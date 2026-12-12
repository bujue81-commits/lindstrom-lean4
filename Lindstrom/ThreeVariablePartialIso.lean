module
public import Lindstrom.ThreeVariableBackAndForth
public import Lindstrom.PotentialIsomorphism

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom.PairEncoding

variable {R S : Vocabulary}

def nullaryAgreement (l r : R 0) : VariableFormula.Sentence R 3 :=
  ⟨(VariableFormula.rel l Fin.elim0).iff (.rel r Fin.elim0),
    by simp [VariableFormula.iff, VariableFormula.and, VariableFormula.not, VariableFormula.Scoped]⟩

theorem realize_nullaryAgreement (W : World R) (l r : R 0) :
    Sentence.Realize W.Carrier (nullaryAgreement l r).toFirstOrder ↔
      (W.rel l Fin.elim0 ↔ W.rel r Fin.elim0) := by
  rw [VariableFormula.Sentence.realize_iff_at W _ (fun _ => Classical.choice W.inhabited)]
  change VariableFormula.Realize W _ ((VariableFormula.rel l _).iff (.rel r _)) ↔ _
  rw [VariableFormula.realize_iff]
  have empty (v : Fin 3 → W.Carrier) : v ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → W.Carrier) :=
    Subsingleton.elim _ _
  simp only [VariableFormula.Realize,empty]

/-- The clauses for a relation symbol on the two sides. -/
def symbolClauses (C : PairEncoding R) : {n : ℕ} → R n → R n → n ≤ 2 →
    List (VariableFormula.Sentence R 3)
  | 0, l, r, _ => [nullaryAgreement l r]
  | 1, l, r, _ =>
    let clauses := C.preservationClauses (.test l) (.test r)
    [clauses.1,clauses.2]
  | 2, l, r, _ =>
    let clauses := C.preservationClauses (.atom l) (.atom r)
    [clauses.1,clauses.2]
  | n+3, _, _, h => (by omega : False).elim

theorem graph_preserves_symbol (C : PairEncoding R) (W : World R) {n : ℕ} (l r : R n) (bound : n ≤ 2)
    (leftUnique : Sentence.Realize W.Carrier (C.endpointClause false).toFirstOrder)
    (rightUnique : Sentence.Realize W.Carrier (C.endpointClause true).toFirstOrder)
    (clauses : ∀ φ ∈ C.symbolClauses l r bound, Sentence.Realize W.Carrier φ.toFirstOrder)
    {f : W.Carrier} {xs ys : Fin n → W.Carrier} (matched : ∀ i, C.Graph W f (xs i) (ys i)) :
    W.rel l xs ↔ W.rel r ys := by
  match n with
  | 0 =>
    simpa only [Subsingleton.elim (Fin.elim0 : Fin 0 → W.Carrier) xs,
      Subsingleton.elim xs ys] using
      (realize_nullaryAgreement W l r).1 (clauses _ (by simp [symbolClauses]))
  | 1 =>
    have h := C.graph_preserves W (.test l) (.test r) leftUnique rightUnique
      (clauses _ (by simp [symbolClauses])) (clauses _ (by simp [symbolClauses]))
      (matched 0) (matched 0)
    have hx : (fun _ : Fin 1 => xs 0) = xs := funext fun i => congrArg xs (Subsingleton.elim 0 i)
    have hy : (fun _ : Fin 1 => ys 0) = ys := funext fun i => congrArg ys (Subsingleton.elim 0 i)
    simpa only [RelationExpression.Eval,true_and,hx,hy] using h
  | 2 =>
    have h := C.graph_preserves W (.atom l) (.atom r) leftUnique rightUnique
      (clauses _ (by simp [symbolClauses])) (clauses _ (by simp [symbolClauses]))
      (matched 0) (matched 1)
    have hx : ![xs 0,xs 1] = xs := by
      funext i
      fin_cases i <;> rfl
    have hy : ![ys 0,ys 1] = ys := by
      funext i
      fin_cases i <;> rfl
    simpa only [RelationExpression.Eval,hx,hy] using h
  | n+3 => omega

/-- Interpret one side of the encoding as a genuine model of the base vocabulary. -/
def sideWorld (C : PairEncoding R) (W : World R) (right : Bool) (copy : ∀ n, S n → R n)
    (hne : Nonempty {x : W.Carrier // W.rel (C.side right) (fun _ => x)}) : World S :=
  ⟨_,hne,fun {_} r xs => W.rel (copy _ r) (Subtype.val ∘ xs)⟩

/-- Equality and the selected relation clauses suffice for a Mathlib partial
isomorphism of the two decoded sides. -/
theorem graph_partialIso (C : PairEncoding R) (W : World R)
    (left right : ∀ n, S n → R n) (bound : ArityBound S 2)
    (h₀ : Nonempty {x : W.Carrier // W.rel C.leftSort (fun _ => x)})
    (h₁ : Nonempty {x : W.Carrier // W.rel C.rightSort (fun _ => x)})
    (leftUnique : Sentence.Realize W.Carrier (C.endpointClause false).toFirstOrder)
    (rightUnique : Sentence.Realize W.Carrier (C.endpointClause true).toFirstOrder)
    (eq₀ : Sentence.Realize W.Carrier (C.preservationClauses .diagonal .diagonal).1.toFirstOrder)
    (eq₁ : Sentence.Realize W.Carrier (C.preservationClauses .diagonal .diagonal).2.toFirstOrder)
    (rel : ∀ n (r : S n) φ, φ ∈ C.symbolClauses (left n r) (right n r) (bound r) →
      Sentence.Realize W.Carrier φ.toFirstOrder) (f : W.Carrier) :
    IsPartialIso (L := lang S)
      (M := (C.sideWorld W false left h₀).Carrier) (N := (C.sideWorld W true right h₁).Carrier)
      (fun x y => C.Graph W f x.val y.val) := by
  constructor
  · intro a b x y hab hxy
    have h := C.graph_preserves W .diagonal .diagonal leftUnique rightUnique eq₀ eq₁ hab hxy
    exact ⟨fun e => Subtype.ext (h.1 (congrArg Subtype.val e)),
      fun e => Subtype.ext (h.2 (congrArg Subtype.val e))⟩
  · intro n r xs ys h
    exact C.graph_preserves_symbol W (left n r) (right n r) (bound r) leftUnique rightUnique (rel n r) h

/-- A sequence of coded partial isomorphisms satisfying coverage and
extension yields a back-and-forth system. -/
theorem potentiallyIsomorphic_of_graphs (C : PairEncoding R) (W : World R)
    (left right : ∀ n, S n → R n)
    (h₀ : Nonempty {x : W.Carrier // W.rel C.leftSort (fun _ => x)})
    (h₁ : Nonempty {x : W.Carrier // W.rel C.rightSort (fun _ => x)})
    (iso : ∀ f, IsPartialIso (L := lang S)
      (M := (C.sideWorld W false left h₀).Carrier) (N := (C.sideWorld W true right h₁).Carrier)
      (fun x y => C.Graph W f x.val y.val))
    (level : ℕ → R 1) (start : ∃ f, W.rel (level 0) (fun _ => f))
    (inc : Sentence.Realize W.Carrier C.extensionClause.toFirstOrder)
    (steps : ∀ n b, Sentence.Realize W.Carrier (C.coverageClause (level n) (level (n+1)) b).toFirstOrder) :
    (C.sideWorld W false left h₀).PotentiallyIsomorphic (C.sideWorld W true right h₁) := by
  let Left := C.sideWorld W false left h₀
  let Right := C.sideWorld W true right h₁
  let Stages := {p : ℕ × W.Carrier // W.rel (level p.1) (fun _ => p.2)}
  let G (p : Stages) (x : Left.Carrier) (y : Right.Carrier) := C.Graph W p.val.2 x.val y.val
  let : Nonempty Stages := by
    obtain ⟨f,hf⟩ := start
    exact ⟨⟨(0,f),hf⟩⟩
  refine ⟨PartialIsoSystem.of_family G (fun p => ?_) ?_ ?_⟩
  · exact iso p.val.2
  · intro p x
    obtain ⟨g,y,hg,extend,mem⟩ := (C.graph_step W _ _ inc (steps p.val.1 false)
      (steps p.val.1 true) p.property).1 x.val x.property
    obtain ⟨p',hp,hl,hy⟩ := mem
    exact ⟨⟨(p.val.1+1,g),hg⟩,fun a b => extend a.val b.val,
      ⟨y,((C.eval_endpoint W true _ y).1 hy).2⟩,⟨p',hp,hl,hy⟩⟩
  · intro p y
    obtain ⟨g,x,hg,extend,mem⟩ := (C.graph_step W _ _ inc (steps p.val.1 false)
      (steps p.val.1 true) p.property).2 y.val y.property
    obtain ⟨p',hp,hx,hr⟩ := mem
    exact ⟨⟨(p.val.1+1,g),hg⟩,fun a b => extend a.val b.val,
      ⟨x,((C.eval_endpoint W false _ x).1 hx).2⟩,⟨p',hp,hx,hr⟩⟩

/-- The three-variable clauses enforce a back-and-forth system on binary vocabularies. -/
theorem potentiallyIsomorphic_of_levels (C : PairEncoding R) (W : World R)
    (left right : ∀ n, S n → R n) (bound : ArityBound S 2)
    (h₀ : Nonempty {x : W.Carrier // W.rel C.leftSort (fun _ => x)})
    (h₁ : Nonempty {x : W.Carrier // W.rel C.rightSort (fun _ => x)})
    (leftUnique : Sentence.Realize W.Carrier (C.endpointClause false).toFirstOrder)
    (rightUnique : Sentence.Realize W.Carrier (C.endpointClause true).toFirstOrder)
    (eq₀ : Sentence.Realize W.Carrier (C.preservationClauses .diagonal .diagonal).1.toFirstOrder)
    (eq₁ : Sentence.Realize W.Carrier (C.preservationClauses .diagonal .diagonal).2.toFirstOrder)
    (rel : ∀ n (r : S n) φ, φ ∈ C.symbolClauses (left n r) (right n r) (bound r) →
      Sentence.Realize W.Carrier φ.toFirstOrder)
    (level : ℕ → R 1) (start : ∃ f, W.rel (level 0) (fun _ => f))
    (inc : Sentence.Realize W.Carrier C.extensionClause.toFirstOrder)
    (steps : ∀ n b, Sentence.Realize W.Carrier (C.coverageClause (level n) (level (n+1)) b).toFirstOrder) :
    (C.sideWorld W false left h₀).PotentiallyIsomorphic (C.sideWorld W true right h₁) :=
  C.potentiallyIsomorphic_of_graphs W left right h₀ h₁
    (C.graph_partialIso W left right bound h₀ h₁ leftUnique rightUnique eq₀ eq₁ rel)
    level start inc steps

end Lindstrom.PairEncoding
