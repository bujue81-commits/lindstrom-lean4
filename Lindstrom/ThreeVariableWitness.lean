module
public import Lindstrom.ThreeVariablePartialIso
public import Lindstrom.FiniteModels

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom.ThreeVariable
universe u w
variable {R : Vocabulary.{u}}

/-- The two original vocabularies and the unary and binary coding symbols. -/
inductive Aux (R : Vocabulary.{u}) : Vocabulary.{u}
  | copy (b : Bool) {n : ℕ} (r : R n) : Aux R n
  | side (b : Bool) : Aux R 1
  | level (n : Option ℕ) : Aux R 1
  | leftLink : Aux R 2
  | rightLink : Aux R 2
  | member : Aux R 2
  | next : Aux R 2

theorem aux_bound (h : ArityBound R 2) : ArityBound (Aux R) 2 := by
  intro n p
  cases p with
  | copy _ r => exact h r
  | _ => decide

def coding (R : Vocabulary) : PairEncoding (Aux R) :=
  ⟨.side false,.side true,.leftLink,.rightLink,.member,.next⟩

abbrev copy (b : Bool) (n : ℕ) (r : R n) : Aux R n := .copy b r

theorem copy_injective (b : Bool) (n : ℕ) : Function.Injective (copy (R := R) b n) := by
  intro x y eq
  cases eq
  rfl

/-- A unary marker is nonempty, expressed with one name. -/
def inhabitedMarker (r : Aux R 1) : VariableFormula.Sentence (Aux R) 3 :=
  ⟨(VariableFormula.rel r (fun _ => 0)).ex 0, ⟨⟨fun _ => Set.mem_insert _ _,trivial⟩,trivial⟩⟩

theorem realize_inhabitedMarker (W : World (Aux R)) (r : Aux R 1) :
    Sentence.Realize (W).Carrier (inhabitedMarker r).toFirstOrder ↔
      ∃ x, (W).rel r (fun _ => x) := by
  rw [VariableFormula.Sentence.realize_iff_at W _ (fun _ => Classical.choice W.inhabited)]
  simp [inhabitedMarker,VariableFormula.Realize,Function.comp_def]

namespace Witness
variable (V U : World.{u,w} R)

abbrev Carrier := V.Carrier ⊕ U.Carrier ⊕ (V.Carrier × U.Carrier) ⊕ (V.Carrier → U.Carrier → Prop)
abbrev lhs (x : V.Carrier) : Carrier V U := .inl x
abbrev rhs (y : U.Carrier) : Carrier V U := .inr (.inl y)
abbrev pair (x : V.Carrier) (y : U.Carrier) : Carrier V U := .inr (.inr (.inl (x,y)))
abbrev code (g : V.Carrier → U.Carrier → Prop) : Carrier V U := .inr (.inr (.inr g))

noncomputable def projectLeft : Carrier V U → V.Carrier
  | .inl x => x
  | _ => Classical.arbitrary _
noncomputable def projectRight : Carrier V U → U.Carrier
  | .inr (.inl y) => y
  | _ => Classical.arbitrary _

abbrev Good (F : Finset (RelSymbol R)) (g : V.Carrier → U.Carrier → Prop) :=
  @IsPartialIso (lang (Subvocab F)) V.Carrier U.Carrier
    (V.reduct (includeRel F)).structureOn (U.reduct (includeRel F)).structureOn g

abbrev Ranked (F : Finset (RelSymbol R)) (d k : ℕ) (g : V.Carrier → U.Carrier → Prop) :=
  @AtLevel (lang (Subvocab F)) V.Carrier U.Carrier
    (V.reduct (includeRel F)).structureOn (U.reduct (includeRel F)).structureOn d k g

noncomputable def world (F : Finset (RelSymbol R)) (d : ℕ) : World (Aux R) where
  Carrier := Carrier V U
  inhabited := inferInstance
  rel := fun {_} sym xs => match sym with
    | .copy false r => V.rel r (projectLeft V U ∘ xs)
    | .copy true r => U.rel r (projectRight V U ∘ xs)
    | .side false => ∃ a, xs 0 = lhs V U a
    | .side true => ∃ b, xs 0 = rhs V U b
    | .level none => False
    | .level (some k) => ∃ g, xs 0 = code V U g ∧ Ranked V U F d k g
    | .leftLink => ∃ a b, xs 0 = pair V U a b ∧ xs 1 = lhs V U a
    | .rightLink => ∃ a b, xs 0 = pair V U a b ∧ xs 1 = rhs V U b
    | .member => ∃ g a b, xs 0 = code V U g ∧ xs 1 = pair V U a b ∧ Good V U F g ∧ g a b
    | .next => ∃ g h, xs 0 = code V U g ∧ xs 1 = code V U h ∧ Good V U F h ∧
        ∀ a b, g a b → h a b

variable {V U} {F : Finset (RelSymbol R)} {d : ℕ}
local notation "W" => world V U F d

theorem left_nonempty : Nonempty {x : (W).Carrier // (W).rel (.side false) (fun _ => x)} :=
  ⟨⟨lhs V U (Classical.arbitrary _),_,rfl⟩⟩

theorem right_nonempty : Nonempty {x : (W).Carrier // (W).rel (.side true) (fun _ => x)} :=
  ⟨⟨rhs V U (Classical.arbitrary _),_,rfl⟩⟩

noncomputable def leftIso : V.Carrier ≃[lang R]
    ((coding R).sideWorld W false (copy false) left_nonempty).Carrier where
  toFun a := ⟨lhs V U a,a,rfl⟩
  invFun x := projectLeft V U x.val
  left_inv _ := rfl
  right_inv x := by
    obtain ⟨a,ha⟩ := x.property
    exact Subtype.ext ((congrArg (fun z => lhs V U (projectLeft V U z)) ha).trans ha.symm)
  map_fun' f := nomatch f
  map_rel' _ _ := Iff.rfl

noncomputable def rightIso : U.Carrier ≃[lang R]
    ((coding R).sideWorld W true (copy true) right_nonempty).Carrier where
  toFun b := ⟨rhs V U b,b,rfl⟩
  invFun x := projectRight V U x.val
  left_inv _ := rfl
  right_inv x := by
    obtain ⟨b,hb⟩ := x.property
    exact Subtype.ext ((congrArg (fun z => rhs V U (projectRight V U z)) hb).trans hb.symm)
  map_fun' f := nomatch f
  map_rel' _ _ := Iff.rfl

theorem left_endpoint (p x : (W).Carrier) : ((coding R).endpoint false).Eval W p x ↔
    ∃ a b, p = pair V U a b ∧ x = lhs V U a := by
  rw [PairEncoding.eval_endpoint]
  change ((∃ a b, p = pair V U a b ∧ x = lhs V U a) ∧ (∃ a, x = lhs V U a)) ↔ _
  exact ⟨And.left, fun h => ⟨h, by obtain ⟨a,_,_,hx⟩ := h; exact ⟨a,hx⟩⟩⟩

theorem right_endpoint (p x : (W).Carrier) : ((coding R).endpoint true).Eval W p x ↔
    ∃ a b, p = pair V U a b ∧ x = rhs V U b := by
  rw [PairEncoding.eval_endpoint]
  change ((∃ a b, p = pair V U a b ∧ x = rhs V U b) ∧ (∃ b, x = rhs V U b)) ↔ _
  exact ⟨And.left, fun h => ⟨h, by obtain ⟨_,b,_,hx⟩ := h; exact ⟨b,hx⟩⟩⟩

theorem left_endpoint_pair (a : V.Carrier) (b : U.Carrier) (x : (W).Carrier) :
    ((coding R).endpoint false).Eval W (pair V U a b) x ↔ x = lhs V U a := by
  refine (left_endpoint (F := F) (d := d) (pair V U a b) x).trans ?_
  constructor
  · rintro ⟨a',b',eq,hx⟩
    have h := congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj eq)))
    exact hx.trans (congrArg (lhs V U) h.symm)
  · intro h
    exact ⟨a,b,rfl,h⟩

theorem right_endpoint_pair (a : V.Carrier) (b : U.Carrier) (x : (W).Carrier) :
    ((coding R).endpoint true).Eval W (pair V U a b) x ↔ x = rhs V U b := by
  refine (right_endpoint (F := F) (d := d) (pair V U a b) x).trans ?_
  constructor
  · rintro ⟨a',b',eq,hx⟩
    have h := congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj eq)))
    exact hx.trans (congrArg (rhs V U) h.symm)
  · intro h
    exact ⟨a,b,rfl,h⟩

theorem member_total (f p : (W).Carrier) (h : (W).rel .member ![f,p]) :
    ∃ x y, ((coding R).endpoint false).Eval W p x ∧ ((coding R).endpoint true).Eval W p y := by
  obtain ⟨g,a,b,_,ep,_,_⟩ := h
  change p = pair V U a b at ep
  subst p
  exact ⟨_,_,(left_endpoint_pair _ _ _).2 rfl,(right_endpoint_pair _ _ _).2 rfl⟩

theorem left_unique : Sentence.Realize (W).Carrier ((coding R).endpointClause false).toFirstOrder := by
  apply ((coding R).realize_endpointClause W false).2
  intro p x y hx hy
  obtain ⟨a,b,rfl,rfl⟩ := (left_endpoint p x).1 hx
  exact ((left_endpoint_pair a b y).1 hy).symm

theorem right_unique : Sentence.Realize (W).Carrier ((coding R).endpointClause true).toFirstOrder := by
  apply ((coding R).realize_endpointClause W true).2
  intro p x y hx hy
  obtain ⟨a,b,rfl,rfl⟩ := (right_endpoint p x).1 hx
  exact ((right_endpoint_pair a b y).1 hy).symm

theorem graph_iff (f x y : (W).Carrier) : (coding R).Graph W f x y ↔
    ∃ g a b, f = code V U g ∧ x = lhs V U a ∧ y = rhs V U b ∧ Good V U F g ∧ g a b := by
  constructor
  · rintro ⟨p,hp,hx,hy⟩
    obtain ⟨g,a,b,ef,ep,good,mem⟩ := hp
    change p = pair V U a b at ep
    subst p
    exact ⟨g,a,b,ef,(left_endpoint_pair _ _ _).1 hx,(right_endpoint_pair _ _ _).1 hy,good,mem⟩
  · rintro ⟨g,a,b,rfl,rfl,rfl,good,mem⟩
    exact ⟨pair V U a b,⟨g,a,b,rfl,rfl,good,mem⟩,
      (left_endpoint_pair _ _ _).2 rfl,(right_endpoint_pair _ _ _).2 rfl⟩

theorem extension : Sentence.Realize (W).Carrier (coding R).extensionClause.toFirstOrder := by
  apply ((coding R).realize_extension W).2
  intro f q p edge mem
  obtain ⟨g,h,ef,eq,good,inc⟩ := edge
  obtain ⟨g',a,b,ef',ep,_,hg⟩ := mem
  have same : g' = g := by simpa [code] using ef'.symm.trans ef
  subst g'
  exact ⟨h,a,b,eq,ep,good,inc _ _ hg⟩

theorem start (eq : reductProfile F d V = reductProfile F d U) :
    ∃ g, Ranked V U F d 0 g :=
  initial_level (L := lang (Subvocab F)) (M := (V.reduct (includeRel F)).Carrier)
    (N := (U.reduct (includeRel F)).Carrier) eq

theorem coverage {k : ℕ} (lt : k < d) (b : Bool) :
    Sentence.Realize (W).Carrier
      ((coding R).coverageClause (.level (some k)) (.level (some (k+1))) b).toFirstOrder := by
  let _ : (lang (Subvocab F)).Structure V.Carrier := (V.reduct (includeRel F)).structureOn
  let _ : (lang (Subvocab F)).Structure U.Carrier := (U.reduct (includeRel F)).structureOn
  apply ((coding R).realize_coverage W _ _ _).2
  rintro f x ⟨g,rfl,hg⟩ hx
  cases b with
  | false =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨q,hq,inc,b,hmem⟩ := level_forth (L := lang (Subvocab F)) hg lt a
    have good := level_good hq
    exact ⟨code V U q,pair V U a b,rhs V U b,⟨g,q,rfl,rfl,good,inc⟩,
      ⟨q,rfl,hq⟩,⟨q,a,b,rfl,rfl,good,hmem⟩,
      (left_endpoint_pair _ _ _).2 rfl,(right_endpoint_pair _ _ _).2 rfl⟩
  | true =>
    obtain ⟨b,rfl⟩ := hx
    obtain ⟨q,hq,inc,a,hmem⟩ := level_back (L := lang (Subvocab F)) hg lt b
    have good := level_good hq
    exact ⟨code V U q,pair V U a b,lhs V U a,⟨g,q,rfl,rfl,good,inc⟩,
      ⟨q,rfl,hq⟩,⟨q,a,b,rfl,rfl,good,hmem⟩,
      (right_endpoint_pair _ _ _).2 rfl,(left_endpoint_pair _ _ _).2 rfl⟩

theorem matched_pairs {f x x' y y' : (W).Carrier} (p : (coding R).Graph W f x y)
    (q : (coding R).Graph W f x' y') :
    ∃ g a a' b b', x = lhs V U a ∧ x' = lhs V U a' ∧ y = rhs V U b ∧ y' = rhs V U b' ∧
      Good V U F g ∧ g a b ∧ g a' b' := by
  obtain ⟨g,a,b,ef,ex,ey,good,hab⟩ := (graph_iff f x y).1 p
  obtain ⟨h,a',b',ef',ex',ey',_,ha'b'⟩ := (graph_iff f x' y').1 q
  have same : h = g := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (ef'.symm.trans ef)))
  subst h
  exact ⟨g,a,a',b,b',ex,ex',ey,ey',good,hab,ha'b'⟩

theorem equality_clauses :
    Sentence.Realize (W).Carrier ((coding R).preservationClauses .diagonal .diagonal).1.toFirstOrder ∧
    Sentence.Realize (W).Carrier ((coding R).preservationClauses .diagonal .diagonal).2.toFirstOrder := by
  let _ : (lang (Subvocab F)).Structure V.Carrier := (V.reduct (includeRel F)).structureOn
  let _ : (lang (Subvocab F)).Structure U.Carrier := (U.reduct (includeRel F)).structureOn
  apply (coding R).realize_preservation_of_graph W _ _ left_unique right_unique member_total
  intro f x x' y y' hx hy
  obtain ⟨g,a,a',b,b',rfl,rfl,rfl,rfl,hg,hab,ha'b'⟩ := matched_pairs hx hy
  change lhs V U a = lhs V U a' ↔ rhs V U b = rhs V U b'
  simpa [lhs,rhs] using hg.equality hab ha'b'

theorem symbol_clauses (arity : ArityBound R 2) (good : ∃ g, Good V U F g)
    (r : RelSymbol R) (mem : r ∈ F) (φ : VariableFormula.Sentence (Aux R) 3)
    (hφ : φ ∈ (coding R).symbolClauses (.copy false r.2) (.copy true r.2) (arity r.2)) :
    Sentence.Realize (W).Carrier φ.toFirstOrder := by
  let _ : (lang (Subvocab F)).Structure V.Carrier := (V.reduct (includeRel F)).structureOn
  let _ : (lang (Subvocab F)).Structure U.Carrier := (U.reduct (includeRel F)).structureOn
  obtain ⟨n,r⟩ := r
  have bound := arity r
  match n with
  | 0 =>
    have h : φ = PairEncoding.nullaryAgreement (.copy false r) (.copy true r) := by
      simpa [PairEncoding.symbolClauses] using hφ
    subst φ
    apply (PairEncoding.realize_nullaryAgreement W _ _).2
    obtain ⟨g,hg⟩ := good
    have hr := hg.relation (⟨r,mem⟩ : Subvocab F 0) Fin.elim0 Fin.elim0 (fun x => x.elim0)
    change V.rel r (_ ∘ Fin.elim0) ↔ U.rel r (_ ∘ Fin.elim0)
    rwa [Subsingleton.elim (projectLeft V U ∘ Fin.elim0) Fin.elim0,
      Subsingleton.elim (projectRight V U ∘ Fin.elim0) Fin.elim0]
  | 1 =>
    let p : RelationExpression (Aux R) := .test (.copy false r)
    let q : RelationExpression (Aux R) := .test (.copy true r)
    have h := (coding R).realize_preservation_of_graph W p q left_unique right_unique member_total
    have both := h (by
      intro f x x' y y' first second
      obtain ⟨g,a,a',b,b',rfl,rfl,rfl,rfl,hg,hab,ha'b'⟩ := matched_pairs first second
      change (lhs V U a = lhs V U a' ∧ V.rel r (fun _ => a)) ↔
        (rhs V U b = rhs V U b' ∧ U.rel r (fun _ => b))
      exact and_congr (by simpa [lhs,rhs] using hg.equality hab ha'b')
        (hg.relation (⟨r,mem⟩ : Subvocab F 1) (fun _ => a) (fun _ => b) (fun _ => hab)))
    have hφ' : φ = ((coding R).preservationClauses p q).1 ∨
        φ = ((coding R).preservationClauses p q).2 := by
      simpa [PairEncoding.symbolClauses,p,q] using hφ
    rcases hφ' with rfl | rfl
    · exact both.1
    · exact both.2
  | 2 =>
    let p : RelationExpression (Aux R) := .atom (.copy false r)
    let q : RelationExpression (Aux R) := .atom (.copy true r)
    have h := (coding R).realize_preservation_of_graph W p q left_unique right_unique member_total
    have both := h (by
      intro f x x' y y' first second
      obtain ⟨g,a,a',b,b',rfl,rfl,rfl,rfl,hg,hab,ha'b'⟩ := matched_pairs first second
      have hl : projectLeft V U ∘ ![lhs V U a,lhs V U a'] = ![a,a'] := by
        funext i
        fin_cases i <;> rfl
      have hr : projectRight V U ∘ ![rhs V U b,rhs V U b'] = ![b,b'] := by
        funext i
        fin_cases i <;> rfl
      change V.rel r (projectLeft V U ∘ ![lhs V U a,lhs V U a']) ↔
        U.rel r (projectRight V U ∘ ![rhs V U b,rhs V U b'])
      rw [hl,hr]
      exact hg.relation (⟨r,mem⟩ : Subvocab F 2) _ _ (by
        intro i
        fin_cases i
        · exact hab
        · exact ha'b'))
    have hφ' : φ = ((coding R).preservationClauses p q).1 ∨
        φ = ((coding R).preservationClauses p q).2 := by
      simpa [PairEncoding.symbolClauses,p,q] using hφ
    rcases hφ' with rfl | rfl
    · exact both.1
    · exact both.2
  | n+3 => omega

end Witness
end Lindstrom.ThreeVariable
