module
public import Lindstrom.PebbleCharacterization

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom.OneVariable
universe u v w s
variable {R : Vocabulary.{u}} {V : World.{u,v} R} {U : World.{u,w} R}

private theorem update_eq_constant {X : Type*} (xs : Fin 1 → X) (i : Fin 1) (a : X) :
    Function.update xs i a = fun _ => a :=
  funext fun j => by rw [Subsingleton.elim j i, Function.update_self]

/-- The one-pebble atomic diagrams realized by elements. For an arbitrary
relation symbol, the diagram reads only the diagonal tuple. -/
def realizedDiagrams (W : World R) : Set (Set (Lindstrom.Atom (lang R) 1)) :=
  Set.range fun a : W.Carrier => PebbleProfile.atomic W (fun _ : Fin 1 => a)

private theorem atoms_eq {xs : Fin 1 → V.Carrier} {ys : Fin 1 → U.Carrier}
    (h : PebbleAtoms V U xs ys) : PebbleProfile.atomic V xs = PebbleProfile.atomic U ys := by
  apply Set.ext
  rintro (⟨i,j⟩ | ⟨⟨n,r⟩,args⟩)
  · exact h.equality i j
  · exact h.relation n r args

theorem pebbleEquivalent_of_diagrams (h : realizedDiagrams V = realizedDiagrams U) :
    V.PebbleEquivalent 1 U := by
  have forth (a : V.Carrier) :
      ∃ b : U.Carrier, PebbleProfile.atomic V (fun _ : Fin 1 => a) =
        PebbleProfile.atomic U (fun _ : Fin 1 => b) := by
    have ha : PebbleProfile.atomic V (fun _ : Fin 1 => a) ∈ realizedDiagrams V := ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := h ▸ ha
    exact ⟨b,hb.symm⟩
  have back (b : U.Carrier) :
      ∃ a : V.Carrier, PebbleProfile.atomic V (fun _ : Fin 1 => a) =
        PebbleProfile.atomic U (fun _ : Fin 1 => b) := by
    have hb : PebbleProfile.atomic U (fun _ : Fin 1 => b) ∈ realizedDiagrams U := ⟨b,rfl⟩
    rw [← h] at hb
    exact hb
  refine ⟨{
    positions := fun xs ys => PebbleProfile.atomic V xs = PebbleProfile.atomic U ys
    inhabited := ?_
    atoms := fun _ _ => PebbleProfile.atomic_agreement
    forth := fun xs ys _ i a => ?_
    back := fun xs ys _ i b => ?_
  }⟩
  · obtain ⟨a⟩ := V.inhabited
    obtain ⟨b,hab⟩ := forth a
    exact ⟨fun _ => a,fun _ => b,hab⟩
  · simpa only [update_eq_constant] using forth a
  · simpa only [update_eq_constant] using back b

private theorem diagrams_eq_of_one_round {xs : Fin 1 → V.Carrier} {ys : Fin 1 → U.Carrier}
    (h : PebbleAt V U 1 xs ys) : realizedDiagrams V = realizedDiagrams U := by
  ext t
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := h.2.1 0 a
    exact ⟨b,by simpa only [update_eq_constant] using (atoms_eq hb.atoms).symm⟩
  · rintro ⟨b,rfl⟩
    obtain ⟨a,ha⟩ := h.2.2 0 b
    exact ⟨a,by simpa only [update_eq_constant] using atoms_eq ha.atoms⟩

/-- One move from a paired position determines the full one-pebble game
because every move replaces the entire assignment. -/
theorem pebbleEquivalent_of_one_round {xs : Fin 1 → V.Carrier} {ys : Fin 1 → U.Carrier}
    (h : PebbleAt V U 1 xs ys) : V.PebbleEquivalent 1 U :=
  pebbleEquivalent_of_diagrams (diagrams_eq_of_one_round h)

theorem pebbleEquivalent_iff_diagrams :
    V.PebbleEquivalent 1 U ↔ realizedDiagrams V = realizedDiagrams U := by
  refine ⟨fun ⟨S⟩ => ?_,pebbleEquivalent_of_diagrams⟩
  obtain ⟨xs,ys,hxy⟩ := S.inhabited
  exact diagrams_eq_of_one_round ⟨S.atoms xs ys hxy,
    fun i a => (S.forth xs ys hxy i a).imp fun _ h => S.atoms _ _ h,
    fun i b => (S.back xs ys hxy i b).imp fun _ h => S.atoms _ _ h⟩

/-- The tuples that can be named using one variable. For arity zero this set
contains the empty tuple on every nonempty carrier. -/
def diagonalTuples (X : Type w) (n : ℕ) : Set (Fin n → X) :=
  Set.range fun a : X => fun _ => a

/-- A one-variable sentence comparing the two copies of a relation on the diagonal. -/
def diagonalAgreement (r : RelSymbol R) : VariableFormula.Sentence (Copies R) 1 :=
  VariableFormula.universalClosure
    ((VariableFormula.rel (.inl r.2) (fun _ => 0)).iff (.rel (.inr r.2) (fun _ => 0)))
    (VariableFormula.scoped_univ _)

theorem realize_diagonalAgreement (W : World (Copies R)) (r : RelSymbol R) :
    Sentence.Realize W.Carrier (diagonalAgreement r).toFirstOrder ↔
      ∀ xs ∈ diagonalTuples W.Carrier r.1, W.rel (.inl r.2) xs ↔ W.rel (.inr r.2) xs := by
  rw [diagonalAgreement, VariableFormula.realize_universalClosure]
  simp only [VariableFormula.realize_iff, VariableFormula.Realize]
  constructor
  · rintro h _ ⟨a,rfl⟩
    exact h (fun _ => a)
  · intro h xs
    exact h _ ⟨xs 0,rfl⟩

theorem copies_pebbleEquivalent (W : World (Copies R))
    (h : ∀ r : RelSymbol R, ∀ xs ∈ diagonalTuples W.Carrier r.1,
      W.rel (.inl r.2) xs ↔ W.rel (.inr r.2) xs) :
    (leftCopy W).PebbleEquivalent 1 (rightCopy W) := by
  apply pebbleEquivalent_of_diagrams
  have atomic (a : W.Carrier) :
      PebbleProfile.atomic (leftCopy W) (fun _ : Fin 1 => a) =
        PebbleProfile.atomic (rightCopy W) (fun _ : Fin 1 => a) := by
    apply atoms_eq
    exact ⟨fun _ _ => Iff.rfl,fun n r _ => h ⟨n,r⟩ _ ⟨a,rfl⟩⟩
  apply Set.ext
  intro t
  exact ⟨fun ⟨a,ha⟩ => ⟨a,(atomic a).symm.trans ha⟩,
    fun ⟨a,ha⟩ => ⟨a,(atomic a).trans ha⟩⟩

variable {A : AbstractLogic.{u,w,s}} {m : ℕ}

/-- A compact logic containing one-variable sentences needs only finitely
many diagonal relation interpretations to decide each one-pebble invariant sentence. -/
theorem finiteSupportOn_of_onePebbleInvariant (he : A.ExpansionInvariant) (hb : A.BoolClosed)
    (hf : A.VariableLEOn (Copies R) 1) (hc : A.CompactnessOn (Copies R))
    (φ : A.Sentence R) (inv : ∀ V U : World R,
      V.PebbleEquivalent 1 U → (A.Holds φ V ↔ A.Holds φ U)) :
    ∃ F, SupportsOn A φ diagonalTuples F := by
  refine finiteSupportOn_of_agreement hc he hb diagonalTuples φ
    (fun W h => inv _ _ (copies_pebbleEquivalent W h)) ?_
  intro r
  obtain ⟨ψ,hψ⟩ := hf (diagonalAgreement r)
  exact ⟨ψ,fun W => (hψ W).trans (realize_diagonalAgreement W r)⟩

/-- One-pebble invariance implies definability by an actual one-variable
sentence in any compact Boolean extension of the fragment. Only compactness
on the doubled source vocabulary is used. -/
theorem sentence_iff_onePebbleInvariant (he : A.ExpansionInvariant) (hb : A.BoolClosed)
    (hf : A.VariableLEOn (Copies R) 1) (hc : A.CompactnessOn (Copies R))
    (φ : A.Sentence R) :
    (∀ V U : World R, V.PebbleEquivalent 1 U → (A.Holds φ V ↔ A.Holds φ U)) ↔
      ∃ p : VariableFormula.Sentence R 1, ∀ W, A.Holds φ W ↔ Sentence.Realize W.Carrier p.toFirstOrder := by
  constructor
  · intro inv
    obtain ⟨F,support⟩ := finiteSupportOn_of_onePebbleInvariant he hb hf hc φ inv
    let _ : Finite (RelSymbol (Subvocab F)) := inferInstanceAs (Finite (Symbol (lang (Subvocab F))))
    let P (W : World.{u,w} (Subvocab F)) := A.Holds φ (expandFinite F W)
    obtain ⟨p,hp⟩ := PebbleProfile.sentence_of_profile_invariant (k := 1) P 1
      (fun V U _ _ h => (inv _ _
        (pebbleEquivalent_of_one_round (PebbleProfile.pebbleAt_of_profile h)).expandFinite).1)
    refine ⟨p.renameRelations (includeRel F),fun W => ?_⟩
    have same : A.Holds φ W ↔ P (W.reduct (includeRel F)) := by
      classical
      cases W with
      | mk X ne rel =>
        apply support X ne
        rintro ⟨n,r⟩ hr xs _
        change rel r xs ↔ if _ : (⟨n,r⟩ : RelSymbol R) ∈ F then rel r xs else False
        rw [dite_eq_left hr]
    exact same.trans ((hp _).trans (VariableFormula.Sentence.realize_renameRelations (includeRel F) W p).symm)
  · rintro ⟨p,hp⟩ V U win
    exact (hp V).trans ((win.realize_sentence p).trans (hp U).symm)

theorem lindstrom_of_compactness_and_pebbles (he : A.ExpansionInvariant) (hb : A.BoolClosed)
    (hf : A.VariableLE 1 m) (hc : A.CompactnessUpToArity m) (hp : A.PebbleInvariantUpToArity 1 m) :
    A.LE_Variable 1 m :=
  fun R arity φ =>
    (sentence_iff_onePebbleInvariant he hb (hf _ arity.copies) (hc _ arity.copies) φ).1 (hp R arity φ)

theorem lindstrom_iff_compactness_and_pebbles {B : AbstractLogic.{u,max u w,s}}
    (he : B.ExpansionInvariant) (hb : B.BoolClosed) (hf : B.VariableLE 1 m) :
    (B.CompactnessUpToArity m ∧ B.PebbleInvariantUpToArity 1 m) ↔ B.LE_Variable 1 m := by
  constructor
  · rintro ⟨hc,hp⟩
    exact lindstrom_of_compactness_and_pebbles he hb hf hc hp
  · intro h
    refine ⟨fun R arity => compactnessOn_of_le_fo (fun φ => ?_),h.pebbleInvariant⟩
    obtain ⟨p,hp⟩ := h R arity φ
    exact ⟨p.toFirstOrder,hp⟩

end Lindstrom.OneVariable
