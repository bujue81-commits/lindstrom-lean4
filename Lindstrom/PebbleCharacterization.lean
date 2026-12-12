module
public import Lindstrom.PebbleUltraproduct
public import Lindstrom.FinitePebbleSystem
public import Lindstrom.RelationalSentenceSupport
public import Lindstrom.ThreeVariableMain

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom
universe u v w s
variable {R S : Vocabulary.{u}} {k m : ℕ}

namespace VariableFormula

def renameRelations (f : ∀ n, R n → S n) : VariableFormula R k → VariableFormula S k
  | .falsum => .falsum
  | .equal i j => .equal i j
  | .rel r args => .rel (f _ r) args
  | .imp p q => .imp (renameRelations f p) (renameRelations f q)
  | .all i p => .all i (renameRelations f p)

theorem scoped_renameRelations (f : ∀ n, R n → S n) (p : VariableFormula R k) (D : Set (Fin k)) :
    (p.renameRelations f).Scoped D ↔ p.Scoped D := by
  induction p generalizing D <;> simp [renameRelations, Scoped, *]

theorem realize_renameRelations (f : ∀ n, R n → S n) (W : World S) (p : VariableFormula R k)
    (v : Fin k → W.Carrier) :
    Realize W v (p.renameRelations f) ↔ Realize (W.reduct f) v p := by
  induction p generalizing v with
  | falsum | equal | rel => rfl
  | imp p q ihp ihq => exact imp_congr (ihp v) (ihq v)
  | all i p ih => exact forall_congr' fun x => ih (Function.update v i x)

def Sentence.renameRelations (f : ∀ n, R n → S n) (p : Sentence R k) : Sentence S k :=
  ⟨p.val.renameRelations f,(scoped_renameRelations f p.val ∅).2 p.property⟩

theorem Sentence.realize_renameRelations (f : ∀ n, R n → S n) (W : World S) (p : Sentence R k) :
    FirstOrder.Language.Sentence.Realize W.Carrier (p.renameRelations f).toFirstOrder ↔
      FirstOrder.Language.Sentence.Realize (W.reduct f).Carrier p.toFirstOrder := by
  rw [Sentence.realize_toFirstOrder,Sentence.realize_toFirstOrder]
  exact forall_congr' fun v => VariableFormula.realize_renameRelations f W p.val v

def renameNames (f : Fin k → Fin m) : VariableFormula R k → VariableFormula R m
  | .falsum => .falsum
  | .equal i j => .equal (f i) (f j)
  | .rel r args => .rel r (f ∘ args)
  | .imp p q => .imp (renameNames f p) (renameNames f q)
  | .all i p => .all (f i) (renameNames f p)

theorem scoped_renameNames (f : Fin k → Fin m) (p : VariableFormula R k) {D : Set (Fin k)}
    (h : p.Scoped D) : (p.renameNames f).Scoped (f '' D) := by
  induction p generalizing D with
  | falsum => exact trivial
  | equal i j => exact ⟨Set.mem_image_of_mem f h.1,Set.mem_image_of_mem f h.2⟩
  | rel r args => exact fun i => Set.mem_image_of_mem f (h i)
  | imp p q ihp ihq => exact ⟨ihp h.1,ihq h.2⟩
  | all i p ih =>
    change (p.renameNames f).Scoped (insert (f i) (f '' D))
    rw [← Set.image_insert_eq]
    exact ih h

theorem realize_renameNames (f : Fin k → Fin m) (inj : Function.Injective f)
    (W : World R) (p : VariableFormula R k) (v : Fin m → W.Carrier) :
    Realize W v (p.renameNames f) ↔ Realize W (v ∘ f) p := by
  induction p generalizing v with
  | falsum | equal | rel => rfl
  | imp p q ihp ihq => exact imp_congr (ihp v) (ihq v)
  | all i p ih =>
    change (∀ x, Realize W (Function.update v (f i) x) (p.renameNames f)) ↔
      (∀ x, Realize W (Function.update (v ∘ f) i x) p)
    exact forall_congr' fun x => (ih (Function.update v (f i) x)).trans
      (iff_of_eq (congrArg (fun w => Realize W w p) (Function.update_comp_eq_of_injective v inj i x)))

def Sentence.renameNames (f : Fin k → Fin m) (p : Sentence R k) : Sentence R m :=
  ⟨p.val.renameNames f,by simpa using scoped_renameNames f p.val p.property⟩

theorem Sentence.realize_renameNames (f : Fin k → Fin m) (inj : Function.Injective f) (W : World R)
    (p : Sentence R k) : FirstOrder.Language.Sentence.Realize W.Carrier (p.renameNames f).toFirstOrder ↔
      FirstOrder.Language.Sentence.Realize W.Carrier p.toFirstOrder := by
  let v : Fin m → W.Carrier := fun _ => Classical.choice W.inhabited
  rw [Sentence.realize_iff_at W _ v,Sentence.realize_iff_at W _ (v ∘ f)]
  exact VariableFormula.realize_renameNames f inj W p.val v

end VariableFormula

/-- A first-order sentence invariant under the `k`-pebble relation is expressible
in the named fragment when the vocabulary is finite. -/
theorem fo_definable_by_pebbles_finite [Finite (RelSymbol R)] (φ : (lang R).Sentence)
    (h : ∀ V U : World.{u,w} R, V.PebbleEquivalent k U →
      (Sentence.Realize V.Carrier φ ↔ Sentence.Realize U.Carrier φ)) :
    ∃ p : VariableFormula.Sentence R k, ∀ W : World.{u,w} R,
      Sentence.Realize W.Carrier φ ↔ Sentence.Realize W.Carrier p.toFirstOrder := by
  classical
  by_contra nd
  choose V U xs ys hn using fun n =>
    PebbleProfile.finite_round_counterexamples (fun W : World.{u,w} R => Sentence.Realize W.Carrier φ) nd n
  have win := PebbleUltraproduct.pebbleEquivalent V U xs ys (fun n => (hn n).1)
  have yes := (PebbleUltraproduct.realize_sentence V φ).2 (Filter.Eventually.of_forall fun n => (hn n).2.1)
  have no : ¬ Sentence.Realize (PebbleUltraproduct.world U).Carrier φ := by
    intro bad
    have hb := (PebbleUltraproduct.realize_sentence U φ).1 bad
    obtain ⟨n,hn'⟩ := hb.exists
    exact (hn n).2.2 hn'
  exact no ((h _ _ win).1 yes)

/-- Extend a finite reduct by assigning the empty relation to omitted symbols. -/
noncomputable def expandFinite (F : Finset (RelSymbol R)) (W : World (Subvocab F)) : World R := by
  classical
  exact ⟨W.Carrier,W.inhabited,fun {n} r xs => if h : (⟨n,r⟩ : RelSymbol R) ∈ F then
    W.rel ⟨r,h⟩ xs else False⟩

theorem reduct_expandFinite (F : Finset (RelSymbol R)) (W : World (Subvocab F)) :
    (expandFinite F W).reduct (includeRel F) = W := by
  classical
  cases W with
  | mk X h r =>
    unfold World.reduct expandFinite
    congr
    funext n p xs
    exact dite_eq_left p.property

theorem World.PebbleEquivalent.expandFinite {F : Finset (RelSymbol R)} {V U : World (Subvocab F)}
    (h : V.PebbleEquivalent k U) : (Lindstrom.expandFinite F V).PebbleEquivalent k (Lindstrom.expandFinite F U) := by
  classical
  obtain ⟨B⟩ := h
  refine ⟨⟨B.positions,B.inhabited,?_,B.forth,B.back⟩⟩
  intro xs ys hxy
  have a := B.atoms xs ys hxy
  refine ⟨a.equality,fun n r i => ?_⟩
  by_cases hr : (⟨n,r⟩ : RelSymbol R) ∈ F
  · simpa only [Lindstrom.expandFinite,dite_eq_left hr] using a.relation n ⟨r,hr⟩ i
  · simp only [Lindstrom.expandFinite,dite_eq_right hr]

/-- The sentence-level preservation theorem for `FO^k`. Invariance under
`k`-pebble systems suffices over arbitrary relational vocabularies. -/
theorem fo_definable_by_pebbles (φ : (lang R).Sentence)
    (h : ∀ V U : World.{u,w} R, V.PebbleEquivalent k U →
      (Sentence.Realize V.Carrier φ ↔ Sentence.Realize U.Carrier φ)) :
    ∃ p : VariableFormula.Sentence R k, ∀ W : World.{u,w} R,
      Sentence.Realize W.Carrier φ ↔ Sentence.Realize W.Carrier p.toFirstOrder := by
  obtain ⟨F,ψ,hψ⟩ := RelationalSentenceSupport.sentence_on_reduct φ
  let _ : Finite (RelSymbol (Subvocab F)) := inferInstanceAs (Finite (Symbol (lang (Subvocab F))))
  have realize_expanded (W : World.{u,w} (Subvocab F)) :
      Sentence.Realize (expandFinite F W).Carrier φ ↔ Sentence.Realize W.Carrier ψ := by
    rw [hψ, reduct_expandFinite]
  obtain ⟨p,hp⟩ := fo_definable_by_pebbles_finite ψ (fun V U win =>
    (realize_expanded V).symm.trans ((h _ _ win.expandFinite).trans (realize_expanded U)))
  exact ⟨p.renameRelations (includeRel F),fun W =>
    (hψ W).trans ((hp (W.reduct (includeRel F))).trans
      (VariableFormula.Sentence.realize_renameRelations (includeRel F) W p).symm)⟩

def AbstractLogic.LE_Variable (A : AbstractLogic.{u,w,s}) (k m : ℕ) : Prop :=
  ∀ R, ArityBound R m → ∀ φ : A.Sentence R, ∃ p : VariableFormula.Sentence R k,
    ∀ W, A.Holds φ W ↔ Sentence.Realize W.Carrier p.toFirstOrder

def AbstractLogic.PebbleInvariantUpToArity (A : AbstractLogic.{u,w,s}) (k m : ℕ) : Prop :=
  ∀ R, ArityBound R m → ∀ (φ : A.Sentence R) (V U : World R), V.PebbleEquivalent k U →
    (A.Holds φ V ↔ A.Holds φ U)

theorem AbstractLogic.pebbleInvariantUpToArity_iff_finite_system (A : AbstractLogic.{u,w,s}) :
    A.PebbleInvariantUpToArity k m ↔
      ∀ R, ArityBound R m → ∀ (φ : A.Sentence R) (V U : World R),
        Nonempty (FinitePebbleSystem k V U) → (A.Holds φ V ↔ A.Holds φ U) := by
  simp only [AbstractLogic.PebbleInvariantUpToArity, World.pebbleEquivalent_iff_finite_system]

theorem AbstractLogic.VariableLE.of_le {A : AbstractLogic.{u,w,s}} (h : A.VariableLE m k)
    {n : ℕ} (hn : n ≤ m) : A.VariableLE n k := by
  intro R arity p
  obtain ⟨φ,hφ⟩ := h R arity (p.renameNames (Fin.castLE hn))
  exact ⟨φ,fun W => (hφ W).trans
    (VariableFormula.Sentence.realize_renameNames (Fin.castLE hn) (Fin.castLE_injective hn) W p)⟩

theorem AbstractLogic.LE_Variable.pebbleInvariant {A : AbstractLogic.{u,w,s}} (h : A.LE_Variable k m) :
    A.PebbleInvariantUpToArity k m := by
  intro R bound φ V U win
  obtain ⟨p,hp⟩ := h R bound φ
  exact (hp V).trans ((win.realize_sentence p).trans (hp U).symm)

/-- Lindström's theorem for regular extensions of the `k`-variable fragment
when `k ≥ 3` and the vocabulary is relational of arity at most two. -/
theorem lindstrom_variable_of_compactness_and_pebbles {A : AbstractLogic.{u,w,s}} (enough : 3 ≤ k)
    (he : A.ExpansionInvariant) (hr : Relativization A) (hb : A.BoolClosed) (hf : A.VariableLE k 2)
    (hc : A.CompactnessUpToArity 2) (hi : A.PebbleInvariantUpToArity k 2) : A.LE_Variable k 2 := by
  intro R bound φ
  have unrestricted : A.PotentialIsoInvariantUpToArity 2 :=
    fun R arity φ V U win => hi R arity φ V U (win.pebbleEquivalent k)
  obtain ⟨ψ,hψ⟩ := ThreeVariable.lindstrom_of_compactness_and_potentialIso he hr hb
    (hf.of_le enough) hc unrestricted R bound φ
  obtain ⟨p,hp⟩ := fo_definable_by_pebbles ψ (fun V U win =>
    (hψ V).symm.trans ((hi R bound φ V U win).trans (hψ U)))
  exact ⟨p,fun W => (hψ W).trans (hp W)⟩

theorem lindstrom_variable_iff_compactness_and_pebbles {B : AbstractLogic.{u,max u w,s}} (enough : 3 ≤ k)
    (he : B.ExpansionInvariant) (hr : Relativization B) (hb : B.BoolClosed) (hf : B.VariableLE k 2) :
    (B.CompactnessUpToArity 2 ∧ B.PebbleInvariantUpToArity k 2) ↔ B.LE_Variable k 2 := by
  constructor
  · rintro ⟨hc,hi⟩
    exact lindstrom_variable_of_compactness_and_pebbles enough he hr hb hf hc hi
  · intro h
    refine ⟨fun R bound => compactnessOn_of_le_fo (fun φ => ?_), h.pebbleInvariant⟩
    obtain ⟨p,hp⟩ := h R bound φ
    exact ⟨p.toFirstOrder,hp⟩

/-- The equivalent named formula agrees on all nonempty Mathlib structures. -/
theorem lindstrom_variable_sentence {A : AbstractLogic.{u,w,s}} (enough : 3 ≤ k)
    (he : A.ExpansionInvariant) (hr : Relativization A) (hb : A.BoolClosed) (hf : A.VariableLE k 2)
    (hc : A.CompactnessUpToArity 2) (hi : A.PebbleInvariantUpToArity k 2)
    (arity : ArityBound R 2) (φ : A.Sentence R) :
    ∃ p : VariableFormula.Sentence R k, ∀ (M : Type w) [Nonempty M] [(lang R).Structure M],
      A.Holds φ (World.pack R M) ↔ Sentence.Realize M p.toFirstOrder := by
  obtain ⟨p,hp⟩ := lindstrom_variable_of_compactness_and_pebbles enough he hr hb hf hc hi R arity φ
  exact ⟨p,fun M _ _ => (hp (World.pack R M)).trans (World.realize_pack R M p.toFirstOrder)⟩

end Lindstrom
