module
public import Lindstrom.MonadicWitness
public import Lindstrom.MonadicDecoding
public import Lindstrom.CountableTheories
public import Lindstrom.PotentialIsoCharacterization

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom
universe u w s

/-- The countable-theory Löwenheim–Skolem property at a specified vocabulary. -/
def AbstractLogic.CountableTheoryModelPropertyOn (A : AbstractLogic.{u,w,s}) (R : Vocabulary.{u}) : Prop :=
  ∀ T : Set (A.Sentence R), T.Countable → A.Satisfiable T →
    ∃ W, Countable W.Carrier ∧ ∀ φ ∈ T, A.Holds φ W

theorem AbstractLogic.CountableTheoryModelPropertyOn.family {A : AbstractLogic.{u,w,s}} {R}
    (h : A.CountableTheoryModelPropertyOn R) {I : Type*} [Countable I] (f : I → A.Sentence R)
    (sat : ∃ W, ∀ i, A.Holds (f i) W) : ∃ W, Countable W.Carrier ∧ ∀ i, A.Holds (f i) W := by
  obtain ⟨V,hV⟩ := sat
  have models : A.Satisfiable (Set.range f) := ⟨V,by rintro _ ⟨i,rfl⟩; exact hV i⟩
  obtain ⟨W,count,hW⟩ := h (Set.range f) (Set.countable_range f) models
  exact ⟨W,count,fun i => hW _ (Set.mem_range_self i)⟩

theorem fo_countableTheoryModelPropertyOn (R : Vocabulary.{u}) :
    FirstOrderLogic.{u,max u w}.CountableTheoryModelPropertyOn R := by
  intro T count
  rintro ⟨W,hW⟩
  have sat : Native.firstOrder.Satisfiable (L := lang R) T :=
    ⟨⟨W.Carrier,W.inhabited,W.structureOn⟩,hW⟩
  obtain ⟨M,hM,hT⟩ := Native.fo_countable_theory.{0,u,w} (lang R) T count sat
  let _ : (lang R).Structure M.Carrier := M.structureOn
  exact ⟨World.pack R M.Carrier,hM,fun p hp =>
    (World.realize_pack R M.Carrier p).2 (hT p hp)⟩

namespace Monadic
variable {R : Vocabulary.{u}} {F : Finset (RelSymbol R)} {A : AbstractLogic.{u,w,s}}
open Encoding (Describes)
open VariableFormula

instance nullarySymbols_finite (F : Finset (RelSymbol R)) : Finite (Subvocab F 0) :=
  Finite.of_injective (fun r => (⟨⟨0,r.val⟩,r.property⟩ : F))
    (fun _ _ h => Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.1 (congrArg Subtype.val h)).2))

theorem countable_code (h : Countable (RelSymbol R)) : Countable (RelSymbol (Code R F)) := by
  let decode : (Bool × RelSymbol R) ⊕ Bool ⊕ (UnaryType F × ℕ) → RelSymbol (Code R F)
    | .inl (b,r) => ⟨r.1,.copy b r.2⟩
    | .inr (.inl b) => ⟨1,.side b⟩
    | .inr (.inr (t,n)) => ⟨1,.marker t n⟩
  have surj : Function.Surjective decode := by
    rintro ⟨n,r⟩
    cases r with
    | copy b p => exact ⟨.inl (b,⟨_,p⟩),rfl⟩
    | side b => exact ⟨.inr (.inl b),rfl⟩
    | marker t n => exact ⟨.inr (.inr (t,n)),rfl⟩
  exact surj.countable

def Opposes (A : AbstractLogic.{u,w,s}) (φ : A.Sentence R) (W : World.{u,w} (Code R F)) : Prop :=
  ∃ h₀ h₁, A.Holds φ (sideWorld W false h₀) ∧ ¬ A.Holds φ (sideWorld W true h₁)

theorem opposes_describes (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.VariableLE 2 1) (arity : ArityBound R 1) (φ : A.Sentence R) :
    Describes A (Opposes (F := F) A φ) := by
  have relative (b : Bool) : ∃ p : A.Sentence (Code R F), ∀ W h,
      A.Holds p W ↔ A.Holds φ (sideWorld W b h) := by
    obtain ⟨f,hf⟩ := he _ _ (copy (F := F) b) (copy_injective b) φ
    obtain ⟨p,hp⟩ := hr _ (.side b) f
    exact ⟨p,fun W h => (hp W h).trans (hf _)⟩
  have dom (b : Bool) : Describes A (fun W : World (Code R F) => Nonempty (domainOf W (.side b))) := by
    obtain ⟨p,hp⟩ := hf _ (aux_bound arity) (inhabitedRelation (.side b : Code R F 1) (0 : Fin 2))
    exact ⟨p,fun W => (hp W).trans (realize_inhabitedRelation W (.side b) (0 : Fin 2))⟩
  obtain ⟨p,hp⟩ := relative false
  obtain ⟨q,hq⟩ := relative true
  obtain ⟨neg,hneg⟩ := hb.1 _ q
  have sides : Describes A (fun W => A.Holds p W ∧ A.Holds neg W) :=
    Encoding.Describes.and ⟨p,fun _ => Iff.rfl⟩ ⟨neg,fun _ => Iff.rfl⟩ hb
  obtain ⟨f,hf⟩ := ((dom false).and (dom true) hb).and sides hb
  exact ⟨f,fun W => (hf W).trans
    ⟨fun ⟨⟨a,b⟩,l,r⟩ => ⟨a,b,(hp W a).1 l,fun h => (hneg W).1 r ((hq W b).2 h)⟩,
    fun ⟨a,b,l,r⟩ => ⟨⟨a,b⟩,(hp W a).2 l,(hneg W).2 (fun h => r ((hq W b).1 h))⟩⟩⟩

def nullaryAgreement (r : Subvocab F 0) : VariableFormula.Sentence (Code R F) 2 :=
  ⟨(rel (.copy false r.val) Fin.elim0).iff (.rel (.copy true r.val) Fin.elim0),
    by simp [VariableFormula.iff,VariableFormula.and,VariableFormula.not,Scoped]⟩

theorem realize_nullaryAgreement (W : World (Code R F)) (r : Subvocab F 0) :
    FirstOrder.Language.Sentence.Realize W.Carrier (nullaryAgreement r).toFirstOrder ↔
      (W.rel (.copy false r.val) Fin.elim0 ↔ W.rel (.copy true r.val) Fin.elim0) := by
  rw [Sentence.realize_iff_at W _ (fun _ => Classical.choice W.inhabited)]
  change Realize W _ ((rel (.copy false r.val) _).iff (.rel (.copy true r.val) _)) ↔ _
  rw [realize_iff]
  have empty (v : Fin 2 → W.Carrier) : v ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → W.Carrier) :=
    Subsingleton.elim _ _
  simp only [Realize,empty]

abbrev Index (F : Finset (RelSymbol R)) :=
  Option (Subvocab F 0 ⊕ Requirement (UnaryType F))

def Index.height : Index F → ℕ
  | some (.inr s) => s.height
  | _ => 0

def Constraint (A : AbstractLogic.{u,w,s}) (φ : A.Sentence R)
    (W : World.{u,w} (Code R F)) : Index F → Prop
  | none => Opposes A φ W
  | some (.inl r) => W.rel (.copy false r.val) Fin.elim0 ↔ W.rel (.copy true r.val) Fin.elim0
  | some (.inr s) => s.Holds W

theorem constraint_describes (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.VariableLE 2 1) (arity : ArityBound R 1)
    (φ : A.Sentence R) (i : Index F) : Describes A (fun W => Constraint A φ W i) := by
  match i with
  | none => exact opposes_describes he hr hb hf arity φ
  | some (.inl r) =>
    obtain ⟨p,hp⟩ := hf _ (aux_bound arity) (nullaryAgreement r)
    exact ⟨p,fun W => (hp W).trans (realize_nullaryAgreement W r)⟩
  | some (.inr s) =>
    obtain ⟨p,hp⟩ := hf _ (aux_bound arity) s.sentence
    exact ⟨p,fun W => (hp W).trans (s.realize_sentence W)⟩

theorem encoding_finitely_satisfiable_on (φ : A.Sentence R)
    (hi : ∀ V U : World R, (V.Carrier ≃[lang R] U.Carrier) → (A.Holds φ V ↔ A.Holds φ U))
    (nd : ¬ ∃ ψ : (lang R).Sentence, ∀ W, A.Holds φ W ↔ FirstOrder.Language.Sentence.Realize W.Carrier ψ)
    (K : Finset (Index F)) :
    ∃ W : World.{u,w} (Code R F), ∀ i ∈ K, Constraint A φ W i := by
  let d := K.sup Index.height
  obtain ⟨V,U,eq,yes,no⟩ := rank_counterexamples φ nd F d
  obtain ⟨E⟩ := enumerations_of_profile eq
  refine ⟨E.world,fun i hiK => ?_⟩
  match i with
  | none =>
    exact ⟨E.left_nonempty,E.right_nonempty,(hi V _ E.leftIso).1 yes,fun h => no ((hi U _ E.rightIso).2 h)⟩
  | some (.inl r) => exact E.nullary eq r
  | some (.inr s) => exact E.realizes s (Finset.le_sup (f := Index.height) hiK)

theorem encoding_finitely_satisfiable (hi : A.IsoInvariant) (φ : A.Sentence R)
    (nd : ¬ ∃ ψ : (lang R).Sentence, ∀ W, A.Holds φ W ↔ FirstOrder.Language.Sentence.Realize W.Carrier ψ)
    (K : Finset (Index F)) :
    ∃ W : World.{u,w} (Code R F), ∀ i ∈ K, Constraint A φ W i :=
  encoding_finitely_satisfiable_on φ (hi R φ) nd K

theorem encoding_theory (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.VariableLE 2 1) (arity : ArityBound R 1)
    (φ : A.Sentence R)
    (hi : ∀ V U : World R, (V.Carrier ≃[lang R] U.Carrier) → (A.Holds φ V ↔ A.Holds φ U))
    (nd : ¬ ∃ ψ : (lang R).Sentence, ∀ W, A.Holds φ W ↔ FirstOrder.Language.Sentence.Realize W.Carrier ψ) :
    ∃ f : Index F → A.Sentence (Code R F),
      (∀ i W, A.Holds (f i) W ↔ Constraint A φ W i) ∧
      (∀ K : Finset (Index F), ∃ W, ∀ i ∈ K, A.Holds (f i) W) := by
  choose f h using constraint_describes he hr hb hf arity φ (F := F)
  refine ⟨f,h,fun K => ?_⟩
  obtain ⟨W,hW⟩ := encoding_finitely_satisfiable_on φ hi nd K
  exact ⟨W,fun i hi => (h i W).2 (hW i hi)⟩

theorem encoding_countable_model (hi : A.IsoInvariant) (he : A.ExpansionInvariant)
    (hr : Relativization A) (hb : A.BoolClosed) (hf : A.VariableLE 2 1) (arity : ArityBound R 1)
    (hc : A.CountableCompactnessOn (Code R F)) (ls : A.CountableTheoryModelPropertyOn (Code R F))
    (φ : A.Sentence R)
    (nd : ¬ ∃ ψ : (lang R).Sentence, ∀ W, A.Holds φ W ↔ FirstOrder.Language.Sentence.Realize W.Carrier ψ) :
    ∃ W : World.{u,w} (Code R F), Countable W.Carrier ∧ ∀ i, Constraint A φ W i := by
  obtain ⟨f,h,finiteSat⟩ := encoding_theory he hr hb hf arity φ (hi R φ) nd (F := F)
  have sat := hc.family f finiteSat
  obtain ⟨W,count,hW⟩ := ls.family f sat
  exact ⟨W,count,fun i => (h i W).1 (hW i)⟩

theorem sentence_of_countable_compactness_and_theory_ls (hi : A.IsoInvariant)
    (he : A.ExpansionInvariant) (hr : Relativization A) (hb : A.BoolClosed)
    (hf : A.VariableLE 2 1) (arity : ArityBound R 1)
    (hc : A.CountableCompactnessOn (Code R F)) (ls : A.CountableTheoryModelPropertyOn (Code R F))
    (φ : A.Sentence R) (support : Supports A φ F) :
    ∃ ψ : (lang R).Sentence, ∀ W, A.Holds φ W ↔ FirstOrder.Language.Sentence.Realize W.Carrier ψ := by
  classical
  by_contra nd
  obtain ⟨W,count,models⟩ := encoding_countable_model hi he hr hb hf arity hc ls φ nd
  obtain ⟨h₀,h₁,yes,no⟩ := models none
  obtain ⟨e⟩ := sides_isomorphic (fun s => models (some (.inr s))) arity
    (fun r => models (some (.inl r))) h₀ h₁
  exact no ((holds_of_support_iso hi support _ _ e).1 yes)

def CompactCountableVocabularies (A : AbstractLogic.{u,w,s}) : Prop :=
  ∀ R, ArityBound R 1 → Countable (RelSymbol R) → A.CompactnessOn R

def CountableTheoryModels (A : AbstractLogic.{u,w,s}) : Prop :=
  ∀ R, ArityBound R 1 → Countable (RelSymbol R) → A.CountableTheoryModelPropertyOn R

def FirstOrderUpperBound (A : AbstractLogic.{u,w,s}) : Prop :=
  ∀ R, ArityBound R 1 → Countable (RelSymbol R) → ∀ φ : A.Sentence R,
    ∃ ψ : (lang R).Sentence, ∀ W, A.Holds φ W ↔ FirstOrder.Language.Sentence.Realize W.Carrier ψ

/-- The monadic Lindström theorem for extensions of FO². Countable
Löwenheim–Skolem is used only for a countable theory in a countable
vocabulary of arity at most one. -/
theorem lindstrom_of_compactness_and_theory_ls (hi : A.IsoInvariant)
    (he : A.ExpansionInvariant) (hr : Relativization A) (hb : A.BoolClosed)
    (hf : A.VariableLE 2 1) (hc : CompactCountableVocabularies A) (ls : CountableTheoryModels A) :
    FirstOrderUpperBound A := by
  intro R arity count φ
  let _ : Countable (RelSymbol R) := count
  have copies : Countable (RelSymbol (Copies R)) := by
    let f : RelSymbol R ⊕ RelSymbol R → RelSymbol (Copies R)
      | .inl r => ⟨r.1,.inl r.2⟩
      | .inr r => ⟨r.1,.inr r.2⟩
    have surj : Function.Surjective f := by
      rintro ⟨n,r⟩
      cases r with
      | inl r => exact ⟨.inl ⟨n,r⟩,rfl⟩
      | inr r => exact ⟨.inr ⟨n,r⟩,rfl⟩
    exact surj.countable
  obtain ⟨F,hF⟩ := finiteSupport_of_compact_variableLE (hc _ arity.copies copies) he hb hf arity (by decide) φ
  have code := countable_code (F := F) count
  exact sentence_of_countable_compactness_and_theory_ls hi he hr hb hf arity
    (hc _ (aux_bound arity) code).countable (ls _ (aux_bound arity) code) φ hF

theorem lindstrom_iff_compactness_and_theory_ls {B : AbstractLogic.{u,max u w,s}}
    (hi : B.IsoInvariant) (he : B.ExpansionInvariant) (hr : Relativization B)
    (hb : B.BoolClosed) (hf : B.VariableLE 2 1) :
    (CompactCountableVocabularies B ∧ CountableTheoryModels B) ↔ FirstOrderUpperBound B := by
  constructor
  · rintro ⟨hc,hls⟩
    exact lindstrom_of_compactness_and_theory_ls hi he hr hb hf hc hls
  · intro h
    refine ⟨fun R arity count => compactnessOn_of_le_fo (h R arity count),?_⟩
    intro R arity count T countT
    rintro ⟨W,hW⟩
    choose f hf using h R arity count
    have sat : FirstOrderLogic.Satisfiable (R := R) (f '' T) :=
      ⟨W,by rintro _ ⟨φ,hφ,rfl⟩; exact (hf φ W).1 (hW φ hφ)⟩
    obtain ⟨N,hN,hT⟩ := fo_countableTheoryModelPropertyOn.{u,w} R (f '' T) (countT.image f) sat
    exact ⟨N,hN,fun φ hφ => (hf φ N).2 (hT _ ⟨φ,hφ,rfl⟩)⟩

/-- Direct semantics on all nonempty models of a countable monadic vocabulary. -/
theorem lindstrom_sentence (hi : A.IsoInvariant) (he : A.ExpansionInvariant)
    (hr : Relativization A) (hb : A.BoolClosed) (hf : A.VariableLE 2 1)
    (hc : CompactCountableVocabularies A) (ls : CountableTheoryModels A)
    (arity : ArityBound R 1) (count : Countable (RelSymbol R)) (φ : A.Sentence R) :
    ∃ ψ : (lang R).Sentence, ∀ (M : Type w) [Nonempty M] [(lang R).Structure M],
      A.Holds φ (World.pack R M) ↔ FirstOrder.Language.Sentence.Realize M ψ := by
  obtain ⟨ψ,hψ⟩ := lindstrom_of_compactness_and_theory_ls hi he hr hb hf hc ls R arity count φ
  exact ⟨ψ,fun M _ _ => (hψ (World.pack R M)).trans (World.realize_pack R M ψ)⟩

end Monadic
end Lindstrom
