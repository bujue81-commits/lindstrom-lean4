module
public import Lindstrom.FiniteModels
public import Lindstrom.LowenheimSkolem

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom
universe u w s
namespace Encoding
variable {R : Vocabulary.{u}} {A : AbstractLogic.{u,w,s}}

def Constraint (A : AbstractLogic) (φ : A.Sentence R) (F : Finset (RelSymbol R)) :
    Option ℕ → World (Aux R) → Prop
  | none, W => Opposes A φ W ∧ ∃ p, marked W (.level (some 0)) p
  | some k, W => StepAt W F k (k+1 : ℕ)

theorem constraint_describes (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.FO_LE) (φ : A.Sentence R) (F : Finset (RelSymbol R))
    (i : Option ℕ) : Describes A (Constraint A φ F i) := by
  cases i with
  | none =>
    exact (opposes_describes he hr hb hf φ).and
      (clause_describes hf (inhabitedLevel (some 0))) hb
  | some k =>
    obtain ⟨p,hp⟩ := clause_describes hf (step F (some k) (some (k+1)))
    exact ⟨p,fun W => (hp W).trans (eval_step W F _ _)⟩

theorem encoding_finitely_satisfiable (hi : A.IsoInvariant) (φ : A.Sentence R)
    (nd : ¬ ∃ ψ : (lang R).Sentence, ∀ W, A.Holds φ W ↔ Sentence.Realize W.Carrier ψ)
    (F : Finset (RelSymbol R)) (K : Finset (Option ℕ)) :
    ∃ W, ∀ i ∈ K, Constraint A φ F i W := by
  let height : Option ℕ → ℕ := Option.elim' 0 Nat.succ
  let d := K.sup height
  obtain ⟨V,U,eq,yes,no⟩ := rank_counterexamples φ nd F d
  let W := Witness.world V U F d
  refine ⟨W,?_⟩
  intro i h
  cases i with
  | none =>
    refine ⟨⟨Witness.left_nonempty,Witness.right_nonempty,?_,?_⟩,Witness.start eq⟩
    · exact (hi R φ V _ Witness.leftIso).1 yes
    · exact fun h => no ((hi R φ U _ Witness.rightIso).2 h)
  | some k =>
    exact Witness.stepAt (show k+1 ≤ d from Finset.le_sup (f := height) h)

/-- A countable presentation by actual abstract sentences. Every finite subfamily has
a common model, and each sentence expresses its specified internal constraint. -/
theorem encoding_theory (hi : A.IsoInvariant) (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.FO_LE) (φ : A.Sentence R)
    (nd : ¬ ∃ ψ : (lang R).Sentence, ∀ W, A.Holds φ W ↔ Sentence.Realize W.Carrier ψ)
    (F : Finset (RelSymbol R)) :
    ∃ f : Option ℕ → A.Sentence (Aux R),
      (∀ i W, A.Holds (f i) W ↔ Constraint A φ F i W) ∧
      (∀ K : Finset (Option ℕ), ∃ W, ∀ i ∈ K, A.Holds (f i) W) := by
  choose f h using constraint_describes he hr hb hf φ F
  refine ⟨f,h,fun K => ?_⟩
  obtain ⟨W,hW⟩ := encoding_finitely_satisfiable hi φ nd F K
  exact ⟨W,fun i hi => (h i W).2 (hW i hi)⟩

theorem active_model (hi : A.IsoInvariant) (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.FO_LE) (hc : A.CountableCompactness)
    (φ : A.Sentence R)
    (nd : ¬ ∃ ψ : (lang R).Sentence, ∀ W, A.Holds φ W ↔ Sentence.Realize W.Carrier ψ)
    (F : Finset (RelSymbol R)) :
    ∃ W, Opposes A φ W ∧ (∃ p, marked W (.level none) p) ∧ StepAt W F none none := by
  obtain ⟨f,h,finiteSat⟩ := encoding_theory hi he hr hb hf φ nd F
  obtain ⟨W,hW⟩ := hc.family f finiteSat
  obtain ⟨opp,p,hp⟩ := (h none W).1 (hW none)
  exact ⟨activate W,opp,⟨p,0,hp⟩,activate_step (fun k => (h (some k) W).1 (hW _))⟩

end Encoding
open Encoding

/-- Countable compactness version with explicit semantic finite occurrence. -/
theorem lindstrom_of_countable_compactness {A : AbstractLogic.{u,w,s}}
    (hi : A.IsoInvariant) (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.FO_LE) (hs : FiniteOccurrence A)
    (hc : A.CountableCompactness) (ls : A.CountableModelProperty) : A.LE_FO := by
  classical
  intro R φ
  by_contra nd
  obtain ⟨F,hF⟩ := hs R φ
  obtain ⟨V,hV⟩ := active_model hi he hr hb hf hc φ nd F
  obtain ⟨p,hp⟩ := clause_describes hf (step F none none)
  have stepDef : Describes A (fun W => StepAt W F none none) :=
    ⟨p,fun W => (hp W).trans (eval_step W F none none)⟩
  obtain ⟨θ,hθ⟩ := (opposes_describes he hr hb hf φ).and
    ((clause_describes hf (inhabitedLevel (R := R) none)).and stepDef hb) hb
  obtain ⟨W,hcW,hw⟩ := ls _ θ ⟨V,(hθ V).2 hV⟩
  obtain ⟨⟨h₀,h₁,yes,no⟩,hn,stepW⟩ := (hθ W).1 hw
  obtain ⟨e⟩ := active_iso h₀ h₁ hn stepW
  exact no ((holds_of_support_iso hi hF _ _ e).1 yes)

/-- Lindström's first theorem for purely relational vocabularies, including nullaries. -/
theorem lindstrom_first_theorem {A : AbstractLogic.{u,w,s}}
    (hi : A.IsoInvariant) (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.FO_LE) (hc : A.Compactness)
    (ls : A.CountableModelProperty) : A.LE_FO :=
  lindstrom_of_countable_compactness hi he hr hb hf
    (finiteOccurrence_of_compact hc he hb hf) hc.countable ls

/-- Unbundled statement on an arbitrary nonempty Mathlib structure. -/
theorem lindstrom_sentence {A : AbstractLogic.{u,w,s}}
    (hi : A.IsoInvariant) (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.FO_LE) (hc : A.Compactness) (ls : A.CountableModelProperty)
    (R : Vocabulary.{u}) (φ : A.Sentence R) :
    ∃ ψ : (lang R).Sentence, ∀ (M : Type w) [Nonempty M] [(lang R).Structure M],
      A.Holds φ (World.pack R M) ↔ Sentence.Realize M ψ := by
  obtain ⟨ψ,hψ⟩ := lindstrom_first_theorem hi he hr hb hf hc ls R φ
  exact ⟨ψ,fun M _ _ => (hψ (World.pack R M)).trans (World.realize_pack R M ψ)⟩

end Lindstrom
