module
public import Lindstrom.RankedModels

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom
universe u w s
open Encoding

variable {A : AbstractLogic.{u,w,s}} {R : Vocabulary.{u}}

/-- The unary projection has exactly the nonzero finite sizes. The ambient
models can have arbitrary cardinality in the chosen model universe. -/
def ProjectivelyDefinesFiniteness (p : R 1) (χ : A.Sentence R) : Prop :=
  (∀ W, A.Holds χ W → Nonempty (domainOf W p) ∧ Finite (domainOf W p)) ∧
  (∀ n : ℕ, ∃ W, A.Holds χ W ∧ Nonempty (Fin (n+1) ≃ domainOf W p))

namespace Encoding

theorem no_infinite_index (hi : A.IsoInvariant) (he : A.ExpansionInvariant)
    (hr : Relativization A) (hb : A.BoolClosed) (hf : A.FO_LE) (ls : A.CountableModelProperty)
    {φ : A.Sentence R} {F : Finset (RelSymbol R)}
    (hF : Supports A φ F) {W : World (Ranked R)}
    (hs : RankedSystem W F) (ho : Opposes A φ (core W)) : Finite (Index W) := by
  classical
  by_contra hn
  let : Infinite (Index W) := not_finite_iff_infinite.1 hn
  obtain ⟨P,hP,hStep⟩ := hs.active_of_infinite
  let V := markActive (core W) P
  have hV : Opposes A φ V := ho
  obtain ⟨p,hp⟩ := clause_describes hf (step F none none)
  have stepDef : Describes A (fun U => StepAt U F none none) :=
    ⟨p,fun U => (hp U).trans (eval_step U F none none)⟩
  obtain ⟨θ,hθ⟩ := (opposes_describes he hr hb hf φ).and
    ((clause_describes hf (inhabitedLevel (R := R) none)).and stepDef hb) hb
  obtain ⟨U,hc,hU⟩ := ls _ θ ⟨V,(hθ V).2 ⟨hV,hP,hStep⟩⟩
  obtain ⟨⟨h₀,h₁,yes,no⟩,hn,stepU⟩ := (hθ U).1 hU
  obtain ⟨e⟩ := active_iso h₀ h₁ hn stepU
  exact no ((holds_of_support_iso hi hF _ _ e).1 yes)

end Encoding

/-- A sentence beyond FO gives a projective definition of finiteness using
sentence-level Löwenheim–Skolem and finite support. -/
theorem projective_finiteness_of_not_fo (hi : A.IsoInvariant) (he : A.ExpansionInvariant)
    (hr : Relativization A) (hb : A.BoolClosed) (hf : A.FO_LE) (ls : A.CountableModelProperty)
    {φ : A.Sentence R} (nd : ¬ ∃ ψ : (lang R).Sentence,
      ∀ W, A.Holds φ W ↔ Sentence.Realize W.Carrier ψ)
    {F : Finset (RelSymbol R)} (hF : Supports A φ F) :
    ∃ χ : A.Sentence (Ranked R), ProjectivelyDefinesFiniteness Ranked.index χ := by
  obtain ⟨q,hq⟩ := opposes_describes he hr hb hf φ
  obtain ⟨r,hr'⟩ := he (Aux R) (Ranked R) (fun _ => Ranked.base)
    (fun _ _ _ heq => by cases heq; rfl) q
  have ho : Describes A (fun W : World (Ranked R) => Opposes A φ (core W)) :=
    ⟨r,fun W => (hr' W).trans (hq (core W))⟩
  obtain ⟨p,hp⟩ := (clause_describes hf (rankedClause F)).and ho hb
  refine ⟨p,⟨fun W hw => ?_,fun d => ?_⟩⟩
  · obtain ⟨hs,ho⟩ := (hp W).1 hw
    have h := (rankedClause_correct W F).1 hs
    obtain ⟨i,_,hi',_,_⟩ := h.start
    exact ⟨⟨⟨i,hi'⟩⟩,no_infinite_index hi he hr hb hf ls hF h ho⟩
  · obtain ⟨V,U,eq,yes,no⟩ := rank_counterexamples φ nd F d
    let W := Witness.rankedWorld V U F d
    refine ⟨W,(hp W).2 ⟨(rankedClause_correct W F).2 (Witness.ranked_system eq),?_⟩,
      ⟨Witness.indexEquiv⟩⟩
    refine ⟨Witness.left_nonempty,Witness.right_nonempty,?_,?_⟩
    · exact (hi R φ V _ Witness.leftIso).1 yes
    · exact fun h => no ((hi R φ U _ Witness.rightIso).2 h)

end Lindstrom
