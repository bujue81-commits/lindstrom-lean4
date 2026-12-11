module
public import Lindstrom.Characterization

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom.Native
universe u v w s

/-- If a first-order theory entails an abstract sentence, one first-order
conjunction already entails it. -/
theorem finite_fo_consequence {A : Logic.{u,v,w,s}} (hc : A.Compactness) (hb : A.BoolClosed)
    (hf : A.FO_LE) {L} (T : L.Theory) (φ : A.Sentence L)
    (entails : ∀ M, (∀ ψ ∈ T, Sentence.Realize M.Carrier ψ) → A.Holds φ M) :
    ∃ θ : L.Sentence,
      (∀ M : Model.{u,v,w} L, (∀ ψ ∈ T, Sentence.Realize M.Carrier ψ) → Sentence.Realize M.Carrier θ) ∧
      (∀ M, Sentence.Realize M.Carrier θ → A.Holds φ M) := by
  classical
  obtain ⟨neg,hn⟩ := hb.1 L φ
  choose p hp using fun ψ : T => hf L ψ.val
  let g : Option T → A.Sentence L := Option.elim' neg p
  have impossible : ¬ ∃ M, ∀ i, A.Holds (g i) M := by
    rintro ⟨M,hM⟩
    exact (hn M).1 (hM none)
      (entails M (fun ψ hψ => (hp ⟨ψ,hψ⟩ M).1 (hM (some ⟨ψ,hψ⟩))))
  have small : ∃ K : Finset (Option T), ¬ ∃ M, ∀ i ∈ K, A.Holds (g i) M := by
    by_contra! h
    exact impossible (hc.family g h)
  obtain ⟨K,hK⟩ := small
  let selected := K.biUnion (fun i => i.elim ∅ fun ψ => {ψ})
  let θ : L.Sentence := Formula.iInf (fun ψ : selected => ψ.val.val)
  have characterize (M : Model.{u,v,w} L) : Sentence.Realize M.Carrier θ ↔
      ∀ ψ ∈ selected, Sentence.Realize M.Carrier ψ.val := by
    unfold θ Sentence.Realize
    rw [Formula.realize_iInf]
    exact ⟨fun h ψ m => h ⟨ψ,m⟩,fun h ψ => h ψ.val ψ.property⟩
  refine ⟨θ,fun M h => (characterize M).2 (fun ψ _ => h ψ.val ψ.property),?_⟩
  intro M h
  by_contra no
  apply hK
  refine ⟨M,fun i hi => ?_⟩
  cases i with
  | none => exact (hn M).2 no
  | some ψ =>
    exact (hp ψ M).2 ((characterize M).1 h ψ
      (Finset.mem_biUnion.2 ⟨some ψ,hi,Finset.mem_singleton_self ψ⟩))

namespace Logic

/-- Compactness and invariance under first-order elementary equivalence
already imply first-order definability. -/
theorem ElementarilyInvariant.le_fo {A : Logic} (he : A.ElementarilyInvariant)
    (hc : A.Compactness) (hb : A.BoolClosed) (hf : A.FO_LE) : A.LE_FO := by
  intro L φ
  obtain ⟨neg,hn⟩ := hb.1 L φ
  let T : L.Theory := {ψ | ∀ M, A.Holds φ M → Sentence.Realize M.Carrier ψ}
  have entails (M : Model L) (hM : ∀ ψ ∈ T, Sentence.Realize M.Carrier ψ) : A.Holds φ M := by
    by_contra no
    have neighborhood (N : Model L)
        (hN : ∀ ψ ∈ L.completeTheory M.Carrier, Sentence.Realize N.Carrier ψ) : A.Holds neg N := by
      have e : M.Carrier ≅[L] N.Carrier := by
        refine elementarilyEquivalent_iff.2 (fun ψ => ⟨fun h => hN ψ h, ?_⟩)
        intro h
        by_contra hm
        exact (Sentence.realize_not N.Carrier).1 (hN ψ.not ((Sentence.realize_not M.Carrier).2 hm)) h
      exact (hn N).2 (fun yes => no ((he L φ M N e).2 yes))
    obtain ⟨δ,trueAt,refutes⟩ := finite_fo_consequence hc hb hf (L.completeTheory M.Carrier)
      neg neighborhood
    have isConsequence : δ.not ∈ T := by
      intro N yes
      exact (Sentence.realize_not N.Carrier).2 (fun h => (hn N).1 (refutes N h) yes)
    exact (Sentence.realize_not M.Carrier).1 (hM _ isConsequence) (trueAt M fun _ h => h)
  obtain ⟨θ,necessary,sufficient⟩ := finite_fo_consequence hc hb hf T φ entails
  exact ⟨θ,fun M => ⟨fun yes => necessary M (fun ψ hψ => hψ M yes),sufficient M⟩⟩

theorem le_fo_iff_elementarily_invariant {A : Logic} (hc : A.Compactness)
    (hb : A.BoolClosed) (hf : A.FO_LE) :
    A.LE_FO ↔ A.ElementarilyInvariant :=
  ⟨LE_FO.elementarilyInvariant, fun h => h.le_fo hc hb hf⟩

end Logic
end Lindstrom.Native

