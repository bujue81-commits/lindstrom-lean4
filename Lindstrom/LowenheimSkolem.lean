module
public import Lindstrom.FirstOrderInstance
public import Mathlib.ModelTheory.Skolem

@[expose] public section
open FirstOrder FirstOrder.Language Cardinal

namespace Lindstrom
universe u w

theorem fo_countable_of_countable_language {R : Vocabulary.{u}} [Countable (lang R).Symbols]
    (W : World.{u,w} R) (φ : (lang R).Sentence) (h : FirstOrderLogic.Holds φ W) :
    ∃ V : World.{u,w} R, Countable V.Carrier ∧ FirstOrderLogic.Holds φ V := by
  cases finite_or_infinite W.Carrier with
  | inl fin => exact ⟨W,inferInstance,h⟩
  | inr inf =>
    obtain ⟨S,_,hs⟩ := exists_elementarySubstructure_card_eq (lang R) (M := W.Carrier)
      ∅ aleph0.{0} le_rfl (by simp) (by simpa only [lift_aleph0, lift_le_aleph0, Language.card] using mk_le_aleph0 (α := (lang R).Symbols))
      (by simp)
    have card : Cardinal.mk S = aleph0 := by simpa using hs
    exact ⟨World.pack R S, mk_le_aleph0_iff.1 card.le,
      (World.realize_pack R S φ).2 ((S.subtype.map_sentence φ).2 h)⟩

/-- Collapse off-support symbols of each arity to a single dummy relation. -/
theorem fo_countableModelProperty : FirstOrderLogic.{u,max u w}.CountableModelProperty := by
  classical
  intro R φ ⟨W,hW⟩
  obtain ⟨F,hF⟩ := fo_finiteOccurrence.{u,w} R φ
  let S : Vocabulary.{u} := fun _ => Option F
  let f (n) (r : R n) : S n := if h : (⟨n,r⟩ : RelSymbol R) ∈ F then some ⟨⟨n,r⟩,h⟩ else none
  let V : World S := ⟨W.Carrier,W.inhabited,fun {n} p xs =>
    match p with
    | none => False
    | some r => if eq : r.val.1 = n then W.rel (eq ▸ r.val.2) xs else False⟩
  have hV : FirstOrderLogic.Holds φ (V.reduct f) := by
    apply (hF W.Carrier W.inhabited W.rel (V.reduct f).rel ?_).1 hW
    rintro ⟨n,r⟩ hr xs
    simp [V,World.reduct,f,hr]
  have hsym : Countable (lang S).Symbols := by
    unfold Language.Symbols
    change Countable ((Σ _ : ℕ, Empty) ⊕ (Σ _ : ℕ, Option F))
    infer_instance
  obtain ⟨U,hc,hU⟩ := fo_countable_of_countable_language V ((relHom f).onSentence φ)
    ((realize_reduct f φ V).2 hV)
  exact ⟨U.reduct f,hc,(realize_reduct f φ U).1 hU⟩

end Lindstrom
