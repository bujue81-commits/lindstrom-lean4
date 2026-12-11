module

public import Mathlib.ModelTheory.PartialEquiv

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Lindstrom

/-- A designated system may omit partial isomorphisms which cannot be extended. -/
theorem countable_back_and_forth {L : Language} {M N : Type*}
    [L.Structure M] [L.Structure N] [Countable M] [Countable N]
    (A : Set (M ≃ₚ[L] N)) (start : A)
    (forth : ∀ p : A, ∀ x : M, ∃ q : A, x ∈ q.val.dom ∧ p ≤ q)
    (back : ∀ p : A, ∀ y : N, ∃ q : A, y ∈ q.val.cod ∧ p ≤ q) :
    ∃ e : M ≃[L] N, start.val ≤ e.toEmbedding.toPartialEquiv := by
  classical
  let : Encodable (M ⊕ N) := Encodable.ofCountable _
  let D : M ⊕ N → Order.Cofinal A := Sum.elim
    (fun x => ⟨{p | x ∈ p.val.dom}, fun p => forth p x⟩)
    (fun y => ⟨{p | y ∈ p.val.cod}, fun p => back p y⟩)
  let S : ℕ →o M ≃ₚ[L] N :=
    ⟨Subtype.val ∘ Order.sequenceOfCofinals start D,
      (Subtype.mono_coe _).comp (Order.sequenceOfCofinals.monotone _ _)⟩
  let F := DirectLimit.partialEquivLimit S
  have left : F.dom = ⊤ := by
    apply top_unique
    intro x _
    exact PartialEquiv.dom_le_dom
      (DirectLimit.le_partialEquivLimit S (Encodable.encode (Sum.inl x : M ⊕ N) + 1))
      (Order.sequenceOfCofinals.encode_mem start D (Sum.inl x))
  have right : F.cod = ⊤ := by
    apply top_unique
    intro y _
    exact PartialEquiv.cod_le_cod
      (DirectLimit.le_partialEquivLimit S (Encodable.encode (Sum.inr y : M ⊕ N) + 1))
      (Order.sequenceOfCofinals.encode_mem start D (Sum.inr y))
  refine ⟨F.toEquivOfEqTop left right, ?_⟩
  convert! DirectLimit.le_partialEquivLimit S 0
  rw [PartialEquiv.toEquivOfEqTop_toEmbedding]
  apply Embedding.toPartialEquiv_toEmbedding

end Lindstrom
