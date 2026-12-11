module
public import Lindstrom.FiniteModelsEF

@[expose] public section
open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Lindstrom.EF
variable {M N : Type*} {k : ℕ}

private theorem can_match [Fintype N] {xs : Fin k → M} {ys : Fin k → N}
    (h : ∀ i j, xs i = xs j ↔ ys i = ys j) (room : k < Fintype.card N) (a : M) :
    ∃ (b : N), ∀ (i j : Fin (k+1)), (Fin.snoc xs a : Fin (k+1) → M) i = (Fin.snoc xs a : Fin (k+1) → M) j ↔
      (Fin.snoc ys b : Fin (k+1) → N) i = (Fin.snoc ys b : Fin (k+1) → N) j := by
  classical
  have responds : ∃ b, ∀ i, xs i = a ↔ ys i = b := by
    by_cases represented : a ∈ Set.range xs
    · obtain ⟨j,rfl⟩ := represented
      exact ⟨ys j,fun i => h i j⟩
    · have fresh : ∃ b, b ∉ Set.range ys := by
        by_contra! covered
        have le := Fintype.card_le_of_surjective ys covered
        simp only [Fintype.card_fin] at le
        exact (not_le_of_gt room) le
      obtain ⟨b,hb⟩ := fresh
      exact ⟨b,fun i => ⟨fun eq => (represented ⟨i,eq⟩).elim,fun eq => (hb ⟨i,eq⟩).elim⟩⟩
  obtain ⟨b,matchs⟩ := responds
  refine ⟨b,fun i j => ?_⟩
  refine Fin.lastCases ?_ (fun i => ?_) i <;>
    refine Fin.lastCases ?_ (fun j => ?_) j
  · exact iff_of_true rfl rfl
  · simpa only [Fin.snoc_last,Fin.snoc_castSucc,eq_comm] using matchs j
  · simpa only [Fin.snoc_last,Fin.snoc_castSucc] using matchs i
  · simpa only [Fin.snoc_castSucc] using h i j

/-- In the empty vocabulary, sufficient unused points on both sides allow
Duplicator to preserve all equality tests for the remaining rounds. -/
theorem empty_wins_of_card_lower_bound [Fintype M] [Fintype N]
    [Language.empty.Structure M] [Language.empty.Structure N]
    {n : ℕ} {xs : Fin k → M} {ys : Fin k → N}
    (pat : ∀ i j, xs i = xs j ↔ ys i = ys j)
    (left : k+n ≤ Fintype.card M) (right : k+n ≤ Fintype.card N) :
    Wins (L := Language.empty) n xs ys := by
  have good {k} {xs : Fin k → M} {ys : Fin k → N}
      (h : ∀ i j, xs i = xs j ↔ ys i = ys j) :
      IsPartialIso (L := Language.empty) (tupleGraph xs ys) := by
    constructor
    · rintro _ _ _ _ ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩
      exact h i j
    · intro n r
      exact nomatch r
  induction n generalizing k with
  | zero => exact good pat
  | succ n ih =>
    refine ⟨good pat,?_,?_⟩
    · intro a
      obtain ⟨b,hb⟩ := can_match pat (by omega) a
      exact ⟨b,ih hb (by omega) (by omega)⟩
    · intro b
      obtain ⟨a,ha⟩ := can_match (fun i j => (pat i j).symm) (by omega) b
      exact ⟨a,ih (fun i j => (ha i j).symm) (by omega) (by omega)⟩

local instance (n : ℕ) : Language.empty.Structure (Fin n) := Language.emptyStructure

theorem fin_agree_at_card (m : ℕ) (φ : Language.empty.Sentence)
    (hr : quantifierRank φ ≤ m) :
    Sentence.Realize (Fin m) φ ↔ Sentence.Realize (Fin (m+1)) φ := by
  have h : Wins (L := Language.empty) m (Fin.elim0 : Fin 0 → Fin m)
      (Fin.elim0 : Fin 0 → Fin (m+1)) :=
    empty_wins_of_card_lower_bound (fun i => Fin.elim0 i) (by simp) (by simp)
  exact (wins_iff_sentence_agreement m).1 h φ hr

/-- The uniform upper bound for finite relational structures is sharp already
in the empty vocabulary: isolating an m-element structure requires rank m+1. -/
theorem empty_structure_sentence_rank_lower_bound (m : ℕ) (φ : Language.empty.Sentence)
    (hm : Sentence.Realize (Fin m) φ) (hn : ¬ Sentence.Realize (Fin (m+1)) φ) :
    m+1 ≤ quantifierRank φ := by
  by_contra! h
  exact hn ((fin_agree_at_card m φ (by omega)).1 hm)

theorem empty_structure_sentence_exact_rank (m : ℕ) :
    ∃ φ : Language.empty.Sentence, quantifierRank φ = m+1 ∧
      ∀ (N : Type) [Language.empty.Structure N], Sentence.Realize N φ ↔
        Nonempty (Fin m ≃[Language.empty] N) := by
  obtain ⟨φ,upper,correct⟩ := finite_structure_sentence (L := Language.empty) (M := Fin m)
  have self : Sentence.Realize (Fin m) φ :=
    (correct (Fin m)).2 ⟨Language.Equiv.refl Language.empty (Fin m)⟩
  have larger : ¬ Sentence.Realize (Fin (m+1)) φ := by
    intro h
    obtain ⟨e⟩ := (correct (Fin (m+1))).1 h
    have sizes := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_fin] at sizes
    omega
  exact ⟨φ,le_antisymm (by simpa using upper)
    (empty_structure_sentence_rank_lower_bound m φ self larger),correct⟩

end Lindstrom.EF



