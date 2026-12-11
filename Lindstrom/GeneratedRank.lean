module
public import Lindstrom.GeneratedStructure
public import Lindstrom.NativeRankZero
public import Mathlib.ModelTheory.Complexity

@[expose] public section
open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Lindstrom
universe w
variable {L : Language} {α : Type*}

theorem isQF_of_rank_zero {k : ℕ} {φ : L.BoundedFormula α k} (h : quantifierRank φ = 0) :
    φ.IsQF := by
  induction φ with
  | falsum => exact .falsum
  | equal => exact .of_isAtomic (.equal _ _)
  | rel => exact .of_isAtomic (.rel _ _)
  | imp p q hp hq =>
    change max (quantifierRank p) (quantifierRank q) = 0 at h
    exact .imp (hp (by omega)) (hq (by omega))
  | all p =>
    change quantifierRank p + 1 = 0 at h
    omega

theorem realize_rank_zero_embedding {M N : Type*} [L.Structure M] [L.Structure N]
    (e : M ↪[L] N) (φ : L.Sentence) (h : quantifierRank φ = 0) :
    Sentence.Realize M φ ↔ Sentence.Realize N φ := by
  have semantics := (isQF_of_rank_zero h).realize_embedding e
    (v := (Empty.elim : Empty → M)) (xs := (Fin.elim0 : Fin 0 → M))
  rw [Subsingleton.elim (e ∘ (Empty.elim : Empty → M)) Empty.elim,
    Subsingleton.elim (e ∘ (Fin.elim0 : Fin 0 → M)) Fin.elim0] at semantics
  exact (EF.sentence_realize_iff_zero φ).symm.trans
    (semantics.symm.trans (EF.sentence_realize_iff_zero φ))

/-- Adjoin one extra point. Operations always return an original point, and
the added point is interpreted as the designated element for each input. -/
abbrev optionExtension {M : Type*} [L.Structure M] (a : M) : L.Structure (Option M) where
  funMap f xs := some (Structure.funMap f (fun i => (xs i).getD a))
  RelMap r xs := Structure.RelMap r (fun i => (xs i).getD a)

def optionEmbedding {M : Type*} [L.Structure M] (a : M) :
    @Language.Embedding L M (Option M) _ (optionExtension (L := L) a) := by
  let _ : L.Structure (Option M) := optionExtension a
  exact { toFun := Option.some
          inj' := Option.some_injective _
          map_fun' := fun _ _ => rfl
          map_rel' := fun _ _ => Iff.rfl }

/-- A sentence isolating a finite nonempty structure needs at least one
quantifier, even if every point of the structure has a closed name. -/
theorem positive_rank_of_isolating_sentence {M : Type w} [L.Structure M] [Nonempty M] [Finite M]
    (φ : L.Sentence)
    (isolates : ∀ (N : Type w) [Nonempty N] [L.Structure N],
      Sentence.Realize N φ ↔ Nonempty (M ≃[L] N)) :
    1 ≤ quantifierRank φ := by
  classical
  by_contra! less
  let _ := Fintype.ofFinite M
  let a := Classical.arbitrary M
  let _ : L.Structure (Option M) := optionExtension a
  have self : Sentence.Realize M φ := (isolates M).2 ⟨Language.Equiv.refl L M⟩
  have ext : Sentence.Realize (Option M) φ :=
    (realize_rank_zero_embedding (optionEmbedding a) φ (by omega)).1 self
  obtain ⟨e⟩ := (isolates (Option M)).1 ext
  have counts := Fintype.card_congr e.toEquiv
  rw [Fintype.card_option] at counts
  omega

namespace NativeRankZero

theorem termDepth_iterateBase {α : Type*} (j : ℕ) :
    termDepth (iterateBase (α := α) j) = j+1 := by
  induction j with
  | zero => simp [iterateBase,termDepth]
  | succ j ih =>
    change (Finset.univ.sup fun _ : Fin 1 => termDepth (iterateBase (α := α) j)) + 1 = j+1+1
    rw [ih]
    have upper : (Finset.univ.sup fun _ : Fin 1 => j+1) ≤ j+1 :=
      Finset.sup_le (fun _ _ => le_rfl)
    have lower : j+1 ≤ (Finset.univ.sup fun _ : Fin 1 => j+1) :=
      Finset.le_sup (f := fun _ : Fin 1 => j+1) (Finset.mem_univ 0)
    rw [le_antisymm upper lower]

theorem chain_namedBy_closed_terms (m : ℕ) :
    letI : vocabulary.Structure (Fin (m+1)) := chain m
    NativeProfile.NamedBy (L := vocabulary) (m+1) (Fin.elim0 : Fin 0 → Fin (m+1)) := by
  let _ : vocabulary.Structure (Fin (m+1)) := chain m
  intro a
  have ha : a.val ≤ m := Nat.le_of_lt_succ a.isLt
  refine ⟨⟨iterateBase a.val,by rw [termDepth_iterateBase]; exact Nat.succ_le_succ ha⟩,?_⟩
  apply Fin.ext
  exact (realize_iterateBase m a.val _).trans (min_eq_right ha)

/-- The constant-generated chain has optimum quantifier rank one. -/
theorem chain_isomorphism_sentence_rank_one (m : ℕ) :
    letI : vocabulary.Structure (Fin (m+1)) := chain m
    ∃ φ : vocabulary.Sentence, quantifierRank φ = 1 ∧ formulaTermDepth φ ≤ m+2 ∧
      ∀ (N : Type) [Nonempty N] [vocabulary.Structure N],
        Sentence.Realize N φ ↔ Nonempty (Fin (m+1) ≃[vocabulary] N) := by
  let _ : vocabulary.Structure (Fin (m+1)) := chain m
  let _ := finite_vocabulary
  obtain ⟨φ,upper,depth,correct⟩ := NativeProfile.generated_structure_sentence (chain_namedBy_closed_terms m)
  let comparison (N : Type) [Nonempty N] [vocabulary.Structure N] := correct N
  exact ⟨φ,le_antisymm upper (positive_rank_of_isolating_sentence φ comparison),depth,comparison⟩

end NativeRankZero
end Lindstrom
