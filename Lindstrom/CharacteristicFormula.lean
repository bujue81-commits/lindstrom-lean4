module

public import Lindstrom.SemanticTypes

@[expose] public section

open FirstOrder FirstOrder.Language
namespace Lindstrom

variable {L : Language} {k : ℕ}

/-- A finite conjunction records exactly which members of a family hold. -/
noncomputable def diagram {I : Type*} [Finite I]
    (f : I → L.BoundedFormula Empty k) (s : Set I) : L.BoundedFormula Empty k := by
  classical
  exact BoundedFormula.iInf fun i => if i ∈ s then f i else (f i).not

theorem realize_diagram {I : Type*} [Finite I] (f : I → L.BoundedFormula Empty k)
    (s : Set I) {M : Type*} [L.Structure M] (xs : Fin k → M) :
    (diagram f s).Realize Empty.elim xs ↔ {i | (f i).Realize Empty.elim xs} = s := by
  classical
  rw [diagram, BoundedFormula.realize_iInf, Set.ext_iff]
  apply forall_congr'
  intro i
  by_cases hi : i ∈ s <;> simp [hi]

namespace AtomicBasis
variable {Test : ℕ → Type*} [∀ k, Finite (Test k)]

noncomputable def characteristic (test : ∀ {k}, Test k → L.BoundedFormula Empty k) :
    (n : ℕ) → {k : ℕ} → Profile Test n k → L.BoundedFormula Empty k
  | 0, _, s => diagram test s
  | n+1, _, (s,t) => diagram test s ⊓
      diagram (fun q => (characteristic test n q).ex) t

theorem realize_characteristic (test : ∀ {k}, Test k → L.BoundedFormula Empty k)
    {M : Type*} [L.Structure M] (n : ℕ) {k : ℕ} (xs : Fin k → M) (q : Profile Test n k) :
    (characteristic test n q).Realize Empty.elim xs ↔ profile test n xs = q := by
  induction n generalizing k with
  | zero => exact realize_diagram _ _ _
  | succ n ih =>
    obtain ⟨s,t⟩ := q
    simp only [characteristic, BoundedFormula.realize_inf, realize_diagram,
      BoundedFormula.realize_ex, ih, profile]
    constructor
    · rintro ⟨rfl,rfl⟩
      rfl
    · intro h
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

end AtomicBasis

variable [Finite (Symbol L)]

noncomputable abbrev characteristic (n : ℕ) {k : ℕ} (q : Profile L n k) : L.BoundedFormula Empty k :=
  AtomicBasis.characteristic (atomFormula L) n q

theorem realize_characteristic {M : Type*} [L.Structure M] (n : ℕ)
    {k : ℕ} (xs : Fin k → M) (q : Profile L n k) :
    (characteristic n q).Realize Empty.elim xs ↔ profile n xs = q :=
  AtomicBasis.realize_characteristic (atomFormula L) n xs q

/-- Definability on every structure in the chosen carrier universe. -/
theorem sentence_of_profile_invariant {World : Type*} (carrier : World → Type*)
    [inst : ∀ W, L.Structure (carrier W)] (P : World → Prop) (n : ℕ)
    (h : ∀ V W, profile (L := L) n (Fin.elim0 : Fin 0 → carrier V) =
      profile n (Fin.elim0 : Fin 0 → carrier W) → P V → P W) :
    ∃ ψ : L.Sentence, ∀ W, P W ↔ Sentence.Realize (carrier W) ψ := by
  let accepted : Set (Profile L n 0) :=
    {q | ∃ W, P W ∧ profile n (Fin.elim0 : Fin 0 → carrier W) = q}
  refine ⟨BoundedFormula.iSup (fun q : accepted => characteristic n q.val), ?_⟩
  intro W
  unfold Sentence.Realize Formula.Realize
  rw [Subsingleton.elim (default : Empty → carrier W) Empty.elim,
    Subsingleton.elim (default : Fin 0 → carrier W) Fin.elim0]
  rw [BoundedFormula.realize_iSup]
  simp only [realize_characteristic]
  constructor
  · intro hw
    exact ⟨⟨_, W, hw, rfl⟩, rfl⟩
  · rintro ⟨q, hq⟩
    obtain ⟨V, hv, eq⟩ := q.property
    exact h V W (eq.trans hq.symm) hv

end Lindstrom
