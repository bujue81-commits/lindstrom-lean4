module
public import Lindstrom.QuantifierRank

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom.EF
universe w z
variable {L : Language} {M : Type w} {N : Type z} [L.Structure M] [L.Structure N]

theorem partialIso_iff_atomic {k : ℕ} (xs : Fin k → M) (ys : Fin k → N) :
    IsPartialIso (L := L) (tupleGraph xs ys) ↔ atomicType (L := L) xs = atomicType ys := by
  refine ⟨fun h => Set.ext fun a => ?_,fun h => tupleGraph_good (n := 0) h⟩
  rcases a with ⟨i,j⟩ | ⟨⟨n,r⟩,idx⟩
  · exact h.equality ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩
  · exact h.relation r _ _ (fun i => ⟨idx i,rfl,rfl⟩)

/-- Spoiler may choose either side. Duplicator must preserve the current partial
isomorphism and be able to respond to every move until the rounds are exhausted.
The atomic tests use equality and the relation symbols of the vocabulary. -/
def Wins : (rounds : ℕ) → {k : ℕ} → (Fin k → M) → (Fin k → N) → Prop
  | 0, _, xs, ys => IsPartialIso (L := L) (tupleGraph xs ys)
  | n+1, _, xs, ys => IsPartialIso (L := L) (tupleGraph xs ys) ∧
      (∀ a, ∃ b, Wins n (Fin.snoc xs a) (Fin.snoc ys b)) ∧
      (∀ b, ∃ a, Wins n (Fin.snoc xs a) (Fin.snoc ys b))

/-- Spoiler wins immediately at a non-atomic position or can choose one side
so that every reply leaves a winning position with fewer rounds. -/
def Spoils : (rounds : ℕ) → {k : ℕ} → (Fin k → M) → (Fin k → N) → Prop
  | 0, _, xs, ys => ¬ IsPartialIso (L := L) (tupleGraph xs ys)
  | n+1, _, xs, ys => ¬ IsPartialIso (L := L) (tupleGraph xs ys) ∨
      (∃ a, ∀ b, Spoils n (Fin.snoc xs a) (Fin.snoc ys b)) ∨
      (∃ b, ∀ a, Spoils n (Fin.snoc xs a) (Fin.snoc ys b))

theorem spoils_iff_not_wins {k : ℕ} (n : ℕ) (xs : Fin k → M) (ys : Fin k → N) :
    Spoils (L := L) n xs ys ↔ ¬ Wins (L := L) n xs ys := by
  classical
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [Spoils,Wins,ih,not_and_or,not_forall,not_exists]

theorem wins_iff_profile {k : ℕ} (n : ℕ) (xs : Fin k → M) (ys : Fin k → N) :
    Wins (L := L) n xs ys ↔ profile (L := L) n xs = profile n ys := by
  induction n generalizing k with
  | zero => exact partialIso_iff_atomic xs ys
  | succ n ih =>
    constructor
    · rintro ⟨atomic,forth,back⟩
      have h₁ := (partialIso_iff_atomic xs ys).1 atomic
      have h₂ : Set.range (fun a => profile (L := L) n (Fin.snoc xs a)) =
          Set.range (fun b => profile (L := L) n (Fin.snoc ys b)) := by
        apply Set.Subset.antisymm
        · rintro _ ⟨a,rfl⟩
          obtain ⟨b,hb⟩ := forth a
          exact ⟨b,((ih _ _).1 hb).symm⟩
        · rintro _ ⟨b,rfl⟩
          obtain ⟨a,ha⟩ := back b
          exact ⟨a,(ih _ _).1 ha⟩
      exact congrArg₂ Prod.mk h₁ h₂
    · intro h
      refine ⟨tupleGraph_good h,?_,?_⟩
      · intro a
        obtain ⟨b,hb⟩ := match_extension h a
        exact ⟨b,(ih _ _).2 hb.symm⟩
      · intro b
        obtain ⟨a,ha⟩ := match_extension h.symm b
        exact ⟨a,(ih _ _).2 ha⟩

/-- A response plan contains a choice and a continuation for every legal move.
At zero rounds its only field is the partial-isomorphism certificate. -/
def ResponsePlan : (rounds : ℕ) → {k : ℕ} → (Fin k → M) → (Fin k → N) → Type (max w z)
  | 0, _, xs, ys => ULift.{max w z} (PLift (IsPartialIso (L := L) (tupleGraph xs ys)))
  | n+1, _, xs, ys => ULift.{max w z} (PLift (IsPartialIso (L := L) (tupleGraph xs ys))) ×
      ((a : M) → Σ b : N, ResponsePlan n (Fin.snoc xs a) (Fin.snoc ys b)) ×
      ((b : N) → Σ a : M, ResponsePlan n (Fin.snoc xs a) (Fin.snoc ys b))

theorem nonempty_responsePlan_iff {k : ℕ} (n : ℕ) (xs : Fin k → M) (ys : Fin k → N) :
    Nonempty (ResponsePlan (L := L) n xs ys) ↔ Wins (L := L) n xs ys := by
  classical
  induction n generalizing k with
  | zero => exact ⟨fun ⟨h⟩ => h.down.down,fun h => ⟨⟨⟨h⟩⟩⟩⟩
  | succ n ih =>
    constructor
    · rintro ⟨⟨good,forth,back⟩⟩
      exact ⟨good.down.down,fun a => ⟨(forth a).1,(ih _ _).1 ⟨(forth a).2⟩⟩,
        fun b => ⟨(back b).1,(ih _ _).1 ⟨(back b).2⟩⟩⟩
    · rintro ⟨h,forth,back⟩
      refine ⟨⟨⟨⟨h⟩⟩,?_,?_⟩⟩
      · intro a
        exact ⟨(forth a).choose,Classical.choice ((ih _ _).2 (forth a).choose_spec)⟩
      · intro b
        exact ⟨(back b).choose,Classical.choice ((ih _ _).2 (back b).choose_spec)⟩

theorem wins_weaken {k n : ℕ} {xs : Fin k → M} {ys : Fin k → N}
    (h : Wins (L := L) (n+1) xs ys) : Wins (L := L) n xs ys := by
  induction n generalizing k with
  | zero => exact h.1
  | succ n ih =>
    refine ⟨h.1,?_,?_⟩
    · intro a
      obtain ⟨b,hb⟩ := h.2.1 a
      exact ⟨b,ih hb⟩
    · intro b
      obtain ⟨a,ha⟩ := h.2.2 b
      exact ⟨a,ih ha⟩

theorem wins_iff_rank_agreement [Finite (Symbol L)] [L.IsRelational] {k : ℕ}
    (n : ℕ) (xs : Fin k → M) (ys : Fin k → N) :
    Wins (L := L) n xs ys ↔ ∀ φ : L.BoundedFormula Empty k,
      quantifierRank φ ≤ n → (φ.Realize Empty.elim xs ↔ φ.Realize Empty.elim ys) :=
  (wins_iff_profile n xs ys).trans (profile_eq_iff_agree xs ys n)

end Lindstrom.EF



