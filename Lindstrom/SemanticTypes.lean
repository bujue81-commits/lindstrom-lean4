module

public import Mathlib.ModelTheory.Semantics
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

open FirstOrder FirstOrder.Language

namespace Lindstrom
universe u v
variable (L : Language.{u,v})

abbrev Symbol := Σ n, L.Relations n
abbrev Atom (k : ℕ) := (Fin k × Fin k) ⊕ (Σ s : Symbol L, Fin s.1 → Fin k)

def atomFormula {k : ℕ} : Atom L k → L.BoundedFormula Empty k
  | .inl (i,j) => .equal (.var (.inr i)) (.var (.inr j))
  | .inr ⟨s,t⟩ => .rel s.2 (fun i => .var (.inr (t i)))

namespace AtomicBasis

/-- Candidate profiles for a family of tests, including inconsistent candidates. -/
def Profile (Test : ℕ → Type v) : ℕ → ℕ → Type v
  | 0, k => Set (Test k)
  | n+1, k => Set (Test k) × Set (Profile Test n (k+1))

instance profileFinite {Test : ℕ → Type v} [∀ k, Finite (Test k)]
    (n k : ℕ) : Finite (Profile Test n k) := by
  induction n generalizing k with
  | zero => unfold Profile; infer_instance
  | succ n ih => unfold Profile; infer_instance

variable {L} {Test : ℕ → Type*} {M : Type*} [L.Structure M]

def atomicType (test : ∀ {k}, Test k → L.BoundedFormula Empty k)
    {k : ℕ} (xs : Fin k → M) : Set (Test k) :=
  {a | (test a).Realize Empty.elim xs}

def profile (test : ∀ {k}, Test k → L.BoundedFormula Empty k) :
    (n : ℕ) → {k : ℕ} → (Fin k → M) → Profile Test n k
  | 0, _, xs => atomicType test xs
  | n+1, _, xs => (atomicType test xs, Set.range (fun x => profile test n (Fin.snoc xs x)))

theorem match_extension (test : ∀ {k}, Test k → L.BoundedFormula Empty k)
    {N : Type*} [L.Structure N] {n k : ℕ} {xs : Fin k → M} {ys : Fin k → N}
    (h : profile test (n+1) xs = profile test (n+1) ys) (x : M) :
    ∃ y : N, profile test n (Fin.snoc ys y) = profile test n (Fin.snoc xs x) := by
  have ranges := congrArg Prod.snd h
  change Set.range _ = Set.range _ at ranges
  exact (show profile test n (Fin.snoc xs x) ∈
    Set.range (fun y : N => profile test n (Fin.snoc ys y)) from
    by rw [← ranges]; exact Set.mem_range_self x)

end AtomicBasis

abbrev Profile := AtomicBasis.Profile (Atom L)

instance atomFinite [Finite (Symbol L)] (k : ℕ) : Finite (Atom L k) := by
  classical
  let := Fintype.ofFinite (Symbol L)
  exact Finite.of_fintype _

instance profileFinite [Finite (Symbol L)] (n k : ℕ) : Finite (Profile L n k) := by
  exact AtomicBasis.profileFinite n k

variable {L} {M : Type*} [L.Structure M]
abbrev atomicType {k : ℕ} (xs : Fin k → M) : Set (Atom L k) :=
  AtomicBasis.atomicType (atomFormula L) xs

abbrev profile (n : ℕ) {k : ℕ} (xs : Fin k → M) : Profile L n k :=
  AtomicBasis.profile (atomFormula L) n xs

variable {N : Type*} [L.Structure N] {n k : ℕ} {xs : Fin k → M} {ys : Fin k → N}

theorem match_extension (h : profile (L := L) (n+1) xs = profile (n+1) ys) (x : M) :
    ∃ y : N, profile (L := L) n (Fin.snoc ys y) = profile n (Fin.snoc xs x) :=
  AtomicBasis.match_extension (atomFormula L) h x

end Lindstrom
