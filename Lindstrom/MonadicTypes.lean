module
public import Lindstrom.FiniteLevels
public import Lindstrom.FiniteReduct
public import Lindstrom.VariableFragment
public import Mathlib.Data.Finset.Max

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom.Monadic
universe u v w
variable {R : Vocabulary.{u}} {F : Finset (RelSymbol R)}

abbrev UnaryType (F : Finset (RelSymbol R)) := Set (Subvocab F 1)

instance unarySymbols_finite (F : Finset (RelSymbol R)) : Finite (Subvocab F 1) :=
  Finite.of_injective (fun r => (⟨⟨1,r.val⟩,r.property⟩ : F))
    (fun _ _ h => Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.1 (congrArg Subtype.val h)).2))

def unaryType (F : Finset (RelSymbol R)) (W : World R) (a : W.Carrier) : UnaryType F :=
  {r | W.rel r.val (fun _ => a)}

abbrev Fiber (W : World R) (τ : UnaryType F) := {a : W.Carrier // unaryType F W a = τ}

/-- Equal depth-`d` profiles let us match any tuple of length at most `d`,
while retaining the atomic diagram of the tuple. -/
theorem match_tuple {L : Language} {M N : Type*} [L.Structure M] [L.Structure N]
    {d n : ℕ}
    (h : profile (L := L) d (Fin.elim0 : Fin 0 → M) = profile d (Fin.elim0 : Fin 0 → N))
    (bound : n ≤ d) (xs : Fin n → M) :
    ∃ ys : Fin n → N, profile (L := L) (d-n) xs = profile (d-n) ys := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0,by simpa only [Nat.sub_zero,Subsingleton.elim xs Fin.elim0] using h⟩
  | succ n ih =>
    obtain ⟨ys,he⟩ := ih (Nat.le_of_succ_le bound) (Fin.init xs)
    rw [show d-n = (d-(n+1))+1 by omega] at he
    obtain ⟨b,hb⟩ := match_extension he (xs (Fin.last n))
    exact ⟨Fin.snoc ys b,by simpa only [Fin.snoc_init_self] using hb.symm⟩

/-- Agreement to depth `d` implies both sides realize any prescribed unary
type at least `n` times, or neither side does, for each `n ≤ d`. -/
theorem has_tuple_iff {V U : World.{u,w} R} {d n : ℕ}
    (same : profile (L := lang (Subvocab F)) d
        (M := (V.reduct (includeRel F)).Carrier) Fin.elim0 =
      profile (L := lang (Subvocab F)) d (M := (U.reduct (includeRel F)).Carrier) Fin.elim0)
    (τ : UnaryType F) (small : n ≤ d) :
    Nonempty (Fin n ↪ Fiber V τ) ↔ Nonempty (Fin n ↪ Fiber U τ) := by
  have transfer {X Y : World.{u,w} R}
      (h : reductProfile F d X = reductProfile F d Y) (e : Fin n ↪ Fiber X τ) :
      Nonempty (Fin n ↪ Fiber Y τ) := by
    let X' := X.reduct (includeRel F)
    let Y' := Y.reduct (includeRel F)
    let xs : Fin n → X'.Carrier := fun i => (e i).val
    obtain ⟨ys,hys⟩ := match_tuple (N := Y'.Carrier) h small xs
    have atomic := Set.ext_iff.1 (profile_atomic hys)
    have hy (i : Fin n) : unaryType F Y (ys i) = τ := by
      have ht : unaryType F X (xs i) = unaryType F Y (ys i) := by
        ext r
        exact atomic (.inr ⟨⟨1,r⟩,fun _ => i⟩)
      exact ht.symm.trans (e i).property
    refine ⟨⟨fun i => ⟨ys i,hy i⟩,fun i j eq => ?_⟩⟩
    apply e.injective
    apply Subtype.ext
    exact (atomic (.inl (i,j))).2 (congrArg Subtype.val eq)
  exact ⟨fun ⟨e⟩ => transfer same e,fun ⟨e⟩ => transfer same.symm e⟩

/-- Enumerate either the whole type, or as many elements as the depth bound
allows. There are no duplicate entries. -/
structure InitialEnumeration (X : Type v) (d : ℕ) where
  length : ℕ
  le_depth : length ≤ d
  entry : Fin length ↪ X
  exhausted : length < d → Function.Surjective entry

theorem extend_embedding {X : Type v} {n : ℕ} (e : Fin n ↪ X) {x : X}
    (fresh : ∀ i, e i ≠ x) : Nonempty (Fin (n+1) ↪ X) := by
  refine ⟨⟨Fin.snoc e x,Fin.snoc_injective_of_injective e.injective ?_⟩⟩
  rintro ⟨i,hi⟩
  exact fresh i hi

/-- Comparable truncated sizes produce enumerations of the same length.
The enumerations are surjective whenever that length is below the depth. -/
theorem paired_enumerations {X : Type v} {Y : Type w} (d : ℕ)
    (same : ∀ n ≤ d, Nonempty (Fin n ↪ X) ↔ Nonempty (Fin n ↪ Y)) :
    ∃ (l : InitialEnumeration X d) (r : InitialEnumeration Y d), l.length = r.length := by
  classical
  let possible := (Finset.range (d+1)).filter (fun n => Nonempty (Fin n ↪ X))
  have zero : 0 ∈ possible := Finset.mem_filter.2 ⟨by simp,⟨⟨Fin.elim0,fun i => i.elim0⟩⟩⟩
  let nonempty : possible.Nonempty := ⟨0,zero⟩
  let n := possible.max' nonempty
  have hn := Finset.mem_filter.1 (Finset.max'_mem possible nonempty)
  have hnd : n ≤ d := Nat.le_of_lt_succ (Finset.mem_range.1 hn.1)
  have impossible (short : n < d) (existsLarger : Nonempty (Fin (n+1) ↪ X)) : False := by
    have larger : n+1 ∈ possible := Finset.mem_filter.2
      ⟨Finset.mem_range.2 (Nat.succ_lt_succ short),existsLarger⟩
    exact (Nat.not_succ_le_self n) (Finset.le_max' _ _ larger)
  obtain ⟨l⟩ := hn.2
  obtain ⟨r⟩ := (same n hnd).1 hn.2
  refine ⟨⟨n,hnd,l,fun lt => ?_⟩,⟨n,hnd,r,fun lt => ?_⟩,rfl⟩
  · intro x
    by_contra! fresh
    exact impossible lt (extend_embedding l fresh)
  · intro y
    by_contra! fresh
    exact impossible lt ((same (n+1) lt).2 (extend_embedding r fresh))

end Lindstrom.Monadic
