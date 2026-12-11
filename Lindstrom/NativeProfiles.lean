module
public import Lindstrom.TermDepth
public import Lindstrom.FiniteModelsEF
public import Lindstrom.NativeLogic
public import Mathlib.Data.Set.Finite.Range

@[expose] public section
open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Lindstrom.NativeProfile
variable {L : Language}

/-- Atoms with k available variables, allowing function terms of depth at most d. -/
abbrev Atom (L : Language) (d k : ℕ) :=
  (TermsAtDepth L (Empty ⊕ Fin k) d × TermsAtDepth L (Empty ⊕ Fin k) d) ⊕
    (Σ r : Symbol L, Fin r.1 → TermsAtDepth L (Empty ⊕ Fin k) d)

instance atomFinite [Finite L.Symbols] (d k : ℕ) : Finite (Atom L d k) := by
  classical
  have : Finite (Symbol L) := Finite.of_injective (Sum.inr : Symbol L → L.Symbols) Sum.inr_injective
  let _ := Fintype.ofFinite (Symbol L)
  let _ := Fintype.ofFinite (TermsAtDepth L (Empty ⊕ Fin k) d)
  exact Finite.of_fintype _

def test (d : ℕ) {k : ℕ} : Atom L d k → L.BoundedFormula Empty k
  | .inl (t,s) => .equal t.val s.val
  | .inr ⟨r,ts⟩ => .rel r.2 (fun i => (ts i).val)

theorem rank_test {d k : ℕ} (a : Atom L d k) : quantifierRank (test d a) = 0 := by
  rcases a with ⟨t,s⟩ | ⟨r,ts⟩ <;> rfl

theorem depth_test {d k : ℕ} (a : Atom L d k) : formulaTermDepth (test d a) ≤ d := by
  rcases a with ⟨t,s⟩ | ⟨r,ts⟩
  · exact max_le t.property s.property
  · apply Finset.sup_le
    exact fun i _ => (ts i).property

abbrev Profile (L : Language) (d : ℕ) := AtomicBasis.Profile (Atom L d)

abbrev profile (d n : ℕ) {M : Type*} [L.Structure M] {k : ℕ} (xs : Fin k → M) :
    Profile L d n k := AtomicBasis.profile (test d) n xs

theorem profile_finite [Finite L.Symbols] (d n k : ℕ) : Finite (Profile L d n k) :=
  AtomicBasis.profileFinite n k

noncomputable abbrev characteristic [Finite L.Symbols] (d n : ℕ) {k : ℕ}
    (q : Profile L d n k) : L.BoundedFormula Empty k :=
  AtomicBasis.characteristic (test d) n q

theorem realize_characteristic [Finite L.Symbols] (d n : ℕ) {M : Type*} [L.Structure M] {k : ℕ}
    (xs : Fin k → M) (q : Profile L d n k) :
    (characteristic d n q).Realize Empty.elim xs ↔ profile d n xs = q :=
  AtomicBasis.realize_characteristic (test d) n xs q

theorem characteristic_bounds [Finite L.Symbols] (d n : ℕ) {k : ℕ} (q : Profile L d n k) :
    quantifierRank (characteristic d n q) ≤ n ∧ formulaTermDepth (characteristic d n q) ≤ d := by
  refine ⟨AtomicBasis.rank_characteristic (test d) rank_test n q, ?_⟩
  induction n generalizing k with
  | zero => exact depth_diagram _ _ depth_test
  | succ n ih =>
    obtain ⟨s,t⟩ := q
    change formulaTermDepth (AtomicBasis.characteristic (test d) (n+1) (s,t)) ≤ d
    rw [AtomicBasis.characteristic,depth_conj]
    refine max_le (depth_diagram _ _ depth_test) (depth_diagram _ _ fun q => ?_)
    rw [depth_ex]
    exact ih q

theorem profile_atomic {d n k : ℕ} {M N : Type*} [L.Structure M] [L.Structure N]
    {xs : Fin k → M} {ys : Fin k → N} (h : profile (L := L) d n xs = profile d n ys) :
    AtomicBasis.atomicType (test (L := L) d) xs = AtomicBasis.atomicType (test (L := L) d) ys := by
  cases n with
  | zero => exact h
  | succ n => exact congrArg Prod.fst h

/-- No finiteness assumption is needed for the preservation direction. -/
theorem profile_preserves {M N : Type*} [L.Structure M] [L.Structure N] {k : ℕ}
    (φ : L.BoundedFormula Empty k) {d n : ℕ} (xs : Fin k → M) (ys : Fin k → N)
    (h : profile (L := L) d n xs = profile d n ys)
    (rank : quantifierRank φ ≤ n) (depth : formulaTermDepth φ ≤ d) :
    φ.Realize Empty.elim xs ↔ φ.Realize Empty.elim ys := by
  induction φ generalizing n with
  | falsum => rfl
  | equal t s =>
    exact Set.ext_iff.1 (profile_atomic h)
      (.inl (⟨t,le_trans (le_max_left _ _) depth⟩,⟨s,le_trans (le_max_right _ _) depth⟩))
  | rel r ts =>
    have ht (i) : termDepth (ts i) ≤ d :=
      Finset.sup_le_iff.1 depth i (Finset.mem_univ _)
    exact Set.ext_iff.1 (profile_atomic h) (.inr ⟨⟨_,r⟩,fun i => ⟨ts i,ht i⟩⟩)
  | imp p q hp hq =>
    exact imp_congr
      (hp xs ys h (le_trans (le_max_left _ _) rank) (le_trans (le_max_left _ _) depth))
      (hq xs ys h (le_trans (le_max_right _ _) rank) (le_trans (le_max_right _ _) depth))
  | all θ ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ rank)
    | succ n =>
      have hr := Nat.le_of_succ_le_succ rank
      constructor
      · intro H y
        obtain ⟨x,hx⟩ := AtomicBasis.match_extension (test d) h.symm y
        exact (ih _ _ hx hr depth).1 (H x)
      · intro H x
        obtain ⟨y,hy⟩ := AtomicBasis.match_extension (test d) h x
        exact (ih _ _ hy.symm hr depth).2 (H y)

theorem profile_eq_iff_bounded_agreement [Finite L.Symbols] (d n : ℕ)
    {M N : Type*} [L.Structure M] [L.Structure N] {k : ℕ} (xs : Fin k → M) (ys : Fin k → N) :
    profile (L := L) d n xs = profile d n ys ↔ ∀ φ : L.BoundedFormula Empty k,
      quantifierRank φ ≤ n → formulaTermDepth φ ≤ d →
        (φ.Realize Empty.elim xs ↔ φ.Realize Empty.elim ys) := by
  refine ⟨fun h φ rank depth => profile_preserves φ xs ys h rank depth,?_⟩
  intro h
  let q := profile (L := L) d n ys
  obtain ⟨rank,depth⟩ := characteristic_bounds d n q
  exact (realize_characteristic d n xs q).1
    ((h _ rank depth).2 ((realize_characteristic d n ys q).2 rfl))

/-- For finite native vocabularies, agreement at every pair of bounds
recovers Mathlib's first-order elementary equivalence. -/
theorem elementarilyEquivalent_iff_all_profiles [Finite L.Symbols]
    {M N : Type*} [L.Structure M] [L.Structure N] :
    M ≅[L] N ↔ ∀ d n, profile (L := L) d n (Fin.elim0 : Fin 0 → M) =
      profile d n (Fin.elim0 : Fin 0 → N) := by
  rw [elementarilyEquivalent_iff]
  constructor
  · intro h d n
    apply (profile_eq_iff_bounded_agreement d n _ _).2
    intro φ _ _
    exact (EF.sentence_realize_iff_zero φ).trans ((h φ).trans (EF.sentence_realize_iff_zero φ).symm)
  · intro h φ
    apply (EF.sentence_realize_iff_zero φ).symm.trans
    apply Iff.trans _ (EF.sentence_realize_iff_zero φ)
    exact profile_preserves φ _ _ (h (formulaTermDepth φ) (quantifierRank φ)) le_rfl le_rfl

/-- All true sentences in the specified fragment of a nonempty native model. -/
def boundedTheory (d n : ℕ) (M : Native.Model L) : Set L.Sentence :=
  {φ | quantifierRank φ ≤ n ∧ formulaTermDepth φ ≤ d ∧ Sentence.Realize M.Carrier φ}

theorem profile_eq_iff_boundedTheory_eq [Finite L.Symbols] (d n : ℕ) (M N : Native.Model L) :
    profile (L := L) d n (Fin.elim0 : Fin 0 → M.Carrier) =
      profile d n (Fin.elim0 : Fin 0 → N.Carrier) ↔ boundedTheory d n M = boundedTheory d n N := by
  rw [profile_eq_iff_bounded_agreement,Set.ext_iff]
  constructor
  · intro h φ
    change (quantifierRank φ ≤ n ∧ formulaTermDepth φ ≤ d ∧ Sentence.Realize M.Carrier φ) ↔
      (quantifierRank φ ≤ n ∧ formulaTermDepth φ ≤ d ∧ Sentence.Realize N.Carrier φ)
    constructor
    · rintro ⟨r,t,yes⟩
      exact ⟨r,t,(EF.sentence_realize_iff_zero φ).1 ((h φ r t).1 ((EF.sentence_realize_iff_zero φ).2 yes))⟩
    · rintro ⟨r,t,yes⟩
      exact ⟨r,t,(EF.sentence_realize_iff_zero φ).1 ((h φ r t).2 ((EF.sentence_realize_iff_zero φ).2 yes))⟩
  · intro h φ r t
    have hp := h φ
    change (quantifierRank φ ≤ n ∧ formulaTermDepth φ ≤ d ∧ Sentence.Realize M.Carrier φ) ↔
      (quantifierRank φ ≤ n ∧ formulaTermDepth φ ≤ d ∧ Sentence.Realize N.Carrier φ) at hp
    simp only [r,t,true_and] at hp
    exact (EF.sentence_realize_iff_zero φ).trans (hp.trans (EF.sentence_realize_iff_zero φ).symm)

/-- The actual bounded theories realized by nonempty models form a finite set. -/
theorem finite_bounded_theories [Finite L.Symbols] (d n : ℕ) :
    (Set.range (boundedTheory (L := L) d n)).Finite := by
  classical
  let p (M : Native.Model L) := profile (L := L) d n (Fin.elim0 : Fin 0 → M.Carrier)
  let representative (q : Set.range p) := q.property.choose
  apply (Set.finite_range (fun q : Set.range p => boundedTheory d n (representative q))).subset
  rintro _ ⟨M,rfl⟩
  let q : Set.range p := ⟨p M,Set.mem_range_self M⟩
  refine ⟨q,(profile_eq_iff_boundedTheory_eq d n (representative q) M).1 ?_⟩
  exact q.property.choose_spec

end Lindstrom.NativeProfile

