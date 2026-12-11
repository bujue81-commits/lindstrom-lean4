module
public import Lindstrom.CharacteristicFormula
public import Lindstrom.FiniteLevels

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom
variable {L : Language} {α : Type*} {k : ℕ}

def quantifierRank : {k : ℕ} → L.BoundedFormula α k → ℕ
  | _, .falsum | _, .equal _ _ | _, .rel _ _ => 0
  | _, .imp φ ψ => max (quantifierRank φ) (quantifierRank ψ)
  | _, .all φ => quantifierRank φ + 1

private theorem rank_neg (φ : L.BoundedFormula α k) : quantifierRank φ.not = quantifierRank φ :=
  Nat.max_zero _
private theorem rank_conj (φ ψ : L.BoundedFormula α k) :
    quantifierRank (φ ⊓ ψ) = max (quantifierRank φ) (quantifierRank ψ) := by
  change quantifierRank (φ.imp ψ.not).not = _
  rw [rank_neg,quantifierRank,rank_neg]

private theorem rank_iInf {I : Type*} [Finite I] (f : I → L.BoundedFormula α k)
    {d : ℕ} (h : ∀ i, quantifierRank (f i) ≤ d) : quantifierRank (BoundedFormula.iInf f) ≤ d := by
  have aux (xs : List I) : quantifierRank ((xs.map f).foldr (· ⊓ ·) ⊤) ≤ d := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons i xs ih => exact (rank_conj _ _).trans_le (max_le (h i) ih)
  exact aux _

private theorem rank_diagram {I : Type*} [Finite I] (f : I → L.BoundedFormula Empty k)
    (s : Set I) {d : ℕ} (h : ∀ i, quantifierRank (f i) ≤ d) :
    quantifierRank (diagram f s) ≤ d := by
  classical
  unfold diagram
  apply rank_iInf
  intro i
  split
  · exact h i
  · exact (rank_neg _).trans_le (h i)

theorem AtomicBasis.rank_characteristic {Test : ℕ → Type*} [∀ k, Finite (Test k)]
    (test : ∀ {k}, Test k → L.BoundedFormula Empty k)
    (atom : ∀ {k} (a : Test k), quantifierRank (test a) = 0)
    (n : ℕ) (q : AtomicBasis.Profile Test n k) :
    quantifierRank (AtomicBasis.characteristic test n q) ≤ n := by
  induction n generalizing k with
  | zero => exact rank_diagram _ _ (fun i => (atom i).le)
  | succ n ih =>
    obtain ⟨s,t⟩ := q
    rw [AtomicBasis.characteristic,rank_conj]
    apply max_le (rank_diagram _ _ (fun i => (atom i).trans_le (Nat.zero_le _)))
    apply rank_diagram
    intro q
    change quantifierRank ((AtomicBasis.characteristic test n q).not.all).not ≤ n+1
    rw [rank_neg,quantifierRank,rank_neg]
    exact Nat.succ_le_succ (ih q)

theorem rank_characteristic [Finite (Symbol L)] (n : ℕ) (q : Profile L n k) :
    quantifierRank (characteristic n q) ≤ n :=
  AtomicBasis.rank_characteristic (atomFormula L) (fun a => by cases a <;> rfl) n q

private def termIndex [L.IsRelational] (t : L.Term (Empty ⊕ Fin k)) : Fin k :=
  match t with
  | .var (.inl x) => nomatch x
  | .var (.inr i) => i
  | .func f _ => isEmptyElim f

private theorem termIndex_realize [L.IsRelational] {M : Type*} [L.Structure M]
    (t : L.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    t.realize (Sum.elim Empty.elim xs) = xs (termIndex t) := by
  rcases t with (x | i) | ⟨f,_⟩
  · exact nomatch x
  · rfl
  · exact isEmptyElim f

theorem profile_preserves [L.IsRelational] {M N : Type*} [L.Structure M] [L.Structure N]
    (φ : L.BoundedFormula Empty k) {d} (xs : Fin k → M) (ys : Fin k → N)
    (h : profile (L := L) d xs = profile d ys) (bound : quantifierRank φ ≤ d) :
    φ.Realize Empty.elim xs ↔ φ.Realize Empty.elim ys := by
  induction φ generalizing d with
  | falsum => rfl
  | equal t v =>
    simp only [BoundedFormula.Realize, termIndex_realize]
    exact Set.ext_iff.1 (profile_atomic h) (.inl (termIndex t,termIndex v))
  | rel r ts =>
    simp only [BoundedFormula.Realize, termIndex_realize]
    exact Set.ext_iff.1 (profile_atomic h) (.inr ⟨⟨_,r⟩,fun i => termIndex (ts i)⟩)
  | imp p q hp hq =>
    exact imp_congr (hp xs ys h (le_trans (le_max_left _ _) bound))
      (hq xs ys h (le_trans (le_max_right _ _) bound))
  | all θ ih =>
    cases d with
    | zero => exact False.elim (Nat.not_succ_le_zero _ bound)
    | succ n =>
      have ht := Nat.le_of_succ_le_succ bound
      constructor
      · intro H y
        obtain ⟨x,hx⟩ := match_extension h.symm y
        exact (ih _ _ hx ht).1 (H x)
      · intro H x
        obtain ⟨y,hy⟩ := match_extension h x
        exact (ih _ _ hy.symm ht).2 (H y)

theorem profile_eq_iff_agree [Finite (Symbol L)] [L.IsRelational] {M N : Type*}
    [L.Structure M] [L.Structure N] (xs : Fin k → M) (ys : Fin k → N) (n : ℕ) :
    profile (L := L) n xs = profile n ys ↔ ∀ φ : L.BoundedFormula Empty k,
    quantifierRank φ ≤ n → (φ.Realize Empty.elim xs ↔ φ.Realize Empty.elim ys) := by
  refine ⟨fun h φ hr => profile_preserves φ xs ys h hr,?_⟩
  intro h
  let q := profile (L := L) n ys
  exact (realize_characteristic n xs q).1
    ((h _ (rank_characteristic n q)).2 ((realize_characteristic n ys q).2 rfl))

end Lindstrom
