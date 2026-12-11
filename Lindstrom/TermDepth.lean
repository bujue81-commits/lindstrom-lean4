module
public import Lindstrom.QuantifierRank

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom
variable {L : Language} {α : Type*} {k : ℕ}

/-- Variables have depth zero. Every function application, including a
constant, adds one to the maximum depth of its arguments. -/
def termDepth : L.Term α → ℕ
  | .var _ => 0
  | .func _ ts => (Finset.univ.sup fun i => termDepth (ts i)) + 1

theorem termDepth_func_le {n d : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) :
    termDepth (.func f ts) ≤ d+1 ↔ ∀ i, termDepth (ts i) ≤ d := by
  simp only [termDepth,Nat.succ_le_succ_iff,Finset.sup_le_iff,Finset.mem_univ,true_implies]

abbrev TermsAtDepth (L : Language) (α : Type*) (d : ℕ) :=
  {t : L.Term α // termDepth t ≤ d}

instance finite_termsAtDepth [Finite L.Symbols] [Finite α] (d : ℕ) :
    Finite (TermsAtDepth L α d) := by
  classical
  induction d with
  | zero =>
    let f (a : α) : TermsAtDepth L α 0 := ⟨.var a,le_rfl⟩
    apply Finite.of_surjective f
    rintro ⟨t,ht⟩
    cases t with
    | var a => exact ⟨a,rfl⟩
    | func g args => exact False.elim (Nat.not_succ_le_zero _ ht)
  | succ d ih =>
    let Symbols := Σ n, L.Functions n
    have : Finite Symbols := Finite.of_injective (Sum.inl : Symbols → L.Symbols) Sum.inl_injective
    let _ := Fintype.ofFinite Symbols
    let _ := Fintype.ofFinite (TermsAtDepth L α d)
    let _ := Fintype.ofFinite α
    let f : (α ⊕ (Σ s : Symbols, Fin s.1 → TermsAtDepth L α d)) → TermsAtDepth L α (d+1)
      | .inl a => ⟨.var a,Nat.zero_le _⟩
      | .inr ⟨⟨_,g⟩,ts⟩ => ⟨.func g (fun i => (ts i).val),
          (termDepth_func_le g _).2 fun i => (ts i).property⟩
    let _ : Finite (α ⊕ (Σ s : Symbols, Fin s.1 → TermsAtDepth L α d)) := Finite.of_fintype _
    apply Finite.of_surjective f
    rintro ⟨t,ht⟩
    cases t with
    | var a => exact ⟨.inl a,rfl⟩
    | func g ts =>
      exact ⟨.inr ⟨⟨_,g⟩,fun i => ⟨ts i,(termDepth_func_le g ts).1 ht i⟩⟩,rfl⟩

/-- The deepest term occurring in an atom of the formula. Quantifiers do
not affect this bound. -/
def formulaTermDepth : {k : ℕ} → L.BoundedFormula α k → ℕ
  | _, .falsum => 0
  | _, .equal t s => max (termDepth t) (termDepth s)
  | _, .rel _ ts => Finset.univ.sup fun i => termDepth (ts i)
  | _, .imp p q => max (formulaTermDepth p) (formulaTermDepth q)
  | _, .all p => formulaTermDepth p

private theorem depth_neg (φ : L.BoundedFormula α k) :
    formulaTermDepth φ.not = formulaTermDepth φ := Nat.max_zero _

theorem depth_conj (φ ψ : L.BoundedFormula α k) :
    formulaTermDepth (φ ⊓ ψ) = max (formulaTermDepth φ) (formulaTermDepth ψ) := by
  change formulaTermDepth (φ.imp ψ.not).not = _
  rw [depth_neg,formulaTermDepth,depth_neg]

theorem depth_ex (φ : L.BoundedFormula α (k+1)) :
    formulaTermDepth φ.ex = formulaTermDepth φ := by
  change formulaTermDepth φ.not.all.not = formulaTermDepth φ
  rw [depth_neg,formulaTermDepth,depth_neg]

private theorem depth_iInf {I : Type*} [Finite I] (f : I → L.BoundedFormula α k)
    {d : ℕ} (h : ∀ i, formulaTermDepth (f i) ≤ d) :
    formulaTermDepth (BoundedFormula.iInf f) ≤ d := by
  have aux (xs : List I) : formulaTermDepth ((xs.map f).foldr (· ⊓ ·) ⊤) ≤ d := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons i xs ih => exact (depth_conj _ _).trans_le (max_le (h i) ih)
  exact aux _

theorem depth_diagram {I : Type*} [Finite I] (f : I → L.BoundedFormula Empty k)
    (s : Set I) {d : ℕ} (h : ∀ i, formulaTermDepth (f i) ≤ d) :
    formulaTermDepth (diagram f s) ≤ d := by
  classical
  unfold diagram
  apply depth_iInf
  intro i
  split
  · exact h i
  · exact (depth_neg _).trans_le (h i)

end Lindstrom
