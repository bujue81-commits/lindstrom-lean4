module
public import Lindstrom.FormulaBuilder
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Order.RelClasses

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom.FiniteArithmetic
universe u v w

/-- Arithmetic on a finite initial segment, with operation graphs as relations. -/
inductive Symbol : Vocabulary.{u}
  | less : Symbol 2
  | sum : Symbol 3
  | product : Symbol 3
  | evaluation : Symbol 3

theorem finite_symbols : Finite (Σ n, Symbol.{u} n) := by
  let index : (Σ n, Symbol.{u} n) → Fin 4 :=
    fun ⟨_,r⟩ => match r with
    | .less => 0
    | .sum => 1
    | .product => 2
    | .evaluation => 3
  apply Finite.of_injective index
  rintro ⟨_,a⟩ ⟨_,b⟩ h
  cases a <;> cases b <;> first | rfl | exact (by decide : ¬ _).elim h

variable {W : World.{u,w} Symbol} {α : Type*}

def Less (W : World Symbol) (a b : W.Carrier) := W.rel .less ![a,b]
def Add (W : World Symbol) (a b c : W.Carrier) := W.rel .sum ![a,b,c]
def Mul (W : World Symbol) (a b c : W.Carrier) := W.rel .product ![a,b,c]
def Zero (W : World Symbol) (a : W.Carrier) := ∀ b, ¬ Less W b a
def Succ (W : World Symbol) (a b : W.Carrier) :=
  Less W a b ∧ ∀ c, Less W a c → ¬ Less W c b
def Pair (W : World Symbol) (a b c : W.Carrier) :=
  (Less W a b ∧ ∃ s, Mul W b b s ∧ Add W s a c) ∨
  (¬ Less W a b ∧ ∃ s t, Mul W a a s ∧ Add W s a t ∧ Add W t b c)

structure Axioms (W : World Symbol) : Prop where
  irrefl : ∀ a, ¬ Less W a a
  trans : ∀ a b c, Less W a b → Less W b c → Less W a c
  total : ∀ a b, Less W a b ∨ a = b ∨ Less W b a
  addZero : ∀ a b c, Zero W b → (Add W a b c ↔ a = c)
  mulZero : ∀ a b c, Zero W b → (Mul W a b c ↔ b = c)
  addSucc : ∀ a b b' c, Succ W b b' → (Add W a b' c ↔ ∃ d, Add W a b d ∧ Succ W d c)
  mulSucc : ∀ a b b' c, Succ W b b' → (Mul W a b' c ↔ ∃ d, Mul W a b d ∧ Add W d a c)

namespace Syntax
open Clause

abbrev fresh : α ⊕ Unit := .inr ()
abbrev old (x : α) : α ⊕ Unit := .inl x
def less (a b : α) : Clause Symbol α := rel₂ .less a b
def add (a b c : α) : Clause Symbol α := rel₃ .sum a b c
def mul (a b c : α) : Clause Symbol α := rel₃ .product a b c

noncomputable def zero (a : α) : Clause Symbol α := all (less fresh (old a)).neg
noncomputable def succ (a b : α) : Clause Symbol α :=
  (less a b).conj (all ((less (old a) fresh).imp (less fresh (old b)).neg))

noncomputable def pair (a b c : α) : Clause Symbol α :=
  let lo := (less a b).conj (ex ((mul (old b) (old b) fresh).conj (add fresh (old a) (old c))))
  let hi := (less a b).neg.conj <| ex <| ex <|
    (mul (old (old a)) (old (old a)) (old fresh)).conj <|
      (add (old fresh) (old (old a)) fresh).conj (add fresh (old (old b)) (old (old c)))
  lo.disj hi

/-- A formula singling out the element at the given distance from zero. -/
noncomputable def numeral : ℕ → {β : Type v} → β → Clause Symbol β
  | 0, _, a => zero a
  | k+1, _, a => ex ((numeral k fresh).conj (succ fresh (old a)))

theorem eval_zero (v : α → W.Carrier) (a : α) : (zero a).eval W v ↔ Zero W (v a) := Iff.rfl
theorem eval_succ (v : α → W.Carrier) (a b : α) :
    (succ a b).eval W v ↔ Succ W (v a) (v b) := Iff.rfl
theorem eval_pair (v : α → W.Carrier) (a b c : α) :
    (pair a b c).eval W v ↔ Pair W (v a) (v b) (v c) := Iff.rfl

/-- One first-order sentence for the order and the two arithmetic recurrences. -/
noncomputable def axioms : Clause Symbol Empty :=
  let v {n} (i : Fin n) : Empty ⊕ Fin n := .inr i
  let ir := allTuple (Fin 1) (less (v 0) (v 0)).neg
  let tr := allTuple (Fin 3) ((less (v 0) (v 1)).imp ((less (v 1) (v 2)).imp (less (v 0) (v 2))))
  let tt := allTuple (Fin 2) ((less (v 0) (v 1)).disj ((eqv (v 0) (v 1)).disj (less (v 1) (v 0))))
  let az := allTuple (Fin 3) ((zero (v 1)).imp ((add (v 0) (v 1) (v 2)).iff (eqv (v 0) (v 2))))
  let mz := allTuple (Fin 3) ((zero (v 1)).imp ((mul (v 0) (v 1) (v 2)).iff (eqv (v 1) (v 2))))
  let astep := allTuple (Fin 4) ((succ (v 1) (v 2)).imp ((add (v 0) (v 2) (v 3)).iff
    (ex ((add (old (v 0)) (old (v 1)) fresh).conj (succ fresh (old (v 3)))))))
  let mstep := allTuple (Fin 4) ((succ (v 1) (v 2)).imp ((mul (v 0) (v 2) (v 3)).iff
    (ex ((mul (old (v 0)) (old (v 1)) fresh).conj (add fresh (old (v 0)) (old (v 3)))))))
  ir.conj (tr.conj (tt.conj (az.conj (mz.conj (astep.conj mstep)))))

theorem eval_axioms (W : World Symbol) : axioms.eval W default ↔ Axioms W := by
  simp only [axioms, allTuple, conj, neg, imp, disj, iff, ex, eval_zero, eval_succ, less, add, mul,
    Clause.rel₂, Clause.rel₃, eqv, Sum.elim_inr, Sum.elim_inl]
  constructor
  · rintro ⟨hir,htr,htt,haz,hmz,has,hms⟩
    exact ⟨fun a => hir ![a],fun a b c => htr ![a,b,c],fun a b => htt ![a,b],
      fun a b c => haz ![a,b,c],fun a b c => hmz ![a,b,c],
      fun a b b' c => has ![a,b,b',c],fun a b b' c => hms ![a,b,b',c]⟩
  · intro h
    exact ⟨fun _ => h.irrefl _,fun _ => h.trans _ _ _, fun _ => h.total _ _,
      fun _ => h.addZero _ _ _,fun _ => h.mulZero _ _ _,
      fun _ => h.addSucc _ _ _ _,fun _ => h.mulSucc _ _ _ _⟩

end Syntax

theorem realize_axioms (W : World Symbol) :
    Sentence.Realize W.Carrier Syntax.axioms.formula ↔ Axioms W :=
  (Syntax.axioms.sentence_correct W).trans (Syntax.eval_axioms W)

/-- Coordinates on a finite linearly ordered model. -/
noncomputable def orderedCoordinates (W : World Symbol) (h : Axioms W) [Fintype W.Carrier] :
    W.Carrier ≃ Fin (Fintype.card W.Carrier) := by
  classical
  let : IsStrictTotalOrder W.Carrier (Less W) :=
    { irrefl := h.irrefl, trans := h.trans
      trichotomous := fun a b hab hba => ((h.total a b).resolve_left hab).resolve_right hba }
  let : LinearOrder W.Carrier := linearOrderOfSTO (Less W)
  exact (Fintype.orderIsoFinOfCardEq W.Carrier rfl).symm.toEquiv

theorem orderedCoordinates_less (h : Axioms W) [Fintype W.Carrier] (a b : W.Carrier) :
    Less W a b ↔ orderedCoordinates W h a < orderedCoordinates W h b := by
  classical
  let : IsStrictTotalOrder W.Carrier (Less W) :=
    { irrefl := h.irrefl, trans := h.trans
      trichotomous := fun a b hab hba => ((h.total a b).resolve_left hab).resolve_right hba }
  let : LinearOrder W.Carrier := linearOrderOfSTO (Less W)
  exact ((Fintype.orderIsoFinOfCardEq W.Carrier rfl).symm.lt_iff_lt).symm

section Coordinates
variable {n : ℕ} (e : W.Carrier ≃ Fin n)
variable (ord : ∀ a b : W.Carrier, Less W a b ↔ (e a).val < (e b).val)
include ord

theorem zero_iff (a : W.Carrier) : Zero W a ↔ (e a).val = 0 := by
  constructor
  · intro h
    have hn := (e a).isLt
    have hz := h (e.symm ⟨0,by omega⟩)
    have hb : (e (e.symm ⟨0,by omega⟩)).val = 0 := by rw [e.apply_symm_apply]
    by_contra hne
    exact hz ((ord _ _).2 (by omega))
  · intro hz b hlt
    have := (ord b a).1 hlt
    omega

theorem succ_iff (a b : W.Carrier) : Succ W a b ↔ (e a).val + 1 = (e b).val := by
  constructor
  · rintro ⟨hab,adjacent⟩
    have hab' := (ord a b).1 hab
    by_contra hn
    let k : Fin n := ⟨(e a).val+1,by omega⟩
    have eq : e (e.symm k) = k := e.apply_symm_apply _
    have he : (e (e.symm k)).val = (e a).val+1 := congrArg Fin.val eq
    exact adjacent (e.symm k) ((ord _ _).2 (by omega)) ((ord _ _).2 (by omega))
  · intro h
    refine ⟨(ord _ _).2 (by omega),fun c hac hcb => ?_⟩
    have := (ord _ _).1 hac
    have := (ord _ _).1 hcb
    omega

theorem add_iff (h : Axioms W) (a b c : W.Carrier) :
    Add W a b c ↔ (e a).val + (e b).val = (e c).val := by
  suffices aux : ∀ k b, (e b).val = k → ∀ c, Add W a b c ↔ (e a).val + k = (e c).val by
    exact aux _ _ rfl _
  intro k
  induction k with
  | zero =>
    intro b hb c
    rw [h.addZero a b c ((zero_iff e ord b).2 hb),Nat.add_zero]
    exact ⟨fun eq => congrArg (Fin.val ∘ e) eq,fun eq => e.injective (Fin.ext eq)⟩
  | succ k ih =>
    intro b hb c
    have hbn := (e b).isLt
    let b₀ := e.symm ⟨k,by omega⟩
    have h₀ : (e b₀).val = k := by simp [b₀]
    rw [h.addSucc a b₀ b c ((succ_iff e ord b₀ b).2 (by omega))]
    constructor
    · rintro ⟨d,hd,hdc⟩
      have := (ih b₀ h₀ d).1 hd
      have := (succ_iff e ord d c).1 hdc
      omega
    · intro hs
      have hcn := (e c).isLt
      let d := e.symm ⟨(e a).val + k,by omega⟩
      have hd : (e d).val = (e a).val + k := by simp [d]
      exact ⟨d,(ih b₀ h₀ d).2 hd.symm,(succ_iff e ord d c).2 (by omega)⟩

theorem mul_iff (h : Axioms W) (a b c : W.Carrier) :
    Mul W a b c ↔ (e a).val * (e b).val = (e c).val := by
  suffices aux : ∀ k b, (e b).val = k → ∀ c, Mul W a b c ↔ (e a).val * k = (e c).val by
    exact aux _ _ rfl _
  intro k
  induction k with
  | zero =>
    intro b hb c
    rw [h.mulZero a b c ((zero_iff e ord b).2 hb), Nat.mul_zero, ← hb]
    exact ⟨fun eq => congrArg (Fin.val ∘ e) eq,fun eq => e.injective (Fin.ext eq)⟩
  | succ k ih =>
    intro b hb c
    have hbn := (e b).isLt
    let b₀ := e.symm ⟨k,by omega⟩
    have h₀ : (e b₀).val = k := by simp [b₀]
    rw [h.mulSucc a b₀ b c ((succ_iff e ord b₀ b).2 (by omega)), Nat.mul_succ]
    constructor
    · rintro ⟨d,hd,hdc⟩
      exact ((ih b₀ h₀ d).1 hd ▸ (add_iff e ord h d a c).1 hdc)
    · intro hs
      have hcn := (e c).isLt
      let d := e.symm ⟨(e a).val * k,by omega⟩
      have hd : (e d).val = (e a).val * k := by simp [d]
      exact ⟨d,(ih b₀ h₀ d).2 hd.symm,(add_iff e ord h d a c).2 (by omega)⟩

end Coordinates

section Standard
variable {n : ℕ} (e : W.Carrier ≃ Fin n)
variable (ord : ∀ a b : W.Carrier, Less W a b ↔ (e a).val < (e b).val)
variable (add : ∀ a b c : W.Carrier, Add W a b c ↔ (e a).val + (e b).val = (e c).val)
variable (mul : ∀ a b c : W.Carrier, Mul W a b c ↔ (e a).val * (e b).val = (e c).val)
include ord

include add mul in
theorem axioms_of_coordinates : Axioms W := by
  constructor
  · intro a ha
    exact (Nat.lt_irrefl _) ((ord a a).1 ha)
  · intro a b c hab hbc
    exact (ord a c).2 ((ord a b).1 hab |>.trans ((ord b c).1 hbc))
  · intro a b
    rcases lt_trichotomy (e a).val (e b).val with h | h | h
    · exact Or.inl ((ord _ _).2 h)
    · exact Or.inr (Or.inl (e.injective (Fin.ext h)))
    · exact Or.inr (Or.inr ((ord _ _).2 h))
  · intro a b c h
    rw [add, (zero_iff e ord b).1 h, Nat.add_zero]
    exact ⟨fun eq => e.injective (Fin.ext eq),fun eq => congrArg (Fin.val ∘ e) eq⟩
  · intro a b c h
    rw [mul, (zero_iff e ord b).1 h, Nat.mul_zero, ← (zero_iff e ord b).1 h]
    exact ⟨fun eq => e.injective (Fin.ext eq),fun eq => congrArg (Fin.val ∘ e) eq⟩
  · intro a b b' c h
    have hb := (succ_iff e ord b b').1 h
    rw [add, ← hb]
    constructor
    · intro hsum
      have hn := (e c).isLt
      let d := e.symm ⟨(e a).val + (e b).val,by omega⟩
      have hd : (e d).val = (e a).val + (e b).val := by simp [d]
      exact ⟨d,(add a b d).2 hd.symm,(succ_iff e ord d c).2 (by omega)⟩
    · rintro ⟨d,hd,hc⟩
      have := (add a b d).1 hd
      have := (succ_iff e ord d c).1 hc
      omega
  · intro a b b' c h
    have hb := (succ_iff e ord b b').1 h
    rw [mul, ← hb, Nat.mul_succ]
    constructor
    · intro hprod
      have hn := (e c).isLt
      let d := e.symm ⟨(e a).val * (e b).val,by omega⟩
      have hd : (e d).val = (e a).val * (e b).val := by simp [d]
      exact ⟨d,(mul a b d).2 hd.symm,(add d a c).2 (by omega)⟩
    · rintro ⟨d,hd,hc⟩
      exact ((mul a b d).1 hd ▸ (add d a c).1 hc)

include add mul in
theorem pair_iff (a b c : W.Carrier) : Pair W a b c ↔ Nat.pair (e a).val (e b).val = (e c).val := by
  classical
  unfold Pair Nat.pair
  by_cases hab : (e a).val < (e b).val
  · simp only [(ord a b).2 hab, hab, ite_true, true_and, not_true_eq_false, false_and, or_false]
    constructor
    · rintro ⟨s,hs,ha⟩
      exact ((mul b b s).1 hs ▸ (add s a c).1 ha)
    · intro h
      have hn := (e c).isLt
      let s := e.symm ⟨(e b).val * (e b).val,by omega⟩
      have hs : (e s).val = (e b).val * (e b).val := by simp [s]
      exact ⟨s,(mul b b s).2 hs.symm,(add s a c).2 (by omega)⟩
  · simp only [mt (ord a b).1 hab, hab, ite_false, false_and, not_false_eq_true, true_and, false_or]
    constructor
    · rintro ⟨s,t,hs,ht,hb⟩
      rw [(mul a a s).1 hs, (add s a t).1 ht]
      exact (add t b c).1 hb
    · intro h
      have hn := (e c).isLt
      let s := e.symm ⟨(e a).val * (e a).val,by omega⟩
      let t := e.symm ⟨(e a).val * (e a).val + (e a).val,by omega⟩
      have hs : (e s).val = (e a).val * (e a).val := by simp [s]
      have ht : (e t).val = (e a).val * (e a).val + (e a).val := by simp [t]
      exact ⟨s,t,(mul a a s).2 hs.symm,(add s a t).2 (by omega),(add t b c).2 (by omega)⟩

theorem eval_numeral (k : ℕ) {β : Type v} (ρ : β → W.Carrier) (a : β) :
    (Syntax.numeral k a).eval W ρ ↔ (e (ρ a)).val = k := by
  induction k generalizing β with
  | zero => exact zero_iff e ord (ρ a)
  | succ k ih =>
    change (∃ b, (Syntax.numeral k Syntax.fresh).eval W
      (Sum.elim ρ (fun _ => b)) ∧ Succ W b (ρ a)) ↔ (e (ρ a)).val = k+1
    simp only [ih, Sum.elim_inr, succ_iff e ord]
    constructor
    · rintro ⟨b,hb,h⟩
      omega
    · intro h
      have hn := (e (ρ a)).isLt
      let b := e.symm ⟨k,by omega⟩
      have hb : (e b).val = k := by simp [b]
      exact ⟨b,hb,by omega⟩

end Standard

/-- The canonical nonempty truncated arithmetic model of size `n+1`. -/
def standard (n : ℕ) (graph : ℕ → ℕ → ℕ → Prop := fun _ _ _ => False) : World.{u,w} Symbol where
  Carrier := ULift.{w} (Fin (n+1))
  inhabited := inferInstance
  rel := fun {_} r xs => match r with
    | .less => (xs 0).down.val < (xs 1).down.val
    | .sum => (xs 0).down.val + (xs 1).down.val = (xs 2).down.val
    | .product => (xs 0).down.val * (xs 1).down.val = (xs 2).down.val
    | .evaluation => graph (xs 0).down.val (xs 1).down.val (xs 2).down.val

abbrev standardEquiv (n : ℕ) (graph : ℕ → ℕ → ℕ → Prop) :
    (standard.{u,w} n graph).Carrier ≃ Fin (n+1) := Equiv.ulift

theorem standard_axioms (n : ℕ) (graph : ℕ → ℕ → ℕ → Prop) :
    Axioms (standard.{u,w} n graph) :=
  axioms_of_coordinates (standardEquiv n graph)
    (fun _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)

/-- A finite arithmetic model together with its exact natural-number coordinates. -/
structure Coordinates (W : World Symbol) where
  size : ℕ
  equiv : W.Carrier ≃ Fin size
  less : ∀ a b, Less W a b ↔ (equiv a).val < (equiv b).val
  add : ∀ a b c, Add W a b c ↔ (equiv a).val + (equiv b).val = (equiv c).val
  mul : ∀ a b c, Mul W a b c ↔ (equiv a).val * (equiv b).val = (equiv c).val

namespace Coordinates

noncomputable def ofAxioms (h : Axioms W) [Finite W.Carrier] : Coordinates W := by
  let := Fintype.ofFinite W.Carrier
  exact ⟨_,orderedCoordinates W h,orderedCoordinates_less h,
    add_iff _ (orderedCoordinates_less h) h,mul_iff _ (orderedCoordinates_less h) h⟩

def canonical (n : ℕ) (graph : ℕ → ℕ → ℕ → Prop) : Coordinates (standard.{u,w} n graph) :=
  ⟨n+1,standardEquiv n graph,fun _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩

variable (C : Coordinates W)
abbrev num (a : W.Carrier) := (C.equiv a).val
abbrev elem (k : ℕ) (hk : k < C.size) := C.equiv.symm ⟨k,hk⟩

theorem num_lt (a : W.Carrier) : C.num a < C.size := (C.equiv a).isLt

@[simp] theorem num_elem (k : ℕ) (hk : k < C.size) : C.num (C.elem k hk) = k :=
  congrArg Fin.val (C.equiv.apply_symm_apply ⟨k,hk⟩)

theorem num_injective : Function.Injective C.num := fun _ _ h => C.equiv.injective (Fin.ext h)
theorem zero (a : W.Carrier) : Zero W a ↔ C.num a = 0 := zero_iff C.equiv C.less a
theorem succ (a b : W.Carrier) : Succ W a b ↔ C.num a + 1 = C.num b := succ_iff C.equiv C.less a b
theorem pair (a b c : W.Carrier) : Pair W a b c ↔ Nat.pair (C.num a) (C.num b) = C.num c :=
  pair_iff C.equiv C.less C.add C.mul a b c
theorem numeral (k : ℕ) {β : Type v} (ρ : β → W.Carrier) (a : β) :
    (Syntax.numeral k a).eval W ρ ↔ C.num (ρ a) = k :=
  eval_numeral C.equiv C.less k ρ a

end Coordinates

end Lindstrom.FiniteArithmetic
