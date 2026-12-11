module
public import Lindstrom.FiniteArithmetic
public import Lindstrom.BoundedProgram

@[expose] public section
open FirstOrder FirstOrder.Language
open Lindstrom.FiniteArithmetic

namespace Lindstrom.FiniteComputation
universe u w

variable {W : World.{u,w} Symbol} (C : Coordinates W) {α : Type*}

/-- Decode the evaluation relation at an arithmetic program tag. -/
def Graph (p : Program) (x y : ℕ) : Prop :=
  ∃ t a b : W.Carrier, C.num t = p.tag ∧ C.num a = x ∧ C.num b = y ∧
    W.rel .evaluation ![t,a,b]

theorem graph_fits {p : Program} {x y : ℕ} (h : Graph C p x y) :
    Fits (C.size-1) p x y := by
  obtain ⟨t,a,b,ht,ha,hb,_⟩ := h
  have := C.num_lt t
  have := C.num_lt a
  have := C.num_lt b
  exact ⟨by omega,by omega,by omega⟩

theorem graph_canonical (B : ℕ) (p : Program) (x y : ℕ) :
    Graph (Coordinates.canonical.{u,w} B
      (fun t a b => ∃ q : Program, q.tag = t ∧ Evaluation B q a b)) p x y ↔
      Evaluation B p x y := by
  let C := Coordinates.canonical.{u,w} B
    (fun t a b => ∃ q : Program, q.tag = t ∧ Evaluation B q a b)
  constructor
  · rintro ⟨t,a,b,ht,ha,hb,q,hq,h⟩
    change q.tag = C.num t at hq
    change Evaluation B q (C.num a) (C.num b) at h
    rw [ha,hb,Program.tag_injective (hq.trans ht)] at h
    exact h
  · intro h
    obtain ⟨ht,ha,hb⟩ := h.fits
    let t := C.elem p.tag (Nat.lt_succ_of_le ht)
    let a := C.elem x (Nat.lt_succ_of_le ha)
    let b := C.elem y (Nat.lt_succ_of_le hb)
    refine ⟨t,a,b,C.num_elem _ _,C.num_elem _ _,C.num_elem _ _,p,(C.num_elem _ _).symm,?_⟩
    change Evaluation B p (C.num a) (C.num b)
    rw [show C.num a = x from C.num_elem _ _, show C.num b = y from C.num_elem _ _]
    exact h

namespace Syntax
open Clause
open FiniteArithmetic.Syntax (zero succ pair old fresh)

abbrev keep {β : Type*} (x : α) : α ⊕ β := .inl x
abbrev pos {n : ℕ} (i : Fin n) : α ⊕ Fin n := .inr i

noncomputable def entry (p : Program) (x y : α) : Clause Symbol α :=
  ex ((FiniteArithmetic.Syntax.numeral p.tag fresh).conj (rel₃ .evaluation fresh (old x) (old y)))

theorem eval_entry (p : Program) (ρ : α → W.Carrier) (x y : α) :
    (entry p x y).eval W ρ ↔ Graph C p (C.num (ρ x)) (C.num (ρ y)) := by
  simp only [entry,ex,conj,C.numeral,rel₃,old,fresh,Sum.elim_inr,Sum.elim_inl]
  exact ⟨fun ⟨t,ht,h⟩ => ⟨t,ρ x,ρ y,ht,rfl,rfl,h⟩,
    fun ⟨t,a,b,ht,ha,hb,h⟩ =>
      ⟨t,ht,by rwa [← C.num_injective ha, ← C.num_injective hb]⟩⟩

noncomputable def rule (p : Program) (x y : α) : Clause Symbol α :=
  match p with
  | .zero => zero y
  | .succ => succ x y
  | .left => ex (pair (old y) fresh (old x))
  | .right => ex (pair fresh (old y) (old x))
  | .pair f g => exTuple (Fin 2) <|
      (entry f (keep x) (pos 0)).conj <|
        (entry g (keep x) (pos 1)).conj (pair (pos 0) (pos 1) (keep y))
  | .comp f g => ex ((entry g (old x) fresh).conj (entry f fresh (old y)))
  | .prec f g =>
    exTuple (Fin 2) <| (pair (pos 0) (pos 1) (keep x)).conj <|
      ((zero (pos 1)).conj (entry f (pos 0) (keep y))).disj <|
      exTuple (Fin 5) <| (succ (pos 0) (keep (pos 1))).conj <|
        (pair (keep (pos 0)) (pos 0) (pos 1)).conj <|
        (entry (.prec f g) (pos 1) (pos 2)).conj <|
        (pair (pos 0) (pos 2) (pos 3)).conj <|
        (pair (keep (pos 0)) (pos 3) (pos 4)).conj (entry g (pos 4) (keep (keep y)))

/-- The arithmetic axioms make every computation clause agree with its
natural-number rule. Every required number fits when its enclosing entry does. -/
theorem eval_rule (p : Program) (ρ : α → W.Carrier) (x y : α) :
    (rule p x y).eval W ρ ↔ Rule (Graph C) p (C.num (ρ x)) (C.num (ρ y)) := by
  cases p with
  | zero => exact (FiniteArithmetic.Syntax.eval_zero ρ y).trans (C.zero _)
  | succ => exact (FiniteArithmetic.Syntax.eval_succ ρ x y).trans (C.succ _ _)
  | left =>
    simp only [rule,Rule,ex,FiniteArithmetic.Syntax.eval_pair,C.pair,old,fresh,Sum.elim_inl,Sum.elim_inr]
    refine ⟨fun ⟨k,hk⟩ => ⟨C.num k,hk⟩,fun ⟨k,hk⟩ => ?_⟩
    have hlt := (Nat.right_le_pair (C.num (ρ y)) k).trans_lt (hk.symm ▸ C.num_lt (ρ x))
    exact ⟨C.elem k hlt,by simpa only [C.num_elem] using hk⟩
  | right =>
    simp only [rule,Rule,ex,FiniteArithmetic.Syntax.eval_pair,C.pair,old,fresh,Sum.elim_inl,Sum.elim_inr]
    refine ⟨fun ⟨z,hz⟩ => ⟨C.num z,hz⟩,fun ⟨z,hz⟩ => ?_⟩
    have hlt := (Nat.left_le_pair z (C.num (ρ y))).trans_lt (hz.symm ▸ C.num_lt (ρ x))
    exact ⟨C.elem z hlt,by simpa only [C.num_elem] using hz⟩
  | pair f g =>
    simp only [rule,Rule,exTuple,conj,eval_entry C,FiniteArithmetic.Syntax.eval_pair,C.pair,
      keep,pos,Sum.elim_inl,Sum.elim_inr]
    constructor
    · rintro ⟨v,hf,hg,hp⟩
      exact ⟨C.num (v 0),C.num (v 1),hf,hg,hp⟩
    · rintro ⟨a,b,hf,hg,hp⟩
      have aLt : a < C.size := (Nat.left_le_pair a b).trans_lt (hp.symm ▸ C.num_lt (ρ y))
      have bLt : b < C.size := (Nat.right_le_pair a b).trans_lt (hp.symm ▸ C.num_lt (ρ y))
      let t := ![C.elem a aLt,C.elem b bLt]
      refine ⟨t,?_⟩
      rw [show C.num (t 0) = a from C.num_elem _ _, show C.num (t 1) = b from C.num_elem _ _]
      exact ⟨hf,hg,hp⟩
  | comp f g =>
    simp only [rule,Rule,ex,conj,eval_entry C,old,fresh,Sum.elim_inl,Sum.elim_inr]
    constructor
    · rintro ⟨a,hg,hf⟩
      exact ⟨C.num a,hg,hf⟩
    · rintro ⟨a,hg,hf⟩
      have ha : a < C.size := by
        obtain ⟨_,_,b,_,_,hb,_⟩ := hg
        exact hb ▸ C.num_lt b
      exact ⟨C.elem a ha,by simpa only [C.num_elem] using hg,
        by simpa only [C.num_elem] using hf⟩
  | prec f g =>
    simp only [rule,Rule,exTuple,conj,disj,eval_entry C,FiniteArithmetic.Syntax.eval_pair,
      FiniteArithmetic.Syntax.eval_succ,FiniteArithmetic.Syntax.eval_zero,C.pair,C.succ,C.zero,
      keep,pos,Sum.elim_inl,Sum.elim_inr]
    constructor
    · rintro ⟨v,hx,base | step⟩
      · obtain ⟨hz,hf⟩ := base
        exact ⟨C.num (v 0),C.num (v 1),hx,by simpa only [hz] using hf⟩
      · obtain ⟨t,hs,hprevKey,hprev,hpayload,hstepKey,hstep⟩ := step
        refine ⟨C.num (v 0),C.num (v 1),hx,?_⟩
        rw [← hs]
        exact ⟨C.num (t 2),by rwa [hprevKey],by rwa [hpayload,hstepKey]⟩
    · rintro ⟨z,k,hx,hstep⟩
      have hsize := C.num_lt (ρ x)
      have hz := (Nat.left_le_pair z k).trans_lt (hx.symm ▸ hsize)
      have hk := (Nat.right_le_pair z k).trans_lt (hx.symm ▸ hsize)
      let v := ![C.elem z hz,C.elem k hk]
      refine ⟨v,?_⟩
      rw [show C.num (v 0) = z from C.num_elem _ _,show C.num (v 1) = k from C.num_elem _ _]
      refine ⟨hx,?_⟩
      cases k with
      | zero => exact Or.inl ⟨rfl,hstep⟩
      | succ j =>
        obtain ⟨a,prev,next⟩ := hstep
        have hprevKey := (graph_fits C prev).2.1
        have ha := (graph_fits C prev).2.2
        have hstepKey := (graph_fits C next).2.1
        have hj : j < C.size := by omega
        have hprevLt : Nat.pair z j < C.size := by omega
        have haLt : a < C.size := by omega
        have hstepLt : Nat.pair z (Nat.pair j a) < C.size := by omega
        have hpayLt := (Nat.right_le_pair z (Nat.pair j a)).trans_lt hstepLt
        let t := ![C.elem j hj,C.elem (Nat.pair z j) hprevLt,C.elem a haLt,
          C.elem (Nat.pair j a) hpayLt,C.elem (Nat.pair z (Nat.pair j a)) hstepLt]
        refine Or.inr ⟨t,?_⟩
        rw [show C.num (t 0) = j from C.num_elem _ _,
          show C.num (t 1) = Nat.pair z j from C.num_elem _ _,
          show C.num (t 2) = a from C.num_elem _ _,
          show C.num (t 3) = Nat.pair j a from C.num_elem _ _,
          show C.num (t 4) = Nat.pair z (Nat.pair j a) from C.num_elem _ _]
        exact ⟨rfl,rfl,prev,rfl,rfl,next⟩

noncomputable def localRule (p : Program) : Clause Symbol Empty :=
  allTuple (Fin 2) ((entry p (pos 0) (pos 1)).imp (rule p (pos 0) (pos 1)))

theorem eval_localRule (p : Program) :
    (localRule p).eval W default ↔ Local (Graph C) p := by
  simp only [localRule,allTuple,imp,eval_entry C,eval_rule C,pos,Sum.elim_inr]
  constructor
  · intro h x y hxy
    have hx := (graph_fits C hxy).2.1
    have hy := (graph_fits C hxy).2.2
    have hx' : x < C.size := by
      have ⟨t,_,_,_,_,_,_⟩ := hxy
      have := C.num_lt t
      omega
    have hy' : y < C.size := by
      have ⟨t,_,_,_,_,_,_⟩ := hxy
      have := C.num_lt t
      omega
    let t := ![C.elem x hx',C.elem y hy']
    have h' := h t
    rw [show C.num (t 0) = x from C.num_elem _ _, show C.num (t 1) = y from C.num_elem _ _] at h'
    exact h' hxy
  · intro h ρ
    exact h _ _

noncomputable def checksClause : Program → Clause Symbol Empty
  | .pair f g => (localRule (.pair f g)).conj ((checksClause f).conj (checksClause g))
  | .comp f g => (localRule (.comp f g)).conj ((checksClause f).conj (checksClause g))
  | .prec f g => (localRule (.prec f g)).conj ((checksClause f).conj (checksClause g))
  | .zero => localRule .zero
  | .succ => localRule .succ
  | .left => localRule .left
  | .right => localRule .right

theorem eval_checksClause (p : Program) :
    (checksClause p).eval W default ↔ Checks (Graph C) p := by
  induction p <;> simp only [checksClause,Checks,conj,eval_localRule C, *]

end Syntax
end Lindstrom.FiniteComputation
