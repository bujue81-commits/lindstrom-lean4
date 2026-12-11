module
public import Lindstrom.ArithmeticCode

@[expose] public section
open FirstOrder.Language (BoundedFormula)
open Nat.Partrec (Code)

namespace Lindstrom.FiniteArithmetic.Codec
universe u w

variable {W : World.{u,w} Symbol}

def less (i j : ℕ) : Code := relation.{0} .less ![i,j]

/-- A zero test on the most recently bound variable. -/
def zeroLast : Code := .rfind' (neg (less 0 1))

/-- The newest variable immediately precedes the previous one. -/
def succLast : Code :=
  conj (less 0 1) (.rfind' (.comp (less 1 0) (neg (less 0 2))))

def numeralStep (c : Code) : Code := ex (conj c succLast)

def numeral : ℕ → Code
  | 0 => zeroLast
  | n+1 => numeralStep (numeral n)

theorem primrec_numeralStep : Primrec numeralStep :=
  primrec_ex.comp (primrec₂_conj.comp Primrec.id (Primrec.const _))

theorem primrec_numeral : Primrec numeral := by
  refine (Primrec.nat_rec₁ (f := fun _ c => numeralStep c) zeroLast
    (primrec_numeralStep.comp Primrec.snd)).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg numeralStep ih

private theorem realize_less {k : ℕ} (xs : Fin k → W.Carrier) (i j : Fin k) :
    (read (less i.val j.val) k).Realize default xs ↔ Less W (xs i.rev) (xs j.rev) := by
  have same : ![i.val,j.val] = fun l => (![i,j] l).val :=
    funext fun l => Fin.cases rfl (Fin.cases rfl fun a => Fin.elim0 a) l
  change (read.{u} (relation.{u} .less ![i.val,j.val]) k).Realize default xs ↔ _
  rw [same,read_relation k .less ![i,j]]
  refine iff_of_eq (congrArg (W.rel .less) ?_)
  funext l
  exact Fin.cases rfl (Fin.cases rfl fun a => Fin.elim0 a) l

private theorem view_newest {X : Type*} {k : ℕ} (xs : Fin k → X) (x : X) :
    Fin.snoc (α := fun _ => X) xs x (Fin.rev (0 : Fin (k+1))) = x := by
  rw [Fin.rev_zero,Fin.snoc_last]

private theorem view_previous {X : Type*} {k : ℕ} (xs : Fin k → X) (x : X) (i : Fin k) :
    Fin.snoc (α := fun _ => X) xs x i.succ.rev = xs i.rev := by
  rw [Fin.rev_succ,Fin.snoc_castSucc]

theorem realize_zeroLast {k : ℕ} (xs : Fin (k+1) → W.Carrier) :
    (read zeroLast (k+1)).Realize default xs ↔ Zero W (xs (0 : Fin (k+1)).rev) := by
  simp only [zeroLast,read_all,read_neg,BoundedFormula.realize_all,BoundedFormula.realize_not,Zero]
  refine forall_congr' fun x => not_congr ?_
  simpa only [view_newest,view_previous,Fin.val_zero,Fin.val_succ] using
    (realize_less (xs := Fin.snoc xs x) (0 : Fin (k+2)) (0 : Fin (k+1)).succ)

theorem realize_succLast {k : ℕ} (xs : Fin (k+2) → W.Carrier) :
    (read succLast (k+2)).Realize default xs ↔
      Succ W (xs (0 : Fin (k+2)).rev) (xs (0 : Fin (k+1)).succ.rev) := by
  simp only [succLast,read_conj,read_all,read_imp,read_neg,BoundedFormula.realize_inf,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_not,Succ]
  refine and_congr (realize_less xs (0 : Fin (k+2)) (0 : Fin (k+1)).succ) ?_
  refine forall_congr' fun z => imp_congr ?_ (not_congr ?_)
  · simpa only [view_newest,view_previous,Fin.val_zero,Fin.val_succ] using
      (realize_less (Fin.snoc xs z) (0 : Fin (k+2)).succ (0 : Fin (k+3)))
  · simpa only [view_newest,view_previous,Fin.val_zero,Fin.val_succ] using
      (realize_less (Fin.snoc xs z) (0 : Fin (k+3)) (0 : Fin (k+1)).succ.succ)

/-- The code produced by `numeral` singles out the specified natural number
on every truncated arithmetic model that contains it. -/
theorem realize_numeral (C : Coordinates W) (n : ℕ) {k : ℕ} (xs : Fin (k+1) → W.Carrier) :
    (read (numeral n) (k+1)).Realize default xs ↔ C.num (xs (0 : Fin (k+1)).rev) = n := by
  induction n generalizing k with
  | zero => exact (realize_zeroLast xs).trans (C.zero _)
  | succ n ih =>
    simp only [numeral,numeralStep,read_ex,read_conj,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      ih,realize_succLast,view_newest,view_previous,C.succ]
    constructor
    · rintro ⟨a,hn,hs⟩
      omega
    · intro h
      have hsize := C.num_lt (xs (0 : Fin (k+1)).rev)
      have hn : n < C.size := by omega
      exact ⟨C.elem n hn,C.num_elem n hn,by rw [C.num_elem,h]⟩

end Lindstrom.FiniteArithmetic.Codec
