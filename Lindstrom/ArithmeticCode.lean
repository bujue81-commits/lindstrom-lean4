module
public import Lindstrom.FiniteArithmetic
public import Mathlib.Computability.PartrecCode

@[expose] public section
open FirstOrder.Language (BoundedFormula Term Sentence)
open Nat.Partrec (Code)
namespace Lindstrom.FiniteArithmetic.Codec

universe u w

/-- Purely relational bounded formulas with no free variables outside the
displayed context. The code uses de Bruijn indices, with zero the newest. -/
abbrev Formula (k : ℕ) := (lang Symbol.{u}).BoundedFormula Empty k

def var (k : ℕ) (i : Fin k) : (lang Symbol.{u}).Term (Empty ⊕ Fin k) := .var (.inr i.rev)

def equal (i j : ℕ) : Code := .pair (Denumerable.ofNat Code i) (Denumerable.ofNat Code j)

def symbolTag : {a : ℕ} → Symbol.{u} a → Code
  | _, .less => .zero
  | _, .sum => .succ
  | _, .product => .left
  | _, .evaluation => .right

def relation {a : ℕ} (r : Symbol.{u} a) (xs : Fin a → ℕ) : Code :=
  .prec (symbolTag r) (match r with
    | .less => .pair (Denumerable.ofNat Code (xs 0)) (Denumerable.ofNat Code (xs 1))
    | .sum | .product | .evaluation =>
      .pair (Denumerable.ofNat Code (xs 0))
        (.pair (Denumerable.ofNat Code (xs 1)) (Denumerable.ofNat Code (xs 2))))

def neg (c : Code) : Code := .comp c .zero
def conj (a b : Code) : Code := neg (.comp a (neg b))
def ex (c : Code) : Code := neg (.rfind' (neg c))

def equality (k i j : ℕ) : Formula.{u} k :=
  if hi : i < k then
    if hj : j < k then .equal (var k ⟨i,hi⟩) (var k ⟨j,hj⟩) else .falsum
  else .falsum

def atomic (k : ℕ) {a : ℕ} (r : Symbol.{u} a) (xs : Fin a → ℕ) : Formula.{u} k :=
  if h : ∀ i, xs i < k then .rel r (fun i => var k ⟨xs i,h i⟩) else .falsum

def readRelation (k : ℕ) (r args : Code) : Formula.{u} k :=
  match r,args with
  | .zero, .pair a b => atomic k .less ![Encodable.encode a,Encodable.encode b]
  | .succ, .pair a (.pair b c) => atomic k .sum ![Encodable.encode a,Encodable.encode b,Encodable.encode c]
  | .left, .pair a (.pair b c) => atomic k .product ![Encodable.encode a,Encodable.encode b,Encodable.encode c]
  | .right, .pair a (.pair b c) => atomic k .evaluation ![Encodable.encode a,Encodable.encode b,Encodable.encode c]
  | _, _ => .falsum

/-- A total parser. Unrecognized nodes and atoms with out-of-scope variables
are read as falsity. -/
def read : Code → (k : ℕ) → Formula.{u} k
  | .pair a b, k => equality k (Encodable.encode a) (Encodable.encode b)
  | .prec r args, k => readRelation k r args
  | .comp a b, k => (read a k).imp (read b k)
  | .rfind' a, k => (read a (k+1)).all
  | _, _ => .falsum

@[simp] theorem read_false (k : ℕ) : read.{u} .zero k = .falsum := rfl
@[simp] theorem read_imp (a b : Code) (k : ℕ) :
    read.{u} (.comp a b) k = (read a k).imp (read b k) := rfl
@[simp] theorem read_all (a : Code) (k : ℕ) :
    read.{u} (.rfind' a) k = (read a (k+1)).all := rfl
@[simp] theorem read_neg (a : Code) (k : ℕ) :
    read.{u} (neg a) k = (read a k).not := rfl

@[simp] theorem read_conj (a b : Code) (k : ℕ) :
    read.{u} (conj a b) k = (read a k ⊓ read b k) := rfl
@[simp] theorem read_ex (a : Code) (k : ℕ) :
    read.{u} (ex a) k = (read a (k+1)).ex := rfl

@[simp] theorem read_equal (k : ℕ) (i j : Fin k) :
    read.{u} (equal i.val j.val) k = .equal (var k i) (var k j) := by
  simp [equal,read,equality,Denumerable.encode_ofNat,i.isLt,j.isLt]

theorem readRelation_code (k : ℕ) {a : ℕ} (r : Symbol.{u} a) (xs : Fin a → ℕ) :
    read.{u} (relation r xs) k = atomic k r xs := by
  cases r <;> simp only [relation,read,symbolTag,readRelation,Denumerable.encode_ofNat]
  all_goals
    congr 1
    funext i
  case less.e_xs => exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i
  all_goals exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))) i

@[simp] theorem read_relation (k : ℕ) {a : ℕ} (r : Symbol.{u} a) (xs : Fin a → Fin k) :
    read.{u} (relation r (fun i => (xs i).val)) k = .rel r (fun i => var k (xs i)) := by
  rw [readRelation_code,atomic,dite_eq_left (fun i => (xs i).isLt)]

def varIndex {R : Vocabulary.{u}} {k : ℕ} : (lang R).Term (Empty ⊕ Fin k) → Fin k
  | .var (.inl e) => nomatch e
  | .var (.inr i) => i.rev
  | .func f _ => nomatch f

@[simp] theorem var_varIndex {k : ℕ} (t : (lang Symbol.{u}).Term (Empty ⊕ Fin k)) :
    var k (varIndex t) = t := by
  cases t with
  | var a =>
    cases a with
    | inl a => exact Empty.elim a
    | inr a => simp [var,varIndex]
  | func f _ => exact Empty.elim f

/-- A structural encoder for every bounded formula in the input vocabulary. -/
def write : {k : ℕ} → Formula.{u} k → Code
  | _, .falsum => .zero
  | _, .equal a b => equal (varIndex a).val (varIndex b).val
  | _, .rel r ts => relation r (fun i => (varIndex (ts i)).val)
  | _, .imp φ ψ => .comp (write φ) (write ψ)
  | _, .all φ => .rfind' (write φ)

@[simp] theorem read_write {k : ℕ} (φ : Formula.{u} k) : read (write φ) k = φ := by
  induction φ with
  | falsum => rfl
  | equal => simp only [write,read_equal,var_varIndex]
  | rel => simp only [write,read_relation,var_varIndex]
  | imp _ _ hφ hψ => simp only [write,read_imp,hφ,hψ]
  | all _ hφ => simp only [write,read_all,hφ]

/-- Every Mathlib formula in the fixed input vocabulary has a code. -/
theorem read_surjective (k : ℕ) : Function.Surjective (fun c => read.{u} c k) :=
  fun φ => ⟨write φ,read_write φ⟩

def readNat (n : ℕ) : Sentence (lang Symbol.{u}) := read (Denumerable.ofNat Code n) 0

theorem readNat_surjective : Function.Surjective readNat.{u} := by
  intro φ
  obtain ⟨c,hc⟩ := read_surjective 0 φ
  exact ⟨Encodable.encode c,by simpa only [readNat,Denumerable.ofNat_encode] using hc⟩

theorem primrec_neg : Primrec neg :=
  Code.primrec₂_comp.comp Primrec.id (Primrec.const _)

theorem primrec₂_conj : Primrec₂ conj := by
  change Primrec fun p : Code × Code => neg (.comp p.1 (neg p.2))
  exact primrec_neg.comp (Code.primrec₂_comp.comp Primrec.fst (primrec_neg.comp Primrec.snd))

theorem primrec_ex : Primrec ex :=
  primrec_neg.comp (Code.primrec_rfind'.comp primrec_neg)

end Lindstrom.FiniteArithmetic.Codec
