module
public import Lindstrom.CodedSecondTheorem

@[expose] public section
open FirstOrder.Language (BoundedFormula Sentence)
open Nat.Partrec (Code)
namespace Lindstrom.FiniteArithmetic.MarkedCodec
universe u

inductive Marker : Vocabulary.{u}
  | mark : Marker 1

abbrev VocabularyWithMarker := Joint Marker.{u} Symbol.{u}
abbrev Formula (k : ℕ) := (lang VocabularyWithMarker.{u}).BoundedFormula Empty k

def markCode (i : ℕ) : Code := .prec .zero (Denumerable.ofNat Code i)

/-- Arithmetic atoms use a tagged pair so that their codes cannot be mistaken
for the unary marker, even when the source code is malformed. -/
def arithmeticCode (tag args : Code) : Code := .prec (.pair .zero tag) args

def includeFormula {k : ℕ} (φ : Codec.Formula.{u} k) : Formula.{u} k :=
  (relHom (rightSymbols Marker Symbol)).onBoundedFormula φ

def markedAtom (k i : ℕ) : Formula.{u} k :=
  if hi : i < k then .rel (.inl .mark) (fun _ => .var (.inr (Fin.rev ⟨i,hi⟩))) else .falsum

def read : Code → (k : ℕ) → Formula.{u} k
  | .comp a b, k => (read a k).imp (read b k)
  | .rfind' a, k => (read a (k+1)).all
  | .prec .zero i, k => markedAtom k (Encodable.encode i)
  | .prec (.pair _ tag) args, k => includeFormula (Codec.readRelation k tag args)
  | .prec _ _, _ => .falsum
  | c, k => includeFormula (Codec.read c k)

def guardedAll (a : Code) : Code := .rfind' (.comp (markCode 0) a)

def guardCode (c : Code) : Code :=
  c.recOn .zero .succ .left .right
    (fun a b _ _ => .pair a b)
    (fun _ _ a b => .comp a b)
    (fun tag args _ _ => arithmeticCode tag args)
    (fun _ a => guardedAll a)

theorem primrec_guardedAll : Primrec guardedAll :=
  Code.primrec_rfind'.comp (Code.primrec₂_comp.comp (Primrec.const _) Primrec.id)

theorem primrec_guardCode : Primrec guardCode := by
  exact Code.primrec_recOn (α := Code) (σ := Code) Primrec.id
    (Primrec.const .zero) (Primrec.const .succ) (Primrec.const .left) (Primrec.const .right)
    (pr := fun _ a b _ _ => .pair a b)
    (Code.primrec₂_pair.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    (co := fun _ _ _ a b => .comp a b)
    (Code.primrec₂_comp.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    (pc := fun _ tag args _ _ => arithmeticCode tag args)
    (Code.primrec₂_prec.comp (Code.primrec₂_pair.comp (Primrec.const _) (Primrec.fst.comp Primrec.snd))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    (rf := fun _ _ a => guardedAll a)
    (primrec_guardedAll.comp (Primrec.snd.comp Primrec.snd))

theorem read_markCode (k : ℕ) (i : Fin k) :
    read.{u} (markCode i.val) k = .rel (.inl .mark) (fun _ => .var (.inr i.rev)) := by
  simp [read,markCode,markedAtom,Denumerable.encode_ofNat,i.isLt]

/-- Guarding can be performed on numeric codes before translation into an
abstract logic. This works on all input numbers, including noncanonical codes. -/
theorem read_guardCode (c : Code) (k : ℕ) :
    read.{u} (guardCode c) k = guard (.inl .mark) (includeFormula (Codec.read c k)) := by
  induction c generalizing k with
  | zero | succ | left | right => rfl
  | pair a b =>
    change includeFormula (Codec.equality k (Encodable.encode a) (Encodable.encode b)) =
      guard (.inl .mark) (includeFormula (Codec.equality k (Encodable.encode a) (Encodable.encode b)))
    unfold Codec.equality
    split <;> try rfl
    split <;> rfl
  | comp a b ha hb =>
    change (read (guardCode a) k).imp (read (guardCode b) k) = _
    rw [ha,hb]
    rfl
  | prec tag args =>
    change includeFormula (Codec.readRelation k tag args) =
      guard (.inl .mark) (includeFormula (Codec.readRelation k tag args))
    unfold Codec.readRelation
    split <;> unfold includeFormula <;> try rfl
    all_goals unfold Codec.atomic; split <;> rfl
  | rfind' a ha =>
    change ((read (markCode 0) (k+1)).imp (read (guardCode a) (k+1))).all = _
    rw [ha, show markCode 0 = markCode ((0 : Fin (k+1)).val) from rfl,read_markCode,Fin.rev_zero]
    rfl

/-- Encode the language of arithmetic and one unary marker. -/
def write : {k : ℕ} → Formula.{u} k → Code
  | _, .falsum => .zero
  | _, .equal a b => Codec.equal (Codec.varIndex a).val (Codec.varIndex b).val
  | _, .rel (.inl .mark) ts => markCode (Codec.varIndex (ts 0)).val
  | _, .rel (.inr r) ts =>
    match Codec.relation r (fun i => (Codec.varIndex (ts i)).val) with
    | .prec tag args => arithmeticCode tag args
    | c => c
  | _, .imp a b => .comp (write a) (write b)
  | _, .all a => .rfind' (write a)

theorem term_index {R : Vocabulary.{u}} {k : ℕ} (t : (lang R).Term (Empty ⊕ Fin k)) :
    FirstOrder.Language.Term.var (.inr (Codec.varIndex t).rev) = t := by
  cases t with
  | var a =>
    cases a with
    | inl a => exact nomatch a
    | inr a => simp [Codec.varIndex]
  | func f _ => exact nomatch f

theorem read_arithmeticCode (k : ℕ) {n : ℕ} (r : Symbol.{u} n) (xs : Fin n → Fin k) :
    read (match Codec.relation r (fun i => (xs i).val) with
      | .prec tag args => arithmeticCode tag args
      | c => c) k = .rel (.inr r) (fun i => .var (.inr (xs i).rev)) := by
  have h := Codec.read_relation k r xs
  cases r <;> exact congrArg includeFormula h

@[simp] theorem read_write {k : ℕ} (φ : Formula.{u} k) : read (write φ) k = φ := by
  induction φ with
  | falsum => rfl
  | @equal k a b =>
    change includeFormula (Codec.read (Codec.equal (Codec.varIndex a).val (Codec.varIndex b).val) k) = _
    rw [Codec.read_equal]
    exact congrArg₂ BoundedFormula.equal (term_index a) (term_index b)
  | @rel k n r ts =>
    cases r with
    | inl r =>
      cases r
      change read (markCode (Codec.varIndex (ts 0)).val) k = _
      rw [read_markCode]
      apply congrArg (fun xs => (BoundedFormula.rel (Sum.inl Marker.mark) xs : Formula k))
      funext i
      simpa only [Subsingleton.elim i 0] using term_index (ts 0)
    | inr r =>
      simp only [write,read_arithmeticCode]
      exact congrArg (BoundedFormula.rel (Sum.inr r)) (funext fun i => term_index (ts i))
  | imp _ _ ha hb =>
    simp only [write,read,ha,hb]
  | all _ ha =>
    simp only [write,read,ha]

def readNat (n : ℕ) : Sentence (lang VocabularyWithMarker.{u}) :=
  read (Denumerable.ofNat Code n) 0

theorem readNat_surjective : Function.Surjective readNat.{u} := by
  intro φ
  exact ⟨Encodable.encode (write φ),by simp [readNat,Denumerable.ofNat_encode]⟩

def guardNat (n : ℕ) : ℕ := Encodable.encode (guardCode (Denumerable.ofNat Code n))

theorem primrec_guardNat : Primrec guardNat :=
  Primrec.encode.comp (primrec_guardCode.comp (Primrec.ofNat Code))

theorem readNat_guardNat (n : ℕ) :
    readNat.{u} (guardNat n) = guardedInput Marker.mark (Codec.readNat n) := by
  simp [readNat,guardNat,Codec.readNat,Denumerable.ofNat_encode,read_guardCode,guardedInput,
    includeFormula,FirstOrder.Language.LHom.onSentence,FirstOrder.Language.LHom.onFormula]

end Lindstrom.FiniteArithmetic.MarkedCodec
