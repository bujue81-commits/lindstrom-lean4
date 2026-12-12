module
public import Lindstrom.AbstractLogic

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom
universe u w s
variable {R : Vocabulary.{u}}
abbrev Copies (R : Vocabulary) : Vocabulary := fun n => R n ⊕ R n
abbrev RelSymbol (R : Vocabulary) := Σ n, R n

def leftCopy (W : World (Copies R)) := W.reduct (fun _ => Sum.inl)
def rightCopy (W : World (Copies R)) := W.reduct (fun _ => Sum.inr)

def agreeSentence (r : RelSymbol R) : (lang (Copies R)).Sentence :=
  let args : Fin r.1 → (lang (Copies R)).Term (Empty ⊕ Fin r.1) := fun i => .var (.inr i)
  let left : (lang (Copies R)).BoundedFormula Empty r.1 := .rel (.inl r.2) args
  let right : (lang (Copies R)).BoundedFormula Empty r.1 := .rel (.inr r.2) args
  (left.iff right).alls

theorem realize_agree (W : World (Copies R)) (r : RelSymbol R) :
    Sentence.Realize W.Carrier (agreeSentence r) ↔
      ∀ xs, W.rel (.inl r.2) xs ↔ W.rel (.inr r.2) xs := by
  unfold agreeSentence Sentence.Realize
  rw [BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_iff]
  rfl

/-- Agreement on the selected symbols for two interpretations on one carrier. -/
def Supports (A : AbstractLogic.{u,w,s}) (φ : A.Sentence R) (F : Finset (RelSymbol R)) :=
  ∀ (X : Type w) (hne : Nonempty X)
    (a b : ∀ {n}, R n → (Fin n → X) → Prop),
    (∀ r ∈ F, ∀ xs, a r.2 xs ↔ b r.2 xs) →
    (A.Holds φ ⟨X,hne,a⟩ ↔ A.Holds φ ⟨X,hne,b⟩)

def FiniteOccurrence (A : AbstractLogic) := ∀ R (φ : A.Sentence R),
  ∃ F, Supports A φ F

/-- Truth depends only on the indicated tuples of the selected relations. -/
def SupportsOn (A : AbstractLogic.{u,w,s}) (φ : A.Sentence R)
    (tuples : (X : Type w) → (n : ℕ) → Set (Fin n → X)) (F : Finset (RelSymbol R)) :=
  ∀ (X : Type w) (hne : Nonempty X)
    (a b : ∀ {n}, R n → (Fin n → X) → Prop),
    (∀ r ∈ F, ∀ xs ∈ tuples X r.1, a r.2 xs ↔ b r.2 xs) →
    (A.Holds φ ⟨X,hne,a⟩ ↔ A.Holds φ ⟨X,hne,b⟩)

/-- Compactness reduces agreement on all observable relations to agreement on
finitely many, provided the comparisons can be expressed in the logic. -/
theorem finiteSupportOn_of_agreement {A : AbstractLogic.{u,w,s}} {R : Vocabulary.{u}}
    (hc : A.CompactnessOn (Copies R))
    (he : A.ExpansionInvariant) (hb : A.BoolClosed)
    (tuples : (X : Type w) → (n : ℕ) → Set (Fin n → X))
    (φ : A.Sentence R)
    (agrees : ∀ W : World (Copies R),
      (∀ i : RelSymbol R, ∀ xs ∈ tuples W.Carrier i.1,
        W.rel (.inl i.2) xs ↔ W.rel (.inr i.2) xs) →
      (A.Holds φ (leftCopy W) ↔ A.Holds φ (rightCopy W)))
    (comparison : ∀ i : RelSymbol R, ∃ ψ : A.Sentence (Copies R),
      ∀ W, A.Holds ψ W ↔ ∀ xs ∈ tuples W.Carrier i.1,
        W.rel (.inl i.2) xs ↔ W.rel (.inr i.2) xs) :
    ∃ F, SupportsOn A φ tuples F := by
  classical
  obtain ⟨l,hl⟩ := he R (Copies R) (fun _ => Sum.inl) (fun _ => Sum.inl_injective) φ
  obtain ⟨r,hr⟩ := he R (Copies R) (fun _ => Sum.inr) (fun _ => Sum.inr_injective) φ
  obtain ⟨nr,hn⟩ := hb.1 _ r
  obtain ⟨bad,hd⟩ := hb.2 _ l nr
  choose eqv heq using comparison
  let f : Option (RelSymbol R) → A.Sentence (Copies R) := Option.elim' bad eqv
  have impossible : ¬ ∃ W, ∀ i, A.Holds (f i) W := by
    rintro ⟨W,hW⟩
    have same := agrees W (fun p => (heq p W).1 (hW (some p)))
    obtain ⟨yes,no⟩ := (hd W).1 (hW none)
    exact (hn W).1 no ((hr W).2 (same.1 ((hl W).1 yes)))
  have small : ∃ F : Finset (Option (RelSymbol R)), ¬ ∃ W, ∀ i ∈ F, A.Holds (f i) W := by
    by_contra! h
    exact impossible (hc.family f h)
  obtain ⟨F,hF⟩ := small
  let support := F.biUnion (fun i => i.elim ∅ (fun r => {r}))
  refine ⟨support, ?_⟩
  intro X hne a b hagree
  have forward (c d : ∀ {n}, R n → (Fin n → X) → Prop)
      (agree : ∀ r ∈ support, ∀ xs ∈ tuples X r.1, c r.2 xs ↔ d r.2 xs)
      (yes : A.Holds φ ⟨X,hne,c⟩) : A.Holds φ ⟨X,hne,d⟩ := by
    by_contra no
    let W : World (Copies R) := ⟨X,hne,fun {_} => Sum.elim c d⟩
    apply hF
    refine ⟨W, ?_⟩
    intro i hi
    cases i with
    | none => exact (hd W).2 ⟨(hl W).2 yes, (hn W).2 (fun h => no ((hr W).1 h))⟩
    | some p =>
      apply (heq p W).2
      exact agree p (Finset.mem_biUnion.mpr ⟨some p, hi, Finset.mem_singleton_self p⟩)
  exact ⟨forward a b hagree, forward b a (fun p hp xs hx => (hagree p hp xs hx).symm)⟩

/-- Full agreement on the selected relation symbols suffices for the original
finite occurrence property. -/
theorem finiteSupport_of_agreement {A : AbstractLogic} {R : Vocabulary} (hc : A.CompactnessOn (Copies R))
    (he : A.ExpansionInvariant) (hb : A.BoolClosed)
    (comparison : ∀ i : RelSymbol R, ∃ ψ : A.Sentence (Copies R),
      ∀ W, A.Holds ψ W ↔ ∀ xs, W.rel (.inl i.2) xs ↔ W.rel (.inr i.2) xs)
    (φ : A.Sentence R) : ∃ F, Supports A φ F := by
  suffices ∃ F, SupportsOn A φ (fun _ _ => Set.univ) F by
    simpa only [SupportsOn, Supports, Set.mem_univ, true_implies] using this
  refine finiteSupportOn_of_agreement hc he hb _ φ (fun W h => ?_) ?_
  · have same : leftCopy W = rightCopy W := by
      have relEq : (fun {n} (p : R n) => W.rel (.inl p)) =
          (fun {n} (p : R n) => W.rel (.inr p)) := by
        funext n p xs
        exact propext (h ⟨n,p⟩ xs (Set.mem_univ _))
      unfold leftCopy rightCopy World.reduct
      congr
    rw [same]
  · simpa only [Set.mem_univ, true_implies] using comparison

/-- Full compactness on the doubled vocabulary yields semantic finite support. -/
theorem finiteOccurrence_of_compact {A : AbstractLogic} (hc : A.Compactness)
    (he : A.ExpansionInvariant) (hb : A.BoolClosed) (hf : A.FO_LE) :
    FiniteOccurrence A := by
  intro R φ
  apply finiteSupport_of_agreement (hc (Copies R)) he hb _ φ
  intro i
  obtain ⟨ψ,hψ⟩ := hf _ (agreeSentence i)
  exact ⟨ψ, fun W => (hψ W).trans (realize_agree W i)⟩

end Lindstrom
