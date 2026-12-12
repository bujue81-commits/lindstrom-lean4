module
public import Mathlib.ModelTheory.Satisfiability

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom
universe u w s
abbrev Vocabulary := ℕ → Type u
abbrev lang (R : Vocabulary) : Language := ⟨fun _ => Empty, R⟩

structure World (R : Vocabulary.{u}) where
  Carrier : Type w
  inhabited : Nonempty Carrier
  rel : ∀ {n}, R n → (Fin n → Carrier) → Prop

attribute [instance] World.inhabited

instance World.structureOn {R : Vocabulary} (W : World R) : (lang R).Structure W.Carrier where
  RelMap := W.rel

def World.reduct {R S : Vocabulary} (f : ∀ n, R n → S n) (W : World S) : World R :=
  ⟨W.Carrier, W.inhabited, fun {n} r => W.rel (f n r)⟩

structure AbstractLogic where
  Sentence : Vocabulary.{u} → Type s
  Holds : {R : Vocabulary.{u}} → Sentence R → World.{u,w} R → Prop

def FirstOrderLogic : AbstractLogic.{u,w,u} where
  Sentence R := (lang R).Sentence
  Holds φ W := Sentence.Realize W.Carrier φ

namespace AbstractLogic
variable (A : AbstractLogic.{u,w,s})

def FO_LE := ∀ R (ψ : (lang R).Sentence), ∃ φ : A.Sentence R,
  ∀ W, A.Holds φ W ↔ Sentence.Realize W.Carrier ψ

def LE_FO := ∀ R (φ : A.Sentence R), ∃ ψ : (lang R).Sentence,
  ∀ W, A.Holds φ W ↔ Sentence.Realize W.Carrier ψ

def IsoInvariant := ∀ R (φ : A.Sentence R) (V W : World R),
  (V.Carrier ≃[lang R] W.Carrier) → (A.Holds φ V ↔ A.Holds φ W)

def BoolClosed := (∀ R (φ : A.Sentence R), ∃ ψ : A.Sentence R,
  ∀ W, A.Holds ψ W ↔ ¬ A.Holds φ W) ∧
  (∀ R (φ ψ : A.Sentence R), ∃ θ : A.Sentence R,
  ∀ W, A.Holds θ W ↔ A.Holds φ W ∧ A.Holds ψ W)

def ExpansionInvariant := ∀ R S (f : ∀ n, R n → S n), (∀ n, Function.Injective (f n)) →
  ∀ φ : A.Sentence R, ∃ ψ : A.Sentence S, ∀ W, A.Holds ψ W ↔ A.Holds φ (W.reduct f)

def Satisfiable {R} (T : Set (A.Sentence R)) := ∃ W, ∀ φ ∈ T, A.Holds φ W

def CompactnessOn (R : Vocabulary.{u}) := ∀ (T : Set (A.Sentence R)),
  (∀ F : Finset (A.Sentence R), ↑F ⊆ T → A.Satisfiable (R := R) (↑F)) → A.Satisfiable T

def Compactness := ∀ R, A.CompactnessOn R

def CountableCompactnessOn (R : Vocabulary.{u}) := ∀ (T : Set (A.Sentence R)), T.Countable →
  (∀ F : Finset (A.Sentence R), ↑F ⊆ T → A.Satisfiable (R := R) (↑F)) → A.Satisfiable T

def CountableCompactness := ∀ R, A.CountableCompactnessOn R

def CountableModelProperty := ∀ R (φ : A.Sentence R), (∃ W, A.Holds φ W) →
  ∃ W, Countable W.Carrier ∧ A.Holds φ W

theorem Compactness.countable {A : AbstractLogic} (h : A.Compactness) :
    A.CountableCompactness := fun R T _ => h R T

private theorem satisfiable_range {A : AbstractLogic} {R} {I : Type*}
    (f : I → A.Sentence R)
    (compact : (∀ F : Finset (A.Sentence R), ↑F ⊆ Set.range f →
      A.Satisfiable (R := R) ↑F) → A.Satisfiable (R := R) (Set.range f))
    (sat : ∀ F : Finset I, ∃ W, ∀ i ∈ F, A.Holds (f i) W) :
    ∃ W, ∀ i, A.Holds (f i) W := by
  classical
  suffices hs : A.Satisfiable (R := R) (Set.range f) by
    obtain ⟨W,hW⟩ := hs
    exact ⟨W,fun i => hW _ (Set.mem_range_self i)⟩
  apply compact
  intro F hF
  choose idx eq using fun i : F => hF i.property
  obtain ⟨W,hW⟩ := sat (Finset.univ.image idx)
  refine ⟨W, fun φ hφ => ?_⟩
  let i : F := ⟨φ,hφ⟩
  change A.Holds i.val W
  rw [← eq i]
  exact hW _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- Indexed families allow repeated sentences. -/
theorem CompactnessOn.family {A : AbstractLogic} {R} (h : A.CompactnessOn R) {I : Type*}
    (f : I → A.Sentence R) (sat : ∀ F : Finset I, ∃ W, ∀ i ∈ F, A.Holds (f i) W) :
    ∃ W, ∀ i, A.Holds (f i) W := satisfiable_range f (h _) sat

theorem Compactness.family {A : AbstractLogic} (h : A.Compactness) {R} {I : Type*}
    (f : I → A.Sentence R) (sat : ∀ F : Finset I, ∃ W, ∀ i ∈ F, A.Holds (f i) W) :
    ∃ W, ∀ i, A.Holds (f i) W := (h R).family f sat

theorem CountableCompactnessOn.family {A : AbstractLogic} {R} (h : A.CountableCompactnessOn R)
    {I : Type*} [Countable I] (f : I → A.Sentence R)
    (sat : ∀ F : Finset I, ∃ W, ∀ i ∈ F, A.Holds (f i) W) :
    ∃ W, ∀ i, A.Holds (f i) W := satisfiable_range f (h _ (Set.countable_range f)) sat

theorem CompactnessOn.countable {A : AbstractLogic} {R} (h : A.CompactnessOn R) :
    A.CountableCompactnessOn R := fun T _ => h T

theorem CountableCompactness.family {A : AbstractLogic} (h : A.CountableCompactness)
    {R} {I : Type*} [Countable I] (f : I → A.Sentence R)
    (sat : ∀ F : Finset I, ∃ W, ∀ i ∈ F, A.Holds (f i) W) :
    ∃ W, ∀ i, A.Holds (f i) W := (h R).family f sat

def Renaming := ∀ R S (e : ∀ n, R n ≃ S n) (φ : A.Sentence R),
  ∃ ψ : A.Sentence S, ∀ W, A.Holds ψ W ↔ A.Holds φ (W.reduct (fun n => e n))

theorem ExpansionInvariant.renaming {A : AbstractLogic} (he : A.ExpansionInvariant) :
    A.Renaming := fun R S e => he R S (fun n => e n) (fun n => (e n).injective)

end AbstractLogic
end Lindstrom
