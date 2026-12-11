module
public import Lindstrom.GraphTranslation

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom.Native
universe u v w s

structure Model (L : Language.{u,v}) where
  Carrier : Type w
  nonempty : Nonempty Carrier
  structureOn : L.Structure Carrier

attribute [instance] Model.nonempty Model.structureOn

def Model.pack (L : Language) (M : Type*) [Nonempty M] [L.Structure M] : Model L :=
  ⟨M,inferInstance,inferInstance⟩

def Model.reduct {L K : Language} (f : L →ᴸ K) (M : Model K) : Model L :=
  ⟨M.Carrier,M.nonempty,f.reduct M.Carrier⟩

theorem Model.realize_reduct {L K : Language} (f : L →ᴸ K) (M : Model K) (ψ : L.Sentence) :
    Sentence.Realize M.Carrier (f.onSentence ψ) ↔ Sentence.Realize (M.reduct f).Carrier ψ := by
  let _ : L.Structure M.Carrier := (M.reduct f).structureOn
  let _ : f.IsExpansionOn M.Carrier := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  exact f.realize_onSentence M.Carrier ψ

structure Logic where
  Sentence : Language.{u,v} → Type s
  Holds : {L : Language.{u,v}} → Sentence L → Model.{u,v,w} L → Prop

namespace Logic
variable (A : Logic.{u,v,w,s})

def FO_LE := ∀ L (ψ : L.Sentence), ∃ φ : A.Sentence L,
  ∀ M, A.Holds φ M ↔ Sentence.Realize M.Carrier ψ

def LE_FO := ∀ L (φ : A.Sentence L), ∃ ψ : L.Sentence,
  ∀ M, A.Holds φ M ↔ Sentence.Realize M.Carrier ψ

def IsoInvariant := ∀ L (φ : A.Sentence L) (M N : Model L),
  (M.Carrier ≃[L] N.Carrier) → (A.Holds φ M ↔ A.Holds φ N)

def ExpansionInvariant := ∀ {L K : Language.{u,v}} (f : L →ᴸ K), f.Injective →
  ∀ φ : A.Sentence L, ∃ ψ : A.Sentence K, ∀ M, A.Holds ψ M ↔ A.Holds φ (M.reduct f)

def BoolClosed := (∀ L (φ : A.Sentence L), ∃ ψ : A.Sentence L,
    ∀ M, A.Holds ψ M ↔ ¬ A.Holds φ M) ∧
  (∀ L (φ ψ : A.Sentence L), ∃ θ : A.Sentence L,
    ∀ M, A.Holds θ M ↔ A.Holds φ M ∧ A.Holds ψ M)

def Satisfiable {L} (T : Set (A.Sentence L)) := ∃ M, ∀ φ ∈ T, A.Holds φ M

def Compactness := ∀ L (T : Set (A.Sentence L)),
  (∀ F : Finset (A.Sentence L), ↑F ⊆ T → A.Satisfiable (L := L) ↑F) → A.Satisfiable T

def CountableCompactness := ∀ L (T : Set (A.Sentence L)), T.Countable →
  (∀ F : Finset (A.Sentence L), ↑F ⊆ T → A.Satisfiable (L := L) ↑F) → A.Satisfiable T

def CountableModelProperty := ∀ L (φ : A.Sentence L), (∃ M, A.Holds φ M) →
  ∃ M, Countable M.Carrier ∧ A.Holds φ M

theorem Compactness.countable {A : Logic} (h : A.Compactness) : A.CountableCompactness :=
  fun L T _ => h L T

private theorem satisfiable_range {A : Logic} {L} {I : Type*} (f : I → A.Sentence L)
    (hc : (∀ F : Finset (A.Sentence L), ↑F ⊆ Set.range f → A.Satisfiable (L := L) ↑F) →
      A.Satisfiable (L := L) (Set.range f))
    (sat : ∀ F : Finset I, ∃ M, ∀ i ∈ F, A.Holds (f i) M) :
    ∃ M, ∀ i, A.Holds (f i) M := by
  classical
  suffices hs : A.Satisfiable (L := L) (Set.range f) by
    obtain ⟨M,hM⟩ := hs
    exact ⟨M,fun i => hM _ (Set.mem_range_self i)⟩
  apply hc
  intro F hF
  choose idx eq using fun i : F => hF i.property
  obtain ⟨M,hM⟩ := sat (Finset.univ.image idx)
  refine ⟨M,fun φ hφ => ?_⟩
  let i : F := ⟨φ,hφ⟩
  change A.Holds i.val M
  rw [← eq i]
  exact hM _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem Compactness.family {A : Logic} (h : A.Compactness) {L} {I : Type*}
    (f : I → A.Sentence L) (sat : ∀ F : Finset I, ∃ M, ∀ i ∈ F, A.Holds (f i) M) :
    ∃ M, ∀ i, A.Holds (f i) M := satisfiable_range f (h L _) sat

theorem CountableCompactness.family {A : Logic} (h : A.CountableCompactness) {L} {I : Type*}
    [Countable I] (f : I → A.Sentence L)
    (sat : ∀ F : Finset I, ∃ M, ∀ i ∈ F, A.Holds (f i) M) :
    ∃ M, ∀ i, A.Holds (f i) M := satisfiable_range f (h L _ (Set.countable_range f)) sat

/-- A semantic description witnessed by an actual abstract sentence. -/
def Describes {L} (P : Model L → Prop) := ∃ φ : A.Sentence L, ∀ M, A.Holds φ M ↔ P M

theorem Describes.and {A : Logic} {L} {P Q : Model L → Prop} (hp : A.Describes P)
    (hq : A.Describes Q) (hb : A.BoolClosed) : A.Describes (fun M => P M ∧ Q M) := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq⟩ := hq
  obtain ⟨r,hr⟩ := hb.2 _ p q
  exact ⟨r,fun M => (hr M).trans (and_congr (hp M) (hq M))⟩

theorem Describes.not {A : Logic} {L} {P : Model L → Prop} (hp : A.Describes P)
    (hb : A.BoolClosed) : A.Describes (fun M => ¬ P M) := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq⟩ := hb.1 _ p
  exact ⟨q,fun M => (hq M).trans (not_congr (hp M))⟩

end Logic

/-- Agreement is expressed by equality of original function values and equivalence of relations.
The graph vocabulary provides one indexing type for both families of symbols. -/
def GraphAgree {L : Language} {X : Type*} [Nonempty X] (a b : L.Structure X)
    (F : Finset (RelSymbol (GraphSymbol L))) :=
  ∀ r ∈ F, ∀ xs, (@graphWorld L X inferInstance a).rel r.2 xs ↔
    (@graphWorld L X inferInstance b).rel r.2 xs

def Supports {A : Logic} {L} (φ : A.Sentence L) (F : Finset (RelSymbol (GraphSymbol L))) :=
  ∀ (X : Type _) (hne : Nonempty X) (a b : L.Structure X), GraphAgree a b F →
    (A.Holds φ ⟨X,hne,a⟩ ↔ A.Holds φ ⟨X,hne,b⟩)

def FiniteOccurrence (A : Logic) := ∀ L (φ : A.Sentence L), ∃ F, Supports φ F

end Lindstrom.Native
