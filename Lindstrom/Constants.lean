module
public import Lindstrom.Relationalization

@[expose] public section
open FirstOrder FirstOrder.Language
open scoped FirstOrder
namespace Lindstrom
universe u w s t

/-- Sentences with a finite tuple of named individual parameters. -/
structure ParameterLogic where
  Expr : Vocabulary.{u} → ℕ → Type t
  Holds : {R : Vocabulary.{u}} → {k : ℕ} → Expr R k → (W : World.{u,w} R) → (Fin k → W.Carrier) → Prop

namespace ParameterLogic
variable (H : ParameterLogic.{u,w,t})

def Expansion := ∀ R S (f : ∀ n, R n → S n), (∀ n, Function.Injective (f n)) →
  ∀ k (φ : H.Expr R k), ∃ ψ : H.Expr S k, ∀ W xs, H.Holds ψ W xs ↔ H.Holds φ (W.reduct f) xs

def Conjunction := ∀ R k (φ ψ : H.Expr R k), ∃ θ : H.Expr R k,
  ∀ W xs, H.Holds θ W xs ↔ H.Holds φ W xs ∧ H.Holds ψ W xs

def ContainsFO := ∀ R k (φ : (lang R).Formula (Fin k)), ∃ ψ : H.Expr R k,
  ∀ W xs, H.Holds ψ W xs ↔ φ.Realize xs

/-- Existentially close all named individuals in one finite tuple. -/
def ExistentialClosure (A : AbstractLogic.{u,w,s}) := ∀ R k (φ : H.Expr R k),
  ∃ ψ : A.Sentence R, ∀ W, A.Holds ψ W ↔ ∃ xs, H.Holds φ W xs

def firstOrder : ParameterLogic.{u,w,u} where
  Expr R k := (lang R).Formula (Fin k)
  Holds φ W xs := φ.Realize (M := W.Carrier) xs

theorem fo_expands : firstOrder.Expansion := by
  intro R S f _ k φ
  refine ⟨(relHom f).onFormula φ,fun W xs => ?_⟩
  let _ : (lang R).Structure W.Carrier := (W.reduct f).structureOn
  let _ : (relHom f).IsExpansionOn W.Carrier := { map_onRelation := fun _ _ => rfl }
  exact (relHom f).realize_onFormula (M := W.Carrier) φ

theorem fo_conjoins : firstOrder.Conjunction := fun R k φ ψ =>
  ⟨@Min.min ((lang R).Formula (Fin k)) inferInstance φ ψ,fun _ _ => Formula.realize_inf⟩

theorem fo_contains : firstOrder.ContainsFO := fun _ _ φ => ⟨φ,fun _ _ => Iff.rfl⟩

theorem fo_closes : firstOrder.ExistentialClosure FirstOrderLogic := by
  intro R k φ
  let ψ : (lang R).Formula (Empty ⊕ Fin k) := Formula.relabel Sum.inr φ
  refine ⟨ψ.iExs (Fin k),fun W => ?_⟩
  change (ψ.iExs (Fin k)).Realize (default : Empty → W.Carrier) ↔ _
  rw [Formula.realize_iExs]
  exact exists_congr fun xs => (Formula.realize_relabel (φ := (φ : (lang R).Formula (Fin k))) ..)

abbrev Named (R : Vocabulary) (k : ℕ) := (lang R)[[Fin k]]
def baseWorld (R : Vocabulary) (k : ℕ) (M : Type*) [Nonempty M] [(Named R k).Structure M] : World R :=
  ⟨M,inferInstance,fun {_} r => Structure.RelMap (L := Named R k) (.inl r)⟩

def names (R : Vocabulary) (k : ℕ) (M : Type*) [(Named R k).Structure M] (i : Fin k) : M :=
  Structure.funMap (L := Named R k) ((lang R).con i) Fin.elim0

/-- Finite individual constants in an independent parameter syntax. The conclusion uses
the original Mathlib language with those constants. -/
theorem lindstrom_with_constants {A : AbstractLogic.{u,w,s}}
    (hi : A.IsoInvariant) (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.FO_LE) (hc : A.Compactness) (ls : A.CountableModelProperty)
    (expand : H.Expansion) (conj : H.Conjunction) (contains : H.ContainsFO)
    (close : H.ExistentialClosure A) (R : Vocabulary.{u}) (k : ℕ) (φ : H.Expr R k) :
    ∃ ψ : (Named R k).Sentence, ∀ (M : Type w) [Nonempty M] [(Named R k).Structure M],
      H.Holds φ (baseWorld R k M) (names R k M) ↔ Sentence.Realize M ψ := by
  let S := GraphSymbol (Named R k)
  let f (n) (r : R n) : S n := .relation (.inl r)
  obtain ⟨p,hp⟩ := expand R S f (fun n _ _ h => by cases h; rfl) k φ
  let mark (i : Fin k) : (lang S).Formula (Fin k) :=
    Relations.formula (L := lang S) (.graph ((lang R).con i)) (fun _ => .var i)
  obtain ⟨m,hm⟩ := contains S k (Formula.iInf mark)
  obtain ⟨both,hboth⟩ := conj S k p m
  obtain ⟨sentence,hclose⟩ := close S k both
  obtain ⟨ψ,hψ⟩ := GraphSymbol.lindstrom_on_graphs hi he hr hb hf hc ls sentence
  refine ⟨ψ,fun M _ _ => ?_⟩
  let W := graphWorld (Named R k) M
  let _ : (lang S).Structure W.Carrier := W.structureOn
  have marked (xs : Fin k → M) : H.Holds m W xs ↔ xs = names R k M := by
    apply (hm W xs).trans
    rw [Formula.realize_iInf,funext_iff]
    apply forall_congr'
    intro i
    change xs i = Structure.funMap (L := Named R k) ((lang R).con i) (fun _ => xs i) ↔ _
    rw [Subsingleton.elim (fun _ : Fin 0 => xs i) Fin.elim0]
    rfl
  apply Iff.trans _ (hψ M)
  rw [hclose]
  constructor
  · intro h
    exact ⟨names R k M,(hboth W _).2 ⟨(hp W _).2 h,(marked _).2 rfl⟩⟩
  · rintro ⟨xs,h⟩
    obtain ⟨ha,hm⟩ := (hboth W xs).1 h
    obtain rfl := (marked xs).1 hm
    exact (hp W _).1 ha

end ParameterLogic
end Lindstrom
