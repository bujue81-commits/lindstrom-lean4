module
public import Lindstrom.ProjectiveFiniteness

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom
universe u w s
variable {R T : Vocabulary.{u}} {A : AbstractLogic.{u,w,s}}

abbrev Joint (R T : Vocabulary.{u}) : Vocabulary.{u} := fun n => R n ⊕ T n

def leftSymbols (R T : Vocabulary.{u}) : ∀ n, R n → Joint R T n := fun _ => Sum.inl
def rightSymbols (R T : Vocabulary.{u}) : ∀ n, T n → Joint R T n := fun _ => Sum.inr

def FiniteValid (T : Vocabulary.{u}) (ψ : (lang T).Sentence) : Prop :=
  ∀ W : World.{u,w} T, Finite W.Carrier → Sentence.Realize W.Carrier ψ

def guardedInput (p : R 1) (ψ : (lang T).Sentence) : (lang (Joint R T)).Sentence :=
  guard (Sum.inl p) ((relHom (rightSymbols R T)).onSentence ψ)

/-- Interpret the input vocabulary on the unary projection of a joint model. -/
def projected (W : World (Joint R T)) (p : R 1)
    (h : Nonempty (domainOf W (Sum.inl p))) : World T :=
  (World.pack _ (domainOf W (Sum.inl p))).reduct (rightSymbols R T)

theorem realize_guardedInput (W : World (Joint R T)) (p : R 1)
    (h : Nonempty (domainOf W (Sum.inl p))) (ψ : (lang T).Sentence) :
    Sentence.Realize W.Carrier (guardedInput p ψ) ↔
      Sentence.Realize (projected W p h).Carrier ψ := by
  let := h
  let D := domainOf W (Sum.inl p)
  have hg := realize_guard W (Sum.inl p) ((relHom (rightSymbols R T)).onSentence ψ)
    (default : Empty → D) (default : Fin 0 → D)
  rw [Subsingleton.elim (Subtype.val ∘ (default : Empty → D)) default,
    Subsingleton.elim (Subtype.val ∘ (default : Fin 0 → D)) default] at hg
  exact hg.trans ((World.realize_pack (Joint R T) D _).symm.trans
    (realize_reduct (rightSymbols R T) ψ (World.pack (Joint R T) D)))

/-- Expand a model with a prescribed input structure on the unary projection. -/
def insertInput (V : World R) (p : R 1) (U : World T)
    (e : U.Carrier ≃ domainOf V p) : World (Joint R T) where
  Carrier := V.Carrier
  inhabited := V.inhabited
  rel := fun {_} r xs => match r with
    | .inl r => V.rel r xs
    | .inr r => ∃ ys : Fin _ → domainOf V p, Subtype.val ∘ ys = xs ∧ U.rel r (e.symm ∘ ys)

def insertInputIso (V : World R) (p : R 1) (U : World T)
    (e : U.Carrier ≃ domainOf V p) :
    U.Carrier ≃[lang T] (projected (insertInput V p U e) p (e.nonempty_congr.mp inferInstance)).Carrier where
  toEquiv := e
  map_fun' f := nomatch f
  map_rel' r xs := by
    change (∃ ys : Fin _ → domainOf V p, Subtype.val ∘ ys = Subtype.val ∘ e ∘ xs ∧
      U.rel r (e.symm ∘ ys)) ↔ U.rel r xs
    constructor
    · rintro ⟨ys,heq,hr⟩
      have htuple : ys = e ∘ xs := funext fun i => Subtype.ext (congrFun heq i)
      simpa only [htuple,Function.comp_def,Equiv.symm_apply_apply] using hr
    · intro hr
      exact ⟨e ∘ xs,rfl,by simpa only [Function.comp_def,Equiv.symm_apply_apply] using hr⟩

/-- A single sentence with exact finite projections reduces finite validity
to validity of an implication with a fixed antecedent. -/
theorem finiteValid_iff_guarded_consequence
    {p : R 1} {χ : A.Sentence R} (hχ : ProjectivelyDefinesFiniteness p χ)
    (ψ : (lang T).Sentence) :
    FiniteValid.{u,w} T ψ ↔
    ∀ W : World (Joint R T), A.Holds χ (W.reduct (leftSymbols R T)) →
      Sentence.Realize W.Carrier (guardedInput p ψ) := by
  constructor
  · intro h W hw
    obtain ⟨hne,hfin⟩ := hχ.1 (W.reduct (leftSymbols R T)) hw
    exact (realize_guardedInput W p hne ψ).2 (h (projected W p hne) hfin)
  · intro h U hU
    let := Fintype.ofFinite U.Carrier
    have hn : 0 < Fintype.card U.Carrier := Fintype.card_pos
    let n := Fintype.card U.Carrier - 1
    obtain ⟨V,hV,⟨f⟩⟩ := hχ.2 n
    let e := ((Fintype.equivFin U.Carrier).trans (finCongr (show Fintype.card U.Carrier = n+1 by
      dsimp [n]; omega))).trans f
    have hv : A.Holds χ ((insertInput V p U e).reduct (leftSymbols R T)) := hV
    have hs := (realize_guardedInput (insertInput V p U e) p
      (e.nonempty_congr.mp inferInstance) ψ).1 (h _ hv)
    exact (StrongHomClass.realize_sentence (insertInputIso V p U e) ψ).2 hs

end Lindstrom
