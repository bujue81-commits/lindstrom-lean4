module
public import Lindstrom.MonadicMain
public import Lindstrom.MonadicPotentialIso
public import Lindstrom.OneVariable

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom.Monadic
universe u w s
variable {R : Vocabulary.{u}} {F : Finset (RelSymbol R)} {A : AbstractLogic.{u,w,s}}

/-- With semantic finite support, countable compactness and potential
isomorphism invariance suffice for first-order expressibility. -/
theorem sentence_of_countable_compactness_and_potentialIso
    (he : A.ExpansionInvariant) (hr : Relativization A) (hb : A.BoolClosed)
    (hf : A.VariableLE 2 1) (hc : A.CountableCompactnessOn (Code R F))
    (hp : A.PotentialIsoInvariantOn R) (arity : ArityBound R 1)
    (φ : A.Sentence R) (support : Supports A φ F) :
    ∃ ψ : (lang R).Sentence, ∀ W, A.Holds φ W ↔ Sentence.Realize W.Carrier ψ := by
  classical
  by_contra nd
  have hi (V U : World R) (e : V.Carrier ≃[lang R] U.Carrier) :
      A.Holds φ V ↔ A.Holds φ U := hp φ V U (World.PotentiallyIsomorphic.of_equiv e)
  obtain ⟨f,equiv,finiteSat⟩ := encoding_theory he hr hb hf arity φ hi nd (F := F)
  obtain ⟨W,model⟩ := hc.family f finiteSat
  have holds i := (equiv i W).1 (model i)
  obtain ⟨h₀,h₁,yes,no⟩ := holds none
  have potential := sides_potentiallyIsomorphic (fun s => holds (some (.inr s))) arity
    (fun r => holds (some (.inl r))) h₀ h₁
  exact no ((holds_of_support_potentiallyIsomorphic_on hp support _ _ potential).1 yes)

/-- Potential isomorphism replaces the countable-theory model property.
The vocabulary may have arbitrarily many nullary and unary symbols. -/
theorem lindstrom_of_compactness_and_potentialIso (he : A.ExpansionInvariant)
    (hr : Relativization A) (hb : A.BoolClosed) (hf : A.VariableLE 2 1)
    (hc : A.CompactnessUpToArity 1) (hp : A.PotentialIsoInvariantUpToArity 1) :
    A.LE_FO_arity 1 := by
  intro R arity φ
  obtain ⟨F,support⟩ := finiteSupport_of_compact_variableLE (hc _ arity.copies) he hb hf arity (by decide) φ
  exact sentence_of_countable_compactness_and_potentialIso he hr hb hf
    (hc _ (aux_bound arity)).countable (hp R arity) arity φ support

theorem lindstrom_iff_compactness_and_potentialIso {B : AbstractLogic.{u,max u w,s}}
    (he : B.ExpansionInvariant) (hr : Relativization B) (hb : B.BoolClosed) (hf : B.VariableLE 2 1) :
    (B.CompactnessUpToArity 1 ∧ B.PotentialIsoInvariantUpToArity 1) ↔ B.LE_FO_arity 1 := by
  constructor
  · rintro ⟨hc,hp⟩
    exact lindstrom_of_compactness_and_potentialIso he hr hb hf hc hp
  · intro h
    refine ⟨fun R arity => compactnessOn_of_le_fo (h R arity),fun R arity φ V U win => ?_⟩
    obtain ⟨ψ,hψ⟩ := h R arity φ
    exact (hψ V).trans ((win.realize_sentence ψ).trans (hψ U).symm)

/-- The finite-variable Lindström characterization starts at two variables
when proved through the monadic potential-isomorphism encoding. -/
theorem lindstrom_variable_of_compactness_and_pebbles {k : ℕ} (enough : 2 ≤ k)
    (he : A.ExpansionInvariant) (hr : Relativization A) (hb : A.BoolClosed)
    (hf : A.VariableLE k 1) (hc : A.CompactnessUpToArity 1)
    (hp : A.PebbleInvariantUpToArity k 1) : A.LE_Variable k 1 := by
  intro R arity φ
  have inv : A.PotentialIsoInvariantUpToArity 1 :=
    fun R arity φ V U h => hp R arity φ V U (h.pebbleEquivalent k)
  obtain ⟨ψ,hψ⟩ := lindstrom_of_compactness_and_potentialIso he hr hb (hf.of_le enough) hc inv R arity φ
  obtain ⟨p,hp'⟩ := fo_definable_by_pebbles ψ (fun V U h =>
    (hψ V).symm.trans ((hp R arity φ V U h).trans (hψ U)))
  exact ⟨p,fun W => (hψ W).trans (hp' W)⟩

theorem lindstrom_variable_iff_compactness_and_pebbles {B : AbstractLogic.{u,max u w,s}}
    {k : ℕ} (enough : 2 ≤ k) (he : B.ExpansionInvariant) (hr : Relativization B)
    (hb : B.BoolClosed) (hf : B.VariableLE k 1) :
    (B.CompactnessUpToArity 1 ∧ B.PebbleInvariantUpToArity k 1) ↔ B.LE_Variable k 1 := by
  constructor
  · rintro ⟨hc,hp⟩
    exact lindstrom_variable_of_compactness_and_pebbles enough he hr hb hf hc hp
  · intro h
    refine ⟨fun R arity => compactnessOn_of_le_fo (fun φ => ?_),h.pebbleInvariant⟩
    obtain ⟨p,hp⟩ := h R arity φ
    exact ⟨p.toFirstOrder,hp⟩

/-- In monadic vocabularies the finite-variable characterization applies to
every positive number of variables. One variable uses diagonal agreement. -/
theorem lindstrom_variable_iff_compactness_and_pebbles_of_pos {B : AbstractLogic.{u,max u w,s}}
    {k : ℕ} (positive : 0 < k) (he : B.ExpansionInvariant) (hr : Relativization B)
    (hb : B.BoolClosed) (hf : B.VariableLE k 1) :
    (B.CompactnessUpToArity 1 ∧ B.PebbleInvariantUpToArity k 1) ↔ B.LE_Variable k 1 := by
  by_cases one : k = 1
  · subst k
    exact OneVariable.lindstrom_iff_compactness_and_pebbles he hb hf
  · exact lindstrom_variable_iff_compactness_and_pebbles (by omega) he hr hb hf

end Lindstrom.Monadic
