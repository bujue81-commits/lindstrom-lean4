module
public import Lindstrom.BoundedArityLowenheimSkolem
@[expose] public section

namespace Lindstrom.BoundedArity
universe u w s
variable {m k : ℕ} {B : AbstractLogic.{u,max u w,s}}

/-- Within compact extensions, characterize the gap between full first-order
definability and k-variable definability by a single separating pair. -/
theorem strict_gap_iff (minimum : 2 ≤ m) (strict : m < k)
    (hi : B.IsoInvariant) (he : B.ExpansionInvariant) (hr : Relativization B)
    (hb : B.BoolClosed) (hf : B.VariableLE k m) (hc : B.CompactnessUpToArity m) :
    (B.LE_FO_arity m ∧ ¬ B.LE_Variable k m) ↔
      B.CountableModelPropertyUpToArity m ∧
      ∃ R, ArityBound R m ∧ ∃ (φ : B.Sentence R) (V U : World R),
        V.PebbleEquivalent k U ∧ ¬ (B.Holds φ V ↔ B.Holds φ U) := by
  have ls := lindstrom_iff_compactness_and_ls minimum strict hi he hr hb hf
  have pe := lindstrom_variable_iff_compactness_and_pebbles minimum strict he hr hb hf
  constructor
  · rintro ⟨fo,no⟩
    refine ⟨(ls.mpr fo).2,?_⟩
    by_contra fail
    apply no
    refine pe.mp ⟨hc,fun R ar φ V U eq => ?_⟩
    exact Classical.byContradiction fun h => fail ⟨R,ar,φ,V,U,eq,h⟩
  · rintro ⟨small,R,ar,φ,V,U,eq,h⟩
    exact ⟨ls.mp ⟨hc,small⟩,fun yes => h ((pe.mpr yes).2 R ar φ V U eq)⟩
end Lindstrom.BoundedArity
