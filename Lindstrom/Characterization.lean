module
public import Lindstrom.NativeFirstOrder

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom.Native
universe u v w s t

namespace Logic
variable {A : Logic.{u,v,w,s}} {B : Logic.{u,v,w,t}}

/-- Every sentence of the first logic has an equivalent sentence of the second. -/
def AtMost (A : Logic.{u,v,w,s}) (B : Logic.{u,v,w,t}) :=
  ∀ L (φ : A.Sentence L), ∃ ψ : B.Sentence L, ∀ M, A.Holds φ M ↔ B.Holds ψ M

/-- The translation need not be injective. Select one preimage for each sentence
in a finite subtheory of the image. -/
theorem AtMost.compactness (h : A.AtMost B) (hc : B.Compactness) : A.Compactness := by
  classical
  intro L T finiteSat
  choose f equivalent using h L
  have hs : B.Satisfiable (L := L) (f '' T) := by
    apply hc
    intro F hF
    choose pre mem eq using fun p : F => hF p.property
    have incl : (↑(Finset.univ.image pre) : Set (A.Sentence L)) ⊆ T := by
      intro φ hφ
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.1 hφ
      exact mem p
    obtain ⟨M,hM⟩ := finiteSat (Finset.univ.image pre) incl
    refine ⟨M,fun ψ hψ => ?_⟩
    let p : F := ⟨ψ,hψ⟩
    have h := (equivalent (pre p) M).1 (hM _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)))
    change B.Holds p.val M
    rw [← eq p]
    exact h
  obtain ⟨M,hM⟩ := hs
  exact ⟨M,fun φ hφ => (equivalent φ M).2 (hM _ ⟨φ,hφ,rfl⟩)⟩

theorem AtMost.countableModelProperty (h : A.AtMost B) (hs : B.CountableModelProperty) :
    A.CountableModelProperty := by
  intro L φ hφ
  obtain ⟨ψ,equiv⟩ := h L φ
  obtain ⟨M,count,hM⟩ := hs L ψ (hφ.imp fun M => (equiv M).1)
  exact ⟨M,count,(equiv M).2 hM⟩

theorem AtMost.finiteOccurrence (h : A.AtMost B) (hs : FiniteOccurrence B) :
    FiniteOccurrence A := by
  intro L φ
  obtain ⟨ψ,equiv⟩ := h L φ
  obtain ⟨F,support⟩ := hs L ψ
  exact ⟨F,fun X ne a b agree =>
    (equiv ⟨X,ne,a⟩).trans ((support X ne a b agree).trans (equiv ⟨X,ne,b⟩).symm)⟩

def ElementarilyInvariant (A : Logic.{u,v,w,s}) := ∀ L (φ : A.Sentence L) (M N : Model L),
  M.Carrier ≅[L] N.Carrier → (A.Holds φ M ↔ A.Holds φ N)

theorem LE_FO.elementarilyInvariant (h : A.LE_FO) : A.ElementarilyInvariant := by
  intro L φ M N equivalent
  obtain ⟨ψ,hψ⟩ := h L φ
  exact (hψ M).trans ((elementarilyEquivalent_iff.1 equivalent ψ).trans (hψ N).symm)

end Logic

/-- The converse transfers first-order witnesses along modelwise equivalence. -/
theorem properties_of_le_fo {A : Logic.{u,v,max u v w,s}} (h : A.LE_FO) :
    A.Compactness ∧ A.CountableModelProperty ∧ FiniteOccurrence A := by
  let trans : A.AtMost firstOrder.{u,v,max u v w} := h
  exact ⟨trans.compactness fo_compact.{u,v,w},
    trans.countableModelProperty fo_countable.{u,v,w},
    trans.finiteOccurrence fo_finite_occurrence.{u,v,w}⟩

theorem lindstrom_iff_compactness {A : Logic.{u,v,max u v w,s}}
    (hi : A.IsoInvariant) (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.FO_LE) :
    (A.Compactness ∧ A.CountableModelProperty) ↔ (A.FO_LE ∧ A.LE_FO) := by
  constructor
  · rintro ⟨hc,ls⟩
    exact ⟨hf,lindstrom_first_theorem hi he hr hb hf hc ls⟩
  · rintro ⟨_,h⟩
    obtain ⟨hc,hs,_⟩ := properties_of_le_fo.{u,v,w,s} h
    exact ⟨hc,hs⟩

theorem lindstrom_iff_countable_compactness {A : Logic.{u,v,max u v w,s}}
    (hi : A.IsoInvariant) (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.FO_LE) :
    (FiniteOccurrence A ∧ A.CountableCompactness ∧ A.CountableModelProperty) ↔
      (A.FO_LE ∧ A.LE_FO) := by
  constructor
  · rintro ⟨hs,hc,ls⟩
    exact ⟨hf,lindstrom_of_countable_compactness hi he hr hb hf hs hc ls⟩
  · rintro ⟨_,h⟩
    obtain ⟨hc,ls,hs⟩ := properties_of_le_fo.{u,v,w,s} h
    exact ⟨hs,hc.countable,ls⟩

theorem not_compact_or_not_countableModelProperty {A : Logic.{u,v,w,s}}
    (hi : A.IsoInvariant) (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.FO_LE) (strict : ¬ A.LE_FO) :
    ¬ A.Compactness ∨ ¬ A.CountableModelProperty := by
  classical
  by_contra! h
  exact strict (lindstrom_first_theorem hi he hr hb hf h.1 h.2)

end Lindstrom.Native

