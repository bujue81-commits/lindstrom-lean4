module
public import Lindstrom.Main

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom
universe u w s
variable {A : AbstractLogic.{u,w,s}} {R : Vocabulary.{u}}

namespace World

/-- Interpret the symbols outside the designated support by empty relations. -/
noncomputable def eraseOutside (V : World R) (F : Finset (RelSymbol R)) : World R := by
  classical
  exact ⟨V.Carrier,V.inhabited,fun {n} r xs => if (⟨n,r⟩ : RelSymbol R) ∈ F then V.rel r xs else False⟩

/-- A system on the supported reducts also works on the full vocabulary
with the unsupported symbols interpreted as empty. -/
theorem potentiallyIsomorphic_eraseOutside {V U : World R} {F : Finset (RelSymbol R)}
    (h : (V.reduct (includeRel F)).PotentiallyIsomorphic (U.reduct (includeRel F))) :
    (V.eraseOutside F).PotentiallyIsomorphic (U.eraseOutside F) := by
  classical
  obtain ⟨S⟩ := h
  refine ⟨⟨S.graphs,S.inhabited,?_,S.forth,S.back⟩⟩
  intro g hg
  refine ⟨(S.partialIso g hg).equality,?_⟩
  intro n r xs ys hg'
  change (V.eraseOutside F).rel r xs ↔ (U.eraseOutside F).rel r ys
  by_cases hr : (⟨n,r⟩ : RelSymbol R) ∈ F
  · have h := (S.partialIso g hg).relation (⟨r,hr⟩ : Subvocab F n) xs ys hg'
    change V.rel r xs ↔ U.rel r ys at h
    simpa only [eraseOutside,hr,ite_true] using h
  · simp only [eraseOutside,hr,ite_false]

end World

def AbstractLogic.PotentialIsoInvariantOn (A : AbstractLogic.{u,w,s}) (R : Vocabulary.{u}) : Prop :=
  ∀ (φ : A.Sentence R) (V U : World R), V.PotentiallyIsomorphic U →
    (A.Holds φ V ↔ A.Holds φ U)

def AbstractLogic.PotentialIsoInvariant (A : AbstractLogic.{u,w,s}) : Prop :=
  ∀ R, A.PotentialIsoInvariantOn R

theorem AbstractLogic.PotentialIsoInvariant.isoInvariant (h : A.PotentialIsoInvariant) :
    A.IsoInvariant :=
  fun R φ V U e => h R φ V U (World.PotentiallyIsomorphic.of_equiv e)

/-- On a finitely supported sentence, it suffices to compare the supported
reducts by a back-and-forth system. -/
theorem holds_of_support_potentiallyIsomorphic_on (h : A.PotentialIsoInvariantOn R)
    {φ : A.Sentence R} {F : Finset (RelSymbol R)} (support : Supports A φ F)
    (V U : World R)
    (potential : (V.reduct (includeRel F)).PotentiallyIsomorphic (U.reduct (includeRel F))) :
    A.Holds φ V ↔ A.Holds φ U := by
  classical
  have erase (W : World R) : A.Holds φ W ↔ A.Holds φ (W.eraseOutside F) :=
    support W.Carrier W.inhabited W.rel (W.eraseOutside F).rel (by
      rintro ⟨n,r⟩ hr xs
      simp only [World.eraseOutside,hr,ite_true])
  exact (erase V).trans ((h φ _ _ (World.potentiallyIsomorphic_eraseOutside potential)).trans
    (erase U).symm)

theorem holds_of_support_potentiallyIsomorphic (h : A.PotentialIsoInvariant)
    {φ : A.Sentence R} {F : Finset (RelSymbol R)} (support : Supports A φ F)
    (V U : World R)
    (potential : (V.reduct (includeRel F)).PotentiallyIsomorphic (U.reduct (includeRel F))) :
    A.Holds φ V ↔ A.Holds φ U :=
  holds_of_support_potentiallyIsomorphic_on (h R) support V U potential

theorem fo_potentialIsoInvariant : FirstOrderLogic.{u,w}.PotentialIsoInvariant :=
  fun _ φ _ _ h => h.realize_sentence φ

theorem AbstractLogic.LE_FO.potentialIsoInvariant (h : A.LE_FO) : A.PotentialIsoInvariant := by
  intro R φ V U e
  obtain ⟨ψ,hψ⟩ := h R φ
  exact (hψ V).trans ((e.realize_sentence ψ).trans (hψ U).symm)

/-- Countable compactness and potential-isomorphism invariance give the
first-order upper bound given finite occurrence. -/
theorem lindstrom_of_countable_compactness_and_potentialIso
    (he : A.ExpansionInvariant) (hr : Relativization A) (hb : A.BoolClosed) (hf : A.FO_LE)
    (hs : FiniteOccurrence A) (hc : A.CountableCompactness) (hp : A.PotentialIsoInvariant) :
    A.LE_FO := by
  open Encoding in
  classical
  intro R φ
  by_contra nd
  obtain ⟨F,hF⟩ := hs R φ
  obtain ⟨W,⟨h₀,h₁,yes,no⟩,init,step⟩ := active_model hp.isoInvariant he hr hb hf hc φ nd F
  have potential := active_potentiallyIsomorphic h₀ h₁ init step
  exact no ((holds_of_support_potentiallyIsomorphic hp hF _ _ potential).1 yes)

theorem lindstrom_of_compactness_and_potentialIso
    (he : A.ExpansionInvariant) (hr : Relativization A) (hb : A.BoolClosed) (hf : A.FO_LE)
    (hc : A.Compactness) (hp : A.PotentialIsoInvariant) : A.LE_FO :=
  lindstrom_of_countable_compactness_and_potentialIso he hr hb hf
    (finiteOccurrence_of_compact hc he hb hf) hc.countable hp

/-- Move a finitely satisfiable abstract theory to its first-order image. -/
theorem compactnessOn_of_le_fo {B : AbstractLogic.{u,max u w,s}}
    (h : ∀ φ : B.Sentence R, ∃ ψ : (lang R).Sentence, ∀ W,
      B.Holds φ W ↔ Sentence.Realize W.Carrier ψ) : B.CompactnessOn R := by
  classical
  intro T finiteSat
  choose f equivalent using h
  have model : FirstOrderLogic.{u,max u w}.Satisfiable (R := R) (f '' T) := by
    apply fo_compact.{u,w}
    intro F hF
    choose pre mem eq using fun p : F => hF p.property
    have incl : (↑(Finset.univ.image pre) : Set (B.Sentence R)) ⊆ T := by
      intro φ hφ
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.1 hφ
      exact mem p
    obtain ⟨M,hM⟩ := finiteSat (Finset.univ.image pre) incl
    refine ⟨M,fun ψ hψ => ?_⟩
    let p : F := ⟨ψ,hψ⟩
    have hpre := (equivalent (pre p) M).1 (hM _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)))
    change FirstOrderLogic.Holds p.val M
    rw [← eq p]
    exact hpre
  obtain ⟨M,hM⟩ := model
  exact ⟨M,fun φ hφ => (equivalent φ M).2 (hM _ ⟨φ,hφ,rfl⟩)⟩

theorem AbstractLogic.LE_FO.compactness {B : AbstractLogic.{u,max u w,s}}
    (h : B.LE_FO) : B.Compactness :=
  fun R => compactnessOn_of_le_fo (h R)

theorem lindstrom_iff_compactness_and_potentialIso {B : AbstractLogic.{u,max u w,s}}
    (he : B.ExpansionInvariant) (hr : Relativization B) (hb : B.BoolClosed) (hf : B.FO_LE) :
    (B.Compactness ∧ B.PotentialIsoInvariant) ↔ (B.FO_LE ∧ B.LE_FO) := by
  constructor
  · rintro ⟨hc,hp⟩
    exact ⟨hf,lindstrom_of_compactness_and_potentialIso he hr hb hf hc hp⟩
  · rintro ⟨_,h⟩
    exact ⟨h.compactness,h.potentialIsoInvariant⟩

end Lindstrom
