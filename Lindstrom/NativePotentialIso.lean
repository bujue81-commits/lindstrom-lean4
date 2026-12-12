module
public import Lindstrom.Characterization
public import Lindstrom.NativeFiniteModels

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom.Native
universe u v w s
open scoped GraphSymbol
variable {L : Language.{u,v}} {A : Logic.{u,v,w,s}}

/-- Potential isomorphism through back-and-forth systems on the function
graphs and the original relations. -/
def Model.PotentiallyIsomorphic (M N : Model.{u,v,w} L) : Prop :=
  (graphOf M).PotentiallyIsomorphic (graphOf N)

theorem Model.PotentiallyIsomorphic.of_equiv {M N : Model.{u,v,w} L}
    (e : M.Carrier ≃[L] N.Carrier) : M.PotentiallyIsomorphic N := by
  have ge : M.Carrier ≃[lang (GraphSymbol L)] N.Carrier := GraphSymbol.equivToGraph e
  exact World.PotentiallyIsomorphic.of_equiv ge

theorem Model.PotentiallyIsomorphic.realize_sentence {M N : Model.{u,v,w} L}
    (h : M.PotentiallyIsomorphic N) (ψ : L.Sentence) :
    Sentence.Realize M.Carrier ψ ↔ Sentence.Realize N.Carrier ψ := by
  have he := World.PotentiallyIsomorphic.realize_sentence h (GraphSymbol.encodeSentence ψ)
  exact (GraphSymbol.sentence_encode ψ M.Carrier).symm.trans
    (he.trans (GraphSymbol.sentence_encode ψ N.Carrier))

theorem Model.potentiallyIsomorphic_iff_iso_of_countable {M N : Model.{u,v,w} L}
    [Countable M.Carrier] [Countable N.Carrier] :
    M.PotentiallyIsomorphic N ↔ Nonempty (M.Carrier ≃[L] N.Carrier) := by
  have h₀ : Countable (graphOf M).Carrier := inferInstanceAs (Countable M.Carrier)
  have h₁ : Countable (graphOf N).Carrier := inferInstanceAs (Countable N.Carrier)
  exact ⟨fun h => Nonempty.map GraphSymbol.equivFromGraph
      ((World.potentiallyIsomorphic_iff_iso_of_countable (U := graphOf N)).1 h),
    fun ⟨e⟩ => Model.PotentiallyIsomorphic.of_equiv e⟩

def Logic.PotentialIsoInvariant (A : Logic.{u,v,w,s}) : Prop :=
  ∀ L (φ : A.Sentence L) (M N : Model L), M.PotentiallyIsomorphic N →
    (A.Holds φ M ↔ A.Holds φ N)

theorem Logic.PotentialIsoInvariant.isoInvariant (h : A.PotentialIsoInvariant) : A.IsoInvariant :=
  fun L φ M N e => h L φ M N (Model.PotentiallyIsomorphic.of_equiv e)

theorem Logic.LE_FO.potentialIsoInvariant (h : A.LE_FO) : A.PotentialIsoInvariant := by
  intro L φ M N hMN
  obtain ⟨ψ,hψ⟩ := h L φ
  exact (hψ M).trans ((hMN.realize_sentence ψ).trans (hψ N).symm)

/-- Interpret unused functions by the given element and unused relations
as empty. This keeps the result a genuine native structure. -/
noncomputable def Model.eraseOutside (M : Model.{u,v,w} L) (F : Finset (RelSymbol (GraphSymbol L)))
    (a : M.Carrier) : Model L :=
  haveI : ∀ p : Prop, Decidable p := Classical.propDecidable
  ⟨M.Carrier,M.nonempty,{
    funMap := fun {n} f xs => if (⟨n+1,.graph f⟩ : RelSymbol (GraphSymbol L)) ∈ F then
      M.structureOn.funMap f xs else a
    RelMap := fun {n} r xs => if (⟨n,.relation r⟩ : RelSymbol (GraphSymbol L)) ∈ F then
      M.structureOn.RelMap r xs else False }⟩

private theorem eraseOutside_rel (M : Model.{u,v,w} L) (F : Finset (RelSymbol (GraphSymbol L)))
    (a : M.Carrier) {n : ℕ} (t : L.Relations n) (xs : Fin n → M.Carrier) :
    haveI : ∀ p : Prop, Decidable p := Classical.propDecidable
    (M.eraseOutside F a).structureOn.RelMap t xs =
      (if (⟨n,.relation t⟩ : RelSymbol (GraphSymbol L)) ∈ F then M.structureOn.RelMap t xs else False) :=
  rfl

private theorem eraseOutside_fun (M : Model.{u,v,w} L) (F : Finset (RelSymbol (GraphSymbol L)))
    (a : M.Carrier) {n : ℕ} (t : L.Functions n) (xs : Fin n → M.Carrier) :
    haveI : ∀ p : Prop, Decidable p := Classical.propDecidable
    (M.eraseOutside F a).structureOn.funMap t xs =
      (if (⟨n+1,.graph t⟩ : RelSymbol (GraphSymbol L)) ∈ F then M.structureOn.funMap t xs else a) :=
  rfl

theorem Model.eraseOutside_agrees (M : Model.{u,v,w} L)
    (F : Finset (RelSymbol (GraphSymbol L))) (a : M.Carrier) :
    GraphAgree M.structureOn (M.eraseOutside F a).structureOn F := by
  classical
  rintro ⟨n,r⟩ hr xs
  change Fin n → M.Carrier at xs
  cases r with
  | relation r =>
    change M.structureOn.RelMap r xs ↔ (M.eraseOutside F a).structureOn.RelMap r xs
    simp only [eraseOutside_rel,hr,ite_true]
  | graph f =>
    change (xs 0 = M.structureOn.funMap f (fun j => xs j.succ)) ↔
      (xs 0 = (M.eraseOutside F a).structureOn.funMap f (fun j => xs j.succ))
    simp only [eraseOutside_fun,hr,ite_true]

/-- Extend a back-and-forth system to all native symbols by keeping one
matched pair in its graphs. The matched elements interpret omitted functions. -/
theorem Model.potentiallyIsomorphic_eraseOutside {M N : Model.{u,v,w} L}
    {F : Finset (RelSymbol (GraphSymbol L))}
    (h : ((graphOf M).reduct (includeRel F)).PotentiallyIsomorphic
      ((graphOf N).reduct (includeRel F))) :
    ∃ (a : M.Carrier) (b : N.Carrier), (M.eraseOutside F a).PotentiallyIsomorphic (N.eraseOutside F b) := by
  classical
  obtain ⟨S⟩ := h
  obtain ⟨g,hg⟩ := S.inhabited
  let a := Classical.choice M.nonempty
  obtain ⟨q,hq,_,b,hab⟩ := S.forth g hg a
  change N.Carrier at b
  let G : Set (M.Carrier → N.Carrier → Prop) := {r | r ∈ S.graphs ∧ r a b}
  refine ⟨a,b,⟨⟨G,⟨q,hq,hab⟩,?_,?_,?_⟩⟩⟩
  · rintro r ⟨hr,hm⟩
    have old := S.partialIso r hr
    refine ⟨old.equality,?_⟩
    intro n t xs ys matchTuples
    change Fin n → M.Carrier at xs
    change Fin n → N.Carrier at ys
    cases t with
    | relation t =>
      change (M.eraseOutside F a).structureOn.RelMap t xs ↔
        (N.eraseOutside F b).structureOn.RelMap t ys
      by_cases ht : (⟨n,.relation t⟩ : RelSymbol (GraphSymbol L)) ∈ F
      · have keep := old.relation (⟨.relation t,ht⟩ : Subvocab F n) xs ys matchTuples
        change M.structureOn.RelMap t xs ↔ N.structureOn.RelMap t ys at keep
        simpa only [eraseOutside_rel,ht,ite_true] using keep
      · simp only [eraseOutside_rel,ht,ite_false]
    | @graph n t =>
      change (xs 0 = (M.eraseOutside F a).structureOn.funMap t (fun j => xs j.succ)) ↔
        (ys 0 = (N.eraseOutside F b).structureOn.funMap t (fun j => ys j.succ))
      by_cases ht : (⟨n+1,.graph t⟩ : RelSymbol (GraphSymbol L)) ∈ F
      · have keep := old.relation (⟨.graph t,ht⟩ : Subvocab F (n+1)) xs ys matchTuples
        change (xs 0 = M.structureOn.funMap t (fun j => xs j.succ)) ↔
          (ys 0 = N.structureOn.funMap t (fun j => ys j.succ)) at keep
        simpa only [eraseOutside_fun,ht,ite_true] using keep
      · simp only [eraseOutside_fun,ht,ite_false]
        exact old.equality (matchTuples 0) hm
  · rintro r ⟨hr,hm⟩ x
    obtain ⟨t,ht,inc,pair⟩ := S.forth r hr x
    exact ⟨t,⟨ht,inc a b hm⟩,inc,pair⟩
  · rintro r ⟨hr,hm⟩ y
    obtain ⟨t,ht,inc,pair⟩ := S.back r hr y
    exact ⟨t,⟨ht,inc a b hm⟩,inc,pair⟩

theorem holds_of_support_potentiallyIsomorphic (h : A.PotentialIsoInvariant)
    {φ : A.Sentence L} {F : Finset (RelSymbol (GraphSymbol L))} (support : Supports φ F)
    (M N : Model L)
    (potential : ((graphOf M).reduct (includeRel F)).PotentiallyIsomorphic
      ((graphOf N).reduct (includeRel F))) : A.Holds φ M ↔ A.Holds φ N := by
  obtain ⟨a,b,hp⟩ := Model.potentiallyIsomorphic_eraseOutside potential
  have hM := support M.Carrier M.nonempty M.structureOn (M.eraseOutside F a).structureOn
    (M.eraseOutside_agrees F a)
  have hN := support N.Carrier N.nonempty N.structureOn (N.eraseOutside F b).structureOn
    (N.eraseOutside_agrees F b)
  exact hM.trans ((h L φ _ _ hp).trans hN.symm)

/-- Native upper bound by potential-isomorphism invariance, with countable
compactness and explicit finite support. -/
theorem lindstrom_of_countable_compactness_and_potentialIso
    (he : A.ExpansionInvariant) (hr : Relativization A) (hb : A.BoolClosed) (hf : A.FO_LE)
    (hs : FiniteOccurrence A) (hc : A.CountableCompactness) (hp : A.PotentialIsoInvariant) :
    A.LE_FO := by
  classical
  intro L φ
  by_contra nd
  obtain ⟨F,hF⟩ := hs L φ
  obtain ⟨ψ,relative⟩ := hr L φ
  obtain ⟨E₀,hE₀⟩ := hs (Marked L) ψ
  let E := E₀ ∪ F.image markSymbol
  have incl : ∀ r ∈ F, markSymbol r ∈ E := fun r h => Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  obtain ⟨M,⟨⟨h₀,h₁,c₀,c₁⟩,yes,no⟩,ini,step⟩ :=
    active_model hp.isoInvariant he hb hf hc relative nd E F
  have backAndForth := Encoding.active_potentiallyIsomorphic h₀ h₁ ini step
  obtain ⟨l⟩ := graph_side_iso M false h₀ E c₀ F incl
  obtain ⟨r⟩ := graph_side_iso M true h₁ E c₁ F incl
  have transfer (s : Bool) := repairedSide_holds_iff relative hE₀
    (show E₀ ⊆ E from fun _ h => Finset.mem_union_left _ h) (side M s)
  have compare := holds_of_support_potentiallyIsomorphic hp hF _ _ (backAndForth.comap l r)
  exact no ((transfer true h₁ c₁).2 (compare.1 ((transfer false h₀ c₀).1 yes)))

theorem lindstrom_of_compactness_and_potentialIso
    (he : A.ExpansionInvariant) (hr : Relativization A) (hb : A.BoolClosed) (hf : A.FO_LE)
    (hc : A.Compactness) (hp : A.PotentialIsoInvariant) : A.LE_FO :=
  lindstrom_of_countable_compactness_and_potentialIso he hr hb hf
    (finiteOccurrence_of_compact hc he hb hf) hc.countable hp

/-- Two-way native characterization in the carrier universe of the FO instance. -/
theorem lindstrom_iff_compactness_and_potentialIso {B : Logic.{u,v,max u v w,s}}
    (he : B.ExpansionInvariant) (hr : Relativization B) (hb : B.BoolClosed) (hf : B.FO_LE) :
    (B.Compactness ∧ B.PotentialIsoInvariant) ↔ (B.FO_LE ∧ B.LE_FO) := by
  constructor
  · rintro ⟨hc,hp⟩
    exact ⟨hf,lindstrom_of_compactness_and_potentialIso he hr hb hf hc hp⟩
  · rintro ⟨_,h⟩
    exact ⟨(properties_of_le_fo.{u,v,w,s} h).1,h.potentialIsoInvariant⟩

end Lindstrom.Native
