module
public import Lindstrom.Characterization

@[expose] public section
open FirstOrder FirstOrder.Language Cardinal

namespace Lindstrom.Native
universe u v w s t

namespace Logic

/-- The theory may be countable inside an uncountable vocabulary. -/
def CountableTheoryModelProperty (A : Logic.{u,v,w,s}) :=
  ∀ L (T : Set (A.Sentence L)), T.Countable → A.Satisfiable T →
    ∃ M, Countable M.Carrier ∧ ∀ φ ∈ T, A.Holds φ M

theorem AtMost.countableTheoryModelProperty {A : Logic.{u,v,w,s}} {B : Logic.{u,v,w,t}}
    (h : A.AtMost B) (ls : B.CountableTheoryModelProperty) : A.CountableTheoryModelProperty := by
  classical
  intro L T count ⟨M,hM⟩
  choose f equiv using h L
  have sat : B.Satisfiable (L := L) (f '' T) := by
    refine ⟨M,?_⟩
    rintro _ ⟨φ,hφ,rfl⟩
    exact (equiv φ M).1 (hM φ hφ)
  obtain ⟨N,hN,models⟩ := ls L (f '' T) (count.image f) sat
  exact ⟨N,hN,fun φ hφ => (equiv φ N).2 (models _ ⟨φ,hφ,rfl⟩)⟩

theorem CountableTheoryModelProperty.sentence {A : Logic} (ls : A.CountableTheoryModelProperty) :
    A.CountableModelProperty := by
  intro L φ ⟨M,hM⟩
  have sat : A.Satisfiable (L := L) {φ} := by
    refine ⟨M,?_⟩
    intro ψ hψ
    rw [Set.mem_singleton_iff.1 hψ]
    exact hM
  obtain ⟨N,count,hN⟩ := ls L {φ} (Set.countable_singleton φ) sat
  exact ⟨N,count,hN φ (Set.mem_singleton φ)⟩

theorem CountableTheoryModelProperty.of_finitely_satisfiable {A : Logic}
    (ls : A.CountableTheoryModelProperty) (hc : A.CountableCompactness) {L}
    (T : Set (A.Sentence L)) (count : T.Countable)
    (finiteSat : ∀ F : Finset (A.Sentence L), ↑F ⊆ T → A.Satisfiable (L := L) ↑F) :
    ∃ M, Countable M.Carrier ∧ ∀ φ ∈ T, A.Holds φ M :=
  ls L T count (hc L T count finiteSat)

end Logic

theorem fo_countable_theory : firstOrder.{u,v,max u v w}.CountableTheoryModelProperty := by
  intro L T count ⟨M,hM⟩
  obtain ⟨N,c,equiv⟩ := fo_countable_agreement.{u,v,w} M T count
  exact ⟨N,c,fun φ hφ => (equiv φ hφ).1 (hM φ hφ)⟩

/-- Entry point using Mathlib's bundled models and native satisfiability predicate. -/
theorem fo_theory_countable_model {L : Language.{u,v}} (T : L.Theory)
    (count : T.Countable) (sat : T.IsSatisfiable) :
    ∃ M : Theory.ModelType.{u,v,max u v} T, Countable M := by
  obtain ⟨M⟩ := sat
  let V : Model.{u,v,max u v} L := ⟨M.Carrier,M.nonempty',M.struc⟩
  have satV : firstOrder.Satisfiable (L := L) T := by
    refine ⟨V,?_⟩
    let _ : L.Structure M.Carrier := M.struc
    exact (Theory.model_iff (M := M.Carrier) T).1 M.is_model
  obtain ⟨N,c,hN⟩ := fo_countable_theory.{u,v,0} L T count satV
  let _ : Theory.Model N.Carrier T := (Theory.model_iff T).2 hN
  exact ⟨Theory.ModelType.of T N.Carrier,c⟩

theorem fo_finitely_satisfiable_countable_model {L : Language.{u,v}} (T : L.Theory)
    (count : T.Countable) (finiteSat : T.IsFinitelySatisfiable) :
    ∃ M : Theory.ModelType.{u,v,max u v} T, Countable M :=
  fo_theory_countable_model T count (Theory.isSatisfiable_iff_isFinitelySatisfiable.2 finiteSat)

theorem countable_theory_of_le_fo {A : Logic.{u,v,max u v w,s}} (h : A.LE_FO) :
    A.CountableTheoryModelProperty :=
  Logic.AtMost.countableTheoryModelProperty (B := firstOrder.{u,v,max u v w})
    h fo_countable_theory.{u,v,w}

/-- Under the A hypotheses a sentence-level property already suffices to get
countable models of satisfiable countable theories. -/
theorem lindstrom_countable_theory_iff_sentence {A : Logic.{u,v,max u v w,s}}
    (hi : A.IsoInvariant) (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.FO_LE) (hs : FiniteOccurrence A) (hc : A.CountableCompactness) :
    A.CountableTheoryModelProperty ↔ A.CountableModelProperty :=
  ⟨Logic.CountableTheoryModelProperty.sentence,fun ls =>
    countable_theory_of_le_fo.{u,v,w,s} (lindstrom_of_countable_compactness hi he hr hb hf hs hc ls)⟩

theorem lindstrom_countable_theory_of_compact {A : Logic.{u,v,max u v w,s}}
    (hi : A.IsoInvariant) (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.FO_LE) (hc : A.Compactness) (ls : A.CountableModelProperty) :
    A.CountableTheoryModelProperty :=
  countable_theory_of_le_fo.{u,v,w,s} (lindstrom_first_theorem hi he hr hb hf hc ls)

/-- With a name for every element of a nonempty type, the type itself realizes
Mathlib's distinct constants theory. -/
theorem distinct_names_satisfiable (α : Type u) [Nonempty α] :
    (Language.empty.distinctConstantsTheory (Set.univ : Set α)).IsSatisfiable := by
  let _ : Language.empty.Structure α := Language.emptyStructure
  have h : Theory.Model α (Language.empty.distinctConstantsTheory (Set.univ : Set α)) := by
    apply (Language.empty.model_distinctConstantsTheory Set.univ).2
    intro x _ y _ eq
    exact eq
  exact Theory.Model.isSatisfiable α

/-- Every model of the distinct constants theory admits an injection of the
whole naming type into its carrier. -/
theorem not_countable_of_distinct_names {α : Type u} [Uncountable α] {M : Type w}
    [(Language.empty.withConstants α).Structure M]
    (h : Theory.Model M (Language.empty.distinctConstantsTheory (Set.univ : Set α))) :
    ¬ Countable M := by
  intro count
  have inj := Set.injOn_univ.1 ((Language.empty.model_distinctConstantsTheory Set.univ).1 h)
  exact not_countable inj.countable

/-- A concrete counterexample to unrestricted theory-level countable LS for FO. -/
theorem fo_unrestricted_countable_theory_fails :
    ∃ (L : Language.{0,0}) (T : L.Theory), T.IsSatisfiable ∧ ¬ T.Countable ∧
      ∀ M : Type w, ∀ [L.Structure M], Theory.Model M T → ¬ Countable M := by
  have h : ℵ₀ < Cardinal.mk (Set ℕ) := by
    rw [mk_set,← mk_nat]
    exact cantor _
  have unc : Uncountable (Set ℕ) :=
    (uncountable_iff_not_countable _).2 (fun c => h.not_ge (mk_le_aleph0_iff.2 c))
  let L := Language.empty.withConstants (Set ℕ)
  let T : L.Theory := Language.empty.distinctConstantsTheory (Set.univ : Set (Set ℕ))
  have sat : T.IsSatisfiable := distinct_names_satisfiable (Set ℕ)
  refine ⟨L,T,sat,?_,fun _ _ model => not_countable_of_distinct_names model⟩
  intro count
  obtain ⟨M,c⟩ := fo_theory_countable_model T count sat
  exact not_countable_of_distinct_names M.is_model c

end Lindstrom.Native

