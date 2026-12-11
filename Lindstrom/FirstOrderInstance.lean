module
public import Lindstrom.FiniteOccurrence
public import Mathlib.ModelTheory.ElementaryMaps

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom
universe u w

theorem fo_contains : FirstOrderLogic.FO_LE := fun _ ψ => ⟨ψ,fun _ => Iff.rfl⟩
theorem fo_iso : FirstOrderLogic.IsoInvariant := fun _ φ _ _ e => StrongHomClass.realize_sentence e φ
theorem fo_bool : FirstOrderLogic.BoolClosed :=
  ⟨fun _ φ => ⟨φ.not,fun W => Sentence.realize_not W.Carrier⟩,
   fun R φ ψ => ⟨(@Min.min (lang R).Sentence inferInstance φ ψ),fun W => Sentence.realize_inf W.Carrier⟩⟩

def relHom {R S : Vocabulary} (f : ∀ n, R n → S n) : lang R →ᴸ lang S where
  onRelation := fun {n} => f n

theorem realize_reduct {R S : Vocabulary} (f : ∀ n, R n → S n) (φ : (lang R).Sentence)
    (W : World S) : Sentence.Realize W.Carrier ((relHom f).onSentence φ) ↔
      Sentence.Realize (W.reduct f).Carrier φ := by
  let : (lang R).Structure W.Carrier := inferInstanceAs ((lang R).Structure (W.reduct f).Carrier)
  let : (relHom f).IsExpansionOn W.Carrier := { map_onRelation := fun _ _ => rfl }
  exact (relHom f).realize_onSentence W.Carrier φ

theorem fo_expansion : FirstOrderLogic.ExpansionInvariant :=
  fun _ _ f _ φ => ⟨(relHom f).onSentence φ, realize_reduct f φ⟩

def World.pack (R : Vocabulary) (X : Type*) [Nonempty X] [st : (lang R).Structure X] : World R :=
  ⟨X, inferInstance, st.RelMap⟩

theorem World.pack_structure (R : Vocabulary) (X : Type*) [Nonempty X] [st : (lang R).Structure X] :
    (World.pack R X).structureOn = st := by
  cases st with
  | mk fn rel =>
    unfold World.pack World.structureOn
    congr 1
    funext n p
    exact nomatch p

theorem World.realize_pack (R : Vocabulary) (X : Type*) [Nonempty X] [st : (lang R).Structure X]
    (φ : (lang R).Sentence) : FirstOrderLogic.Holds φ (World.pack R X) ↔ Sentence.Realize X φ := by
  change @Sentence.Realize (lang R) X (World.pack R X).structureOn φ ↔ _
  rw [World.pack_structure]
/-- The model universe may be arbitrarily far above the vocabulary universe. -/
theorem fo_compact : FirstOrderLogic.{u,max u w}.Compactness := by
  intro R T h
  have hs : Theory.IsFinitelySatisfiable (L := lang R) T := by
    intro F hF
    obtain ⟨W,hW⟩ := h F hF
    let : Theory.Model (L := lang R) W.Carrier (F : (lang R).Theory) :=
      (Theory.model_iff _).2 hW
    exact Theory.Model.isSatisfiable W.Carrier
  obtain ⟨M⟩ := Theory.isSatisfiable_iff_isFinitelySatisfiable.2 hs
  let N := M.ulift.{0,u,u,w}
  let _ : (lang R).Structure N.Carrier := N.struc
  let _ : Theory.Model N.Carrier (T : (lang R).Theory) := N.is_model
  let _ : Nonempty N.Carrier := N.nonempty'
  exact ⟨World.pack R N.Carrier, fun φ hφ => (World.realize_pack R N.Carrier φ).2
    (Theory.realize_sentence_of_mem T hφ (M := N.Carrier))⟩

theorem fo_finiteOccurrence : FiniteOccurrence FirstOrderLogic.{u,max u w} :=
  finiteOccurrence_of_compact fo_compact fo_expansion fo_bool fo_contains

end Lindstrom
