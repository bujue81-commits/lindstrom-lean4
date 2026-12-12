module
public import Lindstrom.PebbleCharacterization
public import Lindstrom.PebbleRelativization

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom
universe u w s
variable {R : Vocabulary.{u}} {A : AbstractLogic.{u,w,s}} {k m : ℕ}

namespace AbstractLogic

/-- Invariance of one abstract sentence under the `k`-pebble system. -/
def PebbleInvariantSentence (A : AbstractLogic.{u,w,s}) (k : ℕ) (φ : A.Sentence R) : Prop :=
  ∀ V U : World R, V.PebbleEquivalent k U → (A.Holds φ V ↔ A.Holds φ U)

/-- Keep only sentences invariant under the pebble system in the arity range
under consideration. Vocabularies outside that range keep their full syntax,
so the regularity interfaces remain well typed on all vocabularies. -/
def PebbleFragment (A : AbstractLogic.{u,w,s}) (k m : ℕ) : AbstractLogic.{u,w,s} where
  Sentence R := {φ : A.Sentence R // ArityBound R m → A.PebbleInvariantSentence k φ}
  Holds φ W := A.Holds φ.val W

namespace PebbleFragment

theorem invariant (A : AbstractLogic.{u,w,s}) (k m : ℕ) :
    (A.PebbleFragment k m).PebbleInvariantUpToArity k m :=
  fun _ bound φ => φ.property bound

theorem contains (hf : A.VariableLE k m) : (A.PebbleFragment k m).VariableLE k m := by
  intro R bound p
  obtain ⟨φ,hφ⟩ := hf R bound p
  exact ⟨⟨φ,fun _ V U win => (hφ V).trans ((win.realize_sentence p).trans (hφ U).symm)⟩,hφ⟩

theorem expansion (he : A.ExpansionInvariant) : (A.PebbleFragment k m).ExpansionInvariant := by
  intro R S f inj φ
  obtain ⟨ψ,hψ⟩ := he R S f inj φ.val
  refine ⟨⟨ψ,fun bound V U win => ?_⟩,hψ⟩
  have source : ArityBound R m := fun n r => bound (f n r)
  exact (hψ V).trans ((φ.property source _ _ (win.reduct f)).trans (hψ U).symm)

theorem bool (hb : A.BoolClosed) : (A.PebbleFragment k m).BoolClosed := by
  constructor
  · intro R φ
    obtain ⟨ψ,hψ⟩ := hb.1 R φ.val
    exact ⟨⟨ψ,fun bound V U win =>
      (hψ V).trans ((φ.property bound V U win).not.trans (hψ U).symm)⟩,hψ⟩
  · intro R φ ψ
    obtain ⟨θ,hθ⟩ := hb.2 R φ.val ψ.val
    exact ⟨⟨θ,fun bound V U win => (hθ V).trans
      ((and_congr (φ.property bound V U win) (ψ.property bound V U win)).trans (hθ U).symm)⟩,hθ⟩

/-- Conjoin the relativized sentence with a one-variable nonemptiness test.
This gives it the same specified truth value when both marked domains are empty. -/
theorem relativization (positive : 0 < k) (hr : Relativization A) (hb : A.BoolClosed)
    (hf : A.VariableLE k m) : Relativization (A.PebbleFragment k m) := by
  classical
  intro R r φ
  obtain ⟨ψ,hψ⟩ := hr R r φ.val
  by_cases arity : ArityBound R m
  · let i : Fin k := ⟨0,positive⟩
    obtain ⟨mark,hmark⟩ := hf R arity (VariableFormula.inhabitedRelation r i)
    obtain ⟨θ,hθ⟩ := hb.2 R mark ψ
    have test (W : World R) : A.Holds mark W ↔ Nonempty (domainOf W r) :=
      (hmark W).trans (VariableFormula.realize_inhabitedRelation W r i)
    have yes (W : World R) (h : Nonempty (domainOf W r)) :
        A.Holds θ W ↔ A.Holds φ.val (World.pack R (domainOf W r)) :=
      (hθ W).trans ((and_iff_right ((test W).2 h)).trans (hψ W h))
    have no (W : World R) (h : ¬ Nonempty (domainOf W r)) : ¬ A.Holds θ W :=
      fun ht => h ((test W).1 ((hθ W).1 ht).1)
    refine ⟨⟨θ,fun bound V U win => ?_⟩,yes⟩
    have same := win.nonempty_domain_iff r i
    by_cases hV : Nonempty (domainOf V r)
    · let hU : Nonempty (domainOf U r) := same.1 hV
      exact (yes V hV).trans ((φ.property bound _ _ (win.relativize r)).trans (yes U hU).symm)
    · exact ⟨fun h => (no V hV h).elim,fun h => (no U (hV ∘ same.2) h).elim⟩
  · exact ⟨⟨ψ,fun bound => (arity bound).elim⟩,hψ⟩

/-- Compactness restricts to a fragment by applying it to the same family
of sentences in the ambient logic. -/
theorem compactness (hc : A.CompactnessUpToArity m) :
    (A.PebbleFragment k m).CompactnessUpToArity m := by
  classical
  intro R bound T finiteSat
  let f (t : T) : A.Sentence R := t.val.val
  let inc : T ↪ (A.PebbleFragment k m).Sentence R := Function.Embedding.subtype _
  obtain ⟨W,hW⟩ := (hc R bound).family f (fun F => by
    have incl : (↑(F.map inc) : Set ((A.PebbleFragment k m).Sentence R)) ⊆ T := by
      intro p hp
      obtain ⟨t,_,rfl⟩ := Finset.mem_map.1 hp
      exact t.property
    obtain ⟨W,hW⟩ := finiteSat (F.map inc) incl
    exact ⟨W,fun t ht => hW _ (Finset.mem_map_of_mem inc ht)⟩)
  exact ⟨W,fun φ hφ => hW ⟨φ,hφ⟩⟩

end PebbleFragment
end AbstractLogic

/-- In a compact regular extension of the finite-variable fragment,
an individual sentence is expressible in that fragment exactly when it
is invariant under the corresponding pebble systems. -/
theorem lindstrom_sentence_iff_pebbleInvariant (enough : 3 ≤ k)
    (he : A.ExpansionInvariant) (hr : Relativization A) (hb : A.BoolClosed)
    (hf : A.VariableLE k 2) (hc : A.CompactnessUpToArity 2)
    (arity : ArityBound R 2) (φ : A.Sentence R) :
    A.PebbleInvariantSentence k φ ↔
      ∃ p : VariableFormula.Sentence R k, ∀ W, A.Holds φ W ↔ Sentence.Realize W.Carrier p.toFirstOrder := by
  constructor
  · intro inv
    exact lindstrom_variable_of_compactness_and_pebbles enough
      (AbstractLogic.PebbleFragment.expansion he)
      (AbstractLogic.PebbleFragment.relativization (by omega) hr hb hf)
      (AbstractLogic.PebbleFragment.bool hb) (AbstractLogic.PebbleFragment.contains hf)
      (AbstractLogic.PebbleFragment.compactness hc) (AbstractLogic.PebbleFragment.invariant A k 2)
      R arity ⟨φ,fun _ => inv⟩
  · rintro ⟨p,hp⟩ V U win
    exact (hp V).trans ((win.realize_sentence p).trans (hp U).symm)

/-- Sentence-level preservation in the finite-partial-map presentation,
with the resulting formula interpreted on arbitrary nonempty Mathlib models. -/
theorem lindstrom_sentence_iff_finitePebbleInvariant (enough : 3 ≤ k)
    (he : A.ExpansionInvariant) (hr : Relativization A) (hb : A.BoolClosed)
    (hf : A.VariableLE k 2) (hc : A.CompactnessUpToArity 2)
    (arity : ArityBound R 2) (φ : A.Sentence R) :
    (∀ V U : World R, Nonempty (FinitePebbleSystem k V U) → (A.Holds φ V ↔ A.Holds φ U)) ↔
      ∃ p : VariableFormula.Sentence R k, ∀ (M : Type w) [Nonempty M] [(lang R).Structure M],
        A.Holds φ (World.pack R M) ↔ Sentence.Realize M p.toFirstOrder := by
  simp only [← World.pebbleEquivalent_iff_finite_system]
  change A.PebbleInvariantSentence k φ ↔ _
  refine (lindstrom_sentence_iff_pebbleInvariant enough he hr hb hf hc arity φ).trans ?_
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨p,fun M _ _ => (hp (World.pack R M)).trans (World.realize_pack R M p.toFirstOrder)⟩
  · rintro ⟨p,hp⟩
    refine ⟨p,fun W => ?_⟩
    have same : World.pack R W.Carrier = W := by cases W; rfl
    simpa only [same] using hp W.Carrier

end Lindstrom
