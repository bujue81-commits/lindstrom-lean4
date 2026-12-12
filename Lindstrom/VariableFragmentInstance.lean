module
public import Lindstrom.PebbleCharacterization

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom
universe u w
variable {R : Vocabulary.{u}} {k : ℕ}

/-- The concrete logic of sentences using at most `k` variable names. -/
def VariableLogic (k : ℕ) : AbstractLogic.{u,w,u} where
  Sentence R := VariableFormula.Sentence R k
  Holds p W := Sentence.Realize W.Carrier p.toFirstOrder

theorem variableLogic_contains (k m : ℕ) : (VariableLogic.{u,w} k).VariableLE k m :=
  fun _ _ p => ⟨p,fun _ => Iff.rfl⟩

theorem variableLogic_expansion (k : ℕ) : (VariableLogic.{u,w} k).ExpansionInvariant :=
  fun _ _ f _ p => ⟨p.renameRelations f,fun W => VariableFormula.Sentence.realize_renameRelations f W p⟩

theorem variableLogic_bool (k : ℕ) : (VariableLogic.{u,w} k).BoolClosed := by
  constructor
  · intro R p
    exact ⟨p.neg,fun W => VariableFormula.Sentence.realize_neg W p⟩
  · intro R p q
    change VariableFormula.Sentence R k at p q
    let r : VariableFormula.Sentence R k :=
      ⟨p.val.and q.val,⟨⟨p.property,⟨q.property,trivial⟩⟩,trivial⟩⟩
    refine ⟨r,fun W => ?_⟩
    let v : Fin k → W.Carrier := fun _ => Classical.choice W.inhabited
    change Sentence.Realize W.Carrier r.toFirstOrder ↔
      Sentence.Realize W.Carrier p.toFirstOrder ∧ Sentence.Realize W.Carrier q.toFirstOrder
    rw [VariableFormula.Sentence.realize_iff_at W r v,
      VariableFormula.Sentence.realize_iff_at W p v,VariableFormula.Sentence.realize_iff_at W q v]
    exact VariableFormula.realize_and W v p.val q.val

namespace VariableFormula

/-- Unary relativization reuses the bound name of each quantifier. -/
def guard (r : R 1) : VariableFormula R k → VariableFormula R k
  | .falsum => .falsum
  | .equal i j => .equal i j
  | .rel r args => .rel r args
  | .imp p q => .imp (guard r p) (guard r q)
  | .all i p => .all i (.imp (.rel r (fun _ => i)) (guard r p))

theorem scoped_guard (r : R 1) (p : VariableFormula R k) {D : Set (Fin k)} (h : p.Scoped D) :
    (p.guard r).Scoped D := by
  induction p generalizing D with
  | falsum | equal | rel => exact h
  | imp p q ihp ihq => exact ⟨ihp h.1,ihq h.2⟩
  | all i p ih => exact ⟨fun _ => Set.mem_insert _ _,ih h⟩

theorem realize_guard (W : World R) (r : R 1) [Nonempty (domainOf W r)]
    (p : VariableFormula R k) (v : Fin k → domainOf W r) :
    Realize W (Subtype.val ∘ v) (p.guard r) ↔ Realize (World.pack R (domainOf W r)) v p := by
  induction p generalizing v with
  | falsum | rel => rfl
  | equal =>
    exact ⟨Subtype.ext,congrArg Subtype.val⟩
  | imp p q ihp ihq => exact imp_congr (ihp v) (ihq v)
  | all i p ih =>
    have test (x : W.Carrier) : Function.update (Subtype.val ∘ v) i x ∘ (fun _ : Fin 1 => i) =
        (fun _ => x) := by
      funext j
      simp
    simp only [guard, Realize, test]
    constructor
    · intro h x
      change ↥(domainOf W r) at x
      apply (ih (Function.update v i x)).1
      rw [Function.comp_update]
      exact h x.val x.property
    · intro h x hx
      let a : domainOf W r := ⟨x,hx⟩
      have hh := (ih (Function.update v i a)).2 (h a)
      simpa only [Function.comp_update] using hh

end VariableFormula

theorem variableLogic_relativization (k : ℕ) : Relativization (VariableLogic.{u,w} k) := by
  intro R r p
  change VariableFormula.Sentence R k at p
  let q : VariableFormula.Sentence R k := ⟨p.val.guard r,VariableFormula.scoped_guard r p.val p.property⟩
  refine ⟨q,fun W h => ?_⟩
  let v : Fin k → domainOf W r := fun _ => Classical.choice h
  change Sentence.Realize W.Carrier q.toFirstOrder ↔
    Sentence.Realize (World.pack R (domainOf W r)).Carrier p.toFirstOrder
  rw [VariableFormula.Sentence.realize_iff_at W q (Subtype.val ∘ v),
    VariableFormula.Sentence.realize_iff_at (World.pack R (domainOf W r)) p v]
  exact VariableFormula.realize_guard W r p.val v

theorem variableLogic_compactness (k : ℕ) : (VariableLogic.{u,max u w} k).Compactness :=
  fun _ => compactnessOn_of_le_fo (fun p => ⟨p.toFirstOrder,fun _ => Iff.rfl⟩)

theorem variableLogic_pebbleInvariant (k m : ℕ) : (VariableLogic.{u,w} k).PebbleInvariantUpToArity k m :=
  fun _ _ p _ _ h => h.realize_sentence p

end Lindstrom
