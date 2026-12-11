module
public import Lindstrom.AbstractLogic

@[expose] public section
open FirstOrder FirstOrder.Language
namespace Lindstrom
universe u w
/-- A Mathlib formula paired with its denotation, for constructing internal axioms. -/
structure Clause (R : Vocabulary.{u}) (α : Type*) where
  formula : (lang R).Formula α
  eval : (W : World.{u,w} R) → (α → W.Carrier) → Prop
  correct : ∀ W v, formula.Realize v ↔ eval W v

namespace Clause
variable {R : Vocabulary} {α β : Type*}
def rel {n} (r : R n) (x : Fin n → α) : Clause R α :=
  ⟨Relations.formula (L := lang R) r (fun i => .var (x i)),fun W v => W.rel r (v ∘ x),
   fun _ _ => Formula.realize_rel⟩
def eqv (x y : α) : Clause R α :=
  ⟨(Term.var x).equal (.var y),fun _ v => v x = v y,fun _ _ => Formula.realize_equal⟩
def imp (a b : Clause R α) : Clause R α :=
  ⟨a.formula.imp b.formula,fun W v => a.eval W v → b.eval W v,
   fun W v => by rw [Formula.realize_imp, a.correct,b.correct]⟩
def conj (a b : Clause R α) : Clause R α :=
  ⟨a.formula ⊓ b.formula,fun W v => a.eval W v ∧ b.eval W v,
   fun W v => by rw [Formula.realize_inf, a.correct,b.correct]⟩
def iff (a b : Clause R α) : Clause R α :=
  ⟨a.formula.iff b.formula,fun W v => a.eval W v ↔ b.eval W v,
   fun W v => by rw [Formula.realize_iff, a.correct,b.correct]⟩

noncomputable def allOf {ι : Type*} [Finite ι] (a : ι → Clause R α) : Clause R α :=
  ⟨Formula.iInf (fun i => (a i).formula),fun W v => ∀ i, (a i).eval W v,
   fun W v => by simp only [Formula.realize_iInf, Clause.correct]⟩

noncomputable def allTuple (β : Type*) [Finite β] (a : Clause R (α ⊕ β)) : Clause R α :=
  ⟨a.formula.iAlls β,fun W v => ∀ xs, a.eval W (Sum.elim v xs),
   fun W v => by simp only [Formula.realize_iAlls, Clause.correct]⟩

noncomputable def all (a : Clause R (α ⊕ Unit)) : Clause R α :=
  ⟨a.formula.iAlls Unit,fun W v => ∀ x, a.eval W (Sum.elim v (fun _ => x)),
   fun W v => by
    simp only [Formula.realize_iAlls, Clause.correct]
    exact ⟨fun h x => h (fun _ => x),fun h f => h (f ())⟩⟩
noncomputable def ex (a : Clause R (α ⊕ Unit)) : Clause R α :=
  ⟨a.formula.iExs Unit,fun W v => ∃ x, a.eval W (Sum.elim v (fun _ => x)),
   fun W v => by
    simp only [Formula.realize_iExs, Clause.correct]
    exact ⟨fun ⟨f,h⟩ => ⟨f (),h⟩,fun ⟨x,h⟩ => ⟨fun _ => x,h⟩⟩⟩

theorem sentence_correct (a : Clause R Empty) (W : World R) :
    Sentence.Realize W.Carrier a.formula ↔ a.eval W default := a.correct W default

end Clause
end Lindstrom
