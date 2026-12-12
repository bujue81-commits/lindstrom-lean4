module
public import Lindstrom.VariableSupport
public import Mathlib.Tactic.FinCases

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom
variable {R : Vocabulary}

/-- Binary relations described using composition, converse, Boolean operations,
the diagonal, and tests of unary predicates. -/
inductive RelationExpression (R : Vocabulary) where
  | atom (r : R 2)
  | test (r : R 1)
  | top
  | diagonal
  | meet (p q : RelationExpression R)
  | compl (p : RelationExpression R)
  | converse (p : RelationExpression R)
  | comp (p q : RelationExpression R)
  | domain (p : RelationExpression R)

namespace RelationExpression

def Eval (W : World R) : RelationExpression R → W.Carrier → W.Carrier → Prop
  | .atom r, x, y => W.rel r ![x,y]
  | .test r, x, y => x = y ∧ W.rel r (fun _ => x)
  | .top, _, _ => True
  | .diagonal, x, y => x = y
  | .meet p q, x, y => Eval W p x y ∧ Eval W q x y
  | .compl p, x, y => ¬ Eval W p x y
  | .converse p, x, y => Eval W p y x
  | .comp p q, x, z => ∃ y, Eval W p x y ∧ Eval W q y z
  | .domain p, x, y => x = y ∧ ∃ z, Eval W p x z

def Uses (allowed : ∀ n, R n → Prop) : RelationExpression R → Prop
  | .atom r => allowed 2 r
  | .test r => allowed 1 r
  | .top | .diagonal => True
  | .meet p q | .comp p q => Uses allowed p ∧ Uses allowed q
  | .compl p | .converse p | .domain p => Uses allowed p

/-- A name distinct from both specified names. -/
def spare (i j : Fin 3) : Fin 3 :=
  if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2

private theorem spare_ne_left (i j : Fin 3) : spare i j ≠ i := by
  fin_cases i <;> fin_cases j <;> decide

private theorem spare_ne_right (i j : Fin 3) : spare i j ≠ j := by
  fin_cases i <;> fin_cases j <;> decide

/-- Composition binds the name distinct from the two external arguments. -/
def formula : RelationExpression R → Fin 3 → Fin 3 → VariableFormula R 3
  | .atom r, i, j => .rel r ![i,j]
  | .test r, i, j => (VariableFormula.equal i j).and (.rel r (fun _ => i))
  | .top, _, _ => VariableFormula.falsum.not
  | .diagonal, i, j => .equal i j
  | .meet p q, i, j => (formula p i j).and (formula q i j)
  | .compl p, i, j => (formula p i j).not
  | .converse p, i, j => formula p j i
  | .comp p q, i, j =>
    let h := spare i j
    ((formula p i h).and (formula q h j)).ex h
  | .domain p, i, j =>
    let h := spare i j
    (VariableFormula.equal i j).and ((formula p i h).ex h)

theorem scoped_formula (p : RelationExpression R) (i j : Fin 3) {S : Set (Fin 3)}
    (hi : i ∈ S) (hj : j ∈ S) : (p.formula i j).Scoped S := by
  induction p generalizing i j S with
  | atom r =>
    intro t
    fin_cases t
    · exact hi
    · exact hj
  | test r => exact ⟨⟨⟨hi,hj⟩,⟨fun _ => hi,trivial⟩⟩,trivial⟩
  | top => exact ⟨trivial,trivial⟩
  | diagonal => exact ⟨hi,hj⟩
  | meet p q ihp ihq => exact ⟨⟨ihp _ _ hi hj, ⟨ihq _ _ hi hj,trivial⟩⟩,trivial⟩
  | compl p ih => exact ⟨ih _ _ hi hj,trivial⟩
  | converse p ih => exact ih _ _ hj hi
  | comp p q ihp ihq =>
    have hl := Set.mem_insert_of_mem (spare i j) hi
    have hr := Set.mem_insert_of_mem (spare i j) hj
    have hs := Set.mem_insert (spare i j) S
    exact ⟨⟨⟨⟨ihp _ _ hl hs,⟨ihq _ _ hs hr,trivial⟩⟩,trivial⟩,trivial⟩,trivial⟩
  | domain p ih =>
    have hl := Set.mem_insert_of_mem (spare i j) hi
    have hs := Set.mem_insert (spare i j) S
    exact ⟨⟨⟨hi,hj⟩,⟨⟨⟨ih _ _ hl hs,trivial⟩,trivial⟩,trivial⟩⟩,trivial⟩

theorem realize_formula (W : World R) (p : RelationExpression R) (v : Fin 3 → W.Carrier)
    (i j : Fin 3) : VariableFormula.Realize W v (p.formula i j) ↔ p.Eval W (v i) (v j) := by
  induction p generalizing i j v with
  | atom r =>
    have h : v ∘ (![i,j] : Fin 2 → Fin 3) = ![v i,v j] := by
      funext t
      fin_cases t <;> rfl
    change W.rel r (v ∘ ![i,j]) ↔ W.rel r ![v i,v j]
    rw [h]
  | test => simp [formula, VariableFormula.Realize, Eval, Function.comp_def]
  | top => simp [formula, VariableFormula.Realize, Eval]
  | diagonal => rfl
  | meet p q ihp ihq => simp only [formula, VariableFormula.realize_and, Eval, ihp, ihq]
  | compl p ih => simp only [formula, VariableFormula.realize_not, Eval, ih]
  | converse p ih => exact ih v j i
  | comp p q ihp ihq =>
    simp only [formula, VariableFormula.realize_ex, VariableFormula.realize_and, ihp, ihq, Eval,
      Function.update_self, Function.update_of_ne (Ne.symm (spare_ne_left i j)),
      Function.update_of_ne (Ne.symm (spare_ne_right i j))]
  | domain p ih =>
    simp only [formula, VariableFormula.realize_and, VariableFormula.realize_ex, ih, Eval,
      Function.update_self, Function.update_of_ne (Ne.symm (spare_ne_left i j))]
    rfl

theorem formula_uses (allowed : ∀ n, R n → Prop) (p : RelationExpression R) (i j : Fin 3) :
    (p.formula i j).Uses allowed ↔ p.Uses allowed := by
  induction p generalizing i j <;>
    simp [formula, Uses, VariableFormula.Uses, VariableFormula.and, VariableFormula.ex,
      VariableFormula.not, *]

/-- Inclusion of two binary relations is expressible using three variable names. -/
def inclusion (p q : RelationExpression R) : VariableFormula.Sentence R 3 :=
  ⟨.all 0 (.all 1 (.imp (p.formula 0 1) (q.formula 0 1))),
    ⟨scoped_formula p _ _ (Set.mem_insert_of_mem 1 (Set.mem_insert _ _)) (Set.mem_insert _ _),
      scoped_formula q _ _ (Set.mem_insert_of_mem 1 (Set.mem_insert _ _)) (Set.mem_insert _ _)⟩⟩

theorem inclusion_uses (allowed : ∀ n, R n → Prop) (p q : RelationExpression R) :
    (inclusion p q).val.Uses allowed ↔ p.Uses allowed ∧ q.Uses allowed := by
  simp only [inclusion, VariableFormula.Uses, formula_uses]

theorem realize_inclusion (W : World R) (p q : RelationExpression R) :
    Sentence.Realize W.Carrier (inclusion p q).toFirstOrder ↔
      ∀ x y, p.Eval W x y → q.Eval W x y := by
  rw [VariableFormula.Sentence.realize_iff_at W _ (fun _ => Classical.choice W.inhabited)]
  simp [inclusion, VariableFormula.Realize, realize_formula]

end RelationExpression
end Lindstrom
