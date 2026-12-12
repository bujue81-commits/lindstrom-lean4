module
public import Lindstrom.FiniteOccurrence

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom
universe u w s

/-- A relational vocabulary whose symbols have arity at most `k`. -/
def ArityBound (R : Vocabulary) (k : ℕ) : Prop := ∀ ⦃n⦄, R n → n ≤ k

theorem ArityBound.copies {R : Vocabulary} {k : ℕ} (h : ArityBound R k) :
    ArityBound (Copies R) k := fun _ => Sum.elim (fun r => h r) (fun r => h r)

/-- First-order formulas with a fixed set of variable names. A quantifier can
reuse a name, shadowing any previous assignment of that name in its scope. -/
inductive VariableFormula (R : Vocabulary) (k : ℕ) where
  | falsum
  | equal (i j : Fin k)
  | rel {n : ℕ} (r : R n) (args : Fin n → Fin k)
  | imp (p q : VariableFormula R k)
  | all (i : Fin k) (p : VariableFormula R k)

namespace VariableFormula
variable {R : Vocabulary} {k : ℕ}

protected def not (p : VariableFormula R k) : VariableFormula R k := .imp p .falsum
protected def and (p q : VariableFormula R k) : VariableFormula R k := (p.imp q.not).not
protected def iff (p q : VariableFormula R k) : VariableFormula R k := (p.imp q).and (q.imp p)
protected def ex (i : Fin k) (p : VariableFormula R k) : VariableFormula R k := (all i p.not).not

def Scoped : VariableFormula R k → Set (Fin k) → Prop
  | .falsum, _ => True
  | .equal i j, S => i ∈ S ∧ j ∈ S
  | .rel _ args, S => ∀ j, args j ∈ S
  | .imp p q, S => p.Scoped S ∧ q.Scoped S
  | .all i p, S => p.Scoped (insert i S)

/-- Every relation symbol in the formula satisfies the given predicate. -/
def Uses (allowed : ∀ n, R n → Prop) : VariableFormula R k → Prop
  | .falsum => True
  | .equal _ _ => True
  | .rel r _ => allowed _ r
  | .imp p q => Uses allowed p ∧ Uses allowed q
  | .all _ p => Uses allowed p

def Realize (W : World R) (v : Fin k → W.Carrier) : VariableFormula R k → Prop
  | .falsum => False
  | .equal i j => v i = v j
  | .rel r args => W.rel r (v ∘ args)
  | .imp p q => Realize W v p → Realize W v q
  | .all i p => ∀ x, Realize W (Function.update v i x) p

@[simp] theorem realize_not (W : World R) (v : Fin k → W.Carrier) (p : VariableFormula R k) :
    Realize W v p.not ↔ ¬ Realize W v p := Iff.rfl

@[simp] theorem realize_and (W : World R) (v : Fin k → W.Carrier) (p q : VariableFormula R k) :
    Realize W v (p.and q) ↔ Realize W v p ∧ Realize W v q := by
  change ¬ (Realize W v p → ¬ Realize W v q) ↔ _
  tauto

@[simp] theorem realize_iff (W : World R) (v : Fin k → W.Carrier) (p q : VariableFormula R k) :
    Realize W v (p.iff q) ↔ (Realize W v p ↔ Realize W v q) := by
  rw [VariableFormula.iff, realize_and]
  exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.1,h.2⟩⟩

@[simp] theorem realize_ex (W : World R) (v : Fin k → W.Carrier) (i : Fin k)
    (p : VariableFormula R k) :
    Realize W v (p.ex i) ↔ ∃ x, Realize W (Function.update v i x) p := by
  change (¬ ∀ x, ¬ Realize W (Function.update v i x) p) ↔ _
  rw [not_forall]
  simp

/-- Interpret named quantification by rebinding the given name to the new
Mathlib bound variable and leaving other names free. -/
def compile : VariableFormula R k → (lang R).Formula (Fin k)
  | .falsum => .falsum
  | .equal i j => (Term.var i).equal (.var j)
  | .rel r args => .rel r (fun j => .var (.inl (args j)))
  | .imp p q => .imp p.compile q.compile
  | .all i p => .all (BoundedFormula.relabel
      (fun j => if j = i then Sum.inr (0 : Fin 1) else Sum.inl j) p.compile)

theorem realize_compile (W : World R) (v : Fin k → W.Carrier) (p : VariableFormula R k) :
    p.compile.Realize v ↔ Realize W v p := by
  induction p generalizing v with
  | falsum => rfl
  | equal => simp [compile, Realize]
  | rel => rfl
  | imp p q ihp ihq =>
    change p.compile.Realize v → q.compile.Realize v ↔
      (Realize W v p → Realize W v q)
    rw [ihp,ihq]
  | all i p ih =>
    simp only [compile, Realize, Formula.Realize, BoundedFormula.realize_all]
    apply forall_congr' fun x => ?_
    rw [BoundedFormula.realize_relabel, Formula.boundedFormula_realize_eq_realize]
    have h : (Sum.elim v ((Fin.snoc default x) ∘ Fin.castAdd 0) ∘
        (fun j => if j = i then Sum.inr (0 : Fin 1) else Sum.inl j)) =
        Function.update v i x := by
      funext j
      by_cases h : j = i
      · subst j
        simpa using Fin.snoc_last (α := fun _ => W.Carrier) x (default : Fin 0 → W.Carrier)
      · simp [h]
    rw [h, ih]

theorem realize_congr (W : World R) (p : VariableFormula R k) {S : Set (Fin k)}
    (scope : p.Scoped S) {v z : Fin k → W.Carrier} (agree : ∀ i ∈ S, v i = z i) :
    Realize W v p ↔ Realize W z p := by
  induction p generalizing S v z with
  | falsum => rfl
  | equal i j =>
    change v i = v j ↔ z i = z j
    rw [agree i scope.1, agree j scope.2]
  | rel r args =>
    have h : v ∘ args = z ∘ args := funext fun j => agree (args j) (scope j)
    change W.rel r (v ∘ args) ↔ W.rel r (z ∘ args)
    rw [h]
  | imp p q ihp ihq =>
    change (Realize W v p → Realize W v q) ↔ (Realize W z p → Realize W z q)
    rw [ihp scope.1 agree, ihq scope.2 agree]
  | all i p ih =>
    apply forall_congr' fun x => ih scope (fun j hj => ?_)
    rcases Set.mem_insert_iff.1 hj with rfl | hj
    · simp
    · by_cases h : j = i <;> simp [h, agree j hj]

/-- Reinterpreting relations outside the formula's vocabulary preserves truth. -/
theorem realize_withRelations (W : World R)
    (interpret : ∀ {n}, R n → (Fin n → W.Carrier) → Prop)
    (allowed : ∀ n, R n → Prop)
    (agree : ∀ n (r : R n), allowed n r → ∀ xs, interpret r xs ↔ W.rel r xs)
    (p : VariableFormula R k) (hp : p.Uses allowed) (v : Fin k → W.Carrier) :
    Realize {W with rel := interpret} v p ↔ Realize W v p := by
  induction p generalizing v with
  | falsum => rfl
  | equal => rfl
  | rel r args => exact agree _ r hp (v ∘ args)
  | imp p q ihp ihq =>
    exact imp_congr (ihp hp.1 v) (ihq hp.2 v)
  | all i p ih =>
    exact forall_congr' fun x => ih hp (Function.update v i x)

/-- A closed formula with at most `k` variable names. -/
abbrev Sentence (R : Vocabulary) (k : ℕ) := {p : VariableFormula R k // p.Scoped ∅}

def Sentence.toFirstOrder (p : Sentence R k) : (lang R).Sentence :=
  (BoundedFormula.relabel Sum.inr p.val.compile).alls

theorem Sentence.realize_toFirstOrder (W : World R) (p : Sentence R k) :
    FirstOrder.Language.Sentence.Realize W.Carrier p.toFirstOrder ↔
      ∀ v, Realize W v p.val := by
  unfold toFirstOrder FirstOrder.Language.Sentence.Realize
  rw [BoundedFormula.realize_alls]
  exact forall_congr' fun v =>
    (Formula.realize_relabel_sumInr p.val.compile).trans (realize_compile W v p.val)

theorem Sentence.realize_iff_at (W : World R) (p : Sentence R k) (v : Fin k → W.Carrier) :
    FirstOrder.Language.Sentence.Realize W.Carrier p.toFirstOrder ↔ Realize W v p.val := by
  rw [realize_toFirstOrder]
  exact ⟨fun h => h v, fun h z => (realize_congr W p.val p.property
    (fun i hi => (Set.notMem_empty i hi).elim)).1 h⟩

theorem Sentence.realize_withRelations (W : World R)
    (interpret : ∀ {n}, R n → (Fin n → W.Carrier) → Prop)
    (allowed : ∀ n, R n → Prop)
    (agree : ∀ n (r : R n), allowed n r → ∀ xs, interpret r xs ↔ W.rel r xs)
    (p : Sentence R k) (hp : p.val.Uses allowed) :
    FirstOrder.Language.Sentence.Realize W.Carrier (p.toFirstOrder) ↔
      @FirstOrder.Language.Sentence.Realize _ W.Carrier
        ({W with rel := interpret} : World R).structureOn p.toFirstOrder := by
  exact (p.realize_toFirstOrder W).trans <| (forall_congr' fun v =>
    (VariableFormula.realize_withRelations W interpret allowed agree p.val hp v).symm).trans
      (p.realize_toFirstOrder {W with rel := interpret}).symm

end VariableFormula

/-- Expressive inclusion of the `k`-variable fragment on one vocabulary. -/
def AbstractLogic.VariableLEOn (A : AbstractLogic.{u,w,s}) (R : Vocabulary.{u}) (k : ℕ) : Prop :=
  ∀ p : VariableFormula.Sentence R k, ∃ φ : A.Sentence R,
    ∀ W, A.Holds φ W ↔ FirstOrder.Language.Sentence.Realize W.Carrier p.toFirstOrder

/-- Expressive inclusion of the `k`-variable fragment on vocabularies of
arity at most `m`. -/
def AbstractLogic.VariableLE (A : AbstractLogic.{u,w,s}) (k m : ℕ) : Prop :=
  ∀ R, ArityBound R m → A.VariableLEOn R k

theorem AbstractLogic.FO_LE.variableLE {A : AbstractLogic.{u,w,s}} (h : A.FO_LE) (k m : ℕ) :
    A.VariableLE k m := fun R _ p => h R p.toFirstOrder

theorem fo_variableLE (k m : ℕ) : FirstOrderLogic.{u,w}.VariableLE k m :=
  fun _ _ p => ⟨p.toFirstOrder, fun _ => Iff.rfl⟩

end Lindstrom
