module
public import Lindstrom.ThreeVariablePartialIso
public import Lindstrom.PebbleProfiles

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom.PairEncoding

variable {R : Vocabulary} {n k : ℕ}

def endpointFormula (C : PairEncoding R) (right : Bool) (i j : Fin k) : VariableFormula R k :=
  (VariableFormula.rel (if right then C.rightLink else C.leftLink) ![i,j]).and
    (.rel (C.side right) (fun _ => j))

theorem realize_endpointFormula (C : PairEncoding R) (W : World R) (right : Bool)
    (v : Fin k → W.Carrier) (i j : Fin k) :
    VariableFormula.Realize W v (C.endpointFormula right i j) ↔
      (C.endpoint right).Eval W (v i) (v j) := by
  rw [endpointFormula, VariableFormula.realize_and, C.eval_endpoint]
  have h : v ∘ (![i,j] : Fin 2 → Fin k) = ![v i,v j] := by
    funext a
    fin_cases a <;> rfl
  simp only [VariableFormula.Realize, h]
  rfl

/-- Quantify the next endpoint in the free name, then recycle the name of
the corresponding pair code. The final atom uses only the endpoint names. -/
def tuplePullbackFormula (C : PairEncoding R) (right : Bool) (r : R n) :
    List (Fin n) → (Fin n → Fin k) → Fin k → VariableFormula R k
  | [], names, _ => .rel r names
  | i :: rest, names, free =>
    ((C.endpointFormula right (names i) free).and
      (C.tuplePullbackFormula right r rest (Equiv.swap (names i) free ∘ names) (names i))).ex free

private theorem assign_endpoint {X : Type*} (v : Fin k → X) (names : Fin n → Fin k)
    (i : Fin n) (free : Fin k) (a : X) (inj : Function.Injective names)
    (fresh : ∀ j, names j ≠ free) :
    Function.update v free a ∘ (Equiv.swap (names i) free ∘ names) =
      Function.update (v ∘ names) i a := by
  funext j
  by_cases e : j = i
  · subst j
    simp
  · simp [e, Equiv.swap_apply_of_ne_of_ne (inj.ne e) (fresh j), fresh j]

/-- The formula evaluates the relation on the uniquely determined endpoints.
The assignment already contains endpoint values for processed coordinates and
pair codes for the remaining coordinates. -/
theorem realize_tuplePullbackFormula (C : PairEncoding R) (W : World R) (right : Bool) (r : R n)
    (todo : List (Fin n)) (names : Fin n → Fin k) (free : Fin k) (v : Fin k → W.Carrier)
    (pairs values : Fin n → W.Carrier)
    (unique : ∀ p x y, (C.endpoint right).Eval W p x → (C.endpoint right).Eval W p y → x = y)
    (ends : ∀ i, (C.endpoint right).Eval W (pairs i) (values i))
    (distinct : todo.Nodup) (inj : Function.Injective names) (fresh : ∀ j, names j ≠ free)
    (remaining : ∀ i ∈ todo, v (names i) = pairs i)
    (processed : ∀ i ∉ todo, v (names i) = values i) :
    VariableFormula.Realize W v (C.tuplePullbackFormula right r todo names free) ↔ W.rel r values := by
  induction todo generalizing names free v with
  | nil =>
    have h : v ∘ names = values := funext fun i => processed i (List.not_mem_nil)
    change W.rel r (v ∘ names) ↔ W.rel r values
    rw [h]
  | cons i rest ih =>
    have hi := List.nodup_cons.1 distinct
    have atPair := remaining i (List.mem_cons_self)
    rw [tuplePullbackFormula, VariableFormula.realize_ex]
    have continued :
        VariableFormula.Realize W (Function.update v free (values i))
          (C.tuplePullbackFormula right r rest (Equiv.swap (names i) free ∘ names) (names i)) ↔
            W.rel r values := by
      apply ih _ _ _ hi.2 ((Equiv.swap (names i) free).injective.comp inj)
      · intro j h
        apply fresh j
        apply (Equiv.swap (names i) free).injective
        exact h.trans (Equiv.swap_apply_right (names i) free).symm
      · intro j hj
        have e : j ≠ i := fun e => hi.1 (e ▸ hj)
        change (Function.update v free (values i) ∘ (Equiv.swap (names i) free ∘ names)) j = _
        rw [assign_endpoint v names i free (values i) inj fresh, Function.update_of_ne e]
        exact remaining j (List.mem_cons_of_mem _ hj)
      · intro j hj
        change (Function.update v free (values i) ∘ (Equiv.swap (names i) free ∘ names)) j = _
        rw [assign_endpoint v names i free (values i) inj fresh]
        by_cases e : j = i
        · subst j
          simp
        · rw [Function.update_of_ne e]
          exact processed j (fun h => (List.mem_cons.1 h).elim e hj)
    have evaluates (x : W.Carrier) :
        VariableFormula.Realize W (Function.update v free x) (C.endpointFormula right (names i) free) ↔
          (C.endpoint right).Eval W (pairs i) x := by
      rw [C.realize_endpointFormula, Function.update_of_ne (fresh i), Function.update_self, atPair]
    constructor
    · rintro ⟨x,h⟩
      obtain ⟨hx,rest⟩ := (VariableFormula.realize_and ..).1 h
      have e := unique _ _ _ ((evaluates x).1 hx) (ends i)
      exact continued.1 (e ▸ rest)
    · intro h
      exact ⟨values i,(VariableFormula.realize_and ..).2
        ⟨(evaluates _).2 (ends i),continued.2 h⟩⟩

/-- One spare name suffices to test whether all pair codes have a common map. -/
def commonMapFormula (C : PairEncoding R) (names : Fin n → Fin k) (free : Fin k) :
    VariableFormula R k :=
  (VariableFormula.conjunction ((List.finRange n).map
    (fun i => VariableFormula.rel C.member ![free,names i]))).ex free

theorem realize_commonMapFormula (C : PairEncoding R) (W : World R)
    (names : Fin n → Fin k) (free : Fin k) (v : Fin k → W.Carrier)
    (fresh : ∀ i, names i ≠ free) :
    VariableFormula.Realize W v (C.commonMapFormula names free) ↔
      ∃ f, ∀ i, W.rel C.member ![f,v (names i)] := by
  rw [commonMapFormula, VariableFormula.realize_ex]
  apply exists_congr
  intro f
  rw [VariableFormula.realize_conjunction]
  have eval (i : Fin n) :
      Function.update v free f ∘ (![free,names i] : Fin 2 → Fin k) = ![f,v (names i)] := by
    funext j
    fin_cases j
    · exact Function.update_self _ _ _
    · exact Function.update_of_ne (fresh i) _ _
  simp only [List.mem_map, List.mem_finRange, true_and]
  constructor
  · intro h i
    have hi := h _ ⟨i,rfl⟩
    exact eval i ▸ hi
  · rintro h _ ⟨i,rfl⟩
    change W.rel C.member (Function.update v free f ∘ ![free,names i])
    rw [eval]
    exact h i

def tupleName (bound : n < k) : Fin n → Fin k := Fin.castLE bound.le
def freeName (bound : n < k) : Fin k := ⟨n,bound⟩

private theorem tupleName_ne_free (bound : n < k) (i : Fin n) :
    tupleName bound i ≠ freeName bound := fun e => (Nat.ne_of_lt i.isLt) (congrArg Fin.val e)

/-- A relation of arity `n` is preserved by each coded partial map using
`n + 1` names. The two pulls back to the pair codes are separate subformulas. -/
def tuplePreservationClause (C : PairEncoding R) (l r : R n) (bound : n < k) :
    VariableFormula.Sentence R k :=
  let names := tupleName bound
  let free := freeName bound
  let body := (C.commonMapFormula names free).imp
    ((C.tuplePullbackFormula false l (List.finRange n) names free).iff
      (C.tuplePullbackFormula true r (List.finRange n) names free))
  VariableFormula.universalClosure body body.scoped_univ

theorem realize_tuplePreservationClause (C : PairEncoding R) (W : World R)
    (l r : R n) (bound : n < k)
    (leftUnique : Sentence.Realize W.Carrier (C.endpointClause false).toFirstOrder)
    (rightUnique : Sentence.Realize W.Carrier (C.endpointClause true).toFirstOrder)
    (total : ∀ f p, W.rel C.member ![f,p] →
      ∃ x y, (C.endpoint false).Eval W p x ∧ (C.endpoint true).Eval W p y) :
    Sentence.Realize W.Carrier (C.tuplePreservationClause l r bound).toFirstOrder ↔
      ∀ f (xs ys : Fin n → W.Carrier), (∀ i, C.Graph W f (xs i) (ys i)) →
        (W.rel l xs ↔ W.rel r ys) := by
  classical
  let names := tupleName bound
  let free := freeName bound
  have injective : Function.Injective names := Fin.castLE_injective _
  have fresh : ∀ i, names i ≠ free := tupleName_ne_free bound
  have eval (b : Bool) (s : R n) (v : Fin k → W.Carrier) (xs : Fin n → W.Carrier)
      (unique : Sentence.Realize W.Carrier (C.endpointClause b).toFirstOrder)
      (ends : ∀ i, (C.endpoint b).Eval W (v (names i)) (xs i)) :
      VariableFormula.Realize W v (C.tuplePullbackFormula b s (List.finRange n) names free) ↔
        W.rel s xs :=
    C.realize_tuplePullbackFormula W b s _ names free v _ xs ((C.realize_endpointClause W b).1 unique)
      ends (List.nodup_finRange n) injective fresh (fun _ _ => rfl)
      (fun i hi => (hi (List.mem_finRange i)).elim)
  rw [tuplePreservationClause, VariableFormula.realize_universalClosure]
  change (∀ v, VariableFormula.Realize W v (C.commonMapFormula names free) →
    VariableFormula.Realize W v ((C.tuplePullbackFormula false l (List.finRange n) names free).iff
      (C.tuplePullbackFormula true r (List.finRange n) names free))) ↔ _
  simp only [C.realize_commonMapFormula W names free _ fresh, VariableFormula.realize_iff]
  constructor
  · intro h f xs ys matched
    choose ps hm hx hy using matched
    let v := Function.extend names ps (fun _ => Classical.choice W.inhabited)
    have he (i : Fin n) : v (names i) = ps i :=
      injective.extend_apply ps (fun _ => Classical.choice W.inhabited) i
    have hs := h v ⟨f,fun i => by simpa only [he i] using hm i⟩
    exact (eval false l v xs leftUnique (fun i => by simpa only [he i] using hx i)).symm.trans
      (hs.trans (eval true r v ys rightUnique (fun i => by simpa only [he i] using hy i)))
  · rintro h v ⟨f,member⟩
    choose xs ys hx hy using fun i => total f (v (names i)) (member i)
    exact (eval false l v xs leftUnique hx).trans
      ((h f xs ys (fun i => ⟨v (names i),member i,hx i,hy i⟩)).trans
        (eval true r v ys rightUnique hy).symm)

/-- Every member code of a map has an endpoint on each side. -/
def memberEndpointsClause (C : PairEncoding R) : VariableFormula.Sentence R 3 :=
  RelationExpression.inclusion (.atom C.member)
    ((RelationExpression.atom C.member).comp
      ((C.endpoint false).domain.meet (C.endpoint true).domain))

theorem realize_memberEndpointsClause (C : PairEncoding R) (W : World R) :
    Sentence.Realize W.Carrier C.memberEndpointsClause.toFirstOrder ↔
      ∀ f p, W.rel C.member ![f,p] →
        ∃ x y, (C.endpoint false).Eval W p x ∧ (C.endpoint true).Eval W p y := by
  rw [memberEndpointsClause, RelationExpression.realize_inclusion]
  constructor
  · intro h f p member
    obtain ⟨q,_,⟨eq,x,hx⟩,⟨_,y,hy⟩⟩ := h f p member
    exact ⟨x,y,eq ▸ hx,eq ▸ hy⟩
  · intro h f p member
    obtain ⟨x,y,hx,hy⟩ := h f p member
    exact ⟨p,member,⟨rfl,x,hx⟩,⟨rfl,y,hy⟩⟩

end Lindstrom.PairEncoding
