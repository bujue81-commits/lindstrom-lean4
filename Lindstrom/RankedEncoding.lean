module
public import Lindstrom.FiniteModels

@[expose] public section
open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Lindstrom.Encoding
universe u w s

/-- A single binary relation assigns levels to codes, with levels ordered on a unary domain. -/
inductive Ranked (R : Vocabulary.{u}) : Vocabulary.{u}
  | base {n} (r : Aux R n) : Ranked R n
  | index : Ranked R 1
  | before : Ranked R 2
  | atIndex : Ranked R 2

variable {R : Vocabulary.{u}} {α : Type*}

def core (W : World (Ranked R)) : World (Aux R) := W.reduct (fun _ => .base)

def isIndex (W : World (Ranked R)) (i : W.Carrier) := W.rel .index (fun _ => i)
def before (W : World (Ranked R)) (i j : W.Carrier) := W.rel .before ![i,j]
def atIndex (W : World (Ranked R)) (p i : W.Carrier) := W.rel .atIndex ![p,i]
def Index (W : World (Ranked R)) := {i : W.Carrier // isIndex W i}

def Immediate (W : World (Ranked R)) (i j : W.Carrier) :=
  before W i j ∧ ∀ k, isIndex W k → before W i k → ¬ before W k j

def ExtendsTo (W : World (Ranked R)) (s : Bool) (j p : W.Carrier) :=
  ∀ a, marked (core W) (.domain s) a → ∃ q b,
    atIndex W q j ∧ marked (core W) (.domain (!s)) b ∧
    (∀ x y, linked (core W) p x y → linked (core W) q x y) ∧
    (if s then linked (core W) q b a else linked (core W) q a b)

/-- Local conditions on one set of levels and the family of graph codes they index. -/
structure RankedSystem (W : World (Ranked R)) (F : Finset (RelSymbol R)) : Prop where
  compare : ∀ i j, isIndex W i → isIndex W j → i ≠ j → ¬ before W i j → before W j i
  start : ∃ i p, isIndex W i ∧ atIndex W p i ∧ ∀ j, isIndex W j → ¬ before W j i
  successor : ∀ i j, isIndex W i → isIndex W j → before W i j →
    ∃ k, isIndex W k ∧ Immediate W i k
  step : ∀ i j p, isIndex W i → isIndex W j → Immediate W i j → atIndex W p i →
    GoodAt (core W) F p ∧ ExtendsTo W false j p ∧ ExtendsTo W true j p

def liftClause (c : Clause (Aux R) α) : Clause (Ranked R) α where
  formula := (relHom (fun _ => Ranked.base)).onFormula c.formula
  eval W := c.eval (core W)
  correct W v := by
    let : (lang (Aux R)).Structure W.Carrier := (core W).structureOn
    let : (relHom (fun _ => Ranked.base)).IsExpansionOn W.Carrier :=
      { map_onRelation := fun r xs => by change W.rel (.base r) xs = W.rel (.base r) xs; rfl }
    exact ((relHom (fun _ => Ranked.base)).realize_onFormula c.formula).trans (c.correct (core W) v)

open Clause

def ix (i : α) : Clause (Ranked R) α := Clause.rel .index (fun _ => i)

def binary (r : Ranked R 2) (i j : α) : Clause (Ranked R) α :=
  let c := Clause.rel r ![i,j]
  ⟨c.formula, fun W v => W.rel r ![v i,v j], fun W v => by
    apply (c.correct W v).trans
    apply iff_of_eq
    apply congrArg (W.rel r)
    funext a
    exact Fin.cases rfl (Fin.cases rfl (fun b => Fin.elim0 b)) a⟩

def lt (i j : α) : Clause (Ranked R) α := binary .before i j
def alloc (p i : α) : Clause (Ranked R) α := binary .atIndex p i
def bot : Clause (Ranked R) α := ⟨⊥, fun _ _ => False, fun _ _ => Formula.realize_bot⟩
def neg (c : Clause (Ranked R) α) : Clause (Ranked R) α := c.imp bot

noncomputable def immediate (i j : α) : Clause (Ranked R) α :=
  (lt i j).conj (all ((ix newVar).imp ((lt (old i) newVar).imp (neg (lt newVar (old j))))))

noncomputable def extendTo (s : Bool) (j p : α) : Clause (Ranked R) α :=
  all <| (liftClause (unary (.domain s) newVar)).imp <| ex <| ex <|
    (alloc (old newVar) (old (old (old j)))).conj <|
    (liftClause (unary (.domain (!s)) newVar)).conj <|
    (liftClause (inc (old (old (old p))) (old newVar))).conj <|
    liftClause (if s then edge (old newVar) newVar (old (old newVar))
      else edge (old newVar) (old (old newVar)) newVar)

theorem eval_extendTo (W : World (Ranked R)) (v : α → W.Carrier) (s : Bool) (j p : α) :
    (extendTo s j p).eval W v ↔ ExtendsTo W s (v j) (v p) := by
  cases s <;> simp [extendTo, ExtendsTo, all, ex, imp, conj, liftClause, unary, alloc, binary,
    edge, Clause.rel, inc, linked, marked, atIndex, Function.comp_def, old, newVar]
  all_goals exact Iff.rfl

theorem eval_lift_good (W : World (Ranked R)) (v : α → W.Carrier)
    (F : Finset (RelSymbol R)) (p : α) :
    (liftClause (good F p)).eval W v ↔ GoodAt (core W) F (v p) :=
  eval_good (core W) v F p

/-- A first-order sentence presenting all the local conditions simultaneously. -/
noncomputable def rankedClause (F : Finset (RelSymbol R)) : Clause (Ranked R) Empty :=
  let compare := all <| all <|
    (ix (old newVar)).imp <| (ix newVar).imp <|
      (neg (eqv (old newVar) newVar)).imp <|
      (neg (lt (old newVar) newVar)).imp (lt newVar (old newVar))
  let start := ex <| ex <|
    (ix (old newVar)).conj <| (alloc newVar (old newVar)).conj <|
      all ((ix newVar).imp (neg (lt newVar (old (old newVar)))))
  let successor := all <| all <|
    (ix (old newVar)).imp <| (ix newVar).imp <| (lt (old newVar) newVar).imp <|
      ex ((ix newVar).conj (immediate (old (old newVar)) newVar))
  let step := all <| all <| all <|
    (ix (old (old newVar))).imp <| (ix (old newVar)).imp <|
      (immediate (old (old newVar)) (old newVar)).imp <|
      (alloc newVar (old (old newVar))).imp <|
      (liftClause (good F newVar)).conj <|
        (extendTo false (old newVar) newVar).conj (extendTo true (old newVar) newVar)
  compare.conj (start.conj (successor.conj step))

theorem rankedClause_correct (W : World (Ranked R)) (F : Finset (RelSymbol R)) :
    (rankedClause F).eval W default ↔ RankedSystem W F := by
  simp only [rankedClause, all, ex, imp, conj, neg, bot, ix, lt, alloc, binary, eqv, immediate,
    Clause.rel, old, newVar, Sum.elim_inl, Sum.elim_inr, eval_lift_good, eval_extendTo,
    Function.comp_def]
  exact ⟨fun ⟨c,i,s,t⟩ => ⟨c,i,s,t⟩, fun ⟨c,i,s,t⟩ => ⟨c,i,s,t⟩⟩

end Lindstrom.Encoding
