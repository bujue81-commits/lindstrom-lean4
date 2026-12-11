module

public import Lindstrom.FormulaBuilder
public import Lindstrom.FiniteReduct
public import Lindstrom.Relativization

@[expose] public section
open FirstOrder FirstOrder.Language
namespace Lindstrom

universe u w
inductive Aux (R : Vocabulary.{u}) : ℕ → Type u
  | copy (side : Bool) {n} (r : R n) : Aux R n
  | domain (side : Bool) : Aux R 1
  | level (i : Option ℕ) : Aux R 1
  | graph : Aux R 3

namespace Encoding
open Clause
variable {R : Vocabulary.{u}} {α : Type*}

def unary (r : Aux R 1) (x : α) := Clause.rel r (fun _ => x)
def edge (p a b : α) : Clause (Aux R) α :=
  let c : Clause (Aux R) α := Clause.rel .graph ![p,a,b]
  ⟨c.formula,fun W v => W.rel .graph ![v p,v a,v b], fun W v => by
    apply (c.correct W v).trans
    apply iff_of_eq
    apply congrArg (W.rel .graph)
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))) i⟩

abbrev old {β : Type*} (i : α) : α ⊕ β := .inl i
abbrev newVar : α ⊕ Unit := .inr ()
abbrev fresh (i : β) : α ⊕ β := .inr i

noncomputable def inc (p q : α) : Clause (Aux R) α := all <| all <|
  (edge (old (old p)) (old newVar) newVar).imp (edge (old (old q)) (old newVar) newVar)

noncomputable def functional (p : α) : Clause (Aux R) α :=
  allTuple (Fin 4) <| ((edge (old p) (fresh 0) (fresh 2)).conj
    (edge (old p) (fresh 1) (fresh 3))).imp
    ((eqv (fresh 0) (fresh 1)).iff (eqv (fresh 2) (fresh 3)))

noncomputable def preserves (r : RelSymbol R) (p : α) : Clause (Aux R) α :=
  allTuple (Fin r.1) <| allTuple (Fin r.1) <|
    (allOf (fun i : Fin r.1 => edge (old (old p)) (old (fresh i)) (fresh i))).imp
    ((Clause.rel (.copy false r.2) (fun i => old (fresh i))).iff
      (Clause.rel (.copy true r.2) fresh))

noncomputable def good (F : Finset (RelSymbol R)) (p : α) : Clause (Aux R) α :=
  (functional p).conj (allOf (fun r : F => preserves r.val p))

noncomputable def extend (side : Bool) (next : Option ℕ) (p : α) : Clause (Aux R) α :=
  all <| (unary (.domain side) newVar).imp <| ex <| ex <|
    (unary (.level next) (old newVar)).conj <|
    (unary (.domain (!side)) newVar).conj <|
    (inc (old (old (old p))) (old newVar)).conj
    (if side then edge (old newVar) newVar (old (old newVar))
      else edge (old newVar) (old (old newVar)) newVar)

noncomputable def inhabitedLevel (i : Option ℕ) : Clause (Aux R) Empty :=
  ex (unary (.level i) newVar)

noncomputable def step (F : Finset (RelSymbol R)) (i j : Option ℕ) : Clause (Aux R) Empty :=
  all <| (unary (.level i) newVar).imp <|
    (good F newVar).conj ((extend false j newVar).conj (extend true j newVar))

def marked (W : World (Aux R)) (r : Aux R 1) (x : W.Carrier) := W.rel r (fun _ => x)
def linked (W : World (Aux R)) (p a b : W.Carrier) := W.rel .graph ![p,a,b]

/-- Extensional semantics of the actual first-order clauses. -/
theorem eval_inc (W : World (Aux R)) (v : α → W.Carrier) (p q : α) :
    (inc (R := R) p q).eval W v ↔
      ∀ x y, linked W (v p) x y → linked W (v q) x y := by
  rfl

theorem eval_good (W : World (Aux R)) (v : α → W.Carrier) (F : Finset (RelSymbol R)) (p : α) :
    (good F p).eval W v ↔
    (∀ a b x y, linked W (v p) a x → linked W (v p) b y → (a=b ↔ x=y)) ∧
      ∀ r ∈ F, ∀ xs ys, (∀ i, linked W (v p) (xs i) (ys i)) →
        (W.rel (.copy false r.2) xs ↔ W.rel (.copy true r.2) ys) := by
  simp only [good, functional, preserves, Clause.conj, Clause.allOf, Clause.allTuple, Clause.imp,
    Clause.iff, Clause.eqv, edge, Clause.rel, linked, Function.comp_def,
     old, fresh, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨he,hr⟩
    exact ⟨fun a b x y ha hb => he ![a,b,x,y] ⟨ha,hb⟩,
      fun r h => hr ⟨r,h⟩⟩
  · rintro ⟨he,hr⟩
    exact ⟨fun z ⟨ha,hb⟩ => he _ _ _ _ ha hb,fun r => hr r.val r.property⟩

def ExtendsAt (W : World (Aux R)) (s : Bool) (j : Option ℕ) (p : W.Carrier) :=
  ∀ a, marked W (.domain s) a → ∃ q b, marked W (.level j) q ∧ marked W (.domain (!s)) b ∧
    (∀ x y, linked W p x y → linked W q x y) ∧
    (if s then linked W q b a else linked W q a b)

theorem eval_extend (W : World (Aux R)) (v : α → W.Carrier) (p : α) (s : Bool) (j : Option ℕ) :
    (extend s j p).eval W v ↔ ExtendsAt W s j (v p) := by
  cases s <;> simp [extend, ExtendsAt, Clause.all, Clause.ex, Clause.imp, Clause.conj, unary,
    edge, Clause.rel, eval_inc, linked, marked, Function.comp_def, 
    old, newVar]

end Encoding
end Lindstrom
