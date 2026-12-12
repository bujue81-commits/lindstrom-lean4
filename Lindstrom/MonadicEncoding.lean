module
public import Lindstrom.MonadicTypes
public import Lindstrom.PebbleProfiles
public import Lindstrom.PebbleRelativization
public import Mathlib.Logic.Encodable.Basic

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom.Monadic
universe u w
variable {R : Vocabulary.{u}} {F : Finset (RelSymbol R)}

/-- The auxiliary vocabulary stays at most unary. Markers name individual
realizations of each supported unary type in both sides. -/
inductive Aux (R : Vocabulary.{u}) (T : Type u) : Vocabulary.{u}
  | copy (b : Bool) {n : ℕ} (r : R n) : Aux R T n
  | side (b : Bool) : Aux R T 1
  | marker (t : T) (i : ℕ) : Aux R T 1

abbrev Code (R : Vocabulary.{u}) (F : Finset (RelSymbol R)) := Aux R (UnaryType F)

theorem aux_bound (arity : ArityBound R 1) : ArityBound (Code R F) 1 := by
  intro n r
  cases r with
  | copy _ r => exact arity r
  | _ => decide

abbrev copy (b : Bool) (n : ℕ) (r : R n) : Code R F n := .copy b r

theorem copy_injective (b : Bool) (n : ℕ) : Function.Injective (copy (F := F) b n) := by
  intro r s h
  cases h
  rfl

abbrev side (W : World (Code R F)) (b : Bool) (x : W.Carrier) := W.rel (.side b) (fun _ => x)
abbrev mark (W : World (Code R F)) (t : UnaryType F) (n : ℕ) (x : W.Carrier) :=
  W.rel (.marker t n) (fun _ => x)

/-- Whether an element has the given type in the designated copy. -/
def fits (W : World (Code R F)) (b : Bool) (t : UnaryType F) (x : W.Carrier) : Prop :=
  ∀ r : Subvocab F 1, W.rel (.copy b r.val) (fun _ => x) ↔ r ∈ t

abbrev MarkedType (W : World (Code R F)) (b : Bool) (t : UnaryType F) (i : ℕ) :=
  ∃ x, side W b x ∧ mark W t i x

def sideWorld (W : World.{u,w} (Code R F)) (b : Bool)
    (h : Nonempty (domainOf W (.side b))) : World.{u,w} R :=
  (World.pack (Code R F) (domainOf W (.side b))).reduct (copy b)

open VariableFormula

abbrev CodeFormula (R : Vocabulary.{u}) (F : Finset (RelSymbol R)) :=
  VariableFormula (Code R F) 2

def atom (r : Code R F 1) (i : Fin 2) : CodeFormula R F := .rel r (fun _ => i)

noncomputable def color (b : Bool) (t : UnaryType F) (i : Fin 2) : CodeFormula R F :=
  VariableFormula.diagram (fun r : Subvocab F 1 => atom (F := F) (.copy b r.val) i) t

theorem realize_color (W : World (Code R F)) (b : Bool) (t : UnaryType F)
    (i : Fin 2) (v : Fin 2 → W.Carrier) :
    Realize W v (color b t i) ↔ fits W b t (v i) := by
  rw [color,VariableFormula.realize_diagram]
  rfl

def tagged (b : Bool) (t : UnaryType F) (n : ℕ) (i : Fin 2) : CodeFormula R F :=
  (atom (.side b) i).and (atom (.marker t n) i)

theorem realize_tagged (W : World (Code R F)) (b : Bool) (t : UnaryType F)
    (n : ℕ) (i : Fin 2) (v : Fin 2 → W.Carrier) :
    Realize W v (tagged b t n i) ↔ side W b (v i) ∧ mark W t n (v i) := by
  rw [tagged,realize_and]
  rfl

def someTagged (b : Bool) (t : UnaryType F) (n : ℕ) : CodeFormula R F := (tagged b t n 0).ex 0

theorem realize_someTagged (W : World (Code R F)) (b : Bool) (t : UnaryType F)
    (n : ℕ) (v : Fin 2 → W.Carrier) :
    Realize W v (someTagged b t n) ↔ MarkedType W b t n := by
  simp only [someTagged,realize_ex,realize_tagged,Function.update_self,MarkedType]

def earlierUnmarked (t : UnaryType F) (n : ℕ) (i : Fin 2) : CodeFormula R F :=
  conjunction ((List.range n).map (fun j => (atom (.marker t j) i).not))

theorem realize_earlierUnmarked (W : World (Code R F)) (t : UnaryType F)
    (n : ℕ) (i : Fin 2) (v : Fin 2 → W.Carrier) :
    Realize W v (earlierUnmarked t n i) ↔ ∀ j < n, ¬ mark W t j (v i) := by
  simp [earlierUnmarked,realize_conjunction,atom,Realize,Function.comp_def]

/-- Clause indices for the countable marker theory. -/
inductive Requirement (T : Type u) where
  | typing (b : Bool) (t : T) (n : ℕ)
  | unique (b : Bool) (t : T) (n : ℕ)
  | apart (b : Bool) (t : T) (n m : ℕ)
  | covered (b : Bool) (t : T) (n : ℕ)
  | sync (t : T) (n : ℕ)

instance [Countable T] : Countable (Requirement T) := by
  let encode : Requirement T → ((Bool × T × ℕ) × Fin 3) ⊕ (Bool × T × ℕ × ℕ) ⊕ (T × ℕ)
    | .typing b t n => .inl ((b,t,n),0)
    | .unique b t n => .inl ((b,t,n),1)
    | .covered b t n => .inl ((b,t,n),2)
    | .apart b t n m => .inr (.inl (b,t,n,m))
    | .sync t n => .inr (.inr (t,n))
  apply Function.Injective.countable (f := encode)
  intro a b h
  cases a <;> cases b <;> simp_all [encode]

def Requirement.height {T : Type*} : Requirement T → ℕ
  | .typing _ _ n | .unique _ _ n | .covered _ _ n | .sync _ n => n+1
  | .apart _ _ n m => max n m+1

def Requirement.Holds (W : World (Code R F)) : Requirement (UnaryType F) → Prop
  | .typing b t n => ∀ x, side W b x ∧ mark W t n x → fits W b t x
  | .unique b t n => ∀ x y, (side W b x ∧ mark W t n x) ∧ (side W b y ∧ mark W t n y) → x = y
  | .apart b t n m => n ≠ m → ∀ x, side W b x ∧ mark W t n x → ¬ mark W t m x
  | .covered b t n => ∀ x, (side W b x ∧ fits W b t x) ∧ (∀ j < n, ¬ mark W t j x) → MarkedType W b t n
  | .sync t n => MarkedType W false t n ↔ MarkedType W true t n

noncomputable def Requirement.formula : Requirement (UnaryType F) → CodeFormula R F
  | .typing b t n => (tagged b t n 0).imp (color b t 0)
  | .unique b t n => ((tagged b t n 0).and (tagged b t n 1)).imp (.equal 0 1)
  | .apart b t n m =>
    if n = m then VariableFormula.falsum.not else (tagged b t n 0).imp (atom (.marker t m) 0).not
  | .covered b t n => (((atom (.side b) 0).and (color b t 0)).and (earlierUnmarked t n 0)).imp
      (someTagged b t n)
  | .sync t n => (someTagged false t n).iff (someTagged true t n)

noncomputable def Requirement.sentence (s : Requirement (UnaryType F)) :
    VariableFormula.Sentence (Code R F) 2 :=
  universalClosure s.formula s.formula.scoped_univ

theorem Requirement.realize_sentence (W : World (Code R F)) (s : Requirement (UnaryType F)) :
    FirstOrder.Language.Sentence.Realize W.Carrier s.sentence.toFirstOrder ↔ s.Holds W := by
  unfold sentence
  rw [realize_universalClosure]
  cases s with
  | typing b t n =>
    simp only [formula, VariableFormula.Realize, Holds]
    change (∀ v, Realize W v (tagged b t n 0) → Realize W v (color b t 0)) ↔ _
    simp only [realize_tagged,realize_color]
    exact ⟨fun h x => h (fun _ => x),fun h v => h (v 0)⟩
  | unique b t n =>
    change (∀ v, Realize W v ((tagged b t n 0).and (tagged b t n 1)) → v 0 = v 1) ↔ _
    simp only [realize_and,realize_tagged,Holds]
    exact ⟨fun h x y hxy => h ![x,y] hxy,fun h v => h (v 0) (v 1)⟩
  | apart b t n m =>
    by_cases e : n = m
    · simp [formula,e,Holds,VariableFormula.Realize]
    · simp only [formula,e,ite_false,Holds]
      change (∀ v, Realize W v (tagged b t n 0) → ¬ mark W t m (v 0)) ↔ _
      simp only [realize_tagged]
      exact ⟨fun h _ x => h (fun _ => x),fun h v => h e (v 0)⟩
  | covered b t n =>
    change (∀ v, Realize W v (((atom (.side b) 0).and (color b t 0)).and
        (earlierUnmarked t n 0)) → Realize W v (someTagged b t n)) ↔ _
    simp only [realize_and,realize_color,realize_earlierUnmarked,realize_someTagged,Holds]
    exact ⟨fun h x => h (fun _ => x),fun h v => h (v 0)⟩
  | sync t n =>
    simp only [formula,realize_iff,realize_someTagged,Holds]
    exact ⟨fun h => h (fun _ => Classical.choice W.inhabited),fun h _ => h⟩

end Lindstrom.Monadic
