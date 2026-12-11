module
public import Mathlib.Computability.PartrecCode

@[expose] public section
namespace Lindstrom.FiniteComputation

open Nat.Partrec (Code)

/-- The primitive recursive basis used by Mathlib, as data for constructing
first-order descriptions of computations. -/
inductive Program
  | zero | succ | left | right
  | pair (f g : Program)
  | comp (f g : Program)
  | prec (f g : Program)
  deriving DecidableEq

namespace Program

def toCode : Program → Code
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .pair f g => .pair f.toCode g.toCode
  | .comp f g => .comp f.toCode g.toCode
  | .prec f g => .prec f.toCode g.toCode

theorem toCode_injective : Function.Injective toCode := by
  intro p
  induction p <;> intro q h <;> cases q <;> simp_all [toCode]
  all_goals
    rename_i f₁ g₁ f₂ g₂ hf hg
    exact ⟨hf rfl,hg rfl⟩

def tag (p : Program) : ℕ := Encodable.encode p.toCode

theorem tag_injective : Function.Injective tag :=
  Encodable.encode_injective.comp toCode_injective

def eval : Program → ℕ → ℕ
  | .zero, _ => 0
  | .succ, x => x+1
  | .left, x => x.unpair.1
  | .right, x => x.unpair.2
  | .pair f g, x => Nat.pair (f.eval x) (g.eval x)
  | .comp f g, x => f.eval (g.eval x)
  | .prec f g, x => (x.unpair.2).rec (f.eval x.unpair.1)
      (fun k y => g.eval (Nat.pair x.unpair.1 (Nat.pair k y)))

@[simp] theorem eval_prec_zero (f g : Program) (z : ℕ) :
    (.prec f g : Program).eval (Nat.pair z 0) = f.eval z := by
  simp [eval]

@[simp] theorem eval_prec_succ (f g : Program) (z k : ℕ) :
    (.prec f g : Program).eval (Nat.pair z (k+1)) =
      g.eval (Nat.pair z (Nat.pair k ((.prec f g : Program).eval (Nat.pair z k)))) := by
  simp [eval]

theorem of_primrec {f : ℕ → ℕ} (h : Nat.Primrec f) : ∃ p : Program, p.eval = f := by
  induction h with
  | zero => exact ⟨.zero,rfl⟩
  | succ => exact ⟨.succ,rfl⟩
  | left => exact ⟨.left,rfl⟩
  | right => exact ⟨.right,rfl⟩
  | pair _ _ hf hg =>
    obtain ⟨f,rfl⟩ := hf
    obtain ⟨g,rfl⟩ := hg
    exact ⟨.pair f g,rfl⟩
  | comp _ _ hf hg =>
    obtain ⟨f,rfl⟩ := hf
    obtain ⟨g,rfl⟩ := hg
    exact ⟨.comp f g,rfl⟩
  | prec _ _ hf hg =>
    obtain ⟨f,rfl⟩ := hf
    obtain ⟨g,rfl⟩ := hg
    exact ⟨.prec f g,rfl⟩

end Program

/-- The bound includes the program tag as well as both numeric arguments. -/
def Fits (B : ℕ) (p : Program) (x y : ℕ) : Prop := p.tag ≤ B ∧ x ≤ B ∧ y ≤ B

theorem Fits.mono {A B : ℕ} {p : Program} {x y : ℕ} (h : Fits A p x y) (le : A ≤ B) :
    Fits B p x y := ⟨h.1.trans le,h.2.1.trans le,h.2.2.trans le⟩

/-- A primitive recursive computation whose entire certificate fits in
the indicated initial segment, including the inputs to all recursive calls. -/
inductive Evaluation (B : ℕ) : Program → ℕ → ℕ → Prop
  | zero {x} : Fits B .zero x 0 → Evaluation B .zero x 0
  | succ {x} : Fits B .succ x (x+1) → Evaluation B .succ x (x+1)
  | left {z k} : Fits B .left (Nat.pair z k) z → Evaluation B .left (Nat.pair z k) z
  | right {z k} : Fits B .right (Nat.pair z k) k → Evaluation B .right (Nat.pair z k) k
  | pair {f g x a b} : Fits B (.pair f g) x (Nat.pair a b) →
      Evaluation B f x a → Evaluation B g x b → Evaluation B (.pair f g) x (Nat.pair a b)
  | comp {f g x a y} : Fits B (.comp f g) x y →
      Evaluation B g x a → Evaluation B f a y → Evaluation B (.comp f g) x y
  | precZero {f g z y} : Fits B (.prec f g) (Nat.pair z 0) y →
      Evaluation B f z y → Evaluation B (.prec f g) (Nat.pair z 0) y
  | precSucc {f g z k a y} : Fits B (.prec f g) (Nat.pair z (k+1)) y →
      Evaluation B (.prec f g) (Nat.pair z k) a →
      Evaluation B g (Nat.pair z (Nat.pair k a)) y → Evaluation B (.prec f g) (Nat.pair z (k+1)) y

namespace Evaluation

theorem fits {B : ℕ} {p : Program} {x y : ℕ} (h : Evaluation B p x y) : Fits B p x y := by
  cases h <;> assumption

theorem mono {A B : ℕ} {p : Program} {x y : ℕ} (h : Evaluation A p x y) (le : A ≤ B) :
    Evaluation B p x y := by
  induction h with
  | zero h => exact .zero (h.mono le)
  | succ h => exact .succ (h.mono le)
  | left h => exact .left (h.mono le)
  | right h => exact .right (h.mono le)
  | pair h _ _ h₁ h₂ => exact .pair (h.mono le) h₁ h₂
  | comp h _ _ h₁ h₂ => exact .comp (h.mono le) h₁ h₂
  | precZero h _ h₁ => exact .precZero (h.mono le) h₁
  | precSucc h _ _ h₁ h₂ => exact .precSucc (h.mono le) h₁ h₂

theorem sound {B : ℕ} {p : Program} {x y : ℕ} (h : Evaluation B p x y) : p.eval x = y := by
  induction h with
  | zero _ => rfl
  | succ _ => rfl
  | left _ => simp [Program.eval]
  | right _ => simp [Program.eval]
  | pair _ _ _ hf hg => simp only [Program.eval,hf,hg]
  | comp _ _ _ hg hf => simp only [Program.eval,hg,hf]
  | precZero _ _ hf => simpa only [Program.eval_prec_zero] using hf
  | precSucc _ _ _ hprev hg => simpa only [Program.eval_prec_succ,hprev] using hg

/-- Each total primitive recursive computation has a certificate with
some finite bound. The bound need not be uniform across inputs. -/
theorem exists_bound (p : Program) (x : ℕ) : ∃ B, Evaluation B p x (p.eval x) := by
  let bound (p : Program) (x y : ℕ) := max p.tag (max x y)
  have fit (p : Program) (x y : ℕ) : Fits (bound p x y) p x y := by
    dsimp [bound,Fits]
    omega
  induction p generalizing x with
  | zero => exact ⟨bound .zero x 0,.zero (fit .zero x 0)⟩
  | succ => exact ⟨bound .succ x (x+1),.succ (fit .succ x (x+1))⟩
  | left =>
    refine ⟨bound .left x x.unpair.1,?_⟩
    have h : Fits (bound .left x x.unpair.1) .left (Nat.pair x.unpair.1 x.unpair.2) x.unpair.1 := by
      simpa only [Nat.pair_unpair] using fit .left x x.unpair.1
    simpa only [Nat.pair_unpair,Program.eval] using Evaluation.left h
  | right =>
    refine ⟨bound .right x x.unpair.2,?_⟩
    have h : Fits (bound .right x x.unpair.2) .right (Nat.pair x.unpair.1 x.unpair.2) x.unpair.2 := by
      simpa only [Nat.pair_unpair] using fit .right x x.unpair.2
    simpa only [Nat.pair_unpair,Program.eval] using Evaluation.right h
  | pair f g hf hg =>
    obtain ⟨A,hA⟩ := hf x
    obtain ⟨B,hB⟩ := hg x
    let need := bound (.pair f g) x (Nat.pair (f.eval x) (g.eval x))
    refine ⟨max need (max A B),.pair ((fit _ _ _).mono (le_max_left _ _)) ?_ ?_⟩
    · exact hA.mono ((le_max_left A B).trans (le_max_right _ _))
    · exact hB.mono ((le_max_right A B).trans (le_max_right _ _))
  | comp f g hf hg =>
    obtain ⟨A,hA⟩ := hg x
    obtain ⟨B,hB⟩ := hf (g.eval x)
    let need := bound (.comp f g) x (f.eval (g.eval x))
    refine ⟨max need (max A B),.comp (a := g.eval x) ((fit _ _ _).mono (le_max_left _ _)) ?_ ?_⟩
    · exact hA.mono ((le_max_left A B).trans (le_max_right _ _))
    · exact hB.mono ((le_max_right A B).trans (le_max_right _ _))
  | prec f g hf hg =>
    suffices h : ∀ z k, ∃ B, Evaluation B (.prec f g) (Nat.pair z k)
        ((.prec f g : Program).eval (Nat.pair z k)) by
      simpa only [Nat.pair_unpair] using h x.unpair.1 x.unpair.2
    intro z k
    induction k with
    | zero =>
      rw [Program.eval_prec_zero]
      obtain ⟨B,hB⟩ := hf z
      let need := bound (.prec f g) (Nat.pair z 0) (f.eval z)
      exact ⟨max need B,.precZero ((fit _ _ _).mono (le_max_left _ _)) (hB.mono (le_max_right _ _))⟩
    | succ k ih =>
      rw [Program.eval_prec_succ]
      obtain ⟨A,hA⟩ := ih
      let a := (.prec f g : Program).eval (Nat.pair z k)
      let arg := Nat.pair z (Nat.pair k a)
      obtain ⟨B,hB⟩ := hg arg
      let need := bound (.prec f g) (Nat.pair z (k+1)) (g.eval arg)
      refine ⟨max need (max A B),.precSucc (a := a) ((fit _ _ _).mono (le_max_left _ _)) ?_ ?_⟩
      · exact hA.mono ((le_max_left A B).trans (le_max_right _ _))
      · exact hB.mono ((le_max_right A B).trans (le_max_right _ _))

end Evaluation

/-- One unfolding of an evaluation, with all at most two immediate computation
steps required to belong to the supplied graph. -/
def Rule (G : Program → ℕ → ℕ → Prop) (p : Program) (x y : ℕ) : Prop :=
  match p with
  | .zero => y = 0
  | .succ => x+1 = y
  | .left => ∃ k, Nat.pair y k = x
  | .right => ∃ z, Nat.pair z y = x
  | .pair f g => ∃ a b, G f x a ∧ G g x b ∧ Nat.pair a b = y
  | .comp f g => ∃ a, G g x a ∧ G f a y
  | .prec f g => ∃ z k, Nat.pair z k = x ∧ match k with
    | 0 => G f z y
    | j+1 => ∃ a, G (.prec f g) (Nat.pair z j) a ∧ G g (Nat.pair z (Nat.pair j a)) y

def Local (G : Program → ℕ → ℕ → Prop) (p : Program) : Prop :=
  ∀ x y, G p x y → Rule G p x y

def Checks (G : Program → ℕ → ℕ → Prop) : Program → Prop
  | .pair f g => Local G (.pair f g) ∧ Checks G f ∧ Checks G g
  | .comp f g => Local G (.comp f g) ∧ Checks G f ∧ Checks G g
  | .prec f g => Local G (.prec f g) ∧ Checks G f ∧ Checks G g
  | .zero => Local G .zero
  | .succ => Local G .succ
  | .left => Local G .left
  | .right => Local G .right

theorem Evaluation.local (B : ℕ) (p : Program) : Local (Evaluation B) p := by
  intro x y h
  cases h with
  | zero _ => rfl
  | succ _ => rfl
  | left _ => exact ⟨_,rfl⟩
  | right _ => exact ⟨_,rfl⟩
  | pair _ hf hg => exact ⟨_,_,hf,hg,rfl⟩
  | comp _ hg hf => exact ⟨_,hg,hf⟩
  | precZero _ hf => exact ⟨_,0,rfl,hf⟩
  | precSucc _ prev next => exact ⟨_,_+1,rfl,_,prev,next⟩

theorem Evaluation.checks (B : ℕ) (p : Program) : Checks (Evaluation B) p := by
  induction p <;> first | exact Evaluation.local B _ | exact ⟨Evaluation.local B _,by assumption,by assumption⟩

/-- Every bounded graph satisfying these local rules gives authentic
computation certificates. The recursive case descends on the numeric argument. -/
theorem Evaluation.of_checks {G : Program → ℕ → ℕ → Prop} {B : ℕ}
    (fits : ∀ p x y, G p x y → Fits B p x y) {p : Program} (h : Checks G p)
    {x y : ℕ} (hxy : G p x y) : Evaluation B p x y := by
  induction p generalizing x y with
  | zero =>
    have r : Rule G .zero x y := h _ _ hxy
    obtain rfl : y = 0 := r
    exact .zero (fits _ _ _ hxy)
  | succ =>
    have r : Rule G .succ x y := h _ _ hxy
    obtain rfl : x+1 = y := r
    exact .succ (fits _ _ _ hxy)
  | left =>
    obtain ⟨k,rfl⟩ := (show Rule G .left x y from h _ _ hxy)
    exact .left (fits _ _ _ hxy)
  | right =>
    obtain ⟨z,rfl⟩ := (show Rule G .right x y from h _ _ hxy)
    exact .right (fits _ _ _ hxy)
  | pair f g hf hg =>
    obtain ⟨a,b,ha,hb,rfl⟩ := h.1 _ _ hxy
    exact .pair (fits _ _ _ hxy) (hf h.2.1 ha) (hg h.2.2 hb)
  | comp f g hf hg =>
    obtain ⟨a,ha,hb⟩ := h.1 _ _ hxy
    exact .comp (fits _ _ _ hxy) (hg h.2.2 ha) (hf h.2.1 hb)
  | prec f g hf hg =>
    suffices aux : ∀ z k y, G (.prec f g) (Nat.pair z k) y →
        Evaluation B (.prec f g) (Nat.pair z k) y by
      simpa only [Nat.pair_unpair] using aux x.unpair.1 x.unpair.2 y
        (by simpa only [Nat.pair_unpair] using hxy)
    intro z k
    induction k with
    | zero =>
      intro y hxy
      obtain ⟨z',k',eq,step⟩ := h.1 _ _ hxy
      obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.1 eq
      exact .precZero (fits _ _ _ hxy) (hf h.2.1 step)
    | succ k ih =>
      intro y hxy
      obtain ⟨z',k',eq,step⟩ := h.1 _ _ hxy
      obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.1 eq
      obtain ⟨a,prev,next⟩ := step
      exact .precSucc (fits _ _ _ hxy) (ih a prev) (hg h.2.2 next)

end Lindstrom.FiniteComputation
