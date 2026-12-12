module
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace Lindstrom
variable {X Y T : Type*}

/-- A finite partial bijection preserving a partition of the two carriers. -/
structure FiniteColorMatching (left : X → T) (right : Y → T) where
  graph : X → Y → Prop
  finiteLeft : Set.Finite {a | ∃ b, graph a b}
  finiteRight : Set.Finite {b | ∃ a, graph a b}
  equality : ∀ ⦃a b x y⦄, graph a x → graph b y → (a = b ↔ x = y)
  colors : ∀ ⦃a b⦄, graph a b → left a = right b

namespace FiniteColorMatching
variable {left : X → T} {right : Y → T}

/-- The fibers of each color are equinumerous or both are infinite. -/
def Compatible (left : X → T) (right : Y → T) : Prop :=
  ∀ t, Nonempty ({a // left a = t} ≃ {b // right b = t}) ∨
    (Infinite {a // left a = t} ∧ Infinite {b // right b = t})

theorem Compatible.symm (h : Compatible left right) : Compatible right left :=
  fun t => (h t).imp (Nonempty.map Equiv.symm) And.symm

def empty (left : X → T) (right : Y → T) : FiniteColorMatching left right :=
  ⟨fun _ _ => False,by simp,by simp,fun {_ _ _ _} h _ => h.elim,fun {_ _} h => h.elim⟩

def swap (p : FiniteColorMatching left right) : FiniteColorMatching right left :=
  ⟨Function.swap p.graph,p.finiteRight,p.finiteLeft,
    fun {_ _ _ _} ha hb => (p.equality ha hb).symm,fun {_ _} h => (p.colors h).symm⟩

/-- A finite partial bijection into an equinumerous or infinite target cannot
cover the target while leaving some source element unused. -/
theorem unused_target (g : X → Y → Prop) (finite : Set.Finite {b | ∃ a, g a b})
    (injective : ∀ ⦃a b x y⦄, g a x → g b y → (a = b ↔ x = y))
    (target : Nonempty (X ≃ Y) ∨ Infinite Y) (a : X) (unused : ∀ b, ¬ g a b) :
    ∃ b, ∀ c, ¬ g c b := by
  classical
  by_contra! full
  have finY : Finite Y := Set.finite_univ_iff.1 (finite.subset (fun b _ => full b))
  rcases target with eq | inf
  · obtain ⟨e⟩ := eq
    let _ : Finite X := Finite.of_injective e e.injective
    choose inverse pair using full
    have hinj : Function.Injective inverse := fun y z eq => (injective (pair y) (pair z)).1 eq
    obtain ⟨x,hx⟩ := Finite.surjective_of_injective (hinj.comp e.injective) a
    change inverse (e x) = a at hx
    exact unused (e x) (hx ▸ pair (e x))
  · exact not_finite Y

theorem unused_right (p : FiniteColorMatching left right) (h : Compatible left right)
    (a : X) (unused : ∀ b, ¬ p.graph a b) :
    ∃ b, left a = right b ∧ ∀ c, ¬ p.graph c b := by
  let t := left a
  let g (x : {x // left x = t}) (y : {y // right y = t}) := p.graph x.val y.val
  have finite : Set.Finite {y | ∃ x, g x y} :=
    (p.finiteRight.preimage_embedding (Function.Embedding.subtype (fun b => right b = t))).subset
      (fun y ⟨x,hx⟩ => ⟨x.val,hx⟩)
  obtain ⟨y,hy⟩ := unused_target g finite
    (fun {_ _ _ _} hx hy => ⟨fun eq => Subtype.ext ((p.equality hx hy).1 (congrArg Subtype.val eq)),
      fun eq => Subtype.ext ((p.equality hx hy).2 (congrArg Subtype.val eq))⟩)
    ((h t).imp id And.right) ⟨a,rfl⟩ (fun b => unused b.val)
  exact ⟨y.val,y.property.symm,fun x hx => hy ⟨x,(p.colors hx).trans y.property⟩ hx⟩

/-- Add one matched pair, given that neither endpoint is already used. -/
def add (p : FiniteColorMatching left right) (a : X) (b : Y)
    (ha : ∀ y, ¬ p.graph a y) (hb : ∀ x, ¬ p.graph x b) (h : left a = right b) :
    FiniteColorMatching left right where
  graph x y := p.graph x y ∨ (x = a ∧ y = b)
  finiteLeft := (p.finiteLeft.insert a).subset (by
    rintro x ⟨y,old | ⟨rfl,_⟩⟩
    · exact Or.inr ⟨y,old⟩
    · exact Or.inl rfl)
  finiteRight := (p.finiteRight.insert b).subset (by
    rintro y ⟨x,old | ⟨_,rfl⟩⟩
    · exact Or.inr ⟨x,old⟩
    · exact Or.inl rfl)
  equality := by
    rintro x z y v (old | ⟨rfl,rfl⟩) (other | ⟨rfl,rfl⟩)
    · exact p.equality old other
    · exact ⟨fun e => (ha y (e ▸ old)).elim,fun e => (hb x (e ▸ old)).elim⟩
    · exact ⟨fun e => (ha v (e.symm ▸ other)).elim,fun e => (hb z (e.symm ▸ other)).elim⟩
    · exact ⟨fun _ => rfl,fun _ => rfl⟩
  colors := by
    rintro _ _ (old | ⟨rfl,rfl⟩)
    · exact p.colors old
    · exact h

theorem forth (p : FiniteColorMatching left right) (h : Compatible left right) (x : X) :
    ∃ q : FiniteColorMatching left right, (∀ a b, p.graph a b → q.graph a b) ∧ ∃ y, q.graph x y := by
  classical
  by_cases used : ∃ y, p.graph x y
  · exact ⟨p,fun _ _ h => h,used⟩
  · have unused : ∀ y, ¬ p.graph x y := fun y h => used ⟨y,h⟩
    obtain ⟨y,matchColor,new⟩ := p.unused_right h x unused
    exact ⟨p.add x y unused new matchColor,fun _ _ h => Or.inl h,y,Or.inr ⟨rfl,rfl⟩⟩

theorem back (p : FiniteColorMatching left right) (h : Compatible left right) (y : Y) :
    ∃ q : FiniteColorMatching left right, (∀ a b, p.graph a b → q.graph a b) ∧ ∃ x, q.graph x y := by
  obtain ⟨q,inc,x,pair⟩ := p.swap.forth h.symm y
  exact ⟨q.swap,fun a b h => inc b a h,x,pair⟩

end FiniteColorMatching
end Lindstrom
