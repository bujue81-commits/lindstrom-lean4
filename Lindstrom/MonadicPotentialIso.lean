module
public import Lindstrom.MonadicDecoding
public import Lindstrom.FiniteColorMatching
public import Lindstrom.PotentialIsomorphism

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom.Monadic
universe u w
variable {R : Vocabulary.{u}} {F : Finset (RelSymbol R)} {W : World.{u,w} (Code R F)}

def unaryProfile (V : World R) (x : V.Carrier) : Set (R 1) := {r | V.rel r (fun _ => x)}

/-- On monadic structures, a partial bijection preserving unary types
is a partial isomorphism if the nullary relations agree. -/
theorem partialIso_of_matching {V U : World R} (arity : ArityBound R 1)
    (zero : ∀ r : R 0, V.rel r Fin.elim0 ↔ U.rel r Fin.elim0)
    (p : FiniteColorMatching (unaryProfile V) (unaryProfile U)) :
    IsPartialIso (L := lang R) p.graph := by
  refine ⟨fun {_ _ _ _} ha hb => p.equality ha hb,?_⟩
  intro n r xs ys matched
  have nr := arity r
  change V.rel r xs ↔ U.rel r ys
  match n with
  | 0 =>
    rw [Subsingleton.elim xs Fin.elim0,Subsingleton.elim ys Fin.elim0]
    exact zero r
  | 1 =>
    have hx : xs = fun _ => xs 0 := funext fun i => congrArg xs (Subsingleton.elim i 0)
    have hy : ys = fun _ => ys 0 := funext fun i => congrArg ys (Subsingleton.elim i 0)
    rw [hx,hy]
    exact Set.ext_iff.1 (p.colors (matched 0)) r
  | n+2 => omega

/-- Equal finite fibers and paired infinite fibers suffice for potential
isomorphism, with separate agreement on the nullary relations. -/
theorem potentiallyIsomorphic_of_fibers {V U : World R} (arity : ArityBound R 1)
    (zero : ∀ r : R 0, V.rel r Fin.elim0 ↔ U.rel r Fin.elim0)
    (compatible : FiniteColorMatching.Compatible (unaryProfile V) (unaryProfile U)) :
    V.PotentiallyIsomorphic U := by
  let Match := FiniteColorMatching (unaryProfile V) (unaryProfile U)
  let _ : Nonempty Match := ⟨FiniteColorMatching.empty _ _⟩
  exact ⟨PartialIsoSystem.of_family (fun p : Match => p.graph) (partialIso_of_matching arity zero)
    (fun p x => p.forth compatible x) (fun p y => p.back compatible y)⟩

/-- Identify the fibers of a decoded side with the marked fibers used by
the encoding. -/
def fiberOnSide (W : World.{u,w} (Code R F)) (b : Bool) (h : Nonempty (domainOf W (.side b)))
    (t : UnaryType F) :
    {x // unaryProfile ((sideWorld W b h).reduct (includeRel F)) x = t} ≃ MarkedFiber W b t where
  toFun x := ⟨x.val.val,x.val.property,Set.ext_iff.1 x.property⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,Set.ext x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sides_potentiallyIsomorphic (models : ∀ s : Requirement (UnaryType F), s.Holds W)
    (arity : ArityBound R 1)
    (zero : ∀ r : Subvocab F 0, W.rel (.copy false r.val) Fin.elim0 ↔ W.rel (.copy true r.val) Fin.elim0)
    (h₀ : Nonempty (domainOf W (.side false))) (h₁ : Nonempty (domainOf W (.side true))) :
    ((sideWorld W false h₀).reduct (includeRel F)).PotentiallyIsomorphic
      ((sideWorld W true h₁).reduct (includeRel F)) := by
  let V := (sideWorld W false h₀).reduct (includeRel F)
  let U := (sideWorld W true h₁).reduct (includeRel F)
  change V.PotentiallyIsomorphic U
  apply potentiallyIsomorphic_of_fibers (fun _ r => arity r.val)
  · intro r
    have hx : ((fun i => (Fin.elim0 i : V.Carrier).val) : Fin 0 → W.Carrier) = Fin.elim0 :=
      Subsingleton.elim _ _
    have hy : ((fun i => (Fin.elim0 i : U.Carrier).val) : Fin 0 → W.Carrier) = Fin.elim0 :=
      Subsingleton.elim _ _
    change W.rel (.copy false r.val) (fun i => (Fin.elim0 i : V.Carrier).val) ↔
      W.rel (.copy true r.val) (fun i => (Fin.elim0 i : U.Carrier).val)
    rw [hx,hy]
    exact zero r
  · intro t
    let l := fiberOnSide W false h₀ t
    let r := fiberOnSide W true h₁ t
    rcases fiber_cases models t with ⟨⟨e⟩,_⟩ | ⟨infLeft,infRight⟩
    · exact Or.inl ⟨l.trans (e.trans r.symm)⟩
    · exact Or.inr ⟨Infinite.of_injective l.symm l.symm.injective,
        Infinite.of_injective r.symm r.symm.injective⟩

end Lindstrom.Monadic
