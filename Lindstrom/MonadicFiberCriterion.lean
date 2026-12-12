module
public import Lindstrom.MonadicPotentialIso

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom.PartialIsoSystem
variable {L : Language} {M N : Type*} [L.Structure M] [L.Structure N]

/-- Switch the two carriers of a back-and-forth system. -/
def reverse (S : PartialIsoSystem L M N) : PartialIsoSystem L N M := by
  let _ : Nonempty S.graphs := S.inhabited.to_subtype
  refine of_family (fun g : S.graphs => Function.swap g.val) ?_ ?_ ?_
  · intro g
    have h := S.partialIso g.val g.property
    exact ⟨fun {_ _ _ _} h₁ h₂ => (h.equality h₁ h₂).symm,
      fun {_} r xs ys matched => (h.relation r ys xs matched).symm⟩
  · intro g y
    obtain ⟨q,hq,inc,x,h⟩ := S.back g.val g.property y
    exact ⟨⟨q,hq⟩,fun _ _ h => inc _ _ h,x,h⟩
  · intro g x
    obtain ⟨q,hq,inc,y,h⟩ := S.forth g.val g.property x
    exact ⟨⟨q,hq⟩,fun _ _ h => inc _ _ h,y,h⟩

/-- A finite subset of the left carrier can be covered by a single graph. -/
theorem cover_finset (S : PartialIsoSystem L M N) (K : Finset M) :
    ∃ g ∈ S.graphs, ∀ a ∈ K, ∃ b, g a b := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    obtain ⟨g,hg⟩ := S.inhabited
    exact ⟨g,hg,by simp⟩
  | @insert a K _ ih =>
    obtain ⟨g,hg,cover⟩ := ih
    obtain ⟨q,hq,inc,b,hab⟩ := S.forth g hg a
    refine ⟨q,hq,fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨b,hab⟩
    · obtain ⟨y,hy⟩ := cover x hx
      exact ⟨y,inc x y hy⟩

end Lindstrom.PartialIsoSystem

namespace Lindstrom.Monadic
variable {R : Vocabulary} {V U : World R}

theorem profiles_of_matched {g : V.Carrier → U.Carrier → Prop} (p : IsPartialIso (L := lang R) g)
    {a : V.Carrier} {b : U.Carrier} (h : g a b) : unaryProfile V a = unaryProfile U b :=
  Set.ext fun r => p.relation r (fun _ => a) (fun _ => b) (fun _ => h)

/-- A finite unary fiber in one structure is bijective to the corresponding
fiber in a potentially isomorphic structure. -/
theorem equivalent_fiber_of_finite (S : PartialIsoSystem (lang R) V.Carrier U.Carrier) (t : Set (R 1))
    [Finite {a : V.Carrier // unaryProfile V a = t}] :
    Nonempty ({a : V.Carrier // unaryProfile V a = t} ≃ {b : U.Carrier // unaryProfile U b = t}) := by
  classical
  let X := {a : V.Carrier // unaryProfile V a = t}
  let Y := {b : U.Carrier // unaryProfile U b = t}
  let _ : Fintype X := Fintype.ofFinite X
  obtain ⟨g,hg,cover⟩ := S.cover_finset ((Finset.univ : Finset X).image Subtype.val)
  have good := S.partialIso g hg
  have total (x : X) : ∃ y : Y, g x.val y.val := by
    obtain ⟨y,hy⟩ := cover x.val (Finset.mem_image_of_mem _ (Finset.mem_univ x))
    exact ⟨⟨y,(profiles_of_matched good hy).symm.trans x.property⟩,hy⟩
  choose f hf using total
  have inj : Function.Injective f := fun a b eq =>
    Subtype.ext ((good.equality (hf a) (hf b)).2 (congrArg Subtype.val eq))
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨q,hq,inc,x,hx⟩ := S.back g hg y.val
    let a : X := ⟨x,(profiles_of_matched (S.partialIso q hq) hx).trans y.property⟩
    exact ⟨a,Subtype.ext (((S.partialIso q hq).equality (inc _ _ (hf a)) hx).1 rfl)⟩
  exact ⟨Equiv.ofBijective f ⟨inj,surj⟩⟩

/-- The classification of monadic potential isomorphism by counts of
unary types. The nullary truth values are recorded independently. -/
theorem potentiallyIsomorphic_iff_fibers (arity : ArityBound R 1) :
    V.PotentiallyIsomorphic U ↔
      (∀ r : R 0, V.rel r Fin.elim0 ↔ U.rel r Fin.elim0) ∧
      FiniteColorMatching.Compatible (unaryProfile V) (unaryProfile U) := by
  classical
  constructor
  · rintro ⟨S⟩
    obtain ⟨g,hg⟩ := S.inhabited
    refine ⟨fun r => (S.partialIso g hg).relation r Fin.elim0 Fin.elim0 (fun i => i.elim0),?_⟩
    intro t
    by_cases left : Finite {a : V.Carrier // unaryProfile V a = t}
    · exact Or.inl (equivalent_fiber_of_finite S t)
    by_cases right : Finite {a : U.Carrier // unaryProfile U a = t}
    · exact Or.inl ((equivalent_fiber_of_finite S.reverse t).map Equiv.symm)
    · exact Or.inr ⟨not_finite_iff_infinite.1 left,not_finite_iff_infinite.1 right⟩
  · rintro ⟨zero,h⟩
    exact potentiallyIsomorphic_of_fibers arity zero h

end Lindstrom.Monadic
