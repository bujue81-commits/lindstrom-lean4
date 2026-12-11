module
public import Lindstrom.BackAndForth
public import Lindstrom.AbstractLogic

@[expose] public section
open FirstOrder FirstOrder.Language
open scoped FirstOrder
namespace Lindstrom

variable {L : Language} {M N : Type*} [L.Structure M] [L.Structure N]

/-- These conditions involve only elements, tuples, and the graph predicate. -/
structure IsPartialIso (g : M → N → Prop) : Prop where
  equality : ∀ {a b x y}, g a x → g b y → (a = b ↔ x = y)
  relation : ∀ {n} (r : L.Relations n) (xs : Fin n → M) (ys : Fin n → N),
    (∀ i, g (xs i) (ys i)) → (Structure.RelMap r xs ↔ Structure.RelMap r ys)

variable [L.IsRelational] {g h : M → N → Prop}

def graphDomain (g : M → N → Prop) : L.Substructure M :=
  ⟨{a | ∃ b, g a b}, fun f => isEmptyElim f⟩

noncomputable def IsPartialIso.partialEquiv (hg : IsPartialIso (L := L) g) : M ≃ₚ[L] N where
  dom := graphDomain g
  cod := graphDomain (Function.swap g)
  toEquiv := {
    toFun := fun a => ⟨a.property.choose,a.val,a.property.choose_spec⟩
    invFun := fun b => ⟨b.property.choose,b.val,b.property.choose_spec⟩
    left_inv := fun a => Subtype.ext ((hg.equality a.property.choose_spec
      (show ∃ x, g x a.property.choose from ⟨_,a.property.choose_spec⟩).choose_spec).2 rfl).symm
    right_inv := fun b => Subtype.ext ((hg.equality b.property.choose_spec
      (show ∃ y, g b.property.choose y from ⟨_,b.property.choose_spec⟩).choose_spec).1 rfl).symm
    map_fun' := fun f => isEmptyElim f
    map_rel' := fun r xs => (hg.relation r _ _ (fun i => (xs i).property.choose_spec)).symm }

theorem IsPartialIso.monotone (hg : IsPartialIso (L := L) g) (hh : IsPartialIso (L := L) h)
    (inc : ∀ a b, g a b → h a b) : hg.partialEquiv ≤ hh.partialEquiv := by
  apply PartialEquiv.le_iff.2
  have hd : hg.partialEquiv.dom ≤ hh.partialEquiv.dom := by
    rintro a ⟨b,hab⟩
    exact ⟨b,inc _ _ hab⟩
  have hc : hg.partialEquiv.cod ≤ hh.partialEquiv.cod := by
    rintro b ⟨a,hab⟩
    exact ⟨a,inc _ _ hab⟩
  refine ⟨hd,hc,fun x => Subtype.ext ?_⟩
  exact (hh.equality (inc _ _ x.property.choose_spec) (hd x.property).choose_spec).1 rfl

/-- Arbitrary codes may name the same graph. -/
theorem equiv_of_active_graphs [Countable M] [Countable N] {P : Type*} [Nonempty P]
    (G : P → M → N → Prop) (good : ∀ p, IsPartialIso (L := L) (G p))
    (forth : ∀ p a, ∃ q, (∀ x y, G p x y → G q x y) ∧ ∃ b, G q a b)
    (back : ∀ p b, ∃ q, (∀ x y, G p x y → G q x y) ∧ ∃ a, G q a b) :
    Nonempty (M ≃[L] N) := by
  classical
  let f (p : P) := (good p).partialEquiv
  let A := Set.range f
  let start : A := ⟨_,Set.mem_range_self (Classical.arbitrary P)⟩
  obtain ⟨e,_⟩ := countable_back_and_forth A start (by
    rintro ⟨_,p,rfl⟩ a
    obtain ⟨q,inc,mem⟩ := forth p a
    exact ⟨⟨f q,Set.mem_range_self q⟩,mem,(good p).monotone (good q) inc⟩) (by
    rintro ⟨_,p,rfl⟩ b
    obtain ⟨q,inc,mem⟩ := back p b
    exact ⟨⟨f q,Set.mem_range_self q⟩,mem,(good p).monotone (good q) inc⟩)
  exact ⟨e⟩

end Lindstrom
