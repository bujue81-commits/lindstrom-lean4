module
public import Lindstrom.MonadicEncoding

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom.Monadic
universe u w
variable {R : Vocabulary.{u}} {F : Finset (RelSymbol R)}

namespace InitialEnumeration
variable {X : Type*} {d : ℕ}

def labels (E : InitialEnumeration X d) (n : ℕ) (x : X) : Prop :=
  ∃ i : Fin E.length, i.val = n ∧ E.entry i = x

theorem unique (E : InitialEnumeration X d) {n x y} (hx : E.labels n x) (hy : E.labels n y) : x = y := by
  obtain ⟨i,hi,rfl⟩ := hx
  obtain ⟨j,hj,rfl⟩ := hy
  exact congrArg E.entry (Fin.ext (hi.trans hj.symm))

theorem apart (E : InitialEnumeration X d) {n m x} (hx : E.labels n x) (hy : E.labels m x) : n = m := by
  obtain ⟨i,hi,rfl⟩ := hx
  obtain ⟨j,hj,e⟩ := hy
  exact hi.symm.trans ((congrArg Fin.val (E.entry.injective e.symm)).trans hj)

theorem exists_labels (E : InitialEnumeration X d) (n : ℕ) :
    (∃ x, E.labels n x) ↔ n < E.length := by
  constructor
  · rintro ⟨x,i,rfl,_⟩
    exact i.isLt
  · intro h
    exact ⟨E.entry ⟨n,h⟩,⟨n,h⟩,rfl,rfl⟩

theorem covered (E : InitialEnumeration X d) {n : ℕ} (depth : n < d) (x : X)
    (h : ∀ j < n, ¬ E.labels j x) : ∃ y, E.labels n y := by
  apply (E.exists_labels n).2
  by_contra! le
  obtain ⟨i,e⟩ := E.exhausted (le.trans_lt depth) x
  exact h i.val (i.isLt.trans_le le) ⟨i,rfl,e⟩

end InitialEnumeration

/-- Matched initial enumerations for the supported unary types. -/
structure Enumerations (V U : World.{u,w} R) (F : Finset (RelSymbol R)) (d : ℕ) where
  left (t : UnaryType F) : InitialEnumeration (Fiber V t) d
  right (t : UnaryType F) : InitialEnumeration (Fiber U t) d
  lengths (t : UnaryType F) : (left t).length = (right t).length

theorem enumerations_of_profile {V U : World.{u,w} R} {d : ℕ}
    (h : reductProfile F d V = reductProfile F d U) : Nonempty (Enumerations V U F d) := by
  choose left right same using fun t : UnaryType F =>
    paired_enumerations d (fun _ le => has_tuple_iff h t le)
  exact ⟨⟨left,right,same⟩⟩

namespace Enumerations
variable {V U : World.{u,w} R} {d : ℕ}
variable (E : Enumerations V U F d)

noncomputable def leftProj (V U : World.{u,w} R) : V.Carrier ⊕ U.Carrier → V.Carrier
  | .inl a => a
  | .inr _ => Classical.choice V.inhabited

noncomputable def rightProj (V U : World.{u,w} R) : V.Carrier ⊕ U.Carrier → U.Carrier
  | .inl _ => Classical.choice U.inhabited
  | .inr b => b

noncomputable def world : World.{u,w} (Code R F) where
  Carrier := V.Carrier ⊕ U.Carrier
  inhabited := inferInstance
  rel := fun {_} p xs => match p with
    | .copy false r => V.rel r (leftProj V U ∘ xs)
    | .copy true r => U.rel r (rightProj V U ∘ xs)
    | .side false => ∃ a, xs 0 = .inl a
    | .side true => ∃ b, xs 0 = .inr b
    | .marker t n => match xs 0 with
      | .inl a => ∃ x : Fiber V t, x.val = a ∧ (E.left t).labels n x
      | .inr b => ∃ y : Fiber U t, y.val = b ∧ (E.right t).labels n y

theorem left_nonempty : Nonempty (domainOf E.world (.side false)) :=
  ⟨⟨.inl (Classical.choice V.inhabited),_,rfl⟩⟩

theorem right_nonempty : Nonempty (domainOf E.world (.side true)) :=
  ⟨⟨.inr (Classical.choice U.inhabited),_,rfl⟩⟩

noncomputable def leftIso : V.Carrier ≃[lang R] (sideWorld E.world false E.left_nonempty).Carrier where
  toFun a := ⟨.inl a,a,rfl⟩
  invFun x := leftProj V U x.val
  left_inv _ := rfl
  right_inv x := by
    obtain ⟨a,ha⟩ := x.property
    exact Subtype.ext ((congrArg (fun z => Sum.inl (leftProj V U z)) ha).trans ha.symm)
  map_fun' f := nomatch f
  map_rel' _ _ := Iff.rfl

noncomputable def rightIso : U.Carrier ≃[lang R] (sideWorld E.world true E.right_nonempty).Carrier where
  toFun a := ⟨.inr a,a,rfl⟩
  invFun x := rightProj V U x.val
  left_inv _ := rfl
  right_inv x := by
    obtain ⟨a,ha⟩ := x.property
    exact Subtype.ext ((congrArg (fun z => Sum.inr (rightProj V U z)) ha).trans ha.symm)
  map_fun' f := nomatch f
  map_rel' _ _ := Iff.rfl

theorem marked_left (t : UnaryType F) (n : ℕ) :
    MarkedType E.world false t n ↔ n < (E.left t).length := by
  rw [← (E.left t).exists_labels n]
  constructor
  · rintro ⟨x,⟨a,rfl⟩,y,_,hy⟩
    exact ⟨y,hy⟩
  · rintro ⟨y,hy⟩
    exact ⟨.inl y.val,⟨_,rfl⟩,y,rfl,hy⟩

theorem marked_right (t : UnaryType F) (n : ℕ) :
    MarkedType E.world true t n ↔ n < (E.right t).length := by
  rw [← (E.right t).exists_labels n]
  constructor
  · rintro ⟨x,⟨a,rfl⟩,y,_,hy⟩
    exact ⟨y,hy⟩
  · rintro ⟨y,hy⟩
    exact ⟨.inr y.val,⟨_,rfl⟩,y,rfl,hy⟩

theorem realizes (s : Requirement (UnaryType F)) (depth : s.height ≤ d) : s.Holds E.world := by
  cases s with
  | typing b t n =>
    cases b
    · rintro _ ⟨⟨a,rfl⟩,y,rfl,_⟩
      exact Set.ext_iff.1 y.property
    · rintro _ ⟨⟨a,rfl⟩,y,rfl,_⟩
      exact Set.ext_iff.1 y.property
  | unique b t n =>
    cases b
    · rintro _ _ ⟨⟨⟨a,rfl⟩,x,rfl,hx⟩,⟨⟨b,rfl⟩,y,rfl,hy⟩⟩
      exact congrArg (fun z : Fiber V t => Sum.inl z.val) ((E.left t).unique hx hy)
    · rintro _ _ ⟨⟨⟨a,rfl⟩,x,rfl,hx⟩,⟨⟨b,rfl⟩,y,rfl,hy⟩⟩
      exact congrArg (fun z : Fiber U t => Sum.inr z.val) ((E.right t).unique hx hy)
  | apart b t n m =>
    cases b
    · rintro ne _ ⟨⟨a,rfl⟩,x,rfl,hx⟩ ⟨y,eq,hy⟩
      exact ne ((E.left t).apart hx (Subtype.ext eq ▸ hy))
    · rintro ne _ ⟨⟨a,rfl⟩,x,rfl,hx⟩ ⟨y,eq,hy⟩
      exact ne ((E.right t).apart hx (Subtype.ext eq ▸ hy))
  | covered b t n =>
    cases b
    · rintro _ ⟨⟨⟨a,rfl⟩,fit⟩,unmarked⟩
      let x : Fiber V t := ⟨a,Set.ext fit⟩
      exact (E.marked_left t n).2 (((E.left t).exists_labels n).1
        ((E.left t).covered depth x (fun j hj lab => unmarked j hj ⟨x,rfl,lab⟩)))
    · rintro _ ⟨⟨⟨a,rfl⟩,fit⟩,unmarked⟩
      let x : Fiber U t := ⟨a,Set.ext fit⟩
      exact (E.marked_right t n).2 (((E.right t).exists_labels n).1
        ((E.right t).covered depth x (fun j hj lab => unmarked j hj ⟨x,rfl,lab⟩)))
  | sync t n =>
    change MarkedType E.world false t n ↔ MarkedType E.world true t n
    rw [E.marked_left,E.marked_right,E.lengths]

theorem nullary (h : reductProfile F d V = reductProfile F d U) (r : Subvocab F 0) :
    E.world.rel (.copy false r.val) Fin.elim0 ↔ E.world.rel (.copy true r.val) Fin.elim0 := by
  have h' := Set.ext_iff.1 (profile_atomic h) (.inr ⟨⟨0,r⟩,Fin.elim0⟩)
  change V.rel r.val Fin.elim0 ↔ U.rel r.val Fin.elim0 at h'
  change V.rel r.val (leftProj V U ∘ Fin.elim0) ↔ U.rel r.val (rightProj V U ∘ Fin.elim0)
  rwa [Subsingleton.elim (leftProj V U ∘ Fin.elim0) Fin.elim0,
    Subsingleton.elim (rightProj V U ∘ Fin.elim0) Fin.elim0]

end Enumerations
end Lindstrom.Monadic
