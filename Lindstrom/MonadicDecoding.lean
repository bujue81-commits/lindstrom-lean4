module
public import Lindstrom.MonadicEncoding
public import Mathlib.Basic.Denumerable

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom.Monadic
universe u w
variable {R : Vocabulary.{u}} {F : Finset (RelSymbol R)} {W : World.{u,w} (Code R F)}

abbrev MarkedFiber (W : World (Code R F)) (b : Bool) (t : UnaryType F) :=
  {x : W.Carrier // side W b x ∧ fits W b t x}

abbrev Occupied (W : World (Code R F)) (b : Bool) (t : UnaryType F) :=
  {n : ℕ // MarkedType W b t n}

variable (h : ∀ s : Requirement (UnaryType F), s.Holds W)

include h in
theorem picker (b : Bool) (t : UnaryType F) {n : ℕ} (hn : MarkedType W b t n) :
    ∃ x : MarkedFiber W b t, mark W t n x.val := by
  obtain ⟨x,hs,hm⟩ := hn
  exact ⟨⟨x,hs,h (.typing b t n) x ⟨hs,hm⟩⟩,hm⟩

include h in
theorem earlier_marker_of_missing (b : Bool) (t : UnaryType F) {n : ℕ}
    (hn : ¬ MarkedType W b t n) (x : MarkedFiber W b t) :
    ∃ j < n, mark W t j x.val := by
  by_contra! none
  exact hn (h (.covered b t n) x.val ⟨x.property,none⟩)

include h in
theorem every_element_marked_of_missing (b : Bool) (t : UnaryType F)
    (missing : ∃ n, ¬ MarkedType W b t n) (x : MarkedFiber W b t) :
    ∃ j, mark W t j x.val := by
  obtain ⟨n,hn⟩ := missing
  obtain ⟨j,_,hj⟩ := earlier_marker_of_missing h b t hn x
  exact ⟨j,hj⟩

/-- When some marker is absent, every element is marked and the occupied
indices label the fiber bijectively. -/
noncomputable def equivOccupied (b : Bool) (t : UnaryType F)
    (missing : ∃ n, ¬ MarkedType W b t n) : MarkedFiber W b t ≃ Occupied W b t := by
  classical
  let select (x : MarkedFiber W b t) := (every_element_marked_of_missing h b t missing x).choose
  have selected (x : MarkedFiber W b t) : mark W t (select x) x.val :=
    (every_element_marked_of_missing h b t missing x).choose_spec
  let pick (n : Occupied W b t) : MarkedFiber W b t := (picker h b t n.property).choose
  have picked (n : Occupied W b t) : mark W t n.val (pick n).val := (picker h b t n.property).choose_spec
  let f (x : MarkedFiber W b t) : Occupied W b t := ⟨select x,x.val,x.property.1,selected x⟩
  refine ⟨f,pick,?_,?_⟩
  · intro x
    apply Subtype.ext
    exact h (.unique b t (select x)) _ _ ⟨⟨(pick (f x)).property.1,picked (f x)⟩,⟨x.property.1,selected x⟩⟩
  · intro n
    apply Subtype.ext
    change select (pick n) = n.val
    by_contra ne
    exact h (.apart b t (select (pick n)) n.val) ne _ ⟨(pick n).property.1,selected (pick n)⟩ (picked n)

include h in
/-- If every marker is occupied, the fiber is infinite. -/
theorem infinite_fiber (b : Bool) (t : UnaryType F) (all : ∀ n, MarkedType W b t n) :
    Infinite (MarkedFiber W b t) := by
  choose x hx using fun n => picker h b t (all n)
  apply Infinite.of_injective x
  intro n m eq
  by_contra ne
  exact h (.apart b t n m) ne _ ⟨(x n).property.1,hx n⟩ (eq.symm ▸ hx m)

include h in
/-- When a marker is missing, every occupied index is smaller than the
missing index, by coverage and pairwise disjointness. -/
theorem finite_fiber_of_missing (b : Bool) (t : UnaryType F) {n : ℕ}
    (hn : ¬ MarkedType W b t n) : Finite (MarkedFiber W b t) := by
  classical
  have below (x : Occupied W b t) : x.val < n := by
    obtain ⟨y,hy⟩ := picker h b t x.property
    obtain ⟨j,hj,hyj⟩ := earlier_marker_of_missing h b t hn y
    have same : j = x.val := by
      by_contra! ne
      exact h (.apart b t j x.val) ne _ ⟨y.property.1,hyj⟩ hy
    simpa only [same] using hj
  let e := equivOccupied h b t ⟨n,hn⟩
  exact Finite.of_injective (fun x => (⟨(e x).val,below (e x)⟩ : Fin n))
    (fun _ _ h => e.injective (Subtype.ext (congrArg Fin.val h)))

include h in
/-- Matching markers certify equal finite size or two infinite fibers. -/
theorem fiber_cases (t : UnaryType F) :
    (Nonempty (MarkedFiber W false t ≃ MarkedFiber W true t) ∧ Finite (MarkedFiber W false t)) ∨
    (Infinite (MarkedFiber W false t) ∧ Infinite (MarkedFiber W true t)) := by
  classical
  by_cases all : ∀ n, MarkedType W false t n
  · exact Or.inr ⟨infinite_fiber h false t all,
      infinite_fiber h true t (fun n => (h (.sync t n)).1 (all n))⟩
  · obtain ⟨n,hn⟩ := not_forall.mp all
    have rightMissing : ¬ MarkedType W true t n := fun e => hn ((h (.sync t n)).2 e)
    let shared : Occupied W false t ≃ Occupied W true t :=
      Equiv.subtypeEquivRight (fun n => h (.sync t n))
    exact Or.inl ⟨⟨(equivOccupied h false t ⟨n,hn⟩).trans
      (shared.trans (equivOccupied h true t ⟨n,rightMissing⟩).symm)⟩,
      finite_fiber_of_missing h false t hn⟩

include h in
theorem equivalent_fibers [Countable W.Carrier] (t : UnaryType F) :
    Nonempty (MarkedFiber W false t ≃ MarkedFiber W true t) := by
  rcases fiber_cases h t with ⟨e,_⟩ | ⟨infLeft,infRight⟩
  · exact e
  · exact nonempty_equiv_of_countable

def readType (W : World (Code R F)) (b : Bool) (a : W.Carrier) : UnaryType F :=
  {r | W.rel (.copy b r.val) (fun _ => a)}

/-- A side is the disjoint union of its unary type fibers. -/
def byType (W : World (Code R F)) (b : Bool) :
    ↥(domainOf W (.side b)) ≃ (Σ t, MarkedFiber W b t) where
  toFun x := ⟨readType W b x.val,x.val,x.property,fun _ => Iff.rfl⟩
  invFun x := ⟨x.2.val,x.2.property.1⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨t,x⟩
    obtain ⟨a,ha,hfit⟩ := x
    have eq : readType W b a = t := Set.ext hfit
    subst t
    rfl

theorem fits_of_byType (W : World (Code R F)) (b : Bool) (x : Σ t, MarkedFiber W b t) :
    fits W b x.1 ((byType W b).symm x).val := x.2.property.2

include h in
/-- On a countable coded model the matching markers give an isomorphism
of the two supported reducts. -/
theorem sides_isomorphic [Countable W.Carrier] (arity : ArityBound R 1)
    (zero : ∀ r : Subvocab F 0,
      W.rel (.copy false r.val) Fin.elim0 ↔ W.rel (.copy true r.val) Fin.elim0)
    (h₀ : Nonempty (domainOf W (.side false))) (h₁ : Nonempty (domainOf W (.side true))) :
    Nonempty (((sideWorld W false h₀).reduct (includeRel F)).Carrier ≃[lang (Subvocab F)]
      ((sideWorld W true h₁).reduct (includeRel F)).Carrier) := by
  classical
  let same (t : UnaryType F) := (equivalent_fibers h t).some
  let e := (byType W false).trans ((Equiv.sigmaCongrRight same).trans (byType W true).symm)
  refine ⟨{ toEquiv := e, map_fun' := (fun f => nomatch f), map_rel' := ?_ }⟩
  intro n r xs
  have nr := arity r.val
  match n with
  | 0 =>
    change W.rel (.copy true r.val) (fun i => (e (xs i)).val) ↔
      W.rel (.copy false r.val) (fun i => (xs i).val)
    rw [Subsingleton.elim (fun i => (e (xs i)).val) Fin.elim0,
      Subsingleton.elim (fun i => (xs i).val) Fin.elim0]
    exact (zero r).symm
  | 1 =>
    have hx : fits W true (readType W false (xs 0).val) (e (xs 0)).val := by
      exact (same (readType W false (xs 0).val) ((byType W false) (xs 0)).2).property.2
    change W.rel (.copy true r.val) (fun i => (e (xs i)).val) ↔
      W.rel (.copy false r.val) (fun i => (xs i).val)
    have ha : (fun i : Fin 1 => (e (xs i)).val) = (fun _ => (e (xs 0)).val) :=
      funext fun i => congrArg (fun j => (e (xs j)).val) (Subsingleton.elim i 0)
    have hb : (fun i : Fin 1 => (xs i).val) = (fun _ => (xs 0).val) :=
      funext fun i => congrArg (fun j => (xs j).val) (Subsingleton.elim i 0)
    rw [ha,hb]
    exact hx r
  | n+2 => omega

end Lindstrom.Monadic
