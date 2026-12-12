module
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Lindstrom.MonadicPebbles
public import Lindstrom.PebbleProfiles

@[expose] public section
open FirstOrder FirstOrder.Language
namespace Lindstrom.Monadic
universe u v
variable {R : Vocabulary.{u}} {k : ℕ} [Fintype (R 1)]

def bound (R : Vocabulary) [Fintype (R 1)] (k : ℕ) :=
  if k = 0 then 1 else k * 2 ^ Fintype.card (R 1)

theorem small_representative (h : ArityBound R 1) (V : World.{u,v} R) (k : ℕ) :
    ∃ U : World.{u,v} R, Finite U.Carrier ∧ Nat.card U.Carrier ≤ bound R k ∧
      V.PebbleEquivalent k U := by
  classical
  obtain ⟨a⟩ := V.inhabited
  by_cases hk : k = 0
  · subst k
    let U : World.{u,v} R := ⟨ULift.{v} PUnit.{1}, inferInstance, fun r _ => V.rel r (fun _ => a)⟩
    refine ⟨U, inferInstanceAs (Finite (ULift.{v} PUnit.{1})), ?_,
      (pebbleEquivalent_iff_min_card h).2 ⟨?_, by simp⟩⟩
    · simp [U, bound]
    · intro r
      exact iff_of_eq (congrArg (V.rel r) (Subsingleton.elim _ _))
  have ex (t : Set (R 1)) : Nonempty (InitialEnumeration (ProfileFiber V t) k) := by
    obtain ⟨e,_,_⟩ := paired_enumerations (X := ProfileFiber V t) (Y := ProfileFiber V t) k
      (fun _ _ => Iff.rfl)
    exact ⟨e⟩
  let E := fun t => Classical.choice (ex t)
  let f : (Σ t, Fin (E t).length) → V.Carrier := fun x => ((E x.1).entry x.2).val
  have pos : 0 < (E (unaryProfile V a)).length := by
    by_contra! hn
    obtain ⟨i,_⟩ := (E (unaryProfile V a)).exhausted (by omega) ⟨a,rfl⟩
    exact (Nat.not_lt_of_ge hn) (Nat.zero_le i.val |>.trans_lt i.isLt)
  let U : World.{u,v} R := ⟨Set.range f, ⟨⟨_,⟨⟨_,⟨0,pos⟩⟩,rfl⟩⟩⟩,
    fun r xs => V.rel r (fun i => (xs i).val)⟩
  refine ⟨U, (Set.finite_range f).to_subtype, ?_,
    (pebbleEquivalent_iff_truncatedCounts h).2 ⟨?_,?_⟩⟩
  · have le := Nat.card_le_card_of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective
    refine le.trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact (Finset.sum_le_sum (s := Finset.univ) (fun t _ => (E t).le_depth)).trans
      (by simp [bound,hk,mul_comm])
  · intro r
    exact iff_of_eq (congrArg (V.rel r) (Subsingleton.elim _ _))
  intro t n hn
  let inc : ProfileFiber U t ↪ ProfileFiber V t :=
    ⟨fun x => ⟨x.val.val,x.property⟩,fun _ _ e => Subtype.ext (Subtype.ext (Subtype.mk.inj e))⟩
  let pick : Fin (E t).length ↪ ProfileFiber U t :=
    ⟨fun i => ⟨⟨_,⟨⟨t,i⟩,rfl⟩⟩,((E t).entry i).property⟩,
      fun i j e => (E t).entry.injective (congrArg inc e)⟩
  refine ⟨?_, fun ⟨e⟩ => ⟨e.trans inc⟩⟩
  rintro ⟨e⟩
  have le : n ≤ (E t).length := by
    by_contra! lt
    let b := Equiv.ofBijective _ ⟨(E t).entry.injective,(E t).exhausted (lt.trans_le hn)⟩
    have l := Fintype.card_le_of_embedding (e.trans b.symm.toEmbedding)
    simp at l
    omega
  exact ⟨(Fin.castLEEmb le).trans pick⟩

theorem finite_model (h : ArityBound R 1) (p : VariableFormula.Sentence R k)
    (V : World.{u,v} R) (sat : Sentence.Realize V.Carrier p.toFirstOrder) :
    ∃ U : World.{u,v} R, Finite U.Carrier ∧ Nat.card U.Carrier ≤ bound R k ∧
      Sentence.Realize U.Carrier p.toFirstOrder := by
  obtain ⟨U,fin,size,eq⟩ := small_representative h V k
  exact ⟨U,fin,size,(eq.realize_sentence p).mp sat⟩

open VariableFormula

theorem richness_sentence (R : Vocabulary.{u}) [Fintype (R 1)] (k : ℕ) :
    ∃ p : VariableFormula.Sentence R k, ∀ V : World.{u,v} R,
      FirstOrder.Language.Sentence.Realize V.Carrier p.toFirstOrder ↔
        ∀ t, Nonempty (Fin k ↪ ProfileFiber V t) := by
  classical
  let d (t : Set (R 1)) : VariableFormula R k :=
    (VariableFormula.diagram (fun ij : Fin k × Fin k => VariableFormula.equal ij.1 ij.2)
      {ij | ij.1 = ij.2}).and
    (VariableFormula.diagram (fun ir : Fin k × R 1 => VariableFormula.rel ir.2 (fun _ => ir.1))
      {ir | ir.2 ∈ t})
  let ps := Finset.univ.toList.map (fun t => (existsClosure (d t)).val)
  refine ⟨existsClosure (conjunction ps), fun V => ?_⟩
  rw [realize_existsClosure]
  simp only [realize_conjunction, ps, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  have aux (t : Set (R 1)) (v : Fin k → V.Carrier) :
      Realize V v (existsClosure (d t)).val ↔ Nonempty (Fin k ↪ ProfileFiber V t) := by
    rw [← VariableFormula.Sentence.realize_iff_at, realize_existsClosure]
    simp only [d, realize_and, VariableFormula.realize_diagram]
    constructor
    · rintro ⟨xs,eq,rel⟩
      exact ⟨⟨fun i => ⟨xs i,Set.ext fun r => rel (i,r)⟩,
        fun i j hij => (eq (i,j)).mp (Subtype.mk.inj hij)⟩⟩
    · rintro ⟨e⟩
      exact ⟨fun i => (e i).val,fun ij =>
        ⟨fun he => e.injective (Subtype.ext he),fun he => congrArg (fun i => (e i).val) he⟩,
        fun ir => Set.ext_iff.mp (e ir.1).property ir.2⟩
  constructor
  · rintro ⟨v,h⟩ t
    exact (aux t v).mp (h _ ⟨t,rfl⟩)
  · intro h
    refine ⟨fun _ => Classical.choice V.inhabited,?_⟩
    rintro _ ⟨t,rfl⟩
    exact (aux t _).mpr (h t)

/-- A single sentence forces the sharp lower bound, including on infinite models. -/
theorem sharp (R : Vocabulary.{u}) [Fintype (R 1)] (k : ℕ) :
    ∃ p : VariableFormula.Sentence R k,
      (∃ V : World.{u,u} R, Finite V.Carrier ∧ Nat.card V.Carrier = bound R k ∧
        FirstOrder.Language.Sentence.Realize V.Carrier p.toFirstOrder) ∧
      ∀ U : World.{u,u} R, FirstOrder.Language.Sentence.Realize U.Carrier p.toFirstOrder →
        Nonempty (Fin (bound R k) ↪ U.Carrier) := by
  classical
  obtain ⟨p,hp⟩ := richness_sentence.{u,u} R k
  refine ⟨p,?_⟩
  by_cases hk : k = 0
  · subst k
    let W : World.{u,u} R := ⟨PUnit.{u+1},inferInstance,fun _ _ => False⟩
    refine ⟨⟨W, inferInstanceAs (Finite PUnit.{u+1}), by simp [W,bound],
      (hp W).mpr fun _ => ⟨⟨Fin.elim0, fun i => i.elim0⟩⟩⟩,?_⟩
    intro U _
    simp only [bound, ite_true]
    exact ⟨⟨fun _ => Classical.choice U.inhabited,fun _ _ _ => Subsingleton.elim _ _⟩⟩
  let X := Fin k × Set (R 1)
  have size : Fintype.card X = bound R k := by simp [X,bound,hk]
  let W : World.{u,u} R := ⟨X,⟨⟨⟨0,Nat.pos_of_ne_zero hk⟩,∅⟩⟩,
    fun {n} r xs => ∃ e : n = 1, (e ▸ r : R 1) ∈ (xs ⟨0,by omega⟩).2⟩
  constructor
  · refine ⟨W,inferInstanceAs (Finite X), (Nat.card_eq_fintype_card (α := X)).trans size,
      (hp W).mpr fun t => ⟨⟨fun i => ⟨(i,t),?_⟩,?_⟩⟩⟩
    · ext r
      change (∃ e : 1 = 1, (e ▸ r : R 1) ∈ t) ↔ r ∈ t
      simp
    · intro i j eq
      exact congrArg Prod.fst (Subtype.mk.inj eq)
  · intro U sat
    let f := fun t => Classical.choice ((hp U).mp sat t)
    let g : X → U.Carrier := fun x => (f x.2 x.1).val
    have inj : Function.Injective g := by
      rintro ⟨i,t⟩ ⟨j,s⟩ e
      have et : t = s := (f t i).property.symm.trans
        ((congrArg (unaryProfile U) e).trans (f s j).property)
      subst s
      exact congrArg (fun a => (a,t)) ((f t).injective (Subtype.ext e))
    exact ⟨(Fintype.equivFinOfCardEq size).symm.toEmbedding.trans ⟨g,inj⟩⟩

end Lindstrom.Monadic
