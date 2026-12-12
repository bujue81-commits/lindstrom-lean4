module
public import Lindstrom.GraphSystem

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom

variable {L : Language} {M N : Type*} [L.Structure M] [L.Structure N]

/-- A nonempty family of partial isomorphism graphs with extensions in both
directions. On relational languages it expresses potential isomorphism. -/
structure PartialIsoSystem (L : Language) (M N : Type*) [L.Structure M] [L.Structure N] where
  graphs : Set (M → N → Prop)
  inhabited : graphs.Nonempty
  partialIso : ∀ g ∈ graphs, IsPartialIso (L := L) g
  forth : ∀ g ∈ graphs, ∀ a, ∃ h ∈ graphs, (∀ x y, g x y → h x y) ∧ ∃ b, h a b
  back : ∀ g ∈ graphs, ∀ b, ∃ h ∈ graphs, (∀ x y, g x y → h x y) ∧ ∃ a, h a b

namespace PartialIsoSystem

def of_family {P : Type*} [Nonempty P] (G : P → M → N → Prop)
    (iso : ∀ p, IsPartialIso (L := L) (G p))
    (forth : ∀ p a, ∃ q, (∀ x y, G p x y → G q x y) ∧ ∃ b, G q a b)
    (back : ∀ p b, ∃ q, (∀ x y, G p x y → G q x y) ∧ ∃ a, G q a b) :
    PartialIsoSystem L M N where
  graphs := Set.range G
  inhabited := Set.range_nonempty G
  partialIso := by
    rintro _ ⟨p,rfl⟩
    exact iso p
  forth := by
    rintro _ ⟨p,rfl⟩ a
    obtain ⟨q,inc,mem⟩ := forth p a
    exact ⟨G q,Set.mem_range_self q,inc,mem⟩
  back := by
    rintro _ ⟨p,rfl⟩ b
    obtain ⟨q,inc,mem⟩ := back p b
    exact ⟨G q,Set.mem_range_self q,inc,mem⟩

def of_equiv (e : M ≃[L] N) : PartialIsoSystem L M N := by
  refine of_family (fun _ : Unit => fun a b => e a = b) (fun _ => ⟨?_,?_⟩) ?_ ?_
  · rintro a b _ _ rfl rfl
    exact e.injective.eq_iff.symm
  · intro n r xs ys h
    have hy : ys = (e ∘ xs) := funext fun i => (h i).symm
    rw [hy]
    exact (StrongHomClass.map_rel e r xs).symm
  · intro _ a
    exact ⟨(),fun _ _ h => h,e a,rfl⟩
  · intro _ b
    exact ⟨(),fun _ _ h => h,e.symm b,e.apply_symm_apply b⟩

/-- Transport the system to isomorphic copies of its two models. -/
def comap {M' N' : Type*} [L.Structure M'] [L.Structure N']
    (S : PartialIsoSystem L M N) (left : M' ≃[L] M) (right : N' ≃[L] N) :
    PartialIsoSystem L M' N' := by
  let : Nonempty (S.graphs) := S.inhabited.to_subtype
  let G (g : S.graphs) (a : M') (b : N') := g.val (left a) (right b)
  refine of_family G ?_ ?_ ?_
  · intro g
    have hg := S.partialIso g.val g.property
    constructor
    · intro a b x y ha hb
      exact left.injective.eq_iff.symm.trans ((hg.equality ha hb).trans right.injective.eq_iff)
    · intro n r xs ys h
      exact (StrongHomClass.map_rel left r xs).symm.trans
        ((hg.relation r (left ∘ xs) (right ∘ ys) h).trans (StrongHomClass.map_rel right r ys))
  · intro g a
    obtain ⟨h,hh,inc,b,hb⟩ := S.forth g.val g.property (left a)
    exact ⟨⟨h,hh⟩,fun _ _ hg => inc _ _ hg,right.symm b,by
      change h (left a) (right (right.symm b))
      rwa [right.apply_symm_apply]⟩
  · intro g b
    obtain ⟨h,hh,inc,a,ha⟩ := S.back g.val g.property (right b)
    exact ⟨⟨h,hh⟩,fun _ _ hg => inc _ _ hg,left.symm a,by
      change h (left (left.symm a)) (right b)
      rwa [left.apply_symm_apply]⟩

theorem equiv_of_countable [L.IsRelational] [Countable M] [Countable N]
    (S : PartialIsoSystem L M N) : Nonempty (M ≃[L] N) := by
  let : Nonempty (S.graphs) := S.inhabited.to_subtype
  refine equiv_of_active_graphs (fun g : S.graphs => g.val)
    (fun g => S.partialIso g.val g.property) ?_ ?_
  · intro g a
    obtain ⟨h,hh,inc,pair⟩ := S.forth g.val g.property a
    exact ⟨⟨h,hh⟩,inc,pair⟩
  · intro g b
    obtain ⟨h,hh,inc,pair⟩ := S.back g.val g.property b
    exact ⟨⟨h,hh⟩,inc,pair⟩

/-- Finiteness of a binary graph as a set of ordered pairs. -/
def FiniteGraph (g : M → N → Prop) : Prop :=
  Set.Finite {p : M × N | g p.1 p.2}

private theorem extend_finite_graph {g t : M → N → Prop}
    (hf : FiniteGraph g) (inc : ∀ x y, g x y → t x y)
    {a : M} {b : N} (hab : t a b) :
    ∃ q, FiniteGraph q ∧ (∀ x y, q x y → t x y) ∧ (∀ x y, g x y → q x y) ∧ q a b := by
  let q (x : M) (y : N) := g x y ∨ (x,y) = (a,b)
  refine ⟨q,?_,?_,fun _ _ h => Or.inl h,Or.inr rfl⟩
  · apply (hf.insert (a,b)).subset
    rintro ⟨x,y⟩ (h | h)
    · exact Or.inr h
    · exact Or.inl h
  · rintro x y (h | h)
    · exact inc x y h
    · cases Prod.mk.inj h with
      | intro hx hy => subst x; subst y; exact hab

/-- A back-and-forth system yields one consisting of finite graphs. -/
def finite_part (S : PartialIsoSystem L M N) : PartialIsoSystem L M N where
  graphs := {g | FiniteGraph g ∧ ∃ t ∈ S.graphs, ∀ x y, g x y → t x y}
  inhabited := by
    obtain ⟨t,ht⟩ := S.inhabited
    refine ⟨fun _ _ => False,?_,t,ht,fun _ _ h => h.elim⟩
    exact Set.finite_empty
  partialIso := by
    rintro g ⟨_,t,ht,inc⟩
    have h := S.partialIso t ht
    exact ⟨fun ha hb => h.equality (inc _ _ ha) (inc _ _ hb),
      fun r xs ys matched => h.relation r xs ys (fun i => inc _ _ (matched i))⟩
  forth := by
    rintro g ⟨finite,t,ht,inc⟩ a
    obtain ⟨t',ht',ext,b,hab⟩ := S.forth t ht a
    obtain ⟨q,hf,sub,contains,h⟩ := extend_finite_graph finite (fun x y h => ext x y (inc x y h)) hab
    exact ⟨q,⟨hf,t',ht',sub⟩,contains,b,h⟩
  back := by
    rintro g ⟨finite,t,ht,inc⟩ b
    obtain ⟨t',ht',ext,a,hab⟩ := S.back t ht b
    obtain ⟨q,hf,sub,contains,h⟩ := extend_finite_graph finite (fun x y h => ext x y (inc x y h)) hab
    exact ⟨q,⟨hf,t',ht',sub⟩,contains,a,h⟩

theorem finite_part_graph (S : PartialIsoSystem L M N) {g : M → N → Prop}
    (h : g ∈ S.finite_part.graphs) : FiniteGraph g := by
  change FiniteGraph g ∧ _ at h
  exact h.1

private theorem term_matched [L.IsRelational] {α : Type*}
    {g : M → N → Prop} {v : α → M} {z : α → N} (hv : ∀ i, g (v i) (z i)) (t : L.Term α) :
    g (t.realize v) (t.realize z) := by
  cases t with
  | var a => exact hv a
  | func f _ => exact isEmptyElim f

private theorem snoc_matched {k : ℕ} {g : M → N → Prop} {xs : Fin k → M} {ys : Fin k → N}
    {a : M} {b : N} (h : ∀ i, g (xs i) (ys i)) (hab : g a b) :
    ∀ i, g (Fin.snoc (α := fun _ => M) xs a i) (Fin.snoc (α := fun _ => N) ys b i) := by
  intro i
  exact Fin.lastCases (by simpa only [Fin.snoc_last] using hab)
    (fun j => by simpa only [Fin.snoc_castSucc] using h j) i

/-- First-order formulas preserve truth for matched assignments in a
back-and-forth system. No cardinality hypothesis on either model is needed. -/
theorem realize_bounded [L.IsRelational] (S : PartialIsoSystem L M N) {α : Type*}
    {k : ℕ} (φ : L.BoundedFormula α k) :
    ∀ {g : M → N → Prop}, g ∈ S.graphs →
    ∀ (v : α → M) (z : α → N) (xs : Fin k → M) (ys : Fin k → N),
      (∀ i, g (v i) (z i)) → (∀ i, g (xs i) (ys i)) →
      (φ.Realize v xs ↔ φ.Realize z ys) := by
  induction φ with
  | falsum => intros; rfl
  | equal t₁ t₂ =>
    intro g hg v z xs ys hv ht
    have matched : ∀ i, g (Sum.elim v xs i) (Sum.elim z ys i) :=
      fun i => match i with
      | .inl a => hv a
      | .inr a => ht a
    exact (S.partialIso g hg).equality (term_matched matched t₁) (term_matched matched t₂)
  | rel r ts =>
    intro g hg v z xs ys hv ht
    have matched : ∀ i, g (Sum.elim v xs i) (Sum.elim z ys i) :=
      fun i => match i with
      | .inl a => hv a
      | .inr a => ht a
    exact (S.partialIso g hg).relation r _ _ (fun i => term_matched matched (ts i))
  | imp a b ih₁ ih₂ =>
    intro g hg v z xs ys hv ht
    simp only [BoundedFormula.realize_imp,ih₁ hg v z xs ys hv ht,ih₂ hg v z xs ys hv ht]
  | all a ih =>
    intro g hg v z xs ys hv ht
    simp only [BoundedFormula.realize_all]
    constructor
    · intro ha b
      obtain ⟨h,hh,inc,a,hab⟩ := S.back g hg b
      exact (ih hh v z _ _ (fun i => inc _ _ (hv i))
        (snoc_matched (fun i => inc _ _ (ht i)) hab)).1 (ha a)
    · intro hb a
      obtain ⟨h,hh,inc,b,hab⟩ := S.forth g hg a
      exact (ih hh v z _ _ (fun i => inc _ _ (hv i))
        (snoc_matched (fun i => inc _ _ (ht i)) hab)).2 (hb b)

theorem realize_sentence [L.IsRelational] (S : PartialIsoSystem L M N) (φ : L.Sentence) :
    Sentence.Realize M φ ↔ Sentence.Realize N φ := by
  obtain ⟨g,hg⟩ := S.inhabited
  exact S.realize_bounded φ hg default default default default
    (fun i => Empty.elim i) (fun i => Fin.elim0 i)

end PartialIsoSystem

universe u w

def World.PotentiallyIsomorphic {R : Vocabulary.{u}} (V U : World.{u,w} R) : Prop :=
  Nonempty (PartialIsoSystem (lang R) V.Carrier U.Carrier)

theorem World.PotentiallyIsomorphic.of_equiv {R : Vocabulary} {V U : World R}
    (e : V.Carrier ≃[lang R] U.Carrier) : V.PotentiallyIsomorphic U :=
  ⟨PartialIsoSystem.of_equiv e⟩

theorem World.PotentiallyIsomorphic.comap {R : Vocabulary} {V U V' U' : World R}
    (h : V.PotentiallyIsomorphic U) (left : V'.Carrier ≃[lang R] V.Carrier)
    (right : U'.Carrier ≃[lang R] U.Carrier) : V'.PotentiallyIsomorphic U' :=
  Nonempty.map (fun S => S.comap left right) h

theorem World.PotentiallyIsomorphic.realize_sentence {R : Vocabulary} {V U : World R}
    (h : V.PotentiallyIsomorphic U) (φ : (lang R).Sentence) :
    Sentence.Realize V.Carrier φ ↔ Sentence.Realize U.Carrier φ := by
  let : (lang R).IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)
  obtain ⟨S⟩ := h
  exact S.realize_sentence φ

theorem World.potentiallyIsomorphic_iff_iso_of_countable {R : Vocabulary} {V U : World R}
    [Countable V.Carrier] [Countable U.Carrier] :
    V.PotentiallyIsomorphic U ↔ Nonempty (V.Carrier ≃[lang R] U.Carrier) := by
  let : (lang R).IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)
  exact ⟨fun ⟨S⟩ => S.equiv_of_countable,fun ⟨e⟩ => World.PotentiallyIsomorphic.of_equiv e⟩

theorem World.potentiallyIsomorphic_iff_finite_system {R : Vocabulary} {V U : World R} :
    V.PotentiallyIsomorphic U ↔
      ∃ S : PartialIsoSystem (lang R) V.Carrier U.Carrier,
        ∀ g ∈ S.graphs, PartialIsoSystem.FiniteGraph g :=
  ⟨fun ⟨S⟩ => ⟨S.finite_part,fun _ h => S.finite_part_graph h⟩,fun ⟨S,_⟩ => ⟨S⟩⟩

end Lindstrom
