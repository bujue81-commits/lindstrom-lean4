module
public import Lindstrom.PebbleBackAndForth
public import Mathlib.Data.Finset.Card

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom
universe u v w
variable {R : Vocabulary.{u}} {k : ℕ} {V : World.{u,v} R} {U : World.{u,w} R}

noncomputable def addPebblePair {X Y : Type*} (x : X) (y : Y) (p : Finset (X × Y)) :
    Finset (X × Y) := by
  classical
  exact insert (x,y) p

theorem mem_addPebblePair {X Y : Type*} (x : X) (y : Y) {p : Finset (X × Y)} {z : X × Y} :
    z ∈ addPebblePair x y p ↔ z = (x,y) ∨ z ∈ p := by
  classical
  exact Finset.mem_insert

/-- The restriction-closed system of finite partial isomorphisms from the
usual definition of `k`-pebble potential isomorphism. The cardinal of the
graph equals that of its domain because the graph is a partial bijection. -/
structure FinitePebbleSystem (k : ℕ) (V : World R) (U : World R) where
  positions : Set (Finset (V.Carrier × U.Carrier))
  inhabited : positions.Nonempty
  card_le : ∀ p ∈ positions, p.card ≤ k
  partialIso : ∀ p ∈ positions, IsPartialIso (L := lang R) (fun x y => (x,y) ∈ p)
  restrict : ∀ p ∈ positions, ∀ q ⊆ p, q ∈ positions
  forth : ∀ p ∈ positions, p.card < k → ∀ x, ∃ y, addPebblePair x y p ∈ positions
  back : ∀ p ∈ positions, p.card < k → ∀ y, ∃ x, addPebblePair x y p ∈ positions

namespace PebbleSystem

noncomputable def pairs {X Y : Type*} (xs : Fin k → X) (ys : Fin k → Y) : Finset (X × Y) := by
  classical
  exact Finset.univ.image (fun i => (xs i,ys i))

theorem mem_pairs {X Y : Type*} {xs : Fin k → X} {ys : Fin k → Y} {p : X × Y} :
    p ∈ pairs xs ys ↔ ∃ i, (xs i,ys i) = p := by
  classical
  simp [pairs,Finset.mem_image]

theorem card_pairs {X Y : Type*} (xs : Fin k → X) (ys : Fin k → Y) :
    (pairs xs ys).card ≤ k := by
  classical
  simpa [pairs] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin k)))
    (f := fun i => (xs i,ys i)))

theorem partialIso_of_subset_pairs {xs : Fin k → V.Carrier} {ys : Fin k → U.Carrier}
    (h : PebbleAtoms V U xs ys) {p : Finset (V.Carrier × U.Carrier)} (sub : p ⊆ pairs xs ys) :
    IsPartialIso (L := lang R) (fun a b => (a,b) ∈ p) := by
  constructor
  · intro a b x y ha hb
    obtain ⟨i,ei⟩ := mem_pairs.1 (sub ha)
    obtain ⟨j,ej⟩ := mem_pairs.1 (sub hb)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ei
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ej
    exact h.equality i j
  · intro n r as bs agree
    choose i hi using fun j => mem_pairs.1 (sub (agree j))
    have ha : xs ∘ i = as := funext fun j => congrArg Prod.fst (hi j)
    have hb : ys ∘ i = bs := funext fun j => congrArg Prod.snd (hi j)
    change V.rel r as ↔ U.rel r bs
    simpa only [ha,hb] using h.relation n r i

/-- Choose an index whose replacement cannot remove any of the prescribed
pairs. There is one reserved representative per pair of the subgraph. -/
theorem unused_name {X Y : Type*} {xs : Fin k → X} {ys : Fin k → Y} {p : Finset (X × Y)}
    (sub : p ⊆ pairs xs ys) (small : p.card < k) :
    ∃ i, ∀ q ∈ p, ∃ j ≠ i, (xs j,ys j) = q := by
  classical
  choose pick hpick using fun q : p => mem_pairs.1 (sub q.property)
  let used := Finset.univ.image pick
  have h : used.card < (Finset.univ : Finset (Fin k)).card := by
    have hcard : used.card ≤ p.card := by
      simpa [used] using (Finset.card_image_le (s := (Finset.univ : Finset p)) (f := pick))
    simpa using hcard.trans_lt small
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  refine ⟨i,fun q hq => ?_⟩
  let qp : p := ⟨q,hq⟩
  have hm : pick qp ∈ used := Finset.mem_image_of_mem pick (Finset.mem_univ qp)
  exact ⟨pick qp,fun eq => hi (eq ▸ hm),hpick qp⟩

theorem addPair_subset_update {X Y : Type*} {xs : Fin k → X} {ys : Fin k → Y} {p : Finset (X × Y)}
    {i : Fin k} (keep : ∀ q ∈ p, ∃ j ≠ i, (xs j,ys j) = q) (x : X) (y : Y) :
    addPebblePair x y p ⊆ pairs (Function.update xs i x) (Function.update ys i y) := by
  intro q hq
  rcases (mem_addPebblePair x y).1 hq with rfl | hq
  · exact mem_pairs.2 ⟨i,by simp⟩
  · obtain ⟨j,hj,eq⟩ := keep q hq
    exact mem_pairs.2 ⟨j,by simpa [hj] using eq⟩

/-- Restrict named positions to obtain the usual finite partial-map system. -/
def toFinite (B : PebbleSystem k V U) : FinitePebbleSystem k V U where
  positions := {p | ∃ xs ys, B.positions xs ys ∧ p ⊆ pairs xs ys}
  inhabited := by
    obtain ⟨xs,ys,h⟩ := B.inhabited
    exact ⟨∅,xs,ys,h,Finset.empty_subset _⟩
  card_le := by
    rintro p ⟨xs,ys,_,sub⟩
    exact (Finset.card_le_card sub).trans (card_pairs xs ys)
  partialIso := by
    rintro p ⟨xs,ys,h,sub⟩
    exact partialIso_of_subset_pairs (B.atoms xs ys h) sub
  restrict := by
    rintro p ⟨xs,ys,h,sub⟩ q hq
    exact ⟨xs,ys,h,hq.trans sub⟩
  forth := by
    rintro p ⟨xs,ys,h,sub⟩ hp x
    obtain ⟨i,hi⟩ := unused_name sub hp
    obtain ⟨y,hy⟩ := B.forth xs ys h i x
    exact ⟨y,_,_,hy,addPair_subset_update hi x y⟩
  back := by
    rintro p ⟨xs,ys,h,sub⟩ hp y
    obtain ⟨i,hi⟩ := unused_name sub hp
    obtain ⟨x,hx⟩ := B.back xs ys h i y
    exact ⟨x,_,_,hx,addPair_subset_update hi x y⟩

end PebbleSystem

namespace FinitePebbleSystem

theorem empty_mem (B : FinitePebbleSystem k V U) : ∅ ∈ B.positions := by
  obtain ⟨p,hp⟩ := B.inhabited
  exact B.restrict p hp ∅ (Finset.empty_subset p)

theorem remove_name (B : FinitePebbleSystem k V U) {p : Finset (V.Carrier × U.Carrier)}
    (hp : p ∈ B.positions) {xs : Fin k → V.Carrier} {ys : Fin k → U.Carrier}
    (h : ∀ i, (xs i,ys i) ∈ p) (i : Fin k) :
    ∃ q ∈ B.positions, q.card < k ∧ ∀ j ≠ i, (xs j,ys j) ∈ q := by
  classical
  let q := ((Finset.univ : Finset (Fin k)).erase i).image (fun j => (xs j,ys j))
  have incl : q ⊆ p := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.1 hz
    exact h j
  have small : q.card < k := by
    have hcard : q.card ≤ ((Finset.univ : Finset (Fin k)).erase i).card := Finset.card_image_le
    have hlt : ((Finset.univ : Finset (Fin k)).erase i).card < (Finset.univ : Finset (Fin k)).card :=
      Finset.card_erase_lt_of_mem (Finset.mem_univ i)
    simpa using hcard.trans_lt hlt
  exact ⟨q,B.restrict p hp q incl,small,
    fun j hj => Finset.mem_image_of_mem _ (Finset.mem_erase_of_ne_of_mem hj (Finset.mem_univ j))⟩

theorem updated_pairs {xs : Fin k → V.Carrier} {ys : Fin k → U.Carrier}
    {p : Finset (V.Carrier × U.Carrier)} {i : Fin k} (keep : ∀ j ≠ i, (xs j,ys j) ∈ p)
    (x : V.Carrier) (y : U.Carrier) :
    ∀ j, ((Function.update xs i x) j,(Function.update ys i y) j) ∈ addPebblePair x y p := by
  intro j
  apply (mem_addPebblePair x y).2
  by_cases e : j = i
  · subst j
    simp
  · exact Or.inr (by simpa [e] using keep j e)

/-- Give the pebbles names. Removing a name leaves at most `k - 1` pairs,
so the corresponding partial map can be extended. -/
def toNamed (B : FinitePebbleSystem k V U) : PebbleSystem k V U where
  positions xs ys := ∃ p ∈ B.positions, ∀ i, (xs i,ys i) ∈ p
  inhabited := by
    let x := Classical.choice V.inhabited
    by_cases h : k = 0
    · subst k
      exact ⟨Fin.elim0,Fin.elim0,∅,B.empty_mem,fun i => i.elim0⟩
    · obtain ⟨y,hy⟩ := B.forth ∅ B.empty_mem (by simpa using Nat.pos_of_ne_zero h) x
      exact ⟨fun _ => x,fun _ => y,addPebblePair x y ∅,hy,fun _ => (mem_addPebblePair x y).2 (Or.inl rfl)⟩
  atoms := by
    rintro xs ys ⟨p,hp,mem⟩
    have iso := B.partialIso p hp
    exact ⟨fun i j => iso.equality (mem i) (mem j),fun _ r i => iso.relation r _ _ (fun j => mem (i j))⟩
  forth := by
    rintro xs ys ⟨p,hp,mem⟩ i x
    obtain ⟨q,hq,small,keep⟩ := B.remove_name hp mem i
    obtain ⟨y,hy⟩ := B.forth q hq small x
    exact ⟨y,addPebblePair x y q,hy,updated_pairs keep x y⟩
  back := by
    rintro xs ys ⟨p,hp,mem⟩ i y
    obtain ⟨q,hq,small,keep⟩ := B.remove_name hp mem i
    obtain ⟨x,hx⟩ := B.back q hq small y
    exact ⟨x,addPebblePair x y q,hx,updated_pairs keep x y⟩

end FinitePebbleSystem

theorem World.pebbleEquivalent_iff_finite_system :
    V.PebbleEquivalent k U ↔ Nonempty (FinitePebbleSystem k V U) :=
  ⟨Nonempty.map PebbleSystem.toFinite,Nonempty.map FinitePebbleSystem.toNamed⟩

end Lindstrom
