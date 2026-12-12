module
public import Lindstrom.MonadicFiberCriterion
public import Lindstrom.FinitePebbleSystem
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom
universe u v w
variable {R : Vocabulary.{u}} {V : World.{u,v} R} {U : World.{u,w} R} {k : ℕ}

namespace FinitePebbleSystem

/-- A set of at most `k` elements can be covered by one position. -/
theorem cover_finset (B : FinitePebbleSystem k V U) (s : Finset V.Carrier) (small : s.card ≤ k) :
    ∃ p ∈ B.positions, p.card ≤ s.card ∧ ∀ a ∈ s, ∃ b, (a,b) ∈ p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,B.empty_mem,le_rfl,by simp⟩
  | @insert a s fresh ih =>
    rw [Finset.card_insert_of_notMem fresh] at small
    have bound : s.card < k := small
    obtain ⟨p,hp,card,cover⟩ := ih bound.le
    obtain ⟨b,hb⟩ := B.forth p hp (card.trans_lt bound) a
    refine ⟨addPebblePair a b p,hb,?_,?_⟩
    · rw [Finset.card_insert_of_notMem fresh]
      exact (Finset.card_insert_le (a,b) p).trans (Nat.succ_le_succ card)
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨b,(mem_addPebblePair x b).2 (Or.inl rfl)⟩
      · obtain ⟨y,hy⟩ := cover x hx
        exact ⟨y,(mem_addPebblePair a b).2 (Or.inr hy)⟩

end FinitePebbleSystem

namespace Monadic

abbrev ProfileFiber (W : World R) (t : Set (R 1)) :=
  {a : W.Carrier // unaryProfile W a = t}

/-- Agreement on every finite count up to `k` is meaningful on arbitrary
carriers, including infinite fibers. -/
def TruncatedCountsAgree (k : ℕ) (V : World R) (U : World R) : Prop :=
  ∀ t n, n ≤ k → (Nonempty (Fin n ↪ ProfileFiber V t) ↔ Nonempty (Fin n ↪ ProfileFiber U t))

private theorem transfer_embedding (B : FinitePebbleSystem k V U) (t : Set (R 1)) {n : ℕ}
    (small : n ≤ k) (e : Fin n ↪ ProfileFiber V t) : Nonempty (Fin n ↪ ProfileFiber U t) := by
  classical
  let values : Fin n ↪ V.Carrier := e.trans (Function.Embedding.subtype _)
  let s := (Finset.univ : Finset (Fin n)).map values
  have size : s.card = n := by simp [s]
  obtain ⟨p,hp,_,cover⟩ := B.cover_finset s (by rwa [size])
  choose y hy using fun i => cover (values i) (Finset.mem_map_of_mem values (Finset.mem_univ i))
  let iso := B.partialIso p hp
  have profile (i : Fin n) : unaryProfile U (y i) = t :=
    (profiles_of_matched iso (hy i)).symm.trans (e i).property
  refine ⟨⟨fun i => ⟨y i,profile i⟩,fun i j eq => ?_⟩⟩
  exact values.injective ((iso.equality (hy i) (hy j)).2 (congrArg Subtype.val eq))

private def reversePebbles (B : PebbleSystem k V U) : PebbleSystem k U V where
  positions ys xs := B.positions xs ys
  inhabited := by
    obtain ⟨xs,ys,h⟩ := B.inhabited
    exact ⟨ys,xs,h⟩
  atoms _ _ h := ⟨fun i j => ((B.atoms _ _ h).equality i j).symm,
    fun n r i => ((B.atoms _ _ h).relation n r i).symm⟩
  forth _ _ h := B.back _ _ h
  back _ _ h := B.forth _ _ h

theorem truncatedCountsAgree_of_pebbleEquivalent (h : V.PebbleEquivalent k U) :
    TruncatedCountsAgree k V U := by
  obtain ⟨B⟩ := h
  intro t n small
  exact ⟨fun ⟨e⟩ => transfer_embedding B.toFinite t small e,
    fun ⟨e⟩ => transfer_embedding (reversePebbles B).toFinite t small e⟩

private theorem unused_right_of_truncated {X Y T : Type*} {left : X → T} {right : Y → T}
    (p : FiniteColorMatching left right)
    (small : ¬ Nonempty (Fin k ↪ {z : X × Y // p.graph z.1 z.2}))
    (a : X) (unused : ∀ b, ¬ p.graph a b)
    (counts : ∀ n ≤ k, (Nonempty (Fin n ↪ {x // left x = left a}) ↔
      Nonempty (Fin n ↪ {y // right y = left a}))) :
    ∃ b, left a = right b ∧ ∀ x, ¬ p.graph x b := by
  classical
  let A := {x // left x = left a}
  let B := {y // right y = left a}
  let g (x : A) (y : B) := p.graph x.val y.val
  obtain ⟨l,r,eq⟩ := paired_enumerations k counts
  by_cases short : l.length < k
  · let eL : Fin l.length ≃ A := Equiv.ofBijective l.entry ⟨l.entry.injective,l.exhausted short⟩
    let eR : Fin r.length ≃ B := Equiv.ofBijective r.entry
      ⟨r.entry.injective,r.exhausted (eq ▸ short)⟩
    let e : A ≃ B := eL.symm.trans ((finCongr eq).trans eR)
    have finite : Set.Finite {y : B | ∃ x : A, g x y} :=
      (p.finiteRight.preimage_embedding (Function.Embedding.subtype (fun y => right y = left a))).subset
        (fun y ⟨x,hx⟩ => ⟨x.val,hx⟩)
    have equal {x x' : A} {y y' : B} (hx : g x y) (hy : g x' y') : x = x' ↔ y = y' :=
      ⟨fun h => Subtype.ext ((p.equality hx hy).1 (congrArg Subtype.val h)),
        fun h => Subtype.ext ((p.equality hx hy).2 (congrArg Subtype.val h))⟩
    obtain ⟨b,hb⟩ := FiniteColorMatching.unused_target g finite
      (fun {_ _ _ _} hx hy => equal hx hy) (Or.inl ⟨e⟩) ⟨a,rfl⟩ (fun b => unused b.val)
    exact ⟨b.val,b.property.symm,fun x hx => hb ⟨x,(p.colors hx).trans b.property⟩ hx⟩
  · have le := l.le_depth
    have h : k = r.length := by omega
    let e : Fin k ↪ B := (finCongr h).toEmbedding.trans r.entry
    by_contra! full
    choose x hx using fun i => full (e i).val (e i).property.symm
    apply small
    refine ⟨⟨fun i => ⟨(x i,(e i).val),hx i⟩,fun i j h => ?_⟩⟩
    exact e.injective (Subtype.ext (congrArg (fun z => z.val.2) h))

private noncomputable def matchingOfPosition {p : Finset (V.Carrier × U.Carrier)}
    (iso : IsPartialIso (L := lang R) (fun x y => (x,y) ∈ p)) :
    FiniteColorMatching (unaryProfile V) (unaryProfile U) := by
  classical
  exact {
    graph := fun x y => (x,y) ∈ p
    finiteLeft := (p.image Prod.fst).finite_toSet.subset (fun x ⟨y,h⟩ => Finset.mem_image_of_mem _ h)
    finiteRight := (p.image Prod.snd).finite_toSet.subset (fun y ⟨x,h⟩ => Finset.mem_image_of_mem _ h)
    equality := fun {_ _ _ _} h h' => iso.equality h h'
    colors := fun {_ _} h => profiles_of_matched iso h
  }

private theorem extend_position (zero : ∀ r : R 0, V.rel r Fin.elim0 ↔ U.rel r Fin.elim0)
    (arity : ArityBound R 1) (counts : TruncatedCountsAgree k V U)
    {p : Finset (V.Carrier × U.Carrier)} (small : p.card < k)
    (iso : IsPartialIso (L := lang R) (fun x y => (x,y) ∈ p)) (a : V.Carrier) :
    ∃ y, (addPebblePair a y p).card ≤ k ∧
      IsPartialIso (L := lang R) (fun x b => (x,b) ∈ addPebblePair a y p) := by
  classical
  by_cases used : ∃ b, (a,b) ∈ p
  · obtain ⟨b,hb⟩ := used
    have eq : addPebblePair a b p = p := Finset.insert_eq_of_mem hb
    refine ⟨b,?_⟩
    rw [eq]
    exact ⟨small.le,iso⟩
  · let G := matchingOfPosition iso
    have bound : ¬ Nonempty (Fin k ↪ {z : V.Carrier × U.Carrier // G.graph z.1 z.2}) := by
      rintro ⟨e⟩
      have h : Fintype.card (Fin k) ≤ Fintype.card p := Fintype.card_le_of_embedding e
      exact (Nat.not_le_of_lt small) (by simpa using h)
    have unused : ∀ b, ¬ G.graph a b := fun b h => used ⟨b,h⟩
    obtain ⟨b,agree,fresh⟩ := unused_right_of_truncated G bound a unused (counts (unaryProfile V a))
    let next := G.add a b unused fresh agree
    have graph : ∀ x y, next.graph x y ↔ (x,y) ∈ addPebblePair a b p := by
      intro x y
      rw [mem_addPebblePair, Prod.mk.injEq, or_comm]
      rfl
    have good := partialIso_of_matching arity zero next
    exact ⟨b,(Finset.card_insert_le (a,b) p).trans small,
      ⟨fun {_ _ _ _} h h' => good.equality ((graph _ _).2 h) ((graph _ _).2 h'),
        fun {_} r xs ys h => good.relation r xs ys (fun i => (graph _ _).2 (h i))⟩⟩

private theorem swap_position (p : Finset (V.Carrier × U.Carrier))
    (iso : IsPartialIso (L := lang R) (fun x y => (x,y) ∈ p)) :
    IsPartialIso (L := lang R)
      (fun y x => (y,x) ∈ p.map (Equiv.prodComm _ _).toEmbedding) := by
  have mem {x : V.Carrier} {y : U.Carrier} (h : (y,x) ∈ p.map (Equiv.prodComm _ _).toEmbedding) :
      (x,y) ∈ p := by
    obtain ⟨⟨a,b⟩,hab,eq⟩ := Finset.mem_map.1 h
    change (b,a) = (y,x) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact hab
  exact ⟨fun {_ _ _ _} h h' => (iso.equality (mem h) (mem h')).symm,
    fun {_} r ys xs h => (iso.relation r xs ys (fun i => mem (h i))).symm⟩

/-- The nullary values and unary fiber counts up to `k` completely determine
the `k`-pebble equivalence of monadic structures. -/
theorem pebbleEquivalent_iff_truncatedCounts (arity : ArityBound R 1) :
    V.PebbleEquivalent k U ↔
      (∀ r : R 0, V.rel r Fin.elim0 ↔ U.rel r Fin.elim0) ∧ TruncatedCountsAgree k V U := by
  classical
  constructor
  · intro h
    obtain ⟨B⟩ := (World.pebbleEquivalent_iff_finite_system).1 h
    exact ⟨fun r => (B.partialIso ∅ B.empty_mem).relation r Fin.elim0 Fin.elim0 (fun i => i.elim0),
      truncatedCountsAgree_of_pebbleEquivalent h⟩
  · rintro ⟨zero,counts⟩
    apply (World.pebbleEquivalent_iff_finite_system).2
    refine ⟨{
      positions := {p | p.card ≤ k ∧ IsPartialIso (L := lang R) (fun x y => (x,y) ∈ p)}
      inhabited := ?_
      card_le := fun _ h => h.1
      partialIso := fun _ h => h.2
      restrict := ?_
      forth := fun _ hp small a => extend_position zero arity counts small hp.2 a
      back := ?_
    }⟩
    · refine ⟨∅,by simp,?_⟩
      have e := partialIso_of_matching (V := V) (U := U) arity zero (FiniteColorMatching.empty _ _)
      exact ⟨fun {_ _ _ _} h => (Finset.notMem_empty _ h).elim,
        fun {_} r xs ys h => e.relation r xs ys (fun i => (Finset.notMem_empty _ (h i)).elim)⟩
    · intro p hp q sub
      exact ⟨(Finset.card_le_card sub).trans hp.1,
        ⟨fun {_ _ _ _} h h' => hp.2.equality (sub h) (sub h'),
          fun {_} r xs ys h => hp.2.relation r xs ys (fun i => sub (h i))⟩⟩
    · intro p hp small b
      let swap : V.Carrier × U.Carrier ↪ U.Carrier × V.Carrier := (Equiv.prodComm _ _).toEmbedding
      have size : (p.map swap).card < k := by simpa using small
      obtain ⟨a,card,iso⟩ := extend_position (fun r => (zero r).symm) arity
        (fun t n h => (counts t n h).symm) size (swap_position p hp.2) b
      have eq : (addPebblePair b a (p.map swap)).map (Equiv.prodComm _ _).toEmbedding = addPebblePair a b p := by
        simp [addPebblePair, Finset.map_insert, Finset.map_map, swap, Function.Embedding.trans]
      refine ⟨a,?_⟩
      rw [← eq]
      exact ⟨(Finset.card_map _).trans_le card,swap_position _ iso⟩

private theorem fin_embedding_iff_le_card {X : Type*} {n : ℕ} :
    Nonempty (Fin n ↪ X) ↔ (n : ℕ∞) ≤ ENat.card X := by
  rw [ENat.card, Cardinal.natCast_le_toENat]
  simpa only [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero] using
    (Cardinal.lift_mk_le' (α := Fin n) (β := X)).symm

theorem truncatedCountsAgree_iff_min_card :
    TruncatedCountsAgree k V U ↔
      ∀ t, min (k : ℕ∞) (ENat.card (ProfileFiber V t)) =
        min (k : ℕ∞) (ENat.card (ProfileFiber U t)) := by
  constructor
  · intro counts t
    apply ENat.eq_of_forall_natCast_le_iff
    intro n
    simp only [le_min_iff, ENat.natCast_le_natCast, ← fin_embedding_iff_le_card]
    exact and_congr_right (counts t n)
  · intro counts t n hn
    simpa only [le_min_iff, ENat.natCast_le_natCast, hn, true_and, ← fin_embedding_iff_le_card] using
      (Iff.of_eq (congrArg (fun c : ℕ∞ => (n : ℕ∞) ≤ c) (counts t)))

theorem pebbleEquivalent_iff_min_card (arity : ArityBound R 1) :
    V.PebbleEquivalent k U ↔
      (∀ r : R 0, V.rel r Fin.elim0 ↔ U.rel r Fin.elim0) ∧
      ∀ t, min (k : ℕ∞) (ENat.card (ProfileFiber V t)) =
        min (k : ℕ∞) (ENat.card (ProfileFiber U t)) :=
  (pebbleEquivalent_iff_truncatedCounts arity).trans (and_congr_right fun _ => truncatedCountsAgree_iff_min_card)

/-- For monadic vocabularies, agreement for every finite number of pebbles
recovers unrestricted potential isomorphism. -/
theorem potentiallyIsomorphic_iff_all_pebbles {V U : World.{u,v} R} (arity : ArityBound R 1) :
    V.PotentiallyIsomorphic U ↔ ∀ k, V.PebbleEquivalent k U := by
  constructor
  · exact fun h k => h.pebbleEquivalent k
  · intro all
    apply (potentiallyIsomorphic_iff_fibers arity).2
    refine ⟨((pebbleEquivalent_iff_truncatedCounts arity).1 (all 0)).1,?_⟩
    intro t
    have card : ENat.card (ProfileFiber V t) = ENat.card (ProfileFiber U t) :=
      ENat.eq_of_forall_natCast_le_iff fun n =>
        fin_embedding_iff_le_card.symm.trans
          ((truncatedCountsAgree_of_pebbleEquivalent (all n) t n le_rfl).trans fin_embedding_iff_le_card)
    by_cases infinite : Infinite (ProfileFiber V t)
    · exact Or.inr ⟨infinite, ENat.card_eq_top.1 (card.symm.trans (ENat.card_eq_top.2 infinite))⟩
    · let _ : Finite (ProfileFiber V t) := (not_infinite_iff_finite.1 infinite)
      let _ : Finite (ProfileFiber U t) := ENat.card_lt_top.1 (card ▸ ENat.card_lt_top_of_finite)
      let _ := Fintype.ofFinite (ProfileFiber V t)
      let _ := Fintype.ofFinite (ProfileFiber U t)
      exact Or.inl ⟨Fintype.equivOfCardEq (by simpa using congrArg ENat.toNat card)⟩

end Monadic
end Lindstrom
