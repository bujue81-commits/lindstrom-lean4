module
public import Lindstrom.RankedEncoding

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom.Encoding
universe u w
variable {R : Vocabulary.{u}}

namespace Witness
variable (V U : World.{u,w} R)

noncomputable def rankedWorld (F : Finset (RelSymbol R)) (d : ℕ) : World (Ranked R) where
  Carrier := Carrier V U d
  inhabited := inferInstance
  rel := fun {_} r xs => match r with
    | .base r => (world V U F d).rel r xs
    | .index => ∃ k : Fin (d+1), xs 0 = index V U k
    | .before => ∃ k l : Fin (d+1), xs 0 = index V U k ∧ xs 1 = index V U l ∧ k < l
    | .atIndex => ∃ k : Fin (d+1), xs 1 = index V U k ∧
        marked (world V U F d) (.level (some k.val)) (xs 0)

variable {V U} {F : Finset (RelSymbol R)} {d : ℕ}
local notation "W" => rankedWorld V U F d
local notation "idx" => index V U (d := d)

theorem ranked_core : core W = world V U F d := rfl

theorem isIndex_index (k : Fin (d+1)) : isIndex W (idx k) := ⟨k,rfl⟩

@[simp] theorem before_iff {k l : Fin (d+1)} : before W (idx k) (idx l) ↔ k < l := by
  simp [before, rankedWorld, index]

@[simp] theorem atIndex_iff {p : Carrier V U d} {k : Fin (d+1)} :
    atIndex W p (idx k) ↔ marked (core W) (.level (some k.val)) p := by
  change (∃ l : Fin (d+1), idx k = idx l ∧ marked (world V U F d) (.level (some l.val)) p) ↔
    marked (world V U F d) (.level (some k.val)) p
  simp [index]

noncomputable def indexEquiv : Fin (d+1) ≃ Index W :=
  Equiv.ofBijective (fun k => ⟨idx k, isIndex_index k⟩) (by
    constructor
    · intro k l h
      have h' := congrArg Subtype.val h
      exact Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h'))
    · rintro ⟨x,k,hx⟩
      exact ⟨k,Subtype.ext hx.symm⟩)

theorem ranked_system (eq : reductProfile F d V = reductProfile F d U) : RankedSystem W F := by
  constructor
  · rintro _ _ ⟨k,rfl⟩ ⟨l,rfl⟩ hne hlt
    have hkl : k ≠ l := fun h => hne (congrArg idx h)
    exact before_iff.2 (lt_of_le_of_ne (le_of_not_gt (fun h => hlt (before_iff.2 h))) hkl.symm)
  · obtain ⟨p,hp⟩ := start eq
    refine ⟨idx 0,p,isIndex_index 0,atIndex_iff.2 hp,?_⟩
    rintro _ ⟨k,rfl⟩ hk
    exact Nat.not_lt_zero k.val (before_iff.1 hk)
  · rintro _ _ ⟨k,rfl⟩ ⟨l,rfl⟩ hk
    have hkl : k.val < l.val := before_iff.1 hk
    let next : Fin (d+1) := ⟨k.val+1,by omega⟩
    refine ⟨idx next,isIndex_index next,before_iff.2 (Nat.lt_succ_self k.val),?_⟩
    rintro _ ⟨m,rfl⟩ hm hm'
    have h₁ : k.val < m.val := before_iff.1 hm
    have h₂ : m.val < k.val + 1 := before_iff.1 hm'
    omega
  · rintro _ _ p ⟨k,rfl⟩ ⟨l,rfl⟩ ⟨hlt,hnext⟩ hp
    have hkl : k.val < l.val := before_iff.1 hlt
    let next : Fin (d+1) := ⟨k.val+1,by omega⟩
    have heq : l = next := by
      apply Fin.ext
      by_contra hn
      have h' : next.val < l.val := by dsimp [next] at hn ⊢; omega
      exact hnext (idx next) (isIndex_index next)
        (before_iff.2 (Nat.lt_succ_self k.val)) (before_iff.2 h')
    rw [heq]
    obtain ⟨hg,h₀,h₁⟩ := stepAt (F := F) (show k.val < d by omega) p (atIndex_iff.1 hp)
    refine ⟨hg,?_,?_⟩
    · intro a ha
      obtain ⟨q,b,hq,hb,hinc,hab⟩ := h₀ a ha
      exact ⟨q,b,atIndex_iff.2 hq,hb,hinc,hab⟩
    · intro a ha
      obtain ⟨q,b,hq,hb,hinc,hab⟩ := h₁ a ha
      exact ⟨q,b,atIndex_iff.2 hq,hb,hinc,hab⟩

end Witness

/-- The indices at or below a given index. The local comparison conditions suffice
for its finiteness to be inherited by immediate successors. -/
def indexPrefix (W : World (Ranked R)) (i : W.Carrier) : Set W.Carrier :=
  {j | isIndex W j ∧ ¬ before W i j}

variable {W : World (Ranked R)} {F : Finset (RelSymbol R)}

theorem RankedSystem.finite_prefix_start (h : RankedSystem W F) {i : W.Carrier}
    (hi : isIndex W i) (hmin : ∀ j, isIndex W j → ¬ before W j i) :
    (indexPrefix W i).Finite := by
  apply (Set.finite_singleton i).subset
  rintro j ⟨hj,hij⟩
  have hEq : i = j := Classical.byContradiction fun hne =>
    hmin j hj (h.compare i j hi hj hne hij)
  exact hEq.symm

theorem RankedSystem.finite_prefix_next (h : RankedSystem W F) {i j : W.Carrier}
    (hj : isIndex W j) (hab : Immediate W i j) (hi : (indexPrefix W i).Finite) :
    (indexPrefix W j).Finite := by
  classical
  apply (hi.insert j).subset
  rintro k ⟨hk,hjk⟩
  by_cases hEq : k = j
  · exact Or.inl hEq
  · refine Or.inr ⟨hk,fun hik => ?_⟩
    exact hab.2 k hk hik (h.compare j k hj hk (Ne.symm hEq) hjk)

theorem RankedSystem.next_of_finite_prefix (h : RankedSystem W F) [Infinite (Index W)]
    {i : W.Carrier} (hi : isIndex W i) (hp : (indexPrefix W i).Finite) :
    ∃ j, isIndex W j ∧ Immediate W i j ∧ (indexPrefix W j).Finite := by
  classical
  have existsLarger : ∃ j, isIndex W j ∧ before W i j := by
    by_contra hno
    let : Finite (indexPrefix W i) := hp
    have hfin : Finite (Index W) :=
      Finite.of_injective (fun j : Index W => (⟨j.val, j.property,
        fun hij => hno ⟨j.val,j.property,hij⟩⟩ : indexPrefix W i))
        (fun a b heq => Subtype.ext (congrArg (fun x : indexPrefix W i => x.val) heq))
    exact (not_finite_iff_infinite.2 (inferInstance : Infinite (Index W))) hfin
  obtain ⟨k,hk,hik⟩ := existsLarger
  obtain ⟨j,hj,hn⟩ := h.successor i k hi hk hik
  exact ⟨j,hj,hn,h.finite_prefix_next hj hn hp⟩

/-- Codes at levels with a finite prefix form a genuine back-and-forth system
whenever the entire index domain is infinite. -/
theorem RankedSystem.active_of_infinite (h : RankedSystem W F) [Infinite (Index W)] :
    ∃ P : W.Carrier → Prop, (∃ p, marked (markActive (core W) P) (.level none) p) ∧
      StepAt (markActive (core W) P) F none none := by
  let P (p : W.Carrier) := ∃ i, isIndex W i ∧ (indexPrefix W i).Finite ∧ atIndex W p i
  obtain ⟨i,p,hi,hp,hmin⟩ := h.start
  refine ⟨P,⟨p,i,hi,h.finite_prefix_start hi hmin,hp⟩,?_⟩
  rintro p ⟨i,hi,hfin,hp⟩
  obtain ⟨j,hj,hij,hfin'⟩ := h.next_of_finite_prefix hi hfin
  obtain ⟨good,left,right⟩ := h.step i j p hi hj hij hp
  refine ⟨good,?_,?_⟩
  · intro a ha
    obtain ⟨q,b,hq,hb,inc,edge⟩ := left a ha
    exact ⟨q,b,⟨j,hj,hfin',hq⟩,hb,inc,edge⟩
  · intro a ha
    obtain ⟨q,b,hq,hb,inc,edge⟩ := right a ha
    exact ⟨q,b,⟨j,hj,hfin',hq⟩,hb,inc,edge⟩

end Lindstrom.Encoding
