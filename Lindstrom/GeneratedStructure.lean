module
public import Lindstrom.NativeProfiles

@[expose] public section
open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Lindstrom
variable {L : Language} {M N : Type*} [L.Structure M] [L.Structure N]

theorem termDepth_relabel {α β : Type*} (t : L.Term α) (f : α → β) :
    termDepth (t.relabel f) = termDepth t := by
  induction t with
  | var => rfl
  | func _ _ ih => simp only [Term.relabel,termDepth,ih]

private theorem realize_old_term {k : ℕ} (t : L.Term (Empty ⊕ Fin k)) (xs : Fin k → M) (a : M) :
    (t.relabel (Sum.map id Fin.castSucc)).realize (Sum.elim Empty.elim (Fin.snoc xs a)) =
      t.realize (Sum.elim Empty.elim xs) := by
  rw [Term.realize_relabel]
  congr 1
  funext x
  rcases x with e | i
  · exact nomatch e
  · simp only [Function.comp_apply,Sum.map_inr,Sum.elim_inr,Fin.snoc_castSucc]

namespace NativeProfile

/-- Choose responses to a prescribed tuple, leaving n rounds unused. -/
theorem match_tuple {d n k : ℕ} (xs : Fin k → M)
    (h : profile (L := L) d (n+k) (Fin.elim0 : Fin 0 → M) =
      profile d (n+k) (Fin.elim0 : Fin 0 → N)) :
    ∃ ys : Fin k → N, profile (L := L) d n xs = profile d n ys := by
  induction k generalizing n with
  | zero =>
    rw [Subsingleton.elim xs Fin.elim0]
    exact ⟨Fin.elim0,h⟩
  | succ k ih =>
    have h' : profile (L := L) d (n+1+k) (Fin.elim0 : Fin 0 → M) =
        profile d (n+1+k) (Fin.elim0 : Fin 0 → N) := by
      rw [show n+1+k = n+(k+1) by omega]
      exact h
    obtain ⟨ys,hy⟩ := ih (Fin.init xs) h'
    obtain ⟨y,heq⟩ := AtomicBasis.match_extension (test d) hy (xs (Fin.last k))
    rw [Fin.snoc_init_self] at heq
    exact ⟨Fin.snoc ys y,heq.symm⟩

/-- Every element can be named by a term of the given depth in the tuple. -/
def NamedBy {k : ℕ} (d : ℕ) (xs : Fin k → M) :=
  ∀ a : M, ∃ t : TermsAtDepth L (Empty ⊕ Fin k) d, t.val.realize (Sum.elim Empty.elim xs) = a

theorem exists_namedBy_of_closure [Finite M] {k} (xs : Fin k → M)
    (h : Substructure.closure L (Set.range xs) = ⊤) :
    ∃ d, NamedBy (L := L) d xs := by
  classical
  let _ := Fintype.ofFinite M
  have names (a : M) : ∃ t : L.Term (Empty ⊕ Fin k), t.realize (Sum.elim Empty.elim xs) = a := by
    have ma : a ∈ Substructure.closure L (Set.range xs) := h.symm ▸ Substructure.mem_top a
    obtain ⟨term,ht⟩ := Substructure.mem_closure_iff_exists_term.1 ma
    let f (b : Set.range xs) : Empty ⊕ Fin k := .inr b.property.choose
    refine ⟨term.relabel f,?_⟩
    rw [Term.realize_relabel,← ht]
    congr 1
    funext b
    exact b.property.choose_spec
  choose t ht using names
  refine ⟨Finset.univ.sup (termDepth ∘ t),fun a => ?_⟩
  exact ⟨⟨t a,Finset.le_sup (f := termDepth ∘ t) (Finset.mem_univ a)⟩,ht a⟩

/-- At a tuple that names every element, one remaining round tests whether the
term evaluations exhaust the other model. Atomic tests certify the resulting map. -/
theorem equiv_of_named_profile {d k : ℕ} {xs : Fin k → M} {ys : Fin k → N}
    (names : NamedBy (L := L) d xs)
    (h : profile (L := L) (d+1) 1 xs = profile (d+1) 1 ys) : Nonempty (M ≃[L] N) := by
  classical
  choose t ht using names
  let f (a : M) := (t a).val.realize (Sum.elim Empty.elim ys)
  have injective : Function.Injective f := by
    intro a b eq
    have p := profile_preserves (.equal (t a).val (t b).val : L.BoundedFormula Empty k)
      xs ys h (Nat.zero_le _) (max_le ((t a).property.trans (Nat.le_succ d)) ((t b).property.trans (Nat.le_succ d)))
    have same : (t a).val.realize (Sum.elim Empty.elim xs) =
      (t b).val.realize (Sum.elim Empty.elim xs) := p.2 eq
    exact (ht a).symm.trans (same.trans (ht b))
  have surjective : Function.Surjective f := by
    intro b
    obtain ⟨a,h'⟩ := AtomicBasis.match_extension (test (L := L) (d+1)) h.symm b
    let t' := (t a).val.relabel (Sum.map id Fin.castSucc)
    have td : termDepth t' ≤ d+1 := (termDepth_relabel _ _).trans_le ((t a).property.trans (Nat.le_succ d))
    have p := profile_preserves (.equal t' (.var (.inr (Fin.last k))) : L.BoundedFormula Empty (k+1))
      (Fin.snoc xs a) (Fin.snoc ys b) h' le_rfl (max_le td (Nat.zero_le _))
    have left : t'.realize (Sum.elim Empty.elim (Fin.snoc xs a)) = (Fin.snoc xs a : Fin (k+1) → M) (Fin.last k) := by
      simpa only [t',Fin.snoc_last,realize_old_term] using ht a
    have right : t'.realize (Sum.elim Empty.elim (Fin.snoc ys b)) = (Fin.snoc ys b : Fin (k+1) → N) (Fin.last k) :=
      p.1 left
    exact ⟨a,by simpa only [f,t',Fin.snoc_last,realize_old_term] using right⟩
  let e := _root_.Equiv.ofBijective f ⟨injective,surjective⟩
  refine ⟨{ e with map_fun' := ?_,map_rel' := ?_ }⟩
  · intro n g args
    let term := Term.func g (fun i => (t (args i)).val)
    have termBound : termDepth term ≤ d+1 :=
      (termDepth_func_le g _).2 (fun i => (t (args i)).property)
    have p := profile_preserves
      (.equal (t (Structure.funMap g args)).val term : L.BoundedFormula Empty k)
      xs ys h (Nat.zero_le _) (max_le ((t (Structure.funMap g args)).property.trans (Nat.le_succ d)) termBound)
    apply p.1
    change (t (Structure.funMap g args)).val.realize (Sum.elim Empty.elim xs) =
      Structure.funMap g (fun i => (t (args i)).val.realize (Sum.elim Empty.elim xs))
    rw [ht]
    exact congrArg (Structure.funMap g) (funext fun i => (ht (args i)).symm)
  · intro n r args
    let ts := fun i => (t (args i)).val
    have hd : formulaTermDepth (.rel r ts : L.BoundedFormula Empty k) ≤ d+1 :=
      Finset.sup_le (fun i _ => (t (args i)).property.trans (Nat.le_succ d))
    have p := profile_preserves (.rel r ts : L.BoundedFormula Empty k) xs ys h (Nat.zero_le _) hd
    have left : (fun i => (ts i).realize (Sum.elim Empty.elim xs)) = args :=
      funext fun i => ht (args i)
    change (Structure.RelMap r (fun i => (ts i).realize (Sum.elim Empty.elim ys))) ↔
      Structure.RelMap r args
    exact p.symm.trans (iff_of_eq (congrArg (Structure.RelMap r) left))

/-- The number of generators, rather than the size of the domain, bounds the
quantifier rank. Checking one function application increases the term depth by one. -/
theorem generated_structure_sentence [Finite L.Symbols] {d k : ℕ} {xs : Fin k → M}
    (names : NamedBy (L := L) d xs) :
    ∃ φ : L.Sentence, quantifierRank φ ≤ k+1 ∧ formulaTermDepth φ ≤ d+1 ∧
      ∀ (N : Type*) [L.Structure N], Sentence.Realize N φ ↔ Nonempty (M ≃[L] N) := by
  let q := profile (L := L) (d+1) (k+1) (Fin.elim0 : Fin 0 → M)
  let φ := characteristic (d+1) (k+1) q
  obtain ⟨rank,depth⟩ := characteristic_bounds _ _ q
  refine ⟨φ,rank,depth,fun N _ => ⟨?_,?_⟩⟩
  · intro h
    have hq := (realize_characteristic (d+1) (k+1) (Fin.elim0 : Fin 0 → N) q).1
      ((EF.sentence_realize_iff_zero φ).2 h)
    obtain ⟨ys,hys⟩ := match_tuple (N := N) (d := d+1) (n := 1) xs (by
      rw [Nat.add_comm 1 k]
      exact hq.symm)
    exact equiv_of_named_profile names hys
  · rintro ⟨e⟩
    apply (StrongHomClass.realize_sentence e φ).1
    exact (EF.sentence_realize_iff_zero φ).1 ((realize_characteristic _ _ _ q).2 rfl)

/-- The Mathlib closure hypothesis allows one to use the rank bound without
supplying explicit names or a term-depth bound. -/
theorem finite_generated_structure_sentence [Finite L.Symbols] [Finite M]
    {k : ℕ} (xs : Fin k → M) (generates : Substructure.closure L (Set.range xs) = ⊤) :
    ∃ φ : L.Sentence, quantifierRank φ ≤ k+1 ∧
      ∀ (N : Type*) [L.Structure N], Sentence.Realize N φ ↔ Nonempty (M ≃[L] N) := by
  obtain ⟨_,names⟩ := exists_namedBy_of_closure xs generates
  obtain ⟨φ,rank,_,correct⟩ := generated_structure_sentence names
  exact ⟨φ,rank,correct⟩

end NativeProfile
end Lindstrom


