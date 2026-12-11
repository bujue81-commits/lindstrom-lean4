module
public import Lindstrom.EFGame

@[expose] public section
open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Lindstrom.EF
variable {L : Language} {M N : Type*} [L.Structure M] [L.Structure N]

/-- Play each element of a prescribed list on the left, retaining all previous
matches and leaving the indicated number of rounds. -/
theorem cover_left {k n : ℕ} {xs : Fin k → M} {ys : Fin k → N} (l : List M)
    (h : Wins (L := L) (n + l.length) xs ys) :
    ∃ (j : ℕ) (as : Fin j → M) (bs : Fin j → N), Wins (L := L) n as bs ∧
      (∀ a b, tupleGraph xs ys a b → tupleGraph as bs a b) ∧
      (∀ a ∈ l, ∃ b, tupleGraph as bs a b) := by
  induction l generalizing k with
  | nil => exact ⟨k,xs,ys,h,fun _ _ e => e,by simp⟩
  | cons a l ih =>
    obtain ⟨b,hb⟩ := h.2.1 a
    obtain ⟨j,as,bs,win,keeps,covers⟩ := ih hb
    obtain ⟨inc,new⟩ := tupleGraph_extends xs ys a b
    refine ⟨j,as,bs,win,fun x y hxy => keeps x y (inc x y hxy),?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b,keeps _ b new⟩
    · exact covers x hx

/-- After all left-hand elements have been covered, a single remaining round
forces every right-hand element to be already matched. -/
theorem onto_of_wins_one {k : ℕ} {xs : Fin k → M} {ys : Fin k → N}
    (h : Wins (L := L) 1 xs ys) (covers : ∀ a, ∃ b, tupleGraph xs ys a b) :
    ∀ b, ∃ a, tupleGraph xs ys a b := by
  intro b
  obtain ⟨a,ha⟩ := h.2.2 b
  obtain ⟨c,hc⟩ := covers a
  obtain ⟨inc,new⟩ := tupleGraph_extends xs ys a b
  have eq : c = b := ha.equality (inc a c hc) new |>.1 rfl
  exact ⟨a,eq ▸ hc⟩

/-- A finite structure is determined up to isomorphism by its EF game with
one additional round. The opponent may have any cardinality. -/
theorem equiv_of_wins_card_succ [L.IsRelational] [Fintype M]
    (h : Wins (L := L) (Fintype.card M + 1) (Fin.elim0 : Fin 0 → M)
      (Fin.elim0 : Fin 0 → N)) : Nonempty (M ≃[L] N) := by
  classical
  let l := (Finset.univ : Finset M).toList
  have length : l.length = Fintype.card M := by simp [l]
  obtain ⟨j,xs,ys,hwin,_,cover⟩ := cover_left (L := L) (n := 1) l (by
    rw [length,Nat.add_comm]
    exact h)
  have left (a : M) : ∃ b, tupleGraph xs ys a b := cover a (by simp [l])
  have right := onto_of_wins_one hwin left
  let p := hwin.1.partialEquiv
  have dom : p.dom = ⊤ := by
    apply top_unique
    intro a _
    exact left a
  have cod : p.cod = ⊤ := by
    apply top_unique
    intro b _
    exact right b
  exact ⟨PartialEquiv.toEquivOfEqTop dom cod⟩

theorem sentence_realize_iff_zero {X : Type*} [L.Structure X] (φ : L.Sentence) :
    BoundedFormula.Realize φ Empty.elim (Fin.elim0 : Fin 0 → X) ↔ Sentence.Realize X φ := by
  unfold Sentence.Realize Formula.Realize
  rw [Subsingleton.elim (Empty.elim : Empty → X) default,
    Subsingleton.elim (Fin.elim0 : Fin 0 → X) default]

theorem wins_iff_sentence_agreement [Finite (Symbol L)] [L.IsRelational] (n : ℕ) :
    Wins (L := L) n (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) ↔
      ∀ φ : L.Sentence, quantifierRank φ ≤ n →
        (Sentence.Realize M φ ↔ Sentence.Realize N φ) := by
  rw [wins_iff_rank_agreement]
  simp only [sentence_realize_iff_zero]

/-- An isomorphism to a finite structure can be certified by one sentence of
rank at most the cardinality plus one. -/
theorem finite_structure_sentence [Finite (Symbol L)] [L.IsRelational] [Fintype M] :
    ∃ φ : L.Sentence, quantifierRank φ ≤ Fintype.card M + 1 ∧
      ∀ (N : Type*) [L.Structure N], Sentence.Realize N φ ↔ Nonempty (M ≃[L] N) := by
  let rank := Fintype.card M + 1
  let q := profile (L := L) rank (Fin.elim0 : Fin 0 → M)
  let φ := characteristic rank q
  refine ⟨φ,rank_characteristic rank q,fun N _ => ⟨?_,?_⟩⟩
  · intro h
    have hq := (realize_characteristic rank (Fin.elim0 : Fin 0 → N) q).1
      ((sentence_realize_iff_zero φ).2 h)
    exact equiv_of_wins_card_succ ((wins_iff_profile rank _ _).2 hq.symm)
  · rintro ⟨e⟩
    exact (StrongHomClass.realize_sentence e φ).1 ((sentence_realize_iff_zero φ).1 ((realize_characteristic rank _ q).2 rfl))

end Lindstrom.EF


