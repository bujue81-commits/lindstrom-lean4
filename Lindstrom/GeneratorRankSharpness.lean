module
public import Lindstrom.GeneratedStructure
public import Lindstrom.EFRankBound

@[expose] public section
open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Lindstrom.GeneratorRankSharpness

inductive FunctionSymbol : ℕ → Type
  | flip : FunctionSymbol 1

abbrev vocabulary : Language := ⟨FunctionSymbol,fun _ => Empty⟩

theorem finite_vocabulary : Finite vocabulary.Symbols := by
  let f : Unit → vocabulary.Symbols := fun _ => .inl ⟨1,.flip⟩
  apply Finite.of_surjective f
  rintro (⟨_,g⟩ | ⟨_,r⟩)
  · cases g
    exact ⟨(),rfl⟩
  · exact nomatch r

/-- Each index gives a separate two-element cycle of the unary operation. -/
instance cycleStructure (I : Type*) : vocabulary.Structure (I × Bool) where
  funMap := fun {_} f xs => match f with
    | .flip => ((xs 0).1, !(xs 0).2)

local instance (I : Type*) : Language.empty.Structure I := Language.emptyStructure

/-- With one unary function and no constants, a term starts at a unique variable. -/
def origin {α : Type*} : vocabulary.Term α → α
  | .var a => a
  | .func .flip ts => origin (ts 0)

theorem realize_index {I α : Type*} (t : vocabulary.Term α) (v : α → I × Bool) :
    (t.realize v).1 = (v (origin t)).1 := by
  induction t with
  | var => rfl
  | func g ts ih =>
    cases g
    exact ih 0

theorem realize_label {I J α : Type*} (t : vocabulary.Term α)
    {v : α → I × Bool} {w : α → J × Bool} (h : ∀ a, (v a).2 = (w a).2) :
    (t.realize v).2 = (t.realize w).2 := by
  induction t with
  | var a => exact h a
  | func g ts ih =>
    cases g
    exact congrArg Bool.not (ih 0)

/-- The equality-only game on component indices lifts to the original language
with its unary function. Terms may have arbitrary depth. -/
theorem preserve_formula {I J : Type*} {k : ℕ}
    (φ : vocabulary.BoundedFormula Empty k) {n : ℕ}
    (xs : Fin k → I × Bool) (ys : Fin k → J × Bool)
    (win : EF.Wins (L := Language.empty) n (Prod.fst ∘ xs) (Prod.fst ∘ ys))
    (labels : ∀ i, (xs i).2 = (ys i).2) (rank : quantifierRank φ ≤ n) :
    φ.Realize Empty.elim xs ↔ φ.Realize Empty.elim ys := by
  induction φ generalizing n with
  | falsum => rfl
  | equal t s =>
    let v := Sum.elim Empty.elim xs
    let w := Sum.elim Empty.elim ys
    have labels' (a : Empty ⊕ Fin _) : (v a).2 = (w a).2 := by
      cases a with
      | inl a => exact nomatch a
      | inr i => exact labels i
    have first (a b : Empty ⊕ Fin _) : (v a).1 = (v b).1 ↔ (w a).1 = (w b).1 := by
      have graph := tupleGraph_good ((EF.wins_iff_profile n _ _).1 win)
      rcases a with e | i
      · exact nomatch e
      rcases b with e | j
      · exact nomatch e
      exact graph.equality ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩
    change t.realize v = s.realize v ↔ t.realize w = s.realize w
    rw [Prod.ext_iff,Prod.ext_iff,realize_index,realize_index,realize_index,realize_index]
    exact and_congr (first (origin t) (origin s))
      (iff_of_eq (congrArg₂ Eq (realize_label t labels') (realize_label s labels')))
  | rel r _ => exact nomatch r
  | imp p q hp hq =>
    exact imp_congr (hp xs ys win labels (le_trans (le_max_left _ _) rank))
      (hq xs ys win labels (le_trans (le_max_right _ _) rank))
  | all θ ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ rank)
    | succ n =>
      have hr := Nat.le_of_succ_le_succ rank
      constructor
      · intro h b
        obtain ⟨i,hi⟩ := win.2.2 b.1
        let a := (i,b.2)
        have hwin : EF.Wins (L := Language.empty) n
            (Prod.fst ∘ Fin.snoc xs a) (Prod.fst ∘ Fin.snoc ys b) := by
          simpa only [Fin.comp_snoc] using hi
        have hl (j : Fin (_+1)) :
            ((Fin.snoc xs a : Fin (_+1) → I × Bool) j).2 =
              ((Fin.snoc ys b : Fin (_+1) → J × Bool) j).2 := by
          refine Fin.lastCases ?_ (fun j => ?_) j
          · simp only [Fin.snoc_last,a]
          · simpa only [Fin.snoc_castSucc] using labels j
        exact (ih _ _ hwin hl hr).1 (h a)
      · intro h a
        obtain ⟨j,hj⟩ := win.2.1 a.1
        let b := (j,a.2)
        have hwin : EF.Wins (L := Language.empty) n
            (Prod.fst ∘ Fin.snoc xs a) (Prod.fst ∘ Fin.snoc ys b) := by
          simpa only [Fin.comp_snoc] using hj
        have hl (i : Fin (_+1)) :
            ((Fin.snoc xs a : Fin (_+1) → I × Bool) i).2 =
              ((Fin.snoc ys b : Fin (_+1) → J × Bool) i).2 := by
          refine Fin.lastCases ?_ (fun i => ?_) i
          · simp only [Fin.snoc_last,b]
          · simpa only [Fin.snoc_castSucc] using labels i
        exact (ih _ _ hwin hl hr).2 (h b)

abbrev Cycles (k : ℕ) := Fin k × Bool

theorem cycles_agree_at_count (k : ℕ) (φ : vocabulary.Sentence) (hr : quantifierRank φ ≤ k) :
    Sentence.Realize (Cycles k) φ ↔ Sentence.Realize (Cycles (k+1)) φ := by
  let xs : Fin 0 → Cycles k := Fin.elim0
  let ys : Fin 0 → Cycles (k+1) := Fin.elim0
  have win : EF.Wins (L := Language.empty) k (Prod.fst ∘ xs) (Prod.fst ∘ ys) :=
    EF.empty_wins_of_card_lower_bound (fun i => Fin.elim0 i) (by simp) (by simp)
  exact (EF.sentence_realize_iff_zero φ).symm.trans
    ((preserve_formula φ xs ys win (fun i => Fin.elim0 i) hr).trans (EF.sentence_realize_iff_zero φ))

theorem standard_generators_name_cycles (k : ℕ) :
    NativeProfile.NamedBy (L := vocabulary) 1 (fun i : Fin k => (i,false)) := by
  rintro ⟨i,b⟩
  cases b
  · exact ⟨⟨.var (.inr i),Nat.zero_le _⟩,rfl⟩
  · refine ⟨⟨.func .flip (fun _ => .var (.inr i)),?_⟩,rfl⟩
    exact (termDepth_func_le (L := vocabulary) FunctionSymbol.flip _).2 (fun _ => le_rfl)

theorem standard_generators_generate (k : ℕ) :
    Substructure.closure vocabulary (Set.range (fun i : Fin k => (i,false))) = ⊤ := by
  apply top_unique
  rintro ⟨i,b⟩ _
  let S := Substructure.closure vocabulary (Set.range (fun i : Fin k => (i,false)))
  have h : (i,false) ∈ S := Substructure.subset_closure (Set.mem_range_self i)
  cases b
  · exact h
  · exact S.fun_mem .flip (fun _ => (i,false)) (fun _ => h)

/-- No generator tuple can omit a cycle. The first coordinate of every term
value is the first coordinate of one of its generators. -/
theorem generator_count_lower_bound {k l : ℕ} (xs : Fin l → Cycles k)
    (generates : Substructure.closure vocabulary (Set.range xs) = ⊤) : k ≤ l := by
  obtain ⟨d,hd⟩ := NativeProfile.exists_namedBy_of_closure xs generates
  have covers : Function.Surjective (Prod.fst ∘ xs) := by
    intro i
    obtain ⟨t,ht⟩ := hd (i,false)
    have eq := (realize_index t.val (Sum.elim Empty.elim xs)).symm.trans (congrArg Prod.fst ht)
    rcases h : origin t.val with e | j
    · exact nomatch e
    · refine ⟨j,?_⟩
      change (xs j).1 = i
      simpa only [h,Sum.elim_inr] using eq
  simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective (Prod.fst ∘ xs) covers

theorem cycles_rank_lower_bound (k : ℕ) (φ : vocabulary.Sentence)
    (h : Sentence.Realize (Cycles k) φ) (notLarger : ¬ Sentence.Realize (Cycles (k+1)) φ) :
    k+1 ≤ quantifierRank φ := by
  by_contra! less
  exact notLarger ((cycles_agree_at_count k φ (by omega)).1 h)

/-- The rank bound in terms of generator count is attained in one fixed
unary-function vocabulary. The isolating sentence also has term depth at most two. -/
theorem cycles_isolating_sentence_exact_rank (k : ℕ) :
    ∃ φ : vocabulary.Sentence, quantifierRank φ = k+1 ∧ formulaTermDepth φ ≤ 2 ∧
      ∀ (N : Type) [vocabulary.Structure N], Sentence.Realize N φ ↔
        Nonempty (Cycles k ≃[vocabulary] N) := by
  let _ := finite_vocabulary
  obtain ⟨φ,upper,depth,correct⟩ :=
    NativeProfile.generated_structure_sentence (standard_generators_name_cycles k)
  have self : Sentence.Realize (Cycles k) φ :=
    (correct (Cycles k)).2 ⟨Language.Equiv.refl vocabulary (Cycles k)⟩
  have larger : ¬ Sentence.Realize (Cycles (k+1)) φ := by
    intro h
    obtain ⟨e⟩ := (correct (Cycles (k+1))).1 h
    have sizes := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at sizes
    omega
  exact ⟨φ,le_antisymm upper (cycles_rank_lower_bound k φ self larger),depth,correct⟩

end Lindstrom.GeneratorRankSharpness
