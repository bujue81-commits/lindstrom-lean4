module
public import Lindstrom.NativeFiniteModels

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom
open scoped GraphSymbol

namespace GraphSymbol

/-- In the absence of nullary relations, the empty position in the graph game
passes all atomic tests, independently of the interpretations of functions. -/
theorem graph_wins_zero {L : Language} {M N : Type*}
    [Nonempty M] [Nonempty N] [L.Structure M] [L.Structure N] [IsEmpty (L.Relations 0)] :
    EF.Wins (L := lang (GraphSymbol L)) 0
      (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) := by
  constructor
  · rintro _ _ _ _ ⟨i,_,_⟩
    exact Fin.elim0 i
  · intro n r xs ys compatible
    cases n with
    | zero =>
      cases r with
      | relation r => exact isEmptyElim r
    | succ n =>
      obtain ⟨i,_,_⟩ := compatible 0
      exact Fin.elim0 i

end GraphSymbol

namespace NativeRankZero

inductive FunctionSymbol : ℕ → Type
  | base : FunctionSymbol 0
  | step : FunctionSymbol 1

abbrev vocabulary : Language := ⟨FunctionSymbol,fun _ => Empty⟩

theorem finite_vocabulary : Finite vocabulary.Symbols := by
  let names : Bool → vocabulary.Symbols
    | false => .inl ⟨0,.base⟩
    | true => .inl ⟨1,.step⟩
  apply Finite.of_surjective names
  rintro (⟨_,f⟩ | ⟨_,r⟩)
  · cases f with
    | base => exact ⟨false,rfl⟩
    | step => exact ⟨true,rfl⟩
  · exact nomatch r

/-- The constant is zero and the unary function advances until the last point. -/
abbrev chain (m : ℕ) : vocabulary.Structure (Fin (m+1)) where
  funMap := fun {_} f xs => match f with
    | .base => 0
    | .step => ⟨min m ((xs 0).val+1),Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

def iterateBase {α : Type*} : ℕ → vocabulary.Term α
  | 0 => .func .base Fin.elim0
  | k+1 => .func .step (fun _ => iterateBase k)

theorem realize_iterateBase {α : Type*} (m k : ℕ) (v : α → Fin (m+1)) :
    (@Term.realize vocabulary _ (chain m) α v (iterateBase k)).val = min m k := by
  induction k with
  | zero => exact (Nat.min_zero m).symm
  | succ k ih =>
    change min m ((@Term.realize vocabulary _ (chain m) α v (iterateBase k)).val + 1) = min m (k+1)
    rw [ih]
    omega

def stabilization (k : ℕ) : vocabulary.Sentence :=
  .equal (iterateBase k) (iterateBase (k+1))

theorem stabilization_rank (k : ℕ) : quantifierRank (stabilization k) = 0 := rfl

theorem realize_stabilization (m k : ℕ) :
    @Sentence.Realize vocabulary (Fin (m+1)) (chain m) (stabilization k) ↔ m ≤ k := by
  let _ : vocabulary.Structure (Fin (m+1)) := chain m
  rw [← EF.sentence_realize_iff_zero]
  let env : Empty ⊕ Fin 0 → Fin (m+1) := Sum.elim Empty.elim Fin.elim0
  change @Term.realize vocabulary _ (chain m) _ env (iterateBase k) =
    @Term.realize vocabulary _ (chain m) _ env (iterateBase (k+1)) ↔ m ≤ k
  rw [← Fin.val_inj,realize_iterateBase,realize_iterateBase]
  omega

/-- The rank-zero part of the complete theory of the finite chain. -/
def rankZeroType (m : ℕ) : Set vocabulary.Sentence :=
  {φ | quantifierRank φ = 0 ∧ @Sentence.Realize vocabulary (Fin (m+1)) (chain m) φ}

theorem rankZeroType_injective : Function.Injective rankZeroType := by
  intro m n h
  have distinguish (k : ℕ) : m ≤ k ↔ n ≤ k := by
    have hφ := Set.ext_iff.1 h (stabilization k)
    simpa only [rankZeroType,Set.mem_ofPred_eq,stabilization_rank,true_and,realize_stabilization] using hφ
  exact Nat.le_antisymm ((distinguish n).2 le_rfl) ((distinguish m).1 le_rfl)

theorem infinitely_many_rankZeroTypes : (Set.range rankZeroType).Infinite :=
  Set.infinite_range_of_injective rankZeroType_injective

/-- Graph atoms and unrestricted native atoms can distinguish different
positions even before any quantifier is played. -/
theorem same_graph_position_distinct_native_rank_zero {m n : ℕ} (h : m < n) :
    letI : vocabulary.Structure (Fin (m+1)) := chain m
    letI : vocabulary.Structure (Fin (n+1)) := chain n
    EF.Wins (L := lang (GraphSymbol vocabulary)) 0
      (Fin.elim0 : Fin 0 → Fin (m+1)) (Fin.elim0 : Fin 0 → Fin (n+1)) ∧
    quantifierRank (stabilization m) = 0 ∧
    Sentence.Realize (Fin (m+1)) (stabilization m) ∧
    ¬ Sentence.Realize (Fin (n+1)) (stabilization m) := by
  let _ : vocabulary.Structure (Fin (m+1)) := chain m
  let _ : vocabulary.Structure (Fin (n+1)) := chain n
  exact ⟨GraphSymbol.graph_wins_zero,stabilization_rank m,
    (realize_stabilization m m).2 le_rfl,fun hn => h.not_ge ((realize_stabilization n m).1 hn)⟩

end NativeRankZero
end Lindstrom



