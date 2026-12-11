module
public import Lindstrom.Relationalization
public import Lindstrom.FiniteModelsEF

@[expose] public section
open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Lindstrom.GraphSymbol
variable {L : Language}

theorem finite_graph_symbols [Finite L.Symbols] : Finite (Symbol (lang (GraphSymbol L))) := by
  let f : L.Symbols → Symbol (lang (GraphSymbol L))
    | .inl ⟨n,g⟩ => ⟨n+1,.graph g⟩
    | .inr ⟨n,r⟩ => ⟨n,.relation r⟩
  apply Finite.of_surjective f
  rintro ⟨n,r⟩
  cases r with
  | relation r => exact ⟨.inr ⟨n,r⟩,rfl⟩
  | graph g => exact ⟨.inl ⟨_,g⟩,rfl⟩

theorem decode_rank {α : Type*} {k : ℕ} (φ : (lang (GraphSymbol L)).BoundedFormula α k) :
    quantifierRank (decode φ) = quantifierRank φ := by
  induction φ with
  | falsum => rfl
  | equal => rfl
  | rel r _ => cases r <;> rfl
  | imp p q hp hq => simp only [decode,quantifierRank,hp,hq]
  | all p hp => simp only [decode,quantifierRank,hp]

variable {M N : Type*} [Nonempty M] [Nonempty N] [L.Structure M] [L.Structure N]

/-- Isomorphisms of structures preserve their function graphs. -/
def equivToGraph (e : M ≃[L] N) : M ≃[lang (GraphSymbol L)] N where
  toEquiv := e.toEquiv
  map_fun' f := nomatch f
  map_rel' := by
    intro n r xs
    cases r with
    | relation r => exact e.map_rel r xs
    | graph f =>
      change e (xs 0) = Structure.funMap f (fun i => e (xs i.succ)) ↔
        xs 0 = Structure.funMap f (fun i => xs i.succ)
      exact (iff_of_eq (congrArg (e (xs 0) = ·) (e.map_fun f (fun i => xs i.succ))).symm).trans
        e.injective.eq_iff

/-- Preservation of a graph evaluated on the old function value and its
arguments forces preservation of that function. This includes nullary functions. -/
def equivFromGraph (e : M ≃[lang (GraphSymbol L)] N) : M ≃[L] N where
  toEquiv := e.toEquiv
  map_fun' := by
    intro n f xs
    have h := e.map_rel (.graph f) (Fin.cons (Structure.funMap f xs) xs)
    exact h.2 rfl
  map_rel' r xs := e.map_rel (.relation r) xs

theorem nonempty_equiv_graph_iff :
    Nonempty (M ≃[lang (GraphSymbol L)] N) ↔ Nonempty (M ≃[L] N) :=
  ⟨Nonempty.map equivFromGraph,Nonempty.map equivToGraph⟩

/-- The graph game has an exact native-syntax interpretation on the formulas
obtained by decoding graph atoms. -/
theorem graph_wins_iff_decoded_rank_agreement [Finite L.Symbols] {k : ℕ}
    (n : ℕ) (xs : Fin k → M) (ys : Fin k → N) :
    EF.Wins (L := lang (GraphSymbol L)) n xs ys ↔
      ∀ φ : (lang (GraphSymbol L)).BoundedFormula Empty k, quantifierRank (decode φ) ≤ n →
        ((decode φ).Realize Empty.elim xs ↔ (decode φ).Realize Empty.elim ys) := by
  let _ := finite_graph_symbols (L := L)
  let _ : (lang (GraphSymbol L)).IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)
  rw [EF.wins_iff_rank_agreement]
  simp only [decode_rank,realize_decode]

/-- One native-language sentence of rank at most m+1 isolates an m-element
nonempty structure in a finite vocabulary. The comparison models are arbitrary
nonempty structures for the same language. -/
theorem native_finite_structure_sentence [Finite L.Symbols] [Fintype M] :
    ∃ ψ : L.Sentence, quantifierRank ψ ≤ Fintype.card M + 1 ∧
      ∀ (N : Type*) [Nonempty N] [L.Structure N],
        Sentence.Realize N ψ ↔ Nonempty (M ≃[L] N) := by
  let _ := finite_graph_symbols (L := L)
  let _ : (lang (GraphSymbol L)).IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)
  obtain ⟨φ,rank,correct⟩ := EF.finite_structure_sentence (L := lang (GraphSymbol L)) (M := M)
  refine ⟨decode φ,by simpa only [decode_rank] using rank,fun N _ _ => ?_⟩
  exact (sentence_decode L φ N).trans
    ((correct N).trans (nonempty_equiv_graph_iff (L := L)))

end Lindstrom.GraphSymbol

