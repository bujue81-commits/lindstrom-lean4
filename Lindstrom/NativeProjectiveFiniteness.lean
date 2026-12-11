module
public import Lindstrom.NativeMain
public import Lindstrom.RankedModels

@[expose] public section
open FirstOrder FirstOrder.Language
namespace Lindstrom.Native
open Lindstrom.Encoding
universe u v w s

/-- The carrier picked out by a unary relation. No closure under the
ambient language's functions is assumed. -/
def UnaryDomain {L : Language} (M : Model L) (p : L.Relations 1) :=
  {x : M.Carrier // M.structureOn.RelMap p (fun _ => x)}

def ProjectivelyDefinesFiniteness {A : Logic} {L : Language} (p : L.Relations 1)
    (χ : A.Sentence L) : Prop :=
  (∀ M, A.Holds χ M → Nonempty (UnaryDomain M p) ∧ Finite (UnaryDomain M p)) ∧
  (∀ n : ℕ, ∃ M, A.Holds χ M ∧ Nonempty (Fin (n+1) ≃ UnaryDomain M p))

inductive RankTag : Vocabulary
  | index : RankTag 1
  | before : RankTag 2
  | atIndex : RankTag 2

abbrev RankedCode (L : Language) := (Code L).sum (lang RankTag)

variable {L : Language}

def rankedIndex : (RankedCode L).Relations 1 := .inr .index

def forgetRank (M : Model (RankedCode L)) : Model (Code L) := M.reduct LHom.sumInl

def readRanked (M : Model (RankedCode L)) : World (Ranked (GraphSymbol L)) where
  Carrier := M.Carrier
  inhabited := M.nonempty
  rel := fun {_} r xs => match r with
    | .base r => (read (forgetRank M)).rel r xs
    | .index => M.structureOn.RelMap (.inr .index) xs
    | .before => M.structureOn.RelMap (.inr .before) xs
    | .atIndex => M.structureOn.RelMap (.inr .atIndex) xs

def rankedProject (n : ℕ) : Ranked (GraphSymbol L) n → GraphSymbol (RankedCode L) n
  | .base r => match project n r with
    | .relation t => .relation (.inl t)
    | .graph f => .graph (.inl f)
  | .index => .relation (.inr .index)
  | .before => .relation (.inr .before)
  | .atIndex => .relation (.inr .atIndex)

theorem readRanked_eq (M : Model (RankedCode L)) :
    readRanked M = (graphOf M).reduct rankedProject := by
  have h : (fun n => @(readRanked M).rel n) =
      (fun n => @((graphOf M).reduct rankedProject).rel n) := by
    funext n r xs
    cases r with
    | base r =>
      change (graphOf (forgetRank M)).rel (project n r) xs =
        (graphOf M).rel (rankedProject n (.base r)) xs
      unfold rankedProject
      generalize ht : project n r = t
      cases t <;> simp only [ht] <;> rfl
    | index | before | atIndex => rfl
  exact congrArg (fun r => World.mk M.Carrier M.nonempty (fun {n} => r n)) h

theorem ranked_clause_describes {A : Logic} (hf : A.FO_LE)
    (p : Clause (Ranked (GraphSymbol L)) Empty) :
    A.Describes (fun (M : Model (RankedCode L)) => p.eval (readRanked M) default) := by
  let θ := (relHom rankedProject).onSentence p.formula
  obtain ⟨ψ,hψ⟩ := hf _ (GraphSymbol.decode θ)
  refine ⟨ψ,fun M => ?_⟩
  change A.Holds ψ M ↔ p.eval (readRanked M) default
  rw [readRanked_eq]
  exact (hψ M).trans ((GraphSymbol.sentence_decode _ θ M.Carrier).trans
    ((realize_reduct rankedProject p.formula (graphOf M)).trans (p.sentence_correct _)))

namespace NativeWitness

noncomputable def rankedModel (M N : Model L) (F : Finset (RelSymbol (GraphSymbol L))) (d : ℕ) :
    Model (RankedCode L) :=
  let C := model M N F d
  let W := Witness.rankedWorld (graphOf M) (graphOf N) F d
  ⟨C.Carrier,C.nonempty,{
    funMap := fun {_} x xs => match x with
      | .inl f => C.structureOn.funMap f xs
      | .inr x => nomatch x
    RelMap := fun {_} r xs => match r with
      | .inl r => C.structureOn.RelMap r xs
      | .inr .index => W.rel .index xs
      | .inr .before => W.rel .before xs
      | .inr .atIndex => W.rel .atIndex xs }⟩

variable {M N : Model L} {F : Finset (RelSymbol (GraphSymbol L))} {d : ℕ}

theorem ranked_forget : forgetRank (rankedModel M N F d) = model M N F d := rfl

theorem ranked_system (eq : reductProfile F d (graphOf M) = reductProfile F d (graphOf N)) :
    RankedSystem (readRanked (rankedModel M N F d)) F := by
  have h := Witness.ranked_system eq
  refine ⟨h.compare,h.start,h.successor,?_⟩
  intro i j p hi hj adj hp
  obtain ⟨good,left,right⟩ := h.step i j p hi hj adj hp
  exact ⟨good_transfer p good,left,right⟩

noncomputable def rankedIndexEquiv :
    Fin (d+1) ≃ UnaryDomain (rankedModel M N F d) rankedIndex :=
  Witness.indexEquiv

end NativeWitness

/-- A native sentence beyond FO projects onto every positive finite
cardinality. Functions remain native in both copies of the input language. -/
theorem projective_finiteness_of_not_fo {A : Logic.{u,v,w,s}} {L : Language.{u,v}}
    (hi : A.IsoInvariant) (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.FO_LE) (hs : FiniteOccurrence A) (ls : A.CountableModelProperty)
    {φ : A.Sentence L} (nd : ¬ ∃ ψ : L.Sentence,
      ∀ M, A.Holds φ M ↔ Sentence.Realize M.Carrier ψ) :
    ∃ χ : A.Sentence (RankedCode L), ProjectivelyDefinesFiniteness rankedIndex χ := by
  classical
  obtain ⟨F,hF⟩ := hs L φ
  obtain ⟨ψ,relative⟩ := hr L φ
  obtain ⟨E₀,hE₀⟩ := hs (Marked L) ψ
  let E := E₀ ∪ F.image markSymbol
  have includes : ∀ r ∈ F, markSymbol r ∈ E :=
    fun r h => Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  obtain ⟨q,hq⟩ := split_describes he hb hf ψ E
  obtain ⟨q',hq'⟩ := he (LHom.sumInl : Code L →ᴸ RankedCode L) LHom.sumInl_injective q
  have hsplit : A.Describes (fun (M : Model (RankedCode L)) => Split ψ E (forgetRank M)) :=
    ⟨q',fun M => (hq' M).trans (hq (forgetRank M))⟩
  obtain ⟨c,hc⟩ := (ranked_clause_describes hf (rankedClause F)).and hsplit hb
  refine ⟨c,⟨fun M hcM => ?_,fun d => ?_⟩⟩
  · obtain ⟨hRank,hSplit⟩ := (hc M).1 hcM
    have sys := (rankedClause_correct (readRanked M) F).1 hRank
    obtain ⟨i,_,hi',_,_⟩ := sys.start
    refine ⟨⟨⟨i,hi'⟩⟩,?_⟩
    by_contra hn
    let : Infinite (Index (readRanked M)) := not_finite_iff_infinite.1 hn
    obtain ⟨P,hP,hStep⟩ := sys.active_of_infinite
    let active := markActive (forgetRank M) P
    have hsplitActive : Split ψ E active := by
      obtain ⟨⟨a,b,c,d⟩,yes,no⟩ := hSplit
      refine ⟨⟨a,b,?_,?_⟩,?_,?_⟩ <;> rwa [show ∀ s, side active s = side (forgetRank M) s
        from side_markActive _ _]
    have hRead : read active = Encoding.markActive (core (readRanked M)) P := read_markActive _ _
    exact active_split_impossible hi he hb hf ls relative hF hE₀
      (fun _ h => Finset.mem_union_left _ h) includes hsplitActive
      (by rwa [hRead]) (by rwa [hRead])
  · obtain ⟨M,N,eq,yes,no⟩ := rank_counterexamples φ nd F d
    refine ⟨NativeWitness.rankedModel M N F d,(hc _).2 ⟨?_,?_⟩,⟨NativeWitness.rankedIndexEquiv⟩⟩
    · exact (rankedClause_correct _ F).2 (NativeWitness.ranked_system eq)
    · rw [NativeWitness.ranked_forget]
      exact split_of_counterexamples hi relative E F d yes no

end Lindstrom.Native
