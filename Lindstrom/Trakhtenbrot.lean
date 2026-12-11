module
public import Lindstrom.FiniteTrace
public import Lindstrom.EffectiveReduction

@[expose] public section
open FirstOrder.Language (Sentence)
open Lindstrom.FiniteArithmetic

namespace Lindstrom.FiniteComputation
universe u w s

namespace Syntax
open Clause

/-- Query a program on an input obtained by pairing a free witness with the
given parameter. The expected output is fixed by a numeral. -/
noncomputable def query (p : Program) (m r : ℕ) : Clause FiniteArithmetic.Symbol Empty :=
  exTuple (Fin 4) <|
    (FiniteArithmetic.Syntax.numeral m (pos 1)).conj <|
    (FiniteArithmetic.Syntax.pair (pos 0) (pos 1) (pos 2)).conj <|
    (FiniteArithmetic.Syntax.numeral r (pos 3)).conj (entry p (pos 2) (pos 3))

theorem eval_query {W : World FiniteArithmetic.Symbol} (C : Coordinates W) (p : Program) (m r : ℕ) :
    (query p m r).eval W default ↔ ∃ k, Graph C p (Nat.pair k m) r := by
  simp only [query,exTuple,conj,C.numeral,FiniteArithmetic.Syntax.eval_pair,C.pair,
    eval_entry C,pos,Sum.elim_inr]
  constructor
  · rintro ⟨xs,hm,hx,hr,he⟩
    refine ⟨C.num (xs 0),?_⟩
    rw [hm] at hx
    rwa [hx,← hr]
  · rintro ⟨k,h⟩
    have ⟨_,a,b,_,ha,hb,_⟩ := h
    have xLt : Nat.pair k m < C.size := ha ▸ C.num_lt a
    have yLt : r < C.size := hb ▸ C.num_lt b
    have kLt := (Nat.left_le_pair k m).trans_lt xLt
    have mLt := (Nat.right_le_pair k m).trans_lt xLt
    let t := ![C.elem k kLt,C.elem m mLt,C.elem (Nat.pair k m) xLt,C.elem r yLt]
    refine ⟨t,?_⟩
    rw [show C.num (t 0) = k from C.num_elem _ _,
      show C.num (t 1) = m from C.num_elem _ _,
      show C.num (t 2) = Nat.pair k m from C.num_elem _ _,
      show C.num (t 3) = r from C.num_elem _ _]
    exact ⟨rfl,rfl,rfl,h⟩

/-- A single Mathlib sentence for the checked arithmetic and computation query. -/
noncomputable def computation (p : Program) (m r : ℕ) : Clause FiniteArithmetic.Symbol Empty :=
  FiniteArithmetic.Syntax.axioms.conj ((checksClause p).conj (query p m r))

end Syntax

theorem finite_model_computation_iff (p : Program) (m r : ℕ) :
    (∃ W : World.{u,w} FiniteArithmetic.Symbol, Finite W.Carrier ∧
      Sentence.Realize W.Carrier (Syntax.computation.{u,w} p m r).formula) ↔
      ∃ k, p.eval (Nat.pair k m) = r := by
  constructor
  · rintro ⟨W,hfinite,hW⟩
    have h := ((Syntax.computation p m r).sentence_correct W).1 hW
    obtain ⟨arith,checked,query⟩ := h
    let C := Coordinates.ofAxioms ((FiniteArithmetic.Syntax.eval_axioms W).1 arith)
    have verified := (Syntax.eval_checksClause C p).1 checked
    obtain ⟨k,hk⟩ := (Syntax.eval_query C p m r).1 query
    have hw : Evaluation (C.size-1) p (Nat.pair k m) r :=
      Evaluation.of_checks (fun _ _ _ h => graph_fits C h) verified hk
    exact ⟨k,hw.sound⟩
  · rintro ⟨k,hk⟩
    obtain ⟨B,certificate⟩ := Evaluation.exists_bound p (Nat.pair k m)
    rw [hk] at certificate
    let G (t a b : ℕ) := ∃ q : Program, q.tag = t ∧ Evaluation B q a b
    let W := standard.{u,w} B G
    let C := Coordinates.canonical.{u,w} B G
    have hfinite : Finite W.Carrier := Finite.of_injective C.equiv C.equiv.injective
    refine ⟨W,hfinite,((Syntax.computation p m r).sentence_correct W).2 ?_⟩
    refine ⟨(FiniteArithmetic.Syntax.eval_axioms W).2 (standard_axioms B G),?_,?_⟩
    · apply (Syntax.eval_checksClause C p).2
      have eq : Graph C = Evaluation B := by
        funext q a b
        exact propext (graph_canonical B q a b)
      rw [eq]
      exact Evaluation.checks B p
    · exact (Syntax.eval_query C p m r).2 ⟨k,(graph_canonical B p _ _).2 certificate⟩

theorem exists_checker_program :
    ∃ p : Program, p.eval = fun n => Encodable.encode (boundedHaltCheck n) :=
  Program.of_primrec (Primrec.nat_iff.1 (Primrec.encode.comp primrec_boundedHaltCheck))

noncomputable def checkerProgram : Program := Classical.choose exists_checker_program

theorem checkerProgram_eval (n : ℕ) :
    checkerProgram.eval n = Encodable.encode (boundedHaltCheck n) :=
  congrFun (Classical.choose_spec exists_checker_program) n

/-- The checked computation sentence for a program given by its natural-number code. -/
noncomputable def haltingSentence (m : ℕ) : (lang FiniteArithmetic.Symbol.{u}).Sentence :=
  (Syntax.computation.{u,w} checkerProgram m (Encodable.encode true)).formula

theorem finite_model_halts_iff (c : Nat.Partrec.Code) :
    (∃ W : World.{u,w} FiniteArithmetic.Symbol, Finite W.Carrier ∧
      Sentence.Realize W.Carrier (haltingSentence.{u,w} (Encodable.encode c))) ↔ (c.eval 0).Dom := by
  rw [haltingSentence,finite_model_computation_iff,halts_iff_boundedHaltCheck]
  simp only [checkerProgram_eval,Encodable.encode_inj]

/-- An explicit fixed-vocabulary family of first-order sentences with non-r.e.
finite validity. The vocabulary has one binary and three ternary relations. -/
noncomputable def finiteValidityInput (m : ℕ) : (lang FiniteArithmetic.Symbol.{u}).Sentence :=
  (haltingSentence.{u,w} m).not

theorem trakhtenbrot_finite_validity :
    ¬ REPred (fun m => FiniteValid.{u,w} FiniteArithmetic.Symbol (finiteValidityInput.{u,w} m)) := by
  apply finiteValidity_not_re_of_halting_encoding
  intro c
  rw [← finite_model_halts_iff.{u,w} c]
  simp only [finiteValidityInput,Sentence.realize_not,not_not]

end Lindstrom.FiniteComputation

namespace Lindstrom
open FiniteComputation
universe u w s

/-- Lindström's second theorem for the supplied relational vocabulary and
effective presentation. The fixed input family is the explicit finite model
reduction of the Mathlib halting problem. -/
theorem lindstrom_second_theorem {A : AbstractLogic.{u,w,s}} {R : Vocabulary.{u}}
    (hi : A.IsoInvariant) (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.FO_LE) (hs : FiniteOccurrence A) (ls : A.CountableModelProperty)
    (E : EffectivePresentation A (Joint (Encoding.Ranked R) FiniteArithmetic.Symbol))
    (hRead : Function.Surjective E.read) (hV : REPred E.Valid)
    (tr : ℕ → ℕ) (hc : Computable tr)
    (ht : ∀ n (W : World (Joint (Encoding.Ranked R) FiniteArithmetic.Symbol)),
      A.Holds (E.read (tr n)) W ↔ Sentence.Realize W.Carrier
        (guardedInput (Encoding.Ranked.index (R := R)) (finiteValidityInput.{u,w} n)))
    (φ : A.Sentence R) :
    ∃ ψ : (lang R).Sentence, ∀ W, A.Holds φ W ↔ Sentence.Realize W.Carrier ψ :=
  le_fo_of_effective_validity_and_finite_obstruction hi he hr hb hf hs ls E hRead hV
    finiteValidityInput.{u,w} trakhtenbrot_finite_validity tr hc ht φ

end Lindstrom
