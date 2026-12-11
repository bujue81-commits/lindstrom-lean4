module
public import Lindstrom.CodedNumerals
public import Lindstrom.Trakhtenbrot
public import Mathlib.Computability.Reduce

@[expose] public section
open FirstOrder.Language (BoundedFormula Formula Sentence)
open Lindstrom.FiniteArithmetic
open Nat.Partrec (Code)

namespace Lindstrom.FiniteComputation
universe u w s
open Codec

namespace Syntax

/-- The input parameter is the newest of four variables. The two other
components of the query are fixed across all input codes. -/
noncomputable def fixedQuery (p : Program) (r : ℕ) : Clause FiniteArithmetic.Symbol (Fin 4) :=
  (FiniteArithmetic.Syntax.pair 0 3 1).conj <|
    (FiniteArithmetic.Syntax.numeral r 2).conj (entry p 1 2)

end Syntax

def closeQuery (c : Code) : Code := ex (ex (ex (ex c)))

theorem primrec_closeQuery : Primrec closeQuery :=
  primrec_ex.comp (primrec_ex.comp (primrec_ex.comp primrec_ex))

theorem read_closeQuery (c : Code) : Codec.read.{u} (closeQuery c) 0 = (Codec.read c 4).exs := by
  simp only [closeQuery,Codec.read_ex,BoundedFormula.exs]

noncomputable def queryCode (p : Program) (r m : ℕ) : Code :=
  closeQuery (Codec.conj (Codec.numeral m)
    (Codec.write (BoundedFormula.relabel Sum.inr (Syntax.fixedQuery.{u,w} p r).formula)))

theorem primrec_queryCode (p : Program) (r : ℕ) : Primrec (queryCode.{u,w} p r) :=
  primrec_closeQuery.comp (primrec₂_conj.comp primrec_numeral (Primrec.const _))

theorem realize_queryCode {W : World.{u,w} FiniteArithmetic.Symbol} (C : Coordinates W)
    (p : Program) (r m : ℕ) :
    Sentence.Realize W.Carrier (Codec.read (queryCode.{u,w} p r m) 0) ↔
      ∃ k, Graph C p (Nat.pair k m) r := by
  change Formula.Realize (Codec.read (queryCode.{u,w} p r m) 0) (default : Empty → W.Carrier) ↔ _
  rw [queryCode,read_closeQuery,BoundedFormula.realize_exs,Codec.read_conj]
  simp only [BoundedFormula.realize_inf,Codec.realize_numeral C,Codec.read_write,
    Formula.realize_relabel_sumInr,Fin.rev_zero]
  have fixedCorrect (xs : Fin 4 → W.Carrier) :
      (Syntax.fixedQuery p r).formula.Realize xs ↔
        Nat.pair (C.num (xs 0)) (C.num (xs 3)) = C.num (xs 1) ∧
        C.num (xs 2) = r ∧ Graph C p (C.num (xs 1)) (C.num (xs 2)) := by
    rw [(Syntax.fixedQuery p r).correct W xs]
    simp only [Syntax.fixedQuery,Clause.conj,FiniteArithmetic.Syntax.eval_pair,C.pair,
      C.numeral,Syntax.eval_entry C]
  simp only [fixedCorrect]
  constructor
  · rintro ⟨xs,hm,hx,hr,h⟩
    have hm' : C.num (xs 3) = m := hm
    refine ⟨C.num (xs 0),?_⟩
    rw [hm'] at hx
    rwa [hx,← hr]
  · rintro ⟨k,h⟩
    have ⟨_,a,b,_,ha,hb,_⟩ := h
    have xLt : Nat.pair k m < C.size := ha ▸ C.num_lt a
    have yLt : r < C.size := hb ▸ C.num_lt b
    have kLt := (Nat.left_le_pair k m).trans_lt xLt
    have mLt := (Nat.right_le_pair k m).trans_lt xLt
    let xs := ![C.elem k kLt,C.elem (Nat.pair k m) xLt,C.elem r yLt,C.elem m mLt]
    refine ⟨xs,?_⟩
    change C.num (xs 3) = m ∧ _
    rw [show C.num (xs 0) = k from C.num_elem _ _,
      show C.num (xs 1) = Nat.pair k m from C.num_elem _ _,
      show C.num (xs 2) = r from C.num_elem _ _,
      show C.num (xs 3) = m from C.num_elem _ _]
    exact ⟨rfl,rfl,rfl,h⟩

/-- Code of the checked query and its two fixed arithmetic and computation
constraints. All dependence on the input goes through `queryCode`. -/
noncomputable def computationCode (p : Program) (r m : ℕ) : Code :=
  Codec.conj (Codec.write FiniteArithmetic.Syntax.axioms.{u,w}.formula)
    (Codec.conj (Codec.write (Syntax.checksClause.{u,w} p).formula) (queryCode.{u,w} p r m))

theorem primrec_computationCode (p : Program) (r : ℕ) :
    Primrec (computationCode.{u,w} p r) :=
  primrec₂_conj.comp (Primrec.const _)
    (primrec₂_conj.comp (Primrec.const _) (primrec_queryCode p r))

theorem computationCode_realize_iff (W : World.{u,w} FiniteArithmetic.Symbol)
    [Finite W.Carrier] (p : Program) (m r : ℕ) :
    Sentence.Realize W.Carrier (Codec.read (computationCode.{u,w} p r m) 0) ↔
      Sentence.Realize W.Carrier (Syntax.computation.{u,w} p m r).formula := by
  simp only [computationCode,read_conj,Codec.read_write,Sentence.realize_inf]
  rw [(Syntax.computation p m r).sentence_correct W]
  simp only [Syntax.computation,Clause.conj,FiniteArithmetic.Syntax.axioms.sentence_correct,
    (Syntax.checksClause p).sentence_correct]
  constructor <;> rintro ⟨hA,hC,hQ⟩ <;> refine ⟨hA,hC,?_⟩
  · let C := Coordinates.ofAxioms ((FiniteArithmetic.Syntax.eval_axioms W).1 hA)
    exact (Syntax.eval_query C p m r).2 ((realize_queryCode C p r m).1 hQ)
  · let C := Coordinates.ofAxioms ((FiniteArithmetic.Syntax.eval_axioms W).1 hA)
    exact (realize_queryCode C p r m).2 ((Syntax.eval_query C p m r).1 hQ)

/-- Natural-number codes for the finite-validity reduction. -/
noncomputable def reductionCode (m : ℕ) : ℕ :=
  Encodable.encode (Codec.neg (computationCode.{u,w} checkerProgram (Encodable.encode true) m))

theorem primrec_reductionCode : Primrec reductionCode.{u,w} :=
  Primrec.encode.comp (primrec_neg.comp (primrec_computationCode _ _))

theorem read_reductionCode (W : World.{u,w} FiniteArithmetic.Symbol) [Finite W.Carrier] (m : ℕ) :
    Sentence.Realize W.Carrier (readNat (reductionCode.{u,w} m)) ↔
      Sentence.Realize W.Carrier (finiteValidityInput.{u,w} m) := by
  simp only [readNat,reductionCode,Denumerable.ofNat_encode,read_neg,Sentence.realize_not,
    finiteValidityInput,haltingSentence]
  exact not_congr (computationCode_realize_iff W _ _ _)

theorem halting_complement_reduces_to_finite_validity :
    ManyOneReducible (fun c : Code => ¬ (c.eval 0).Dom)
      (fun n => FiniteValid.{u,w} FiniteArithmetic.Symbol (readNat n)) := by
  classical
  refine ⟨fun c => reductionCode.{u,w} (Encodable.encode c),
    (primrec_reductionCode.comp Primrec.encode).to_comp,?_⟩
  intro c
  constructor
  · intro h W hW
    apply (read_reductionCode W _).2
    apply (Sentence.realize_not W.Carrier).2
    intro hc
    exact h ((finite_model_halts_iff.{u,w} c).1 ⟨W,hW,hc⟩)
  · intro hv hc
    obtain ⟨W,hW,hc⟩ := (finite_model_halts_iff.{u,w} c).2 hc
    exact (Sentence.realize_not W.Carrier).1 ((read_reductionCode W _).1 (hv W hW)) hc

/-- Finite validity is non-r.e. on the natural-number presentation of the
entire first-order input vocabulary. -/
theorem trakhtenbrot_coded_validity :
    ¬ REPred (fun n => FiniteValid.{u,w} FiniteArithmetic.Symbol (readNat n)) := by
  intro h
  obtain ⟨f,hf,hcorrect⟩ := halting_complement_reduces_to_finite_validity.{u,w}
  have hre : REPred (fun c => FiniteValid.{u,w} FiniteArithmetic.Symbol (readNat (f c))) := by
    unfold REPred at *
    exact h.comp hf
  exact ComputablePred.halting_problem_not_re 0 (hre.of_eq fun c => (hcorrect c).symm)

end Lindstrom.FiniteComputation

namespace Lindstrom
universe u w s
open FiniteComputation (trakhtenbrot_coded_validity)

variable {A : AbstractLogic.{u,w,s}} {R : Vocabulary.{u}}
variable (E : EffectivePresentation A (Joint R FiniteArithmetic.Symbol))

/-- Uniform syntactic operations on the whole first-order input vocabulary
and on abstract sentence codes. Relativization is required on nonempty domains. -/
structure EffectiveFOOperations (p : R 1) where
  embed : ℕ → ℕ
  relativize : ℕ → ℕ
  embed_computable : Computable embed
  relativize_computable : Computable relativize
  embed_correct : ∀ n (W : World (Joint R FiniteArithmetic.Symbol)),
    A.Holds (E.read (embed n)) W ↔
      Sentence.Realize (W.reduct (rightSymbols R FiniteArithmetic.Symbol)).Carrier
        (FiniteArithmetic.Codec.readNat n)
  relativize_correct : ∀ n (W : World (Joint R FiniteArithmetic.Symbol))
      (_hne : Nonempty (domainOf W (Sum.inl p))),
    A.Holds (E.read (relativize n)) W ↔ A.Holds (E.read n)
      (World.pack _ (domainOf W (Sum.inl p)))

theorem EffectiveFOOperations.translate_correct {p : R 1}
    (ops : EffectiveFOOperations E p) (n : ℕ)
    (W : World (Joint R FiniteArithmetic.Symbol)) (hn : Nonempty (domainOf W (Sum.inl p))) :
    A.Holds (E.read (ops.relativize (ops.embed n))) W ↔
      Sentence.Realize W.Carrier (guardedInput p (FiniteArithmetic.Codec.readNat n)) := by
  let := hn
  exact (ops.relativize_correct (ops.embed n) W hn).trans <|
    (ops.embed_correct n (World.pack _ (domainOf W (Sum.inl p)))).trans
      (realize_guardedInput W p hn _).symm

/-- The second theorem using a uniform first-order input embedding and a
computable unary relativization operation on the abstract sentence codes. -/
theorem lindstrom_second_theorem_of_effective_fo
    (hi : A.IsoInvariant) (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.FO_LE) (hs : FiniteOccurrence A)
    (ls : A.CountableModelProperty)
    (E : EffectivePresentation A (Joint (Encoding.Ranked R) FiniteArithmetic.Symbol))
    (hRead : Function.Surjective E.read) (hV : REPred E.Valid)
    (ops : EffectiveFOOperations E (Encoding.Ranked.index (R := R))) (φ : A.Sentence R) :
    ∃ ψ : (lang R).Sentence, ∀ W, A.Holds φ W ↔ Sentence.Realize W.Carrier ψ := by
  classical
  by_contra hn
  obtain ⟨F,hF⟩ := hs R φ
  obtain ⟨χ,hχ⟩ := projective_finiteness_of_not_fo hi he hr hb hf ls hn hF
  obtain ⟨χ',hχ'⟩ := he _ _ (leftSymbols (Encoding.Ranked R) FiniteArithmetic.Symbol)
    (fun _ => Sum.inl_injective) χ
  obtain ⟨a,rfl⟩ := hRead χ'
  apply trakhtenbrot_coded_validity.{u,w}
  refine finiteValidity_re_of_projective_on_models E hV hχ a hχ'
    FiniteArithmetic.Codec.readNat (ops.relativize ∘ ops.embed)
      (ops.relativize_computable.comp ops.embed_computable) ?_
  intro n W hw
  exact ops.translate_correct E n W (hχ.1 _ hw).1

end Lindstrom
