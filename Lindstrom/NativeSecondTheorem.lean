module
public import Lindstrom.NativeFiniteValidity

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom.Native
universe u v w s

/-- Natural-number codes for the sentences of a native abstract logic, with
computable Boolean operations. -/
structure EffectivePresentation (A : Logic.{u,v,w,s}) (K : Language.{u,v}) where
  read : ℕ → A.Sentence K
  neg : ℕ → ℕ
  conj : ℕ × ℕ → ℕ
  neg_computable : Computable neg
  conj_computable : Computable conj
  holds_neg : ∀ n M, A.Holds (read (neg n)) M ↔ ¬ A.Holds (read n) M
  holds_conj : ∀ m n M, A.Holds (read (conj (m,n))) M ↔
    A.Holds (read m) M ∧ A.Holds (read n) M

def EffectivePresentation.Valid {A : Logic} {K : Language}
    (E : EffectivePresentation A K) (n : ℕ) : Prop :=
  ∀ M, A.Holds (E.read n) M

variable {A : Logic.{u,v,w,s}} {L : Language.{u,v}}
open FiniteArithmetic

/-- A uniform translation of the whole first-order language of arithmetic
with one unary marker, along its embedding into a native auxiliary language. -/
structure EffectiveArithmeticEmbedding (E : EffectivePresentation A (WithArithmetic L))
    (p : L.Relations 1) where
  embed : ℕ → ℕ
  computable : Computable embed
  correct : ∀ n M, A.Holds (E.read (embed n)) M ↔
    Sentence.Realize M.Carrier ((markedArithmeticMap p).onSentence (MarkedCodec.readNat n))

theorem EffectiveArithmeticEmbedding.translate_guard {E : EffectivePresentation A (WithArithmetic L)}
    {p : L.Relations 1} (ops : EffectiveArithmeticEmbedding E p) (n : ℕ)
    (M : Model (WithArithmetic L)) :
    A.Holds (E.read (ops.embed (MarkedCodec.guardNat n))) M ↔
      Sentence.Realize M.Carrier (guardedArithmeticSentence p (FiniteArithmetic.Codec.readNat n)) := by
  rw [ops.correct,MarkedCodec.readNat_guardNat]
  rfl

theorem finiteValidity_re_of_projective (E : EffectivePresentation A (WithArithmetic L))
    (hV : REPred E.Valid) {p : L.Relations 1} {χ : A.Sentence L}
    (hχ : ProjectivelyDefinesFiniteness p χ) (a : ℕ)
    (ha : ∀ M, A.Holds (E.read a) M ↔ A.Holds χ (M.reduct LHom.sumInl))
    (ops : EffectiveArithmeticEmbedding E p) :
    REPred (fun n => FiniteValid.{v,w} FiniteArithmetic.Symbol (FiniteArithmetic.Codec.readNat n)) := by
  let translate := ops.embed ∘ MarkedCodec.guardNat
  have computableTranslate : Computable translate := ops.computable.comp MarkedCodec.primrec_guardNat.to_comp
  let f n := E.neg (E.conj (a,E.neg (translate n)))
  have hf : Computable f := E.neg_computable.comp
    (E.conj_computable.comp ((Computable.const a).pair (E.neg_computable.comp computableTranslate)))
  have hre : REPred (fun n => E.Valid (f n)) := by
    unfold REPred at *
    exact hV.comp hf
  apply hre.of_eq
  intro n
  rw [finiteValid_iff_nativeGuarded hχ]
  unfold EffectivePresentation.Valid
  simp only [f,translate,Function.comp_apply,E.holds_neg,E.holds_conj,ha,ops.translate_guard]
  classical
  exact forall_congr' fun _ =>
    ⟨fun h hp => by_contra fun hn => h ⟨hp,hn⟩,fun h ⟨hp,hn⟩ => hn (h hp)⟩

/-- Lindström's second theorem for native Mathlib languages, including
constants and functions of arbitrary finite arity. The effective
presentation is supplied for the indicated auxiliary language. -/
theorem lindstrom_second_theorem
    (hi : A.IsoInvariant) (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.FO_LE) (hs : FiniteOccurrence A)
    (ls : A.CountableModelProperty)
    (E : EffectivePresentation A (WithArithmetic (RankedCode L)))
    (hRead : Function.Surjective E.read) (hV : REPred E.Valid)
    (ops : EffectiveArithmeticEmbedding E (rankedIndex (L := L))) (φ : A.Sentence L) :
    ∃ ψ : L.Sentence, ∀ M, A.Holds φ M ↔ Sentence.Realize M.Carrier ψ := by
  classical
  by_contra hn
  obtain ⟨χ,hχ⟩ := projective_finiteness_of_not_fo hi he hr hb hf hs ls hn
  obtain ⟨χ',hχ'⟩ := he (LHom.sumInl : RankedCode L →ᴸ WithArithmetic (RankedCode L))
    LHom.sumInl_injective χ
  obtain ⟨a,rfl⟩ := hRead χ'
  exact FiniteComputation.trakhtenbrot_coded_validity.{v,w}
    (finiteValidity_re_of_projective E hV hχ a hχ' ops)

/-- Unbundled statement for arbitrary nonempty structures in the fixed carrier universe. -/
theorem lindstrom_second_sentence
    (hi : A.IsoInvariant) (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.FO_LE) (hs : FiniteOccurrence A)
    (ls : A.CountableModelProperty)
    (E : EffectivePresentation A (WithArithmetic (RankedCode L)))
    (hRead : Function.Surjective E.read) (hV : REPred E.Valid)
    (ops : EffectiveArithmeticEmbedding E (rankedIndex (L := L))) (φ : A.Sentence L) :
    ∃ ψ : L.Sentence, ∀ (M : Type w) [Nonempty M] [L.Structure M],
      A.Holds φ (Model.pack L M) ↔ Sentence.Realize M ψ := by
  obtain ⟨ψ,hψ⟩ := lindstrom_second_theorem hi he hr hb hf hs ls E hRead hV ops φ
  exact ⟨ψ,fun M _ _ => hψ (Model.pack L M)⟩

end Lindstrom.Native
