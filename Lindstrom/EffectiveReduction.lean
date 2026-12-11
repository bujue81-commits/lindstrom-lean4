module
public import Lindstrom.FiniteValidity
public import Mathlib.Computability.Halting

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom
universe u w s
variable {A : AbstractLogic.{u,w,s}} {R T S : Vocabulary.{u}}

/-- A sentence presentation with computable Boolean operations. Validity
is stated separately using Mathlib's notion of recursive enumerability. -/
structure EffectivePresentation (A : AbstractLogic.{u,w,s}) (S : Vocabulary.{u}) where
  read : ℕ → A.Sentence S
  neg : ℕ → ℕ
  conj : ℕ × ℕ → ℕ
  neg_computable : Computable neg
  conj_computable : Computable conj
  holds_neg : ∀ n W, A.Holds (read (neg n)) W ↔ ¬ A.Holds (read n) W
  holds_conj : ∀ m n W, A.Holds (read (conj (m,n))) W ↔
    A.Holds (read m) W ∧ A.Holds (read n) W

def EffectivePresentation.Valid (E : EffectivePresentation A S) (n : ℕ) : Prop :=
  ∀ W, A.Holds (E.read n) W

/-- The translation needs to be correct on models of the fixed antecedent. -/
theorem finiteValidity_re_of_projective_on_models (E : EffectivePresentation A (Joint R T))
    (hV : REPred E.Valid) {p : R 1} {χ : A.Sentence R}
    (hχ : ProjectivelyDefinesFiniteness p χ) (a : ℕ)
    (ha : ∀ W, A.Holds (E.read a) W ↔ A.Holds χ (W.reduct (leftSymbols R T)))
    (input : ℕ → (lang T).Sentence) (tr : ℕ → ℕ) (hc : Computable tr)
    (ht : ∀ n W, A.Holds χ (W.reduct (leftSymbols R T)) →
      (A.Holds (E.read (tr n)) W ↔ Sentence.Realize W.Carrier (guardedInput p (input n)))) :
    REPred (fun n => FiniteValid.{u,w} T (input n)) := by
  let f n := E.neg (E.conj (a,E.neg (tr n)))
  have hf : Computable f := E.neg_computable.comp
    (E.conj_computable.comp ((Computable.const a).pair (E.neg_computable.comp hc)))
  have hre : REPred (fun n => E.Valid (f n)) := by
    unfold REPred at *
    exact hV.comp hf
  apply hre.of_eq
  intro n
  rw [finiteValid_iff_guarded_consequence hχ]
  unfold EffectivePresentation.Valid
  simp only [f,E.holds_neg,E.holds_conj,ha]
  classical
  exact forall_congr' fun W =>
    ⟨fun h hp => (ht n W hp).1 (by_contra fun hn => h ⟨hp,hn⟩),
      fun h ⟨hp,hn⟩ => hn ((ht n W hp).2 (h hp))⟩

/-- A fixed code for the translated antecedent can be built into the reduction. -/
theorem finiteValidity_re_of_projective (E : EffectivePresentation A (Joint R T))
    (hV : REPred E.Valid) {p : R 1} {χ : A.Sentence R}
    (hχ : ProjectivelyDefinesFiniteness p χ) (a : ℕ)
    (ha : ∀ W, A.Holds (E.read a) W ↔ A.Holds χ (W.reduct (leftSymbols R T)))
    (input : ℕ → (lang T).Sentence) (tr : ℕ → ℕ) (hc : Computable tr)
    (ht : ∀ n W, A.Holds (E.read (tr n)) W ↔ Sentence.Realize W.Carrier (guardedInput p (input n))) :
    REPred (fun n => FiniteValid.{u,w} T (input n)) :=
  finiteValidity_re_of_projective_on_models E hV hχ a ha input tr hc (fun n W _ => ht n W)

/-- The effective part of the second theorem, for one relational vocabulary.
The remaining obstruction is non-r.e. finite validity of the chosen first-order
input presentation (the Trakhtenbrot step). -/
theorem le_fo_of_effective_validity_and_finite_obstruction
    (hi : A.IsoInvariant) (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.FO_LE) (hs : FiniteOccurrence A)
    (ls : A.CountableModelProperty)
    (E : EffectivePresentation A (Joint (Encoding.Ranked R) T))
    (hRead : Function.Surjective E.read) (hV : REPred E.Valid)
    (input : ℕ → (lang T).Sentence)
    (hFin : ¬ REPred (fun n => FiniteValid.{u,w} T (input n)))
    (tr : ℕ → ℕ) (hc : Computable tr)
    (ht : ∀ n (W : World (Joint (Encoding.Ranked R) T)), A.Holds (E.read (tr n)) W ↔
      Sentence.Realize W.Carrier (guardedInput (Encoding.Ranked.index (R := R)) (input n)))
    (φ : A.Sentence R) :
    ∃ ψ : (lang R).Sentence, ∀ W, A.Holds φ W ↔ Sentence.Realize W.Carrier ψ := by
  classical
  by_contra hn
  obtain ⟨F,hF⟩ := hs R φ
  obtain ⟨χ,hχ⟩ := projective_finiteness_of_not_fo hi he hr hb hf ls hn hF
  obtain ⟨χ',hχ'⟩ := he _ _ (leftSymbols (Encoding.Ranked R) T)
    (fun _ => Sum.inl_injective) χ
  obtain ⟨a,rfl⟩ := hRead χ'
  exact hFin (finiteValidity_re_of_projective E hV hχ a hχ' input tr hc ht)

/-- A single primitive recursive checker for bounded executions from input zero.
Its argument encodes the execution bound and the program. -/
def boundedHaltCheck (k : ℕ) : Bool :=
  let c := Denumerable.ofNat Nat.Partrec.Code k.unpair.2
  (c.evaln k.unpair.1 0).isSome

theorem primrec_boundedHaltCheck : Primrec boundedHaltCheck :=
  (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
    (Primrec.id.pair (Primrec.const 0)))).comp
      ((Primrec.fst.pair ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.snd)).comp Primrec.unpair)

theorem halts_iff_boundedHaltCheck (c : Nat.Partrec.Code) :
    (c.eval 0).Dom ↔ ∃ k : ℕ, boundedHaltCheck (Nat.pair k (Encodable.encode c)) = true := by
  simp only [boundedHaltCheck, Nat.unpair_pair, Denumerable.ofNat_encode, Part.dom_iff_mem,
    Option.isSome_iff_exists, Nat.Partrec.Code.evaln_complete, Option.mem_def]
  exact exists_comm

/-- Mathlib supplies the computational obstruction once a family of FO
sentences has been shown to have finite models exactly for the halting codes. -/
theorem finiteValidity_not_re_of_halting_encoding
    (input : ℕ → (lang T).Sentence)
    (halt : ∀ c : Nat.Partrec.Code, (c.eval 0).Dom ↔
      ∃ W : World.{u,w} T, Finite W.Carrier ∧
        ¬ Sentence.Realize W.Carrier (input (Encodable.encode c))) :
    ¬ REPred (fun n => FiniteValid.{u,w} T (input n)) := by
  classical
  intro hre
  have h : REPred (fun c : Nat.Partrec.Code =>
      FiniteValid.{u,w} T (input (Encodable.encode c))) := by
    unfold REPred at *
    exact hre.comp Primrec.encode.to_comp
  apply ComputablePred.halting_problem_not_re 0
  apply h.of_eq
  intro c
  constructor
  · intro hv hc
    obtain ⟨W,hfin,hn⟩ := (halt c).1 hc
    exact hn (hv W hfin)
  · intro hc W hfin
    by_contra hn
    exact hc ((halt c).2 ⟨W,hfin,hn⟩)

end Lindstrom
