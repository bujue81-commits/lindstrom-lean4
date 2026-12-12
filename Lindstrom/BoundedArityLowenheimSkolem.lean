module
public import Lindstrom.BoundedArity
public import Lindstrom.ThreeVariableLowenheimSkolem

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom.BoundedArity

open ThreeVariable (activate activeRelations activate_agrees Unchanged Models Opposes
  SideNonempty sideWorld coding inhabitedMarker realize_inhabitedMarker models_describes_on)
open Encoding (Describes)

universe u w s
variable {R : Vocabulary.{u}} {A : AbstractLogic.{u,w,s}} {m k : ℕ}

private theorem uses_renameNames {a b : ℕ} (f : Fin a → Fin b) (p : VariableFormula R a)
    (allowed : ∀ n, R n → Prop) :
    (p.renameNames f).Uses allowed ↔ p.Uses allowed := by
  induction p <;> simp [VariableFormula.renameNames, VariableFormula.Uses, *]

private theorem uses_conjunction (ps : List (VariableFormula R k)) (allowed : ∀ n, R n → Prop) :
    (VariableFormula.conjunction ps).Uses allowed ↔ ∀ p ∈ ps, p.Uses allowed := by
  induction ps with
  | nil => simp [VariableFormula.conjunction, VariableFormula.not, VariableFormula.Uses]
  | cons p ps ih =>
    change (p.and (VariableFormula.conjunction ps)).Uses allowed ↔ _
    simp [VariableFormula.and, VariableFormula.not, VariableFormula.Uses, ih]

private theorem uses_universals (is : List (Fin k)) (p : VariableFormula R k)
    (allowed : ∀ n, R n → Prop) :
    (VariableFormula.universals is p).Uses allowed ↔ p.Uses allowed := by
  induction is with
  | nil => rfl
  | cons i is ih => exact ih

private theorem tuplePullback_unchanged {n : ℕ} (b : Bool) (r : R n)
    (is : List (Fin n)) (names : Fin n → Fin k) (free : Fin k) :
    ((coding R).tuplePullbackFormula b (.copy b r) is names free).Uses Unchanged := by
  induction is generalizing names free with
  | nil => trivial
  | cons i is ih =>
    have endpoint : ((coding R).endpointFormula b (names i) free).Uses Unchanged := by
      cases b <;> simp [PairEncoding.endpointFormula, PairEncoding.side, coding,
        VariableFormula.and, VariableFormula.not, VariableFormula.Uses, Unchanged]
    simpa only [PairEncoding.tuplePullbackFormula, VariableFormula.ex, VariableFormula.and,
      VariableFormula.not, VariableFormula.Uses, and_true] using And.intro endpoint (ih _ _)

private theorem tuplePreservation_unchanged {n : ℕ} (r : R n) (bound : n < k) :
    ((coding R).tuplePreservationClause (.copy false r) (.copy true r) bound).val.Uses Unchanged := by
  unfold PairEncoding.tuplePreservationClause VariableFormula.universalClosure
  rw [uses_universals]
  have maps : ((coding R).commonMapFormula (PairEncoding.tupleName bound)
      (PairEncoding.freeName bound)).Uses Unchanged := by
    simp [PairEncoding.commonMapFormula, VariableFormula.ex, VariableFormula.not,
      VariableFormula.Uses, uses_conjunction, coding, Unchanged]
  simp [VariableFormula.Uses, VariableFormula.iff, VariableFormula.and, VariableFormula.not,
    maps, tuplePullback_unchanged]

/-- Activating the reserved marker preserves all fixed encoding sentences,
including the higher-arity tuple clauses. -/
theorem fixedClauses_unchanged (arity : ArityBound R m) (strict : m < k) (enough : 3 ≤ k)
    (F : Finset (RelSymbol R)) {p : VariableFormula.Sentence (ThreeVariable.Aux R) k}
    (hp : p ∈ fixedClauses arity strict enough F) : p.val.Uses Unchanged := by
  classical
  rcases List.mem_append.1 hp with core | indexed
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.1 core
    change (q.val.renameNames (Fin.castLE enough)).Uses Unchanged
    rw [uses_renameNames]
    simp only [systemClauses, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [PairEncoding.endpointClause, PairEncoding.memberEndpointsClause,
        PairEncoding.preservationClauses, PairEncoding.extensionClause, PairEncoding.commonMap,
        PairEncoding.pullback, PairEncoding.endpoint, PairEncoding.side,
        RelationExpression.inclusion_uses, RelationExpression.Uses, Unchanged, coding, inhabitedMarker,
        VariableFormula.Uses, VariableFormula.ex, VariableFormula.not]
  · obtain ⟨r,_,rfl⟩ := List.mem_map.1 indexed
    exact tuplePreservation_unchanged r.val.2 ((arity r.val.2).trans_lt strict)

theorem activate_models_fixed (arity : ArityBound R m) (strict : m < k) (enough : 3 ≤ k)
    {F : Finset (RelSymbol R)} {W : World.{u,w} (ThreeVariable.Aux R)}
    (fixed : Models W (fixedClauses arity strict enough F)) :
    Models (activate W) (fixedClauses arity strict enough F) := by
  intro p hp
  exact (VariableFormula.Sentence.realize_withRelations W (activeRelations W) Unchanged
    (activate_agrees W) p (fixedClauses_unchanged arity strict enough F hp)).1 (fixed p hp)

def ActiveSplit (A : AbstractLogic.{u,w,s}) (arity : ArityBound R m) (strict : m < k)
    (enough : 3 ≤ k) (φ : A.Sentence R) (F : Finset (RelSymbol R))
    (W : World.{u,w} (ThreeVariable.Aux R)) : Prop :=
  Opposes A φ W ∧ Models W (fixedClauses arity strict enough F) ∧ Models W (ThreeVariable.activeClauses R)

theorem activeSplit_describes (he : A.ExpansionInvariant) (hr : Relativization A) (hb : A.BoolClosed)
    (hf : A.VariableLEOn (ThreeVariable.Aux R) k) (arity : ArityBound R m) (strict : m < k)
    (enough : 3 ≤ k) (φ : A.Sentence R) (F : Finset (RelSymbol R)) :
    Describes A (ActiveSplit A arity strict enough φ F) := by
  have active : Describes A (fun W => Models W (ThreeVariable.activeClauses R)) := by
    obtain ⟨ψ,hψ⟩ := models_describes_on hf hb ((ThreeVariable.activeClauses R).map (lift enough))
    refine ⟨ψ,fun W => (hψ W).trans ⟨fun h p hp => ?_,?_⟩⟩
    · exact (realize_lift enough W p).1 (h _ (List.mem_map.2 ⟨p,hp,rfl⟩))
    · intro h p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.1 hp
      exact (realize_lift enough W q).2 (h q hq)
  exact (opposes_describes he hr hb hf enough φ).and ((models_describes_on hf hb _).and active hb) hb

theorem active_model (he : A.ExpansionInvariant) (hr : Relativization A) (hb : A.BoolClosed)
    (hf : A.VariableLEOn (ThreeVariable.Aux R) k) (hc : A.CountableCompactnessOn (ThreeVariable.Aux R))
    (arity : ArityBound R m) (strict : m < k) (enough : 3 ≤ k) (φ : A.Sentence R)
    (hi : ∀ V U : World.{u,w} R, (V.Carrier ≃[lang R] U.Carrier) → (A.Holds φ V ↔ A.Holds φ U))
    (F : Finset (RelSymbol R))
    (nd : ¬ ∃ ψ : (lang R).Sentence, ∀ W, A.Holds φ W ↔ Sentence.Realize W.Carrier ψ) :
    ∃ W, ActiveSplit A arity strict enough φ F W := by
  classical
  obtain ⟨W,hW⟩ := encoding_model he hr hb hf hc arity strict enough φ hi F nd
  obtain ⟨opposes,fixed⟩ := hW none
  have start := (realize_inhabitedMarker W (.level (some 0))).1
    (models_systemClause enough arity strict fixed _ (by simp [systemClauses]))
  exact ⟨activate W,opposes,activate_models_fixed arity strict enough fixed,
    ThreeVariable.activate_models_active start (fun j b => (realize_lift enough W _).1 (hW (some (j,b))))⟩

theorem active_potentiallyIsomorphic (arity : ArityBound R m) (strict : m < k) (enough : 3 ≤ k)
    {F : Finset (RelSymbol R)} {W : World.{u,w} (ThreeVariable.Aux R)}
    (fixed : Models W (fixedClauses arity strict enough F))
    (active : Models W (ThreeVariable.activeClauses R)) (h₀ : SideNonempty W false)
    (h₁ : SideNonempty W true) :
    ((sideWorld W false h₀).reduct (includeRel F)).PotentiallyIsomorphic
      ((sideWorld W true h₁).reduct (includeRel F)) := by
  apply models_potentiallyIsomorphic_of_levels arity strict enough fixed (fun _ => .level none) _ _ h₀ h₁
  · exact (realize_inhabitedMarker W _).1 (active _ (by simp [ThreeVariable.activeClauses]))
  · intro _ b
    cases b <;> apply active <;> simp [ThreeVariable.activeClauses]

theorem activeSplit_not_countable (hi : A.IsoInvariant) (arity : ArityBound R m) (strict : m < k)
    (enough : 3 ≤ k) {φ : A.Sentence R} {F : Finset (RelSymbol R)} (support : Supports A φ F)
    {W : World.{u,w} (ThreeVariable.Aux R)} (split : ActiveSplit A arity strict enough φ F W) :
    ¬ Countable W.Carrier := by
  obtain ⟨⟨h₀,h₁,yes,no⟩,fixed,active⟩ := split
  exact ThreeVariable.opposite_sides_not_countable hi support h₀ h₁ yes no
    (active_potentiallyIsomorphic arity strict enough fixed active h₀ h₁)

/-- Failure of first-order definability produces a single satisfiable abstract
sentence all of whose models have uncountable carriers. -/
theorem uncountable_sentence_of_not_fo (hi : A.IsoInvariant) (he : A.ExpansionInvariant)
    (hr : Relativization A) (hb : A.BoolClosed) (hf : A.VariableLEOn (ThreeVariable.Aux R) k)
    (hc : A.CountableCompactnessOn (ThreeVariable.Aux R))
    (arity : ArityBound R m) (strict : m < k) (enough : 3 ≤ k)
    (φ : A.Sentence R) {F : Finset (RelSymbol R)} (support : Supports A φ F)
    (nd : ¬ ∃ ψ : (lang R).Sentence, ∀ W, A.Holds φ W ↔ Sentence.Realize W.Carrier ψ) :
    ∃ θ : A.Sentence (ThreeVariable.Aux R), (∃ W, A.Holds θ W) ∧
      ∀ W, A.Holds θ W → ¬ Countable W.Carrier := by
  obtain ⟨W,hW⟩ := active_model he hr hb hf hc arity strict enough φ (hi R φ) F nd
  obtain ⟨θ,hθ⟩ := activeSplit_describes he hr hb hf arity strict enough φ F
  exact ⟨θ,⟨W,(hθ W).2 hW⟩,fun N hN => activeSplit_not_countable hi arity strict enough support ((hθ N).1 hN)⟩

/-- With explicit finite semantic support, countable compactness on the
auxiliary vocabulary and the sentence-level model property suffice. -/
theorem sentence_of_countable_compactness_and_ls (hi : A.IsoInvariant) (he : A.ExpansionInvariant)
    (hr : Relativization A) (hb : A.BoolClosed) (hf : A.VariableLEOn (ThreeVariable.Aux R) k)
    (hc : A.CountableCompactnessOn (ThreeVariable.Aux R))
    (ls : ∀ θ : A.Sentence (ThreeVariable.Aux R), (∃ W, A.Holds θ W) →
      ∃ W, Countable W.Carrier ∧ A.Holds θ W)
    (arity : ArityBound R m) (strict : m < k) (enough : 3 ≤ k)
    (φ : A.Sentence R) {F : Finset (RelSymbol R)} (support : Supports A φ F) :
    ∃ ψ : (lang R).Sentence, ∀ W, A.Holds φ W ↔ Sentence.Realize W.Carrier ψ := by
  classical
  by_contra nd
  obtain ⟨θ,sat,noCountable⟩ :=
    uncountable_sentence_of_not_fo hi he hr hb hf hc arity strict enough φ support nd
  obtain ⟨N,count,hN⟩ := ls θ sat
  exact noCountable N hN count

/-- If `2 ≤ m < k`, a compact regular extension of `FO^k` with the
sentence-level countable model property is first-order on vocabularies of arity at most `m`. -/
theorem lindstrom_of_compactness_and_ls (minimum : 2 ≤ m) (strict : m < k)
    (hi : A.IsoInvariant) (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.VariableLE k m) (hc : A.CompactnessUpToArity m)
    (ls : A.CountableModelPropertyUpToArity m) : A.LE_FO_arity m := by
  intro R arity φ
  have aux := aux_bound minimum arity
  obtain ⟨F,support⟩ := finiteSupport_of_compact_variableLE (hc _ arity.copies) he hb hf arity strict.le φ
  exact sentence_of_countable_compactness_and_ls hi he hr hb (hf _ aux) (hc _ aux).countable
    (ls _ aux) arity strict (by omega) φ support

theorem lindstrom_iff_compactness_and_ls {B : AbstractLogic.{u,max u w,s}}
    (minimum : 2 ≤ m) (strict : m < k) (hi : B.IsoInvariant) (he : B.ExpansionInvariant)
    (hr : Relativization B) (hb : B.BoolClosed) (hf : B.VariableLE k m) :
    (B.CompactnessUpToArity m ∧ B.CountableModelPropertyUpToArity m) ↔ B.LE_FO_arity m := by
  constructor
  · rintro ⟨hc,ls⟩
    exact lindstrom_of_compactness_and_ls minimum strict hi he hr hb hf hc ls
  · intro h
    refine ⟨fun R arity => compactnessOn_of_le_fo (h R arity),fun R arity φ sat => ?_⟩
    obtain ⟨ψ,hψ⟩ := h R arity φ
    obtain ⟨W,hW⟩ := sat
    obtain ⟨N,count,hN⟩ := fo_countableModelProperty.{u,w} R ψ ⟨W,(hψ W).1 hW⟩
    exact ⟨N,count,(hψ N).2 hN⟩

/-- In a compact extension of the fragment, the two semantic hypotheses
have the same strength. -/
theorem countableModelProperty_iff_potentialIsoInvariant {B : AbstractLogic.{u,max u w,s}}
    (minimum : 2 ≤ m) (strict : m < k) (hi : B.IsoInvariant) (he : B.ExpansionInvariant)
    (hr : Relativization B) (hb : B.BoolClosed) (hf : B.VariableLE k m) (hc : B.CompactnessUpToArity m) :
    B.CountableModelPropertyUpToArity m ↔ B.PotentialIsoInvariantUpToArity m := by
  have ls := lindstrom_iff_compactness_and_ls minimum strict hi he hr hb hf
  have iso := lindstrom_iff_compactness_and_potentialIso minimum strict he hr hb hf
  exact ⟨fun h => (iso.2 (ls.1 ⟨hc,h⟩)).2,fun h => (ls.2 (iso.1 ⟨hc,h⟩)).2⟩

theorem lindstrom_sentence_of_ls (minimum : 2 ≤ m) (strict : m < k)
    (hi : A.IsoInvariant) (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.VariableLE k m) (hc : A.CompactnessUpToArity m)
    (ls : A.CountableModelPropertyUpToArity m) (arity : ArityBound R m) (φ : A.Sentence R) :
    ∃ ψ : (lang R).Sentence, ∀ (M : Type w) [Nonempty M] [(lang R).Structure M],
      A.Holds φ (World.pack R M) ↔ Sentence.Realize M ψ := by
  obtain ⟨ψ,hψ⟩ := lindstrom_of_compactness_and_ls minimum strict hi he hr hb hf hc ls R arity φ
  exact ⟨ψ,fun M _ _ => (hψ (World.pack R M)).trans (World.realize_pack R M ψ)⟩

end Lindstrom.BoundedArity
