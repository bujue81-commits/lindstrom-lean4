module
public import Lindstrom.ThreeVariableMain

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom
universe u w s

/-- The sentence-level countable model property restricted by maximum arity. -/
def AbstractLogic.CountableModelPropertyUpToArity (A : AbstractLogic.{u,w,s}) (m : ℕ) : Prop :=
  ∀ R, ArityBound R m → ∀ φ : A.Sentence R, (∃ W, A.Holds φ W) →
    ∃ W, Countable W.Carrier ∧ A.Holds φ W

namespace ThreeVariable
variable {R : Vocabulary.{u}} {A : AbstractLogic.{u,w,s}}
open Encoding (Describes)

/-- Interpret the reserved marker as the union of the numbered levels. -/
def activeRelations (W : World.{u,w} (Aux R)) : ∀ {n}, Aux R n → (Fin n → W.Carrier) → Prop
  | _, .level none, xs => ∃ k, W.rel (.level (some k)) xs
  | _, r, xs => W.rel r xs

def activate (W : World.{u,w} (Aux R)) : World.{u,w} (Aux R) :=
  {W with rel := activeRelations W}

def Unchanged : ∀ n, Aux R n → Prop
  | _, .level none => False
  | _, _ => True

theorem activate_agrees (W : World.{u,w} (Aux R)) (n : ℕ) (r : Aux R n)
    (h : Unchanged n r) (xs : Fin n → W.Carrier) : activeRelations W r xs ↔ W.rel r xs := by
  cases r with
  | level i =>
    cases i with
    | none => exact h.elim
    | some i => rfl
  | _ => rfl

theorem fixedClauses_unchanged (arity : ArityBound R 2) (F : Finset (RelSymbol R))
    {p : VariableFormula.Sentence (Aux R) 3} (hp : p ∈ fixedClauses arity F) :
    p.val.Uses Unchanged := by
  classical
  rcases List.mem_append.1 hp with core | indexed
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at core
    rcases core with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [PairEncoding.endpointClause, PairEncoding.preservationClauses, PairEncoding.extensionClause,
        PairEncoding.commonMap, PairEncoding.pullback, PairEncoding.endpoint, PairEncoding.side,
        RelationExpression.inclusion_uses, RelationExpression.Uses, Unchanged, coding, inhabitedMarker,
        VariableFormula.Uses, VariableFormula.ex, VariableFormula.not]
  · obtain ⟨r,_,hr⟩ := List.mem_flatMap.1 indexed
    obtain ⟨⟨n,r⟩,mem⟩ := r
    have hn := arity r
    match n with
    | 0 =>
      have he : p = PairEncoding.nullaryAgreement (.copy false r) (.copy true r) := by
        simpa [PairEncoding.symbolClauses] using hr
      subst p
      simp [PairEncoding.nullaryAgreement, VariableFormula.iff, VariableFormula.and,
        VariableFormula.not, VariableFormula.Uses, Unchanged]
    | 1 =>
      simp only [PairEncoding.symbolClauses, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;>
        simp [PairEncoding.preservationClauses, PairEncoding.commonMap, PairEncoding.pullback,
          PairEncoding.endpoint, PairEncoding.side, RelationExpression.inclusion_uses,
          RelationExpression.Uses, Unchanged, coding]
    | 2 =>
      simp only [PairEncoding.symbolClauses, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;>
        simp [PairEncoding.preservationClauses, PairEncoding.commonMap, PairEncoding.pullback,
          PairEncoding.endpoint, PairEncoding.side, RelationExpression.inclusion_uses,
          RelationExpression.Uses, Unchanged, coding]
    | n+3 => omega

theorem activate_models_fixed {W : World.{u,w} (Aux R)} (arity : ArityBound R 2)
    (F : Finset (RelSymbol R)) (fixed : Models W (fixedClauses arity F)) :
    Models (activate W) (fixedClauses arity F) := by
  intro p hp
  exact (VariableFormula.Sentence.realize_withRelations W (activeRelations W) Unchanged
    (activate_agrees W) p (fixedClauses_unchanged arity F hp)).1 (fixed p hp)

theorem activate_eval_endpoint (W : World.{u,w} (Aux R)) (b : Bool) (p x : W.Carrier) :
    ((coding R).endpoint b).Eval (activate W) p x ↔ ((coding R).endpoint b).Eval W p x := by
  cases b <;> exact ((coding R).eval_endpoint (activate W) _ p x).trans
    ((coding R).eval_endpoint W _ p x).symm

theorem activate_coverage (W : World.{u,w} (Aux R))
    (steps : ∀ k b, Sentence.Realize W.Carrier
      ((coding R).coverageClause (.level (some k)) (.level (some (k+1))) b).toFirstOrder) (b : Bool) :
    Sentence.Realize (activate W).Carrier
      ((coding R).coverageClause (.level none) (.level none) b).toFirstOrder := by
  apply ((coding R).realize_coverage (activate W) _ _ _).2
  rintro f x ⟨k,hk⟩ hx
  have side : (activate W).rel ((coding R).side b) (fun _ => x) ↔
      W.rel ((coding R).side b) (fun _ => x) := by cases b <;> rfl
  obtain ⟨g,p,y,edge,level,mem,here,other⟩ :=
    ((coding R).realize_coverage W _ _ b).1 (steps k b) f x hk (side.1 hx)
  refine ⟨g,p,y,edge,⟨k+1,level⟩,mem,?_,?_⟩
  · exact (activate_eval_endpoint W b p x).2 here
  · exact (activate_eval_endpoint W (!b) p y).2 other

/-- The active marker is inhabited and closed under both extension steps. -/
def activeClauses (R : Vocabulary) : List (VariableFormula.Sentence (Aux R) 3) :=
  [inhabitedMarker (.level none), (coding R).coverageClause (.level none) (.level none) false,
    (coding R).coverageClause (.level none) (.level none) true]

theorem activate_models_active {W : World.{u,w} (Aux R)}
    (start : ∃ f, W.rel (.level (some 0)) (fun _ => f))
    (steps : ∀ k b, Sentence.Realize W.Carrier
      ((coding R).coverageClause (.level (some k)) (.level (some (k+1))) b).toFirstOrder) :
    Models (activate W) (activeClauses R) := by
  intro p hp
  simp only [activeClauses, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · apply (realize_inhabitedMarker (activate W) _).2
    obtain ⟨f,hf⟩ := start
    exact ⟨f,0,hf⟩
  · exact activate_coverage W steps false
  · exact activate_coverage W steps true

def ActiveSplit (A : AbstractLogic.{u,w,s}) (arity : ArityBound R 2) (φ : A.Sentence R)
    (F : Finset (RelSymbol R)) (W : World.{u,w} (Aux R)) : Prop :=
  Opposes A φ W ∧ Models W (fixedClauses arity F) ∧ Models W (activeClauses R)

/-- A single abstract sentence describes the split with an active
back-and-forth system. Its first-order requirements use only three names. -/
theorem activeSplit_describes (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.VariableLE 3 2) (arity : ArityBound R 2)
    (φ : A.Sentence R) (F : Finset (RelSymbol R)) : Describes A (ActiveSplit A arity φ F) :=
  (opposes_describes he hr hb hf arity φ).and
    ((models_describes hf arity hb _).and (models_describes hf arity hb _) hb) hb

theorem active_model (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.VariableLE 3 2) (hc : A.CountableCompactnessOn (Aux R))
    (arity : ArityBound R 2) (φ : A.Sentence R)
    (hi : ∀ V U : World.{u,w} R, (V.Carrier ≃[lang R] U.Carrier) → (A.Holds φ V ↔ A.Holds φ U))
    (F : Finset (RelSymbol R))
    (nd : ¬ ∃ ψ : (lang R).Sentence, ∀ W, A.Holds φ W ↔ Sentence.Realize W.Carrier ψ) :
    ∃ W, ActiveSplit A arity φ F W := by
  classical
  obtain ⟨W,hW⟩ := encoding_model he hr hb hf hc arity φ hi F nd
  obtain ⟨opposes,fixed⟩ := hW none
  have start := (realize_inhabitedMarker W (.level (some 0))).1 (fixed _ (by simp [fixedClauses]))
  exact ⟨activate W,opposes,activate_models_fixed arity F fixed,
    activate_models_active start (fun k b => hW (some (k,b)))⟩

theorem active_potentiallyIsomorphic {W : World.{u,w} (Aux R)} (arity : ArityBound R 2)
    {F : Finset (RelSymbol R)} (fixed : Models W (fixedClauses arity F))
    (active : Models W (activeClauses R))
    (h₀ : SideNonempty W false) (h₁ : SideNonempty W true) :
    ((sideWorld W false h₀).reduct (includeRel F)).PotentiallyIsomorphic
      ((sideWorld W true h₁).reduct (includeRel F)) := by
  apply models_potentiallyIsomorphic_of_levels arity fixed (fun _ => .level none) _ _ h₀ h₁
  · exact (realize_inhabitedMarker W _).1 (active _ (by simp [activeClauses]))
  · intro k b
    cases b <;> apply active <;> simp [activeClauses]

/-- Opposite truth values on potentially isomorphic supported reducts force
the ambient carrier to be uncountable. -/
theorem opposite_sides_not_countable (hi : A.IsoInvariant)
    {φ : A.Sentence R} {F : Finset (RelSymbol R)} (support : Supports A φ F)
    {W : World.{u,w} (Aux R)} (h₀ : SideNonempty W false) (h₁ : SideNonempty W true)
    (yes : A.Holds φ (sideWorld W false h₀)) (no : ¬ A.Holds φ (sideWorld W true h₁))
    (potential : ((sideWorld W false h₀).reduct (includeRel F)).PotentiallyIsomorphic
      ((sideWorld W true h₁).reduct (includeRel F))) :
    ¬ Countable W.Carrier := by
  intro count
  let _ : Countable ((sideWorld W false h₀).reduct (includeRel F)).Carrier := by
    change Countable {x : W.Carrier // W.rel (.side false) (fun _ => x)}
    infer_instance
  let _ : Countable ((sideWorld W true h₁).reduct (includeRel F)).Carrier := by
    change Countable {x : W.Carrier // W.rel (.side true) (fun _ => x)}
    infer_instance
  obtain ⟨e⟩ := World.potentiallyIsomorphic_iff_iso_of_countable.1 potential
  exact no ((holds_of_support_iso hi support _ _ e).1 yes)

/-- On a countable carrier the active system gives an isomorphism of the
supported reducts, ruling out opposite truth values. -/
theorem activeSplit_not_countable (hi : A.IsoInvariant) (arity : ArityBound R 2)
    {φ : A.Sentence R} {F : Finset (RelSymbol R)} (support : Supports A φ F)
    {W : World.{u,w} (Aux R)} (split : ActiveSplit A arity φ F W) :
    ¬ Countable W.Carrier := by
  obtain ⟨⟨h₀,h₁,yes,no⟩,fixed,active⟩ := split
  exact opposite_sides_not_countable hi support h₀ h₁ yes no
    (active_potentiallyIsomorphic arity fixed active h₀ h₁)

/-- With explicit finite semantic support, the argument uses countable
compactness and the countable model property for one sentence at a time. -/
theorem sentence_of_countable_compactness_and_ls (hi : A.IsoInvariant)
    (he : A.ExpansionInvariant) (hr : Relativization A) (hb : A.BoolClosed)
    (hf : A.VariableLE 3 2) (hc : A.CountableCompactnessOn (Aux R))
    (ls : ∀ θ : A.Sentence (Aux R), (∃ W, A.Holds θ W) →
      ∃ W, Countable W.Carrier ∧ A.Holds θ W)
    (arity : ArityBound R 2) (φ : A.Sentence R)
    {F : Finset (RelSymbol R)} (support : Supports A φ F) :
    ∃ ψ : (lang R).Sentence, ∀ W, A.Holds φ W ↔ Sentence.Realize W.Carrier ψ := by
  classical
  by_contra nd
  obtain ⟨W,hW⟩ := active_model he hr hb hf hc arity φ (hi R φ) F nd
  obtain ⟨θ,hθ⟩ := activeSplit_describes he hr hb hf arity φ F
  obtain ⟨N,count,hN⟩ := ls θ ⟨W,(hθ W).2 hW⟩
  exact activeSplit_not_countable hi arity support ((hθ N).1 hN) count

/-- Compact regular extensions of FO³ with the sentence-level countable model
property are first-order on relational vocabularies of arity at most two. -/
theorem lindstrom_of_compactness_and_ls (hi : A.IsoInvariant) (he : A.ExpansionInvariant)
    (hr : Relativization A) (hb : A.BoolClosed) (hf : A.VariableLE 3 2)
    (hc : A.CompactnessUpToArity 2) (ls : A.CountableModelPropertyUpToArity 2) :
    A.LE_FO_arity 2 := by
  intro R arity φ
  obtain ⟨F,hF⟩ := finiteSupport_of_compact_variableLE (hc _ arity.copies) he hb hf arity (by decide) φ
  exact sentence_of_countable_compactness_and_ls hi he hr hb hf (hc _ (aux_bound arity)).countable
    (ls _ (aux_bound arity)) arity φ hF

/-- The converse uses Mathlib compactness in its supported carrier universe. -/
theorem lindstrom_iff_compactness_and_ls {B : AbstractLogic.{u,max u w,s}}
    (hi : B.IsoInvariant) (he : B.ExpansionInvariant) (hr : Relativization B)
    (hb : B.BoolClosed) (hf : B.VariableLE 3 2) :
    (B.CompactnessUpToArity 2 ∧ B.CountableModelPropertyUpToArity 2) ↔ B.LE_FO_arity 2 := by
  constructor
  · rintro ⟨hc,ls⟩
    exact lindstrom_of_compactness_and_ls hi he hr hb hf hc ls
  · intro h
    refine ⟨fun R arity => compactnessOn_of_le_fo (h R arity),fun R arity φ sat => ?_⟩
    obtain ⟨ψ,hψ⟩ := h R arity φ
    obtain ⟨W,hW⟩ := sat
    obtain ⟨N,count,hN⟩ := fo_countableModelProperty.{u,w} R ψ ⟨W,(hψ W).1 hW⟩
    exact ⟨N,count,(hψ N).2 hN⟩

/-- Direct interpretation on every nonempty Mathlib structure of the language. -/
theorem lindstrom_sentence_of_ls (hi : A.IsoInvariant) (he : A.ExpansionInvariant)
    (hr : Relativization A) (hb : A.BoolClosed) (hf : A.VariableLE 3 2)
    (hc : A.CompactnessUpToArity 2) (ls : A.CountableModelPropertyUpToArity 2)
    (arity : ArityBound R 2) (φ : A.Sentence R) :
    ∃ ψ : (lang R).Sentence, ∀ (M : Type w) [Nonempty M] [(lang R).Structure M],
      A.Holds φ (World.pack R M) ↔ Sentence.Realize M ψ := by
  obtain ⟨ψ,hψ⟩ := lindstrom_of_compactness_and_ls hi he hr hb hf hc ls R arity φ
  exact ⟨ψ,fun M _ _ => (hψ (World.pack R M)).trans (World.realize_pack R M ψ)⟩

end ThreeVariable
end Lindstrom
