module
public import Lindstrom.ThreeVariableWitness
public import Lindstrom.PotentialIsoCharacterization

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom
universe u w s

/-- First-order expressibility on all vocabularies up to a fixed arity. -/
def AbstractLogic.LE_FO_arity (A : AbstractLogic.{u,w,s}) (m : ℕ) : Prop :=
  ∀ R, ArityBound R m → ∀ φ : A.Sentence R, ∃ ψ : (lang R).Sentence,
    ∀ W, A.Holds φ W ↔ Sentence.Realize W.Carrier ψ

def AbstractLogic.CompactnessUpToArity (A : AbstractLogic.{u,w,s}) (m : ℕ) : Prop :=
  ∀ R, ArityBound R m → A.CompactnessOn R

def AbstractLogic.PotentialIsoInvariantUpToArity (A : AbstractLogic.{u,w,s}) (m : ℕ) : Prop :=
  ∀ R, ArityBound R m → A.PotentialIsoInvariantOn R

namespace ThreeVariable
variable {R : Vocabulary.{u}} {A : AbstractLogic.{u,w,s}}
open Encoding (Describes)

def SideNonempty (W : World.{u,w} (Aux R)) (b : Bool) : Prop :=
  Nonempty {x : W.Carrier // W.rel (.side b) (fun _ => x)}

def sideWorld (W : World.{u,w} (Aux R)) (b : Bool) (h : SideNonempty W b) : World.{u,w} R :=
  (coding R).sideWorld W b (copy b) (by cases b <;> exact h)

def Opposes (A : AbstractLogic.{u,w,s}) (φ : A.Sentence R) (W : World.{u,w} (Aux R)) : Prop :=
  ∃ h₀ h₁, A.Holds φ (sideWorld W false h₀) ∧ ¬ A.Holds φ (sideWorld W true h₁)

theorem opposes_describes_of_markers (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (φ : A.Sentence R)
    (dom : ∀ b, Describes A (fun W : World.{u,w} (Aux R) => SideNonempty W b)) :
    Describes A (Opposes A φ) := by
  have relativized (b : Bool) : ∃ p : A.Sentence (Aux R), ∀ W h,
      A.Holds p W ↔ A.Holds φ (sideWorld W b h) := by
    obtain ⟨f,hf⟩ := he _ _ (copy b) (copy_injective b) φ
    obtain ⟨p,hp⟩ := hr _ (.side b) f
    refine ⟨p,fun W h => (hp W h).trans ?_⟩
    cases b <;> exact hf _
  obtain ⟨p,hp⟩ := relativized false
  obtain ⟨q,hq⟩ := relativized true
  obtain ⟨neg,hneg⟩ := hb.1 _ q
  have sides : Describes A (fun W => A.Holds p W ∧ A.Holds neg W) :=
    Encoding.Describes.and ⟨p,fun _ => Iff.rfl⟩ ⟨neg,fun _ => Iff.rfl⟩ hb
  obtain ⟨f,hf⟩ := ((dom false).and (dom true) hb).and sides hb
  exact ⟨f,fun W => (hf W).trans
    ⟨fun ⟨⟨a,b⟩,l,r⟩ => ⟨a,b,(hp W a).1 l,fun h => (hneg W).1 r ((hq W b).2 h)⟩,
    fun ⟨a,b,l,r⟩ => ⟨⟨a,b⟩,(hp W a).2 l,(hneg W).2 (fun h => r ((hq W b).1 h))⟩⟩⟩

theorem opposes_describes (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.VariableLE 3 2) (arity : ArityBound R 2) (φ : A.Sentence R) :
    Describes A (Opposes A φ) := by
  apply opposes_describes_of_markers he hr hb φ
  intro b
  obtain ⟨p,hp⟩ := hf _ (aux_bound arity) (inhabitedMarker (.side b))
  refine ⟨p,fun W => (hp W).trans ((realize_inhabitedMarker W _).trans ?_)⟩
  exact ⟨fun ⟨x,hx⟩ => ⟨⟨x,hx⟩⟩,fun ⟨x⟩ => ⟨x,x.property⟩⟩

noncomputable def fixedClauses (arity : ArityBound R 2) (F : Finset (RelSymbol R)) :
    List (VariableFormula.Sentence (Aux R) 3) :=
  let eq := (coding R).preservationClauses .diagonal .diagonal
  [(coding R).endpointClause false,(coding R).endpointClause true,eq.1,eq.2,
    (coding R).extensionClause,inhabitedMarker (.level (some 0))] ++
      F.attach.toList.flatMap (fun r =>
        (coding R).symbolClauses (.copy false r.val.2) (.copy true r.val.2) (arity r.val.2))

def Models {k : ℕ} (W : World.{u,w} (Aux R)) (ps : List (VariableFormula.Sentence (Aux R) k)) : Prop :=
  ∀ p ∈ ps, Sentence.Realize W.Carrier p.toFirstOrder

theorem models_describes_on {k : ℕ} (hf : A.VariableLEOn (Aux R) k) (hb : A.BoolClosed)
    (ps : List (VariableFormula.Sentence (Aux R) k)) :
    Describes A (fun W => Models W ps) := by
  induction ps with
  | nil =>
    let tt : VariableFormula.Sentence (Aux R) k := ⟨VariableFormula.falsum.not,⟨trivial,trivial⟩⟩
    obtain ⟨ψ,hψ⟩ := hf tt
    refine ⟨ψ,fun W => (hψ W).trans ?_⟩
    rw [VariableFormula.Sentence.realize_iff_at W _ (fun _ => Classical.choice W.inhabited)]
    simp [Models,tt,VariableFormula.Realize]
  | cons p ps ih =>
    have first : Describes A (fun (W : World.{u,w} (Aux R)) => Sentence.Realize W.Carrier p.toFirstOrder) :=
      hf p
    obtain ⟨ψ,hψ⟩ := first.and ih hb
    exact ⟨ψ,fun W => (hψ W).trans (by simp [Models])⟩

theorem models_describes (hf : A.VariableLE 3 2) (arity : ArityBound R 2) (hb : A.BoolClosed)
    (ps : List (VariableFormula.Sentence (Aux R) 3)) :
    Describes A (fun W => Models W ps) :=
  models_describes_on (hf _ (aux_bound arity)) hb ps

theorem witness_fixed (arity : ArityBound R 2) {V U : World.{u,w} R} {F : Finset (RelSymbol R)}
    {d : ℕ} (eq : reductProfile F d V = reductProfile F d U) :
    Models (Witness.world V U F d) (fixedClauses arity F) := by
  classical
  let W := Witness.world V U F d
  let _ : (lang (Subvocab F)).Structure V.Carrier := (V.reduct (includeRel F)).structureOn
  let _ : (lang (Subvocab F)).Structure U.Carrier := (U.reduct (includeRel F)).structureOn
  obtain ⟨g,hg⟩ := Witness.start eq
  intro p hp
  rcases List.mem_append.1 hp with fixed | indexed
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at fixed
    rcases fixed with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Witness.left_unique
    · exact Witness.right_unique
    · exact Witness.equality_clauses.1
    · exact Witness.equality_clauses.2
    · exact Witness.extension
    · apply (realize_inhabitedMarker W _).2
      exact ⟨Witness.code V U g,g,rfl,hg⟩
  · obtain ⟨r,_,hr⟩ := List.mem_flatMap.1 indexed
    exact Witness.symbol_clauses arity ⟨g,level_good hg⟩ r.val r.property p hr

def Constraint (A : AbstractLogic.{u,w,s}) (arity : ArityBound R 2)
    (φ : A.Sentence R) (F : Finset (RelSymbol R)) (W : World.{u,w} (Aux R)) : Option (ℕ × Bool) → Prop
  | none => Opposes A φ W ∧ Models W (fixedClauses arity F)
  | some (k,b) => Sentence.Realize W.Carrier
      ((coding R).coverageClause (.level (some k)) (.level (some (k+1))) b).toFirstOrder

theorem encoding_finitely_satisfiable (arity : ArityBound R 2) (φ : A.Sentence R)
    (hi : ∀ V U : World.{u,w} R, (V.Carrier ≃[lang R] U.Carrier) → (A.Holds φ V ↔ A.Holds φ U))
    (F : Finset (RelSymbol R))
    (nd : ¬ ∃ ψ : (lang R).Sentence, ∀ W, A.Holds φ W ↔ Sentence.Realize W.Carrier ψ)
    (K : Finset (Option (ℕ × Bool))) : ∃ W, ∀ i ∈ K, Constraint A arity φ F W i := by
  let height : Option (ℕ × Bool) → ℕ := Option.elim' 0 (fun p => p.1+1)
  let d := K.sup height
  obtain ⟨V,U,eq,yes,no⟩ := rank_counterexamples φ nd F d
  let W := Witness.world V U F d
  refine ⟨W,?_⟩
  intro i hiK
  cases i with
  | none =>
    let h₀ : SideNonempty W false := Witness.left_nonempty
    let h₁ : SideNonempty W true := Witness.right_nonempty
    have l : V.Carrier ≃[lang R] (sideWorld W false h₀).Carrier := Witness.leftIso
    have r : U.Carrier ≃[lang R] (sideWorld W true h₁).Carrier := Witness.rightIso
    exact ⟨⟨h₀,h₁,(hi V _ l).1 yes,fun h => no ((hi U _ r).2 h)⟩,witness_fixed arity eq⟩
  | some p => exact Witness.coverage (show p.1 < d from Finset.le_sup (f := height) hiK) p.2

theorem encoding_model (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.VariableLE 3 2) (hc : A.CountableCompactnessOn (Aux R))
    (arity : ArityBound R 2) (φ : A.Sentence R)
    (hi : ∀ V U : World.{u,w} R, (V.Carrier ≃[lang R] U.Carrier) → (A.Holds φ V ↔ A.Holds φ U))
    (F : Finset (RelSymbol R))
    (nd : ¬ ∃ ψ : (lang R).Sentence, ∀ W, A.Holds φ W ↔ Sentence.Realize W.Carrier ψ) :
    ∃ W, ∀ i, Constraint A arity φ F W i := by
  have h (i : Option (ℕ × Bool)) : Describes A (fun W => Constraint A arity φ F W i) := by
    cases i with
    | none =>
      exact (opposes_describes he hr hb hf arity φ).and
        (models_describes hf arity hb _) hb
    | some p => exact hf _ (aux_bound arity) _
  choose f hf' using h
  obtain ⟨W,hW⟩ := hc.family f (fun K => by
    obtain ⟨W,hW⟩ := encoding_finitely_satisfiable arity φ hi F nd K
    exact ⟨W,fun i hi => (hf' i W).2 (hW i hi)⟩)
  exact ⟨W,fun i => (hf' i W).1 (hW i)⟩

/-- The fixed clauses apply to any sequence of markers with a starting map
and the two extension clauses between consecutive markers. -/
theorem models_potentiallyIsomorphic_of_levels {W : World.{u,w} (Aux R)} (arity : ArityBound R 2)
    {F : Finset (RelSymbol R)} (fixed : Models W (fixedClauses arity F))
    (level : ℕ → Aux R 1) (start : ∃ f, W.rel (level 0) (fun _ => f))
    (steps : ∀ k b, Sentence.Realize W.Carrier
      ((coding R).coverageClause (level k) (level (k+1)) b).toFirstOrder)
    (h₀ : SideNonempty W false) (h₁ : SideNonempty W true) :
    ((sideWorld W false h₀).reduct (includeRel F)).PotentiallyIsomorphic
      ((sideWorld W true h₁).reduct (includeRel F)) := by
  classical
  have member (r : RelSymbol R) (hr : r ∈ F) p
      (hp : p ∈ (coding R).symbolClauses (.copy false r.2) (.copy true r.2) (arity r.2)) :
      p ∈ fixedClauses arity F :=
    List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨⟨r,hr⟩,by simp,hp⟩))
  exact (coding R).potentiallyIsomorphic_of_levels (S := Subvocab F) W
    (fun _ r => .copy false r.val) (fun _ r => .copy true r.val) (fun _ r => arity r.val)
    h₀ h₁ (fixed _ (by simp [fixedClauses])) (fixed _ (by simp [fixedClauses]))
    (fixed _ (by simp [fixedClauses])) (fixed _ (by simp [fixedClauses]))
    (fun n r p hp => fixed p (member ⟨n,r.val⟩ r.property p hp))
    level start (fixed _ (by simp [fixedClauses])) steps

theorem models_potentiallyIsomorphic {W : World.{u,w} (Aux R)} (arity : ArityBound R 2)
    {F : Finset (RelSymbol R)} (fixed : Models W (fixedClauses arity F))
    (steps : ∀ k b, Sentence.Realize W.Carrier
      ((coding R).coverageClause (.level (some k)) (.level (some (k+1))) b).toFirstOrder)
    (h₀ : SideNonempty W false) (h₁ : SideNonempty W true) :
    ((sideWorld W false h₀).reduct (includeRel F)).PotentiallyIsomorphic
      ((sideWorld W true h₁).reduct (includeRel F)) :=
  models_potentiallyIsomorphic_of_levels arity fixed (fun n => .level (some n))
    ((realize_inhabitedMarker W _).1 (fixed _ (by simp [fixedClauses]))) steps h₀ h₁

/-- The compactness argument for the three-variable fragment with explicit
finite support, in any fixed carrier universe. -/
theorem sentence_of_countable_compactness (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.VariableLE 3 2) (hc : A.CountableCompactnessOn (Aux R))
    (hp : A.PotentialIsoInvariantOn R) (arity : ArityBound R 2) (φ : A.Sentence R)
    {F : Finset (RelSymbol R)} (support : Supports A φ F) :
    ∃ ψ : (lang R).Sentence, ∀ W, A.Holds φ W ↔ Sentence.Realize W.Carrier ψ := by
  classical
  by_contra nd
  obtain ⟨W,hW⟩ := encoding_model he hr hb hf hc arity φ
    (fun V U h => hp φ V U (World.PotentiallyIsomorphic.of_equiv h)) F nd
  obtain ⟨⟨h₀,h₁,yes,no⟩,fixed⟩ := hW none
  have h := models_potentiallyIsomorphic arity fixed (fun k b => hW (some (k,b))) h₀ h₁
  exact no ((holds_of_support_potentiallyIsomorphic_on hp support _ _ h).1 yes)

/-- An extension of the three-variable fragment that is compact and invariant
under potential isomorphism is first-order on relational vocabularies of
arity at most two. -/
theorem lindstrom_of_compactness_and_potentialIso (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.VariableLE 3 2) (hc : A.CompactnessUpToArity 2)
    (hp : A.PotentialIsoInvariantUpToArity 2) : A.LE_FO_arity 2 := by
  intro R arity φ
  obtain ⟨F,hF⟩ :=
    finiteSupport_of_compact_variableLE (hc _ arity.copies) he hb hf arity (by decide) φ
  exact sentence_of_countable_compactness he hr hb hf (hc _ (aux_bound arity)).countable
    (hp _ arity) arity φ hF

/-- The converse uses Mathlib compactness in its supported carrier universe. -/
theorem lindstrom_iff_compactness_and_potentialIso {B : AbstractLogic.{u,max u w,s}}
    (he : B.ExpansionInvariant) (hr : Relativization B) (hb : B.BoolClosed) (hf : B.VariableLE 3 2) :
    (B.CompactnessUpToArity 2 ∧ B.PotentialIsoInvariantUpToArity 2) ↔ B.LE_FO_arity 2 := by
  constructor
  · rintro ⟨hc,hp⟩
    exact lindstrom_of_compactness_and_potentialIso he hr hb hf hc hp
  · intro h
    refine ⟨fun R bound => compactnessOn_of_le_fo (h R bound),fun R bound φ V U e => ?_⟩
    obtain ⟨ψ,hψ⟩ := h R bound φ
    exact (hψ V).trans ((e.realize_sentence ψ).trans (hψ U).symm)

/-- Direct statement over arbitrary nonempty Mathlib models. -/
theorem lindstrom_sentence (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.VariableLE 3 2) (hc : A.CompactnessUpToArity 2)
    (hp : A.PotentialIsoInvariantUpToArity 2) (arity : ArityBound R 2) (φ : A.Sentence R) :
    ∃ ψ : (lang R).Sentence, ∀ (M : Type w) [Nonempty M] [(lang R).Structure M],
      A.Holds φ (World.pack R M) ↔ Sentence.Realize M ψ := by
  obtain ⟨ψ,hψ⟩ := lindstrom_of_compactness_and_potentialIso he hr hb hf hc hp R arity φ
  exact ⟨ψ,fun M _ _ => (hψ (World.pack R M)).trans (World.realize_pack R M ψ)⟩

end ThreeVariable
end Lindstrom
