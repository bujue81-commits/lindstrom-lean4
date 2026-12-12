module
public import Lindstrom.TuplePreservation
public import Lindstrom.PebbleCharacterization

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom.BoundedArity

open ThreeVariable
open Encoding (Describes)
universe u w s
variable {R : Vocabulary.{u}} {A : AbstractLogic.{u,w,s}} {m k : ℕ}

theorem aux_bound (minimum : 2 ≤ m) (arity : ArityBound R m) : ArityBound (ThreeVariable.Aux R) m := by
  intro n r
  cases r with
  | copy _ r => exact arity r
  | _ => omega

/-- Reuse a three-variable coding clause in a larger alphabet of names. -/
def lift (enough : 3 ≤ k) (p : VariableFormula.Sentence R 3) : VariableFormula.Sentence R k :=
  p.renameNames (Fin.castLE enough)

theorem realize_lift (enough : 3 ≤ k) (W : World R) (p : VariableFormula.Sentence R 3) :
    Sentence.Realize W.Carrier (lift enough p).toFirstOrder ↔
      Sentence.Realize W.Carrier p.toFirstOrder :=
  VariableFormula.Sentence.realize_renameNames _ (Fin.castLE_injective enough) W p

theorem opposes_describes (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.VariableLEOn (ThreeVariable.Aux R) k) (enough : 3 ≤ k) (φ : A.Sentence R) :
    Describes A (Opposes A φ) := by
  apply opposes_describes_of_markers he hr hb φ
  intro b
  let p := inhabitedMarker (ThreeVariable.Aux.side (R := R) b)
  obtain ⟨q,hq⟩ := hf (lift enough p)
  refine ⟨q,fun W => (hq W).trans ((realize_lift enough W p).trans
    ((realize_inhabitedMarker W _).trans ?_))⟩
  exact ⟨fun ⟨x,hx⟩ => ⟨⟨x,hx⟩⟩,fun ⟨x⟩ => ⟨x,x.property⟩⟩

def systemClauses (R : Vocabulary) : List (VariableFormula.Sentence (ThreeVariable.Aux R) 3) :=
  let C := coding R
  let eq := C.preservationClauses .diagonal .diagonal
  [C.endpointClause false,C.endpointClause true,C.memberEndpointsClause,eq.1,eq.2,
    C.extensionClause,inhabitedMarker (.level (some 0))]

noncomputable def fixedClauses (arity : ArityBound R m) (strict : m < k) (enough : 3 ≤ k)
    (F : Finset (RelSymbol R)) : List (VariableFormula.Sentence (ThreeVariable.Aux R) k) :=
  (systemClauses R).map (lift enough) ++ F.attach.toList.map (fun r =>
    (coding R).tuplePreservationClause (.copy false r.val.2) (.copy true r.val.2)
      ((arity r.val.2).trans_lt strict))

/-- The same finite-depth witness preserves tuples of any arity from the support. -/
theorem witness_preserves {V U : World.{u,w} R} {F : Finset (RelSymbol R)} {d : ℕ}
    (good : ∃ g, Witness.Good V U F g) {n : ℕ} (r : Subvocab F n)
    (f : (Witness.world V U F d).Carrier) (xs ys : Fin n → (Witness.world V U F d).Carrier)
    (matched : ∀ i, (coding R).Graph (Witness.world V U F d) f (xs i) (ys i)) :
    (Witness.world V U F d).rel (.copy false r.val) xs ↔
      (Witness.world V U F d).rel (.copy true r.val) ys := by
  change V.rel r.val (Witness.projectLeft V U ∘ xs) ↔ U.rel r.val (Witness.projectRight V U ∘ ys)
  let _ : (lang (Subvocab F)).Structure V.Carrier := (V.reduct (includeRel F)).structureOn
  let _ : (lang (Subvocab F)).Structure U.Carrier := (U.reduct (includeRel F)).structureOn
  cases n with
  | zero =>
    obtain ⟨_,hg⟩ := good
    exact hg.relation r _ _ (fun i => i.elim0)
  | succ n =>
    have entry (i : Fin (n+1)) : ∃ g, f = Witness.code V U g ∧ Witness.Good V U F g ∧
        g (Witness.projectLeft V U (xs i)) (Witness.projectRight V U (ys i)) := by
      obtain ⟨g,a,b,hf,hx,hy,hg,edge⟩ := (Witness.graph_iff f (xs i) (ys i)).1 (matched i)
      rw [hx,hy]
      exact ⟨g,hf,hg,edge⟩
    obtain ⟨g,hf,hg,_⟩ := entry 0
    apply hg.relation r _ _
    intro i
    obtain ⟨q,hq,_,h⟩ := entry i
    have same : q = g := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (hq.symm.trans hf)))
    exact same ▸ h

theorem witness_fixed (arity : ArityBound R m) (strict : m < k) (enough : 3 ≤ k)
    {V U : World.{u,w} R} {F : Finset (RelSymbol R)} {d : ℕ}
    (eq : reductProfile F d V = reductProfile F d U) :
    Models (Witness.world V U F d) (fixedClauses arity strict enough F) := by
  classical
  let W := Witness.world V U F d
  let _ : (lang (Subvocab F)).Structure V.Carrier := (V.reduct (includeRel F)).structureOn
  let _ : (lang (Subvocab F)).Structure U.Carrier := (U.reduct (includeRel F)).structureOn
  obtain ⟨g,hg⟩ := Witness.start eq
  have good : ∃ g, Witness.Good V U F g := ⟨g,level_good hg⟩
  intro p hp
  rcases List.mem_append.1 hp with base | symbols
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.1 base
    apply (realize_lift enough W q).2
    simp only [systemClauses, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Witness.left_unique
    · exact Witness.right_unique
    · exact ((coding R).realize_memberEndpointsClause W).2 Witness.member_total
    · exact Witness.equality_clauses.1
    · exact Witness.equality_clauses.2
    · exact Witness.extension
    · exact (realize_inhabitedMarker W _).2 ⟨Witness.code V U g,g,rfl,hg⟩
  · obtain ⟨r,_,rfl⟩ := List.mem_map.1 symbols
    apply ((coding R).realize_tuplePreservationClause W _ _ _
      Witness.left_unique Witness.right_unique Witness.member_total).2
    exact witness_preserves good (⟨r.val.2,r.property⟩ : Subvocab F r.val.1)

def coverageClause (R : Vocabulary) (enough : 3 ≤ k) (j : ℕ) (side : Bool) :
    VariableFormula.Sentence (ThreeVariable.Aux R) k :=
  lift enough ((coding R).coverageClause (.level (some j)) (.level (some (j+1))) side)

theorem models_systemClause (enough : 3 ≤ k) (arity : ArityBound R m) (strict : m < k)
    {F : Finset (RelSymbol R)} {W : World.{u,w} (ThreeVariable.Aux R)}
    (fixed : Models W (fixedClauses arity strict enough F))
    (p : VariableFormula.Sentence (ThreeVariable.Aux R) 3) (hp : p ∈ systemClauses R) :
    Sentence.Realize W.Carrier p.toFirstOrder :=
  (realize_lift enough W p).1 (fixed _ (List.mem_append.2 (Or.inl (List.mem_map.2 ⟨p,hp,rfl⟩))))

set_option maxHeartbeats 600000 in
theorem models_potentiallyIsomorphic_of_levels (arity : ArityBound R m) (strict : m < k) (enough : 3 ≤ k)
    {F : Finset (RelSymbol R)} {W : World.{u,w} (ThreeVariable.Aux R)}
    (fixed : Models W (fixedClauses arity strict enough F))
    (level : ℕ → ThreeVariable.Aux R 1) (start : ∃ f, W.rel (level 0) (fun _ => f))
    (steps : ∀ j b, Sentence.Realize W.Carrier
      ((coding R).coverageClause (level j) (level (j+1)) b).toFirstOrder)
    (h₀ : SideNonempty W false) (h₁ : SideNonempty W true) :
    ((sideWorld W false h₀).reduct (includeRel F)).PotentiallyIsomorphic
      ((sideWorld W true h₁).reduct (includeRel F)) := by
  classical
  let C := coding R
  have base := models_systemClause enough arity strict fixed
  have leftUnique := base (C.endpointClause false) (by simp [systemClauses,C])
  have rightUnique := base (C.endpointClause true) (by simp [systemClauses,C])
  have total := (C.realize_memberEndpointsClause W).1
    (base C.memberEndpointsClause (by simp [systemClauses,C]))
  refine C.potentiallyIsomorphic_of_graphs W (S := Subvocab F)
    (fun _ r => .copy false r.val) (fun _ r => .copy true r.val) h₀ h₁ ?_
    level start (base C.extensionClause (by simp [systemClauses,C])) steps
  intro f
  constructor
  · intro a b x y hab hxy
    have h := C.graph_preserves W .diagonal .diagonal leftUnique rightUnique
      (base _ (by simp [systemClauses,C])) (base _ (by simp [systemClauses,C])) hab hxy
    exact ⟨fun e => Subtype.ext (h.1 (congrArg Subtype.val e)),
      fun e => Subtype.ext (h.2 (congrArg Subtype.val e))⟩
  · intro n r xs ys matched
    let p := C.tuplePreservationClause (.copy false r.val) (.copy true r.val) ((arity r.val).trans_lt strict)
    have hp : p ∈ fixedClauses arity strict enough F :=
      List.mem_append.2 (Or.inr (List.mem_map.2 ⟨⟨⟨n,r.val⟩,r.property⟩,by simp,rfl⟩))
    have realized : Sentence.Realize W.Carrier p.toFirstOrder := fixed p hp
    change W.rel (.copy false r.val) (Subtype.val ∘ xs) ↔
      W.rel (.copy true r.val) (Subtype.val ∘ ys)
    have preserves := (C.realize_tuplePreservationClause W (.copy false r.val) (.copy true r.val)
      ((arity r.val).trans_lt strict) leftUnique rightUnique total).1 realized
    exact preserves f (Subtype.val ∘ xs) (Subtype.val ∘ ys) matched

theorem models_potentiallyIsomorphic (arity : ArityBound R m) (strict : m < k) (enough : 3 ≤ k)
    {F : Finset (RelSymbol R)} {W : World.{u,w} (ThreeVariable.Aux R)}
    (fixed : Models W (fixedClauses arity strict enough F))
    (steps : ∀ j b, Sentence.Realize W.Carrier (coverageClause R enough j b).toFirstOrder)
    (h₀ : SideNonempty W false) (h₁ : SideNonempty W true) :
    ((sideWorld W false h₀).reduct (includeRel F)).PotentiallyIsomorphic
      ((sideWorld W true h₁).reduct (includeRel F)) :=
  models_potentiallyIsomorphic_of_levels arity strict enough fixed (fun j => .level (some j))
    ((realize_inhabitedMarker W _).1
      (models_systemClause enough arity strict fixed _ (by simp [systemClauses])))
    (fun j b => (realize_lift enough W _).1 (steps j b)) h₀ h₁

def Constraint (A : AbstractLogic.{u,w,s}) (arity : ArityBound R m) (strict : m < k)
    (enough : 3 ≤ k) (φ : A.Sentence R) (F : Finset (RelSymbol R))
    (W : World.{u,w} (ThreeVariable.Aux R)) : Option (ℕ × Bool) → Prop
  | none => Opposes A φ W ∧ Models W (fixedClauses arity strict enough F)
  | some (j,b) => Sentence.Realize W.Carrier (coverageClause R enough j b).toFirstOrder

theorem encoding_finitely_satisfiable (arity : ArityBound R m) (strict : m < k) (enough : 3 ≤ k)
    (φ : A.Sentence R)
    (hi : ∀ V U : World.{u,w} R, (V.Carrier ≃[lang R] U.Carrier) → (A.Holds φ V ↔ A.Holds φ U))
    (F : Finset (RelSymbol R))
    (nd : ¬ ∃ ψ : (lang R).Sentence, ∀ W, A.Holds φ W ↔ Sentence.Realize W.Carrier ψ)
    (K : Finset (Option (ℕ × Bool))) : ∃ W, ∀ i ∈ K, Constraint A arity strict enough φ F W i := by
  let height : Option (ℕ × Bool) → ℕ := Option.elim' 0 (fun p => p.1+1)
  let d := K.sup height
  obtain ⟨V,U,eq,yes,no⟩ := rank_counterexamples φ nd F d
  let W := Witness.world V U F d
  refine ⟨W,fun i hiK => ?_⟩
  cases i with
  | none =>
    let h₀ : SideNonempty W false := Witness.left_nonempty
    let h₁ : SideNonempty W true := Witness.right_nonempty
    have l : V.Carrier ≃[lang R] (sideWorld W false h₀).Carrier := Witness.leftIso
    have r : U.Carrier ≃[lang R] (sideWorld W true h₁).Carrier := Witness.rightIso
    exact ⟨⟨h₀,h₁,(hi V _ l).1 yes,fun h => no ((hi U _ r).2 h)⟩,witness_fixed arity strict enough eq⟩
  | some p =>
    exact (realize_lift enough W _).2 (Witness.coverage (show p.1 < d from Finset.le_sup (f := height) hiK) p.2)

theorem encoding_model (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.VariableLEOn (ThreeVariable.Aux R) k) (hc : A.CountableCompactnessOn (ThreeVariable.Aux R))
    (arity : ArityBound R m) (strict : m < k) (enough : 3 ≤ k) (φ : A.Sentence R)
    (hi : ∀ V U : World.{u,w} R, (V.Carrier ≃[lang R] U.Carrier) → (A.Holds φ V ↔ A.Holds φ U))
    (F : Finset (RelSymbol R))
    (nd : ¬ ∃ ψ : (lang R).Sentence, ∀ W, A.Holds φ W ↔ Sentence.Realize W.Carrier ψ) :
    ∃ W, ∀ i, Constraint A arity strict enough φ F W i := by
  have h (i : Option (ℕ × Bool)) : Describes A (fun W => Constraint A arity strict enough φ F W i) := by
    cases i with
    | none => exact (opposes_describes he hr hb hf enough φ).and (models_describes_on hf hb _) hb
    | some p => exact hf (coverageClause R enough p.1 p.2)
  choose f describes using h
  obtain ⟨W,hW⟩ := hc.family f (fun K => by
    obtain ⟨W,hW⟩ := encoding_finitely_satisfiable arity strict enough φ hi F nd K
    exact ⟨W,fun i hi => (describes i W).2 (hW i hi)⟩)
  exact ⟨W,fun i => (describes i W).1 (hW i)⟩

theorem sentence_of_countable_compactness (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.VariableLEOn (ThreeVariable.Aux R) k) (hc : A.CountableCompactnessOn (ThreeVariable.Aux R))
    (hp : A.PotentialIsoInvariantOn R) (arity : ArityBound R m) (strict : m < k) (enough : 3 ≤ k)
    (φ : A.Sentence R) {F : Finset (RelSymbol R)} (support : Supports A φ F) :
    ∃ ψ : (lang R).Sentence, ∀ W, A.Holds φ W ↔ Sentence.Realize W.Carrier ψ := by
  classical
  by_contra nd
  obtain ⟨W,hW⟩ := encoding_model he hr hb hf hc arity strict enough φ
    (fun V U h => hp φ V U (World.PotentiallyIsomorphic.of_equiv h)) F nd
  obtain ⟨⟨h₀,h₁,yes,no⟩,fixed⟩ := hW none
  have h := models_potentiallyIsomorphic arity strict enough fixed (fun j b => hW (some (j,b))) h₀ h₁
  exact no ((holds_of_support_potentiallyIsomorphic_on hp support _ _ h).1 yes)

/-- Compactness and invariance under potential isomorphisms bound a regular
extension of `FO^k` by full first-order logic when `2 ≤ m < k`. -/
theorem lindstrom_of_compactness_and_potentialIso (minimum : 2 ≤ m) (strict : m < k)
    (he : A.ExpansionInvariant) (hr : Relativization A) (hb : A.BoolClosed)
    (hf : A.VariableLE k m) (hc : A.CompactnessUpToArity m) (hp : A.PotentialIsoInvariantUpToArity m) :
    A.LE_FO_arity m := by
  intro R arity φ
  obtain ⟨F,support⟩ := finiteSupport_of_compact_variableLE (hc _ arity.copies) he hb hf arity strict.le φ
  exact sentence_of_countable_compactness he hr hb (hf _ (aux_bound minimum arity))
    (hc _ (aux_bound minimum arity)).countable (hp R arity) arity strict (by omega) φ support

theorem lindstrom_iff_compactness_and_potentialIso {B : AbstractLogic.{u,max u w,s}}
    (minimum : 2 ≤ m) (strict : m < k)
    (he : B.ExpansionInvariant) (hr : Relativization B) (hb : B.BoolClosed) (hf : B.VariableLE k m) :
    (B.CompactnessUpToArity m ∧ B.PotentialIsoInvariantUpToArity m) ↔ B.LE_FO_arity m := by
  constructor
  · rintro ⟨hc,hp⟩
    exact lindstrom_of_compactness_and_potentialIso minimum strict he hr hb hf hc hp
  · intro h
    refine ⟨fun R bound => compactnessOn_of_le_fo (h R bound),fun R bound φ V U e => ?_⟩
    obtain ⟨ψ,hψ⟩ := h R bound φ
    exact (hψ V).trans ((e.realize_sentence ψ).trans (hψ U).symm)

/-- The bounded-arity generalization of the finite-variable characterization. -/
theorem lindstrom_variable_of_compactness_and_pebbles (minimum : 2 ≤ m) (strict : m < k)
    (he : A.ExpansionInvariant) (hr : Relativization A) (hb : A.BoolClosed)
    (hf : A.VariableLE k m) (hc : A.CompactnessUpToArity m) (hp : A.PebbleInvariantUpToArity k m) :
    A.LE_Variable k m := by
  intro R arity φ
  have inv : A.PotentialIsoInvariantUpToArity m :=
    fun R arity φ V U h => hp R arity φ V U (h.pebbleEquivalent k)
  obtain ⟨ψ,hψ⟩ := lindstrom_of_compactness_and_potentialIso minimum strict he hr hb hf hc inv R arity φ
  obtain ⟨p,hp'⟩ := fo_definable_by_pebbles ψ (fun V U h =>
    (hψ V).symm.trans ((hp R arity φ V U h).trans (hψ U)))
  exact ⟨p,fun W => (hψ W).trans (hp' W)⟩

theorem lindstrom_variable_iff_compactness_and_pebbles {B : AbstractLogic.{u,max u w,s}}
    (minimum : 2 ≤ m) (strict : m < k)
    (he : B.ExpansionInvariant) (hr : Relativization B) (hb : B.BoolClosed) (hf : B.VariableLE k m) :
    (B.CompactnessUpToArity m ∧ B.PebbleInvariantUpToArity k m) ↔ B.LE_Variable k m := by
  constructor
  · rintro ⟨hc,hp⟩
    exact lindstrom_variable_of_compactness_and_pebbles minimum strict he hr hb hf hc hp
  · intro h
    refine ⟨fun R arity => compactnessOn_of_le_fo (fun φ => ?_),h.pebbleInvariant⟩
    obtain ⟨p,hp⟩ := h R arity φ
    exact ⟨p.toFirstOrder,hp⟩

/-- The same named sentence works on every nonempty Mathlib model in the
carrier universe, including models of arbitrary infinite cardinality there. -/
theorem lindstrom_variable_sentence (minimum : 2 ≤ m) (strict : m < k)
    (he : A.ExpansionInvariant) (hr : Relativization A) (hb : A.BoolClosed)
    (hf : A.VariableLE k m) (hc : A.CompactnessUpToArity m) (hp : A.PebbleInvariantUpToArity k m)
    (arity : ArityBound R m) (φ : A.Sentence R) :
    ∃ p : VariableFormula.Sentence R k, ∀ (M : Type w) [Nonempty M] [(lang R).Structure M],
      A.Holds φ (World.pack R M) ↔ Sentence.Realize M p.toFirstOrder := by
  obtain ⟨p,hp⟩ := lindstrom_variable_of_compactness_and_pebbles minimum strict he hr hb hf hc hp R arity φ
  exact ⟨p,fun M _ _ => (hp (World.pack R M)).trans (World.realize_pack R M p.toFirstOrder)⟩

end Lindstrom.BoundedArity
