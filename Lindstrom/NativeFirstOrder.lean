module
public import Lindstrom.NativeMain
public import Mathlib.ModelTheory.Skolem

@[expose] public section
open FirstOrder FirstOrder.Language Cardinal
namespace Lindstrom.Native
universe u v w

def firstOrder : Logic.{u,v,w,max u v} where
  Sentence L := L.Sentence
  Holds φ M := Sentence.Realize M.Carrier φ

theorem fo_contains : firstOrder.FO_LE := fun _ ψ => ⟨ψ,fun _ => Iff.rfl⟩

theorem fo_iso : firstOrder.IsoInvariant :=
  fun _ φ _ _ e => StrongHomClass.realize_sentence e φ

theorem fo_expansion : firstOrder.ExpansionInvariant :=
  fun f _ φ => ⟨f.onSentence φ,fun M => M.realize_reduct f φ⟩

theorem fo_bool : firstOrder.BoolClosed :=
  ⟨fun _ φ => ⟨φ.not,fun M => Sentence.realize_not M.Carrier⟩,
   fun L φ ψ => ⟨@Min.min L.Sentence inferInstance φ ψ,fun M => Sentence.realize_inf M.Carrier⟩⟩

theorem fo_compact : firstOrder.{u,v,max u v w}.Compactness := by
  intro L T h
  have hs : Theory.IsFinitelySatisfiable (L := L) T := by
    intro F hF
    obtain ⟨M,hM⟩ := h F hF
    let _ : Theory.Model M.Carrier (F : L.Theory) := (Theory.model_iff _).2 hM
    exact Theory.Model.isSatisfiable M.Carrier
  obtain ⟨M⟩ := Theory.isSatisfiable_iff_isFinitelySatisfiable.2 hs
  let N := M.ulift.{u,v,max u v,w}
  let W : Model L := ⟨N.Carrier,N.nonempty',N.struc⟩
  let _ : L.Structure N.Carrier := N.struc
  let _ : Theory.Model N.Carrier (T : L.Theory) := N.is_model
  exact ⟨W,fun _ hφ => Theory.realize_sentence_of_mem T hφ (M := N.Carrier)⟩

theorem fo_finite_occurrence : FiniteOccurrence firstOrder.{u,v,max u v w} :=
  finiteOccurrence_of_compact fo_compact.{u,v,w} fo_expansion fo_bool fo_contains

/-- Downward Löwenheim–Skolem in a countable vocabulary, preserving every sentence. -/
theorem small_elementary_equivalent {L : Language.{u,v}} [Countable L.Symbols]
    (M : Model.{u,v,w} L) :
    ∃ N : Model.{u,v,w} L, Countable N.Carrier ∧ (M.Carrier ≅[L] N.Carrier) := by
  cases finite_or_infinite M.Carrier with
  | inl fin => exact ⟨M,inferInstance,elementarilyEquivalent_iff.2 fun _ => Iff.rfl⟩
  | inr inf =>
    obtain ⟨S,_,hs⟩ := exists_elementarySubstructure_card_eq L (M := M.Carrier)
      ∅ aleph0.{0} le_rfl (by simp)
      (by simpa only [lift_aleph0,lift_le_aleph0,Language.card] using mk_le_aleph0 (α := L.Symbols))
      (by simp)
    have card : Cardinal.mk S = aleph0 := by simpa using hs
    exact ⟨Model.pack L S,mk_le_aleph0_iff.1 card.le,
      elementarilyEquivalent_iff.2 fun φ => (S.subtype.map_sentence φ).symm⟩

theorem small_model_of_countable_language {L : Language.{u,v}} [Countable L.Symbols]
    (M : Model.{u,v,w} L) (φ : L.Sentence) (h : firstOrder.Holds φ M) :
    ∃ N : Model.{u,v,w} L, Countable N.Carrier ∧ firstOrder.Holds φ N := by
  obtain ⟨N,c,e⟩ := small_elementary_equivalent M
  exact ⟨N,c,(elementarilyEquivalent_iff.1 e φ).1 h⟩

/-- Preserve both truth values on a countable collection of sentences in an arbitrary
vocabulary. Symbols outside the union of their supports can share dummy interpretations. -/
theorem fo_countable_agreement {L : Language.{u,v}} (M : Model.{u,v,max u v w} L)
    (T : L.Theory) (count : T.Countable) :
    ∃ N : Model.{u,v,max u v w} L, Countable N.Carrier ∧
      ∀ φ ∈ T, Sentence.Realize M.Carrier φ ↔ Sentence.Realize N.Carrier φ := by
  classical
  let _ : Countable T := count.to_subtype
  choose support hs using fun φ : T => fo_finite_occurrence.{u,v,w} L φ.val
  let F : Set (RelSymbol (GraphSymbol L)) := ⋃ φ : T, (support φ : Set _)
  have hF : F.Countable := Set.countable_iUnion (fun φ => (support φ).countable_toSet)
  let _ : Countable F := hF.to_subtype
  let fn (n : ℕ) := {f : L.Functions n // (⟨n+1,.graph f⟩ : RelSymbol (GraphSymbol L)) ∈ F}
  let rel (n : ℕ) := {r : L.Relations n // (⟨n,.relation r⟩ : RelSymbol (GraphSymbol L)) ∈ F}
  let K : Language.{u,v} := ⟨fun n => Option (fn n),fun n => Option (rel n)⟩
  let f : L →ᴸ K := {
    onFunction := fun {n} x => if h : (⟨n+1,.graph x⟩ : RelSymbol (GraphSymbol L)) ∈ F then
      some ⟨x,h⟩ else none
    onRelation := fun {n} x => if h : (⟨n,.relation x⟩ : RelSymbol (GraphSymbol L)) ∈ F then
      some ⟨x,h⟩ else none }
  let V : Model K := ⟨M.Carrier,M.nonempty,{
    funMap := fun {_} x xs => x.elim (Classical.arbitrary _) (fun x => M.structureOn.funMap x.val xs)
    RelMap := fun {_} x xs => x.elim False (fun x => M.structureOn.RelMap x.val xs) }⟩
  have hV (φ : L.Sentence) (hφ : φ ∈ T) :
      Sentence.Realize M.Carrier φ ↔ Sentence.Realize V.Carrier (f.onSentence φ) := by
    refine (hs ⟨φ,hφ⟩ M.Carrier M.nonempty M.structureOn (V.reduct f).structureOn ?_).trans
      (V.realize_reduct f φ).symm
    rintro ⟨n,r⟩ hrSupport xs
    have hr : (⟨n,r⟩ : RelSymbol (GraphSymbol L)) ∈ F :=
      Set.mem_iUnion.2 ⟨⟨φ,hφ⟩,hrSupport⟩
    cases r with
    | relation r =>
      change M.structureOn.RelMap r xs ↔ (if h : _ ∈ F then some ⟨r,h⟩ else none : K.Relations _).elim
        False (fun x => M.structureOn.RelMap x.val xs)
      rw [dite_eq_left hr]
      rfl
    | graph g =>
      change xs 0 = M.structureOn.funMap g _ ↔ xs 0 =
        (if h : _ ∈ F then some ⟨g,h⟩ else none : K.Functions _).elim _ _
      rw [dite_eq_left hr]
      rfl
  have fnCount (n) : Countable (fn n) := by
    apply Function.Injective.countable (f := fun x : fn n => (⟨⟨n+1,.graph x.val⟩,x.property⟩ : F))
    intro x y h
    have e := congrArg Subtype.val h
    apply Subtype.ext
    exact GraphSymbol.graph.inj (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  have relCount (n) : Countable (rel n) := by
    apply Function.Injective.countable (f := fun x : rel n => (⟨⟨n,.relation x.val⟩,x.property⟩ : F))
    intro x y h
    have e := congrArg Subtype.val h
    apply Subtype.ext
    exact GraphSymbol.relation.inj (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  have symCount : Countable K.Symbols := by
    change Countable ((Σ n, Option (fn n)) ⊕ (Σ n, Option (rel n)))
    infer_instance
  obtain ⟨U,hc,e⟩ := small_elementary_equivalent V
  exact ⟨U.reduct f,hc,fun φ hφ => (hV φ hφ).trans
    ((elementarilyEquivalent_iff.1 e (f.onSentence φ)).trans (U.realize_reduct f φ))⟩

theorem fo_countable : firstOrder.{u,v,max u v w}.CountableModelProperty := by
  intro L φ ⟨M,hM⟩
  obtain ⟨N,count,equiv⟩ := fo_countable_agreement.{u,v,w} M {φ} (Set.countable_singleton φ)
  exact ⟨N,count,(equiv φ (Set.mem_singleton φ)).1 hM⟩

def guarded {L : Language} {α : Type*} :
    {k : ℕ} → L.BoundedFormula α k → (Marked L).BoundedFormula α k
  | _, .falsum => .falsum
  | _, .equal a b => .equal (LHom.sumInl.onTerm a) (LHom.sumInl.onTerm b)
  | _, .rel r ts => .rel (.inl r) (fun i => LHom.sumInl.onTerm (ts i))
  | _, .imp p q => .imp (guarded p) (guarded q)
  | k, .all p => .all (.imp (.rel domainRel (fun _ => .var (.inr (Fin.last k)))) (guarded p))

theorem realize_guarded {L : Language} {α : Type*} (M : Model (Marked L))
    (hne : Nonempty (domain M))
    (hc : ∀ n (f : L.Functions n) (xs : Fin n → M.Carrier), (∀ i, xs i ∈ domain M) →
      M.structureOn.funMap (.inl f) xs ∈ domain M)
    {k} (φ : L.BoundedFormula α k) (v : α → (restrict M hne hc).Carrier)
    (xs : Fin k → (restrict M hne hc).Carrier) :
    (guarded φ).Realize (Subtype.val ∘ v) (Subtype.val ∘ xs) ↔ φ.Realize v xs := by
  let V := restrict M hne hc
  let K := M.reduct (LHom.sumInl : L →ᴸ Marked L)
  let _ : L.Structure M.Carrier := K.structureOn
  let _ : (LHom.sumInl : L →ᴸ Marked L).IsExpansionOn M.Carrier := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  let e : V.Carrier ↪[L] M.Carrier := {
    toFun := Subtype.val
    inj' := Subtype.val_injective
    map_fun' := fun _ _ => rfl
    map_rel' := fun _ _ => Iff.rfl }
  change (guarded φ).Realize (e ∘ v) (e ∘ xs) ↔ φ.Realize v xs
  induction φ with
  | falsum => rfl
  | equal =>
    simp only [guarded, BoundedFormula.Realize, LHom.realize_onTerm, ← Sum.comp_elim,
      HomClass.realize_term, EmbeddingLike.apply_eq_iff_eq e]
  | rel =>
    simp only [guarded,BoundedFormula.Realize]
    change K.structureOn.RelMap _ _ ↔ _
    simp only [LHom.realize_onTerm, ← Sum.comp_elim, HomClass.realize_term]
    exact StrongHomClass.map_rel e _ _
  | imp _ _ hp hq => simp only [guarded,BoundedFormula.realize_imp,hp,hq]
  | all θ ih =>
    simp only [guarded,BoundedFormula.realize_all,BoundedFormula.realize_imp]
    constructor
    · intro h a
      apply (ih (Fin.snoc xs a)).1
      rw [Fin.comp_snoc]
      apply h
      simp only [BoundedFormula.Realize,Term.realize_var,Sum.elim_inr,Fin.snoc_last]
      exact a.property
    · intro h a ha
      have hp : a ∈ domain M := by
        simp only [BoundedFormula.Realize,Term.realize_var,Sum.elim_inr,Fin.snoc_last] at ha
        exact ha
      have hv := (ih (Fin.snoc xs ⟨a,hp⟩)).2 (h ⟨a,hp⟩)
      have ee : (e : V.Carrier → M.Carrier) ∘ Fin.snoc xs ⟨a,hp⟩ = Fin.snoc (e ∘ xs) a :=
        Fin.comp_snoc _ _ _
      exact ee ▸ hv

theorem fo_relative : Relativization firstOrder := by
  intro L φ
  refine ⟨guarded φ,fun M hn hc => ?_⟩
  let V := restrict M hn hc
  have h := realize_guarded M hn hc φ (default : Empty → V.Carrier) (default : Fin 0 → V.Carrier)
  change (guarded (φ : L.Sentence)).Realize (default : Empty → M.Carrier) default ↔ _
  rwa [Subsingleton.elim (Subtype.val ∘ (default : Empty → V.Carrier)) default,
    Subsingleton.elim (Subtype.val ∘ (default : Fin 0 → V.Carrier)) default] at h

end Lindstrom.Native

