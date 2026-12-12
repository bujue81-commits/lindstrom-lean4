module
public import Lindstrom.NativeWitness

@[expose] public section
open FirstOrder FirstOrder.Language
namespace Lindstrom.Native
open Lindstrom.Encoding

variable {L : Language} {A : Logic}

def SideConditions (M : Model (Code L)) (F : Finset (RelSymbol (GraphSymbol (Marked L)))) :=
  Nonempty (domain (side M false)) ∧ Nonempty (domain (side M true)) ∧
  KeepsClosed (side M false) F ∧ KeepsClosed (side M true) F

def Split (ψ : A.Sentence (Marked L)) (F : Finset (RelSymbol (GraphSymbol (Marked L))))
    (M : Model (Code L)) :=
  SideConditions M F ∧ A.Holds ψ (side M false) ∧ ¬ A.Holds ψ (side M true)

theorem domain_describes (hf : A.FO_LE) (s : Bool) :
    A.Describes (fun (M : Model (Code L)) => Nonempty (domain (side M s))) := by
  let p : Clause (Aux (GraphSymbol L)) Empty := Clause.ex (unary (.domain s) newVar)
  obtain ⟨f,hf⟩ := read_clause hf p
  exact ⟨f,fun M => (hf M).trans
    ⟨fun ⟨x,hx⟩ => ⟨⟨x,hx⟩⟩,fun ⟨x⟩ => ⟨x.val,x.property⟩⟩⟩

theorem split_describes (he : A.ExpansionInvariant) (hb : A.BoolClosed) (hf : A.FO_LE)
    (ψ : A.Sentence (Marked L)) (F : Finset (RelSymbol (GraphSymbol (Marked L)))) :
    A.Describes (Split ψ F) := by
  have left : A.Describes (fun (M : Model (Code L)) => A.Holds ψ (side M false)) :=
    he (sideMap false) (sideMap_injective false) ψ
  have right : A.Describes (fun (M : Model (Code L)) => A.Holds ψ (side M true)) :=
    he (sideMap true) (sideMap_injective true) ψ
  exact ((domain_describes hf false).and ((domain_describes hf true).and
    ((closure_describes hf false F).and (closure_describes hf true F) hb) hb) hb).and
    (left.and (right.not hb) hb) hb

theorem level_describes (hf : A.FO_LE) (i : Option ℕ) :
    A.Describes (fun (M : Model (Code L)) => ∃ p, marked (read M) (.level i) p) :=
  read_clause hf (inhabitedLevel i)

theorem step_describes (hf : A.FO_LE) (F : Finset (RelSymbol (GraphSymbol L))) (i j : Option ℕ) :
    A.Describes (fun (M : Model (Code L)) => StepAt (read M) F i j) := by
  obtain ⟨p,hp⟩ := read_clause hf (Encoding.step F i j)
  exact ⟨p,fun M => (hp M).trans (eval_step (read M) F i j)⟩

theorem graph_side_iso (M : Model (Code L)) (s : Bool)
    (hne : Nonempty (domain (side M s))) (E : Finset (RelSymbol (GraphSymbol (Marked L))))
    (hclose : KeepsClosed (side M s) E) (F : Finset (RelSymbol (GraphSymbol L)))
    (hF : ∀ r ∈ F, markSymbol r ∈ E) :
    Nonempty (((graphOf (repairedSide (side M s) hne E hclose)).reduct (includeRel F)).Carrier ≃[lang (Subvocab F)]
      ((sideWorld (read M) s hne).reduct (includeRel F)).Carrier) := by
  refine ⟨{ toEquiv := _root_.Equiv.refl _
            map_fun' := fun f => nomatch f
            map_rel' := ?_ }⟩
  intro n r xs
  exact (copy_rel M s r.val (Subtype.val ∘ xs)).trans
    (repaired_graph (side M s) hne E hclose ⟨n,r.val⟩ (hF _ r.property) xs).symm

theorem split_of_counterexamples (hi : A.IsoInvariant) {φ : A.Sentence L}
    {ψ : A.Sentence (Marked L)}
    (relative : ∀ M hne hc, A.Holds ψ M ↔ A.Holds φ (restrict M hne hc))
    (E : Finset (RelSymbol (GraphSymbol (Marked L)))) (F : Finset (RelSymbol (GraphSymbol L)))
    (d : ℕ) {M N : Model L} (hm : A.Holds φ M) (hn : ¬ A.Holds φ N) :
    Split ψ E (NativeWitness.model M N F d) := by
  let C := NativeWitness.model M N F d
  refine ⟨⟨NativeWitness.nonempty_left,NativeWitness.nonempty_right,
    fun n f _ xs _ => NativeWitness.closed_left n f xs,
    fun n f _ xs _ => NativeWitness.closed_right n f xs⟩,?_,?_⟩
  · apply (relative (side C false) NativeWitness.nonempty_left
      (fun n f xs _ => NativeWitness.closed_left n f xs)).2
    exact (hi L φ M _ NativeWitness.leftIso).1 hm
  · intro hp
    apply hn
    apply (hi L φ N _ NativeWitness.rightIso).2
    exact (relative (side C true) NativeWitness.nonempty_right
      (fun n f xs _ => NativeWitness.closed_right n f xs)).1 hp

def Constraint (ψ : A.Sentence (Marked L)) (E : Finset (RelSymbol (GraphSymbol (Marked L))))
    (F : Finset (RelSymbol (GraphSymbol L))) : Option ℕ → Model (Code L) → Prop
  | none, M => Split ψ E M ∧ ∃ p, marked (read M) (.level (some 0)) p
  | some k, M => StepAt (read M) F k (k+1 : ℕ)

theorem encoding_theory (hi : A.IsoInvariant) (he : A.ExpansionInvariant) (hb : A.BoolClosed)
    (hf : A.FO_LE) {φ : A.Sentence L} {ψ : A.Sentence (Marked L)}
    (relative : ∀ M hne hc, A.Holds ψ M ↔ A.Holds φ (restrict M hne hc))
    (nd : ¬ ∃ θ : L.Sentence, ∀ M, A.Holds φ M ↔ Sentence.Realize M.Carrier θ)
    (E : Finset (RelSymbol (GraphSymbol (Marked L)))) (F : Finset (RelSymbol (GraphSymbol L))) :
    ∃ f : Option ℕ → A.Sentence (Code L),
      (∀ i M, A.Holds (f i) M ↔ Constraint ψ E F i M) ∧
      (∀ K : Finset (Option ℕ), ∃ M, ∀ i ∈ K, A.Holds (f i) M) := by
  have describes (i : Option ℕ) : A.Describes (Constraint ψ E F i) := by
    cases i with
    | none => exact (split_describes he hb hf ψ E).and (level_describes hf (some 0)) hb
    | some n => exact step_describes hf F n (n+1 : ℕ)
  choose f h using describes
  refine ⟨f,h,fun K => ?_⟩
  let height : Option ℕ → ℕ := Option.elim' 0 Nat.succ
  let d := K.sup height
  obtain ⟨M,N,eq,yes,no⟩ := rank_counterexamples φ nd F d
  refine ⟨NativeWitness.model M N F d,fun i hiK => (h i _).2 ?_⟩
  cases i with
  | none => exact ⟨split_of_counterexamples hi relative E F d yes no,NativeWitness.start eq⟩
  | some n => exact NativeWitness.step (show n+1 ≤ d from Finset.le_sup (f := height) hiK)

theorem active_model (hi : A.IsoInvariant) (he : A.ExpansionInvariant) (hb : A.BoolClosed)
    (hf : A.FO_LE) (hc : A.CountableCompactness)
    {φ : A.Sentence L} {ψ : A.Sentence (Marked L)}
    (relative : ∀ M hne hc, A.Holds ψ M ↔ A.Holds φ (restrict M hne hc))
    (nd : ¬ ∃ θ : L.Sentence, ∀ M, A.Holds φ M ↔ Sentence.Realize M.Carrier θ)
    (E : Finset (RelSymbol (GraphSymbol (Marked L)))) (F : Finset (RelSymbol (GraphSymbol L))) :
    ∃ M, Split ψ E M ∧ (∃ p, marked (read M) (.level none) p) ∧ StepAt (read M) F none none := by
  obtain ⟨f,hf',finiteSat⟩ := encoding_theory hi he hb hf relative nd E F
  obtain ⟨M,hM⟩ := hc.family f finiteSat
  obtain ⟨hSplit,p,hp⟩ := (hf' none M).1 (hM none)
  have splitActive : Split ψ E (activate M) := by
    unfold Split SideConditions at *
    obtain ⟨⟨a,b,c,d⟩,yes,no⟩ := hSplit
    refine ⟨⟨a,b,?_,?_⟩,?_,?_⟩ <;> rwa [side_activate]
  refine ⟨activate M,splitActive,?_,?_⟩
  · rw [read_activate]
    exact ⟨p,0,hp⟩
  · rw [read_activate]
    exact activate_step (fun k => (hf' (some k) M).1 (hM (some k)))

theorem repairedSide_holds_iff {φ : A.Sentence L} {ψ : A.Sentence (Marked L)}
    (relative : ∀ V hne hc, A.Holds ψ V ↔ A.Holds φ (restrict V hne hc))
    {E₀ E : Finset (RelSymbol (GraphSymbol (Marked L)))} (hE₀ : Supports ψ E₀) (sub : E₀ ⊆ E)
    (M : Model (Marked L)) (hne : Nonempty (domain M)) (c : KeepsClosed M E) :
    A.Holds ψ M ↔ A.Holds φ (repairedSide M hne E c) := by
  apply Iff.trans _ (relative (repair M hne E) hne (repair_closed _ hne E c))
  apply hE₀
  intro r hr
  exact repair_agree _ hne E r (sub hr)

/-- An active back-and-forth system cannot separate two native reducts on a
finitely supported, relativized abstract sentence. Only sentence-level LS is used. -/
theorem active_split_impossible (hi : A.IsoInvariant) (he : A.ExpansionInvariant)
    (hb : A.BoolClosed) (hf : A.FO_LE) (ls : A.CountableModelProperty)
    {φ : A.Sentence L} {ψ : A.Sentence (Marked L)}
    (relative : ∀ V hne hc, A.Holds ψ V ↔ A.Holds φ (restrict V hne hc))
    {E₀ E : Finset (RelSymbol (GraphSymbol (Marked L)))} {F : Finset (RelSymbol (GraphSymbol L))}
    (hF : Supports φ F) (hE₀ : Supports ψ E₀) (sub : E₀ ⊆ E)
    (includes : ∀ r ∈ F, markSymbol r ∈ E) {M : Model (Code L)}
    (hs : Split ψ E M) (ini : ∃ p, marked (read M) (.level none) p)
    (stepM : StepAt (read M) F none none) : False := by
  obtain ⟨θ,hθ⟩ := (split_describes he hb hf ψ E).and
    ((level_describes hf none).and (step_describes hf F none none) hb) hb
  obtain ⟨N,count,hN⟩ := ls _ θ ⟨M,(hθ _).2 ⟨hs,ini,stepM⟩⟩
  obtain ⟨⟨⟨h₀,h₁,c₀,c₁⟩,yes,no⟩,ini,stepN⟩ := (hθ N).1 hN
  let _ : Countable (read N).Carrier := count
  obtain ⟨e⟩ := active_iso h₀ h₁ ini stepN
  obtain ⟨l⟩ := graph_side_iso N false h₀ E c₀ F includes
  obtain ⟨r⟩ := graph_side_iso N true h₁ E c₁ F includes
  have transfer (s : Bool) := repairedSide_holds_iff relative hE₀ sub (side N s)
  exact no ((transfer true h₁ c₁).2 ((holds_of_support_iso hi hF _ _ (r.symm.comp (e.comp l))).1
    ((transfer false h₀ c₀).1 yes)))

/-- Native A version. Semantic finite occurrence is available in every vocabulary,
including the expansion by the single relativizing predicate. -/
theorem lindstrom_of_countable_compactness (hi : A.IsoInvariant) (he : A.ExpansionInvariant)
    (hr : Relativization A) (hb : A.BoolClosed) (hf : A.FO_LE) (hs : FiniteOccurrence A)
    (hc : A.CountableCompactness) (ls : A.CountableModelProperty) : A.LE_FO := by
  classical
  intro L φ
  by_contra nd
  obtain ⟨F,hF⟩ := hs L φ
  obtain ⟨ψ,relative⟩ := hr L φ
  obtain ⟨E₀,hE₀⟩ := hs (Marked L) ψ
  let E := E₀ ∪ F.image markSymbol
  have includes : ∀ r ∈ F, markSymbol r ∈ E :=
    fun r hr => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr)
  obtain ⟨M,splitActive,active,stepActive⟩ := active_model hi he hb hf hc relative nd E F
  exact active_split_impossible hi he hb hf ls relative hF hE₀
    (fun _ hr => Finset.mem_union_left _ hr) includes splitActive active stepActive

/-- Native B version for all Mathlib languages, including constants and functions. -/
theorem lindstrom_first_theorem (hi : A.IsoInvariant) (he : A.ExpansionInvariant)
    (hr : Relativization A) (hb : A.BoolClosed) (hf : A.FO_LE) (hc : A.Compactness)
    (ls : A.CountableModelProperty) : A.LE_FO :=
  lindstrom_of_countable_compactness hi he hr hb hf (finiteOccurrence_of_compact hc he hb hf)
    hc.countable ls

universe u v w s
theorem lindstrom_sentence {A : Logic.{u,v,w,s}} (hi : A.IsoInvariant) (he : A.ExpansionInvariant)
    (hr : Relativization A) (hb : A.BoolClosed) (hf : A.FO_LE) (hc : A.Compactness)
    (ls : A.CountableModelProperty) (L : Language.{u,v}) (φ : A.Sentence L) :
    ∃ ψ : L.Sentence, ∀ (M : Type w) [Nonempty M] [L.Structure M],
      A.Holds φ (Model.pack L M) ↔ Sentence.Realize M ψ := by
  obtain ⟨ψ,hψ⟩ := lindstrom_first_theorem hi he hr hb hf hc ls L φ
  exact ⟨ψ,fun M _ _ => hψ (Model.pack L M)⟩

end Lindstrom.Native
