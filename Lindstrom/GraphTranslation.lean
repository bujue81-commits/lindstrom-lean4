module
public import Lindstrom.Relationalization

@[expose] public section
open FirstOrder FirstOrder.Language
namespace Lindstrom.GraphSymbol
universe t
variable {L : Language} {α : Type*} {β : Type t}
local notation "G" => lang (GraphSymbol L)

/-- Introduce a witness for the value of every immediate subterm. -/
noncomputable def value : (t : L.Term α) → {β : Type t} → (α → β) → β → (lang (GraphSymbol L)).Formula β
  | .var x, _, σ, z => (Term.var z).equal (.var (σ x))
  | .func (l := n) f ts, _, σ, z =>
    ((Formula.iInf fun i => value (ts i) (Sum.inl ∘ σ) (Sum.inr i)) ⊓
      Relations.formula (L := G) (.graph f)
        (Fin.cases (.var (.inl z)) (fun i => .var (.inr i)))).iExs (Fin n)

theorem realize_value {M : Type*} [Nonempty M] [L.Structure M] (t : L.Term α)
    (σ : α → β) (z : β) (v : β → M) :
    (value t σ z).Realize (M := M) v ↔ v z = t.realize (v ∘ σ) := by

  induction t generalizing β with
  | var => exact Formula.realize_equal
  | func f ts ih =>
    simp only [value, Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf, ih,
      Formula.realize_rel]
    change (∃ args, (∀ i, args i = (ts i).realize (v ∘ σ)) ∧
      v z = Structure.funMap f args) ↔ _
    constructor
    · rintro ⟨args,eq,h⟩
      rw [funext eq] at h
      exact h
    · intro h
      exact ⟨_,fun _ => rfl,h⟩

def underBinder {k} (σ : α ⊕ Fin k → β) : α ⊕ Fin (k+1) → β ⊕ Unit :=
  Sum.elim (fun a => .inl (σ (.inl a)))
    (Fin.lastCases (.inr ()) (fun i => .inl (σ (.inr i))))

noncomputable def encode : {k : ℕ} → L.BoundedFormula α k →
    {β : Type t} → (α ⊕ Fin k → β) → (lang (GraphSymbol L)).Formula β
  | _, .falsum, _, _ => ⊥
  | _, .equal t s, _, σ =>
    ((value t (Sum.inl ∘ σ) (.inr ())) ⊓ (value s (Sum.inl ∘ σ) (.inr ()))).iExs Unit
  | _, .rel (l := n) r ts, _, σ =>
    ((Formula.iInf (fun i => value (ts i) (Sum.inl ∘ σ) (.inr i))) ⊓
      Relations.formula (L := G) (.relation r) (fun i => .var (.inr i))).iExs (Fin n)
  | _, .imp p q, _, σ => (encode p σ).imp (encode q σ)
  | _, .all p, _, σ => (encode p (underBinder σ)).iAlls Unit

theorem realize_encode {M : Type*} [Nonempty M] [L.Structure M] {k}
    (φ : L.BoundedFormula α k) (σ : α ⊕ Fin k → β) (v : β → M) :
    (encode φ σ).Realize (M := M) v ↔
      φ.Realize (fun a => v (σ (.inl a))) (fun i => v (σ (.inr i))) := by
  have env {k : ℕ} {β : Type t} (σ : α ⊕ Fin k → β) (v : β → M) :
      Sum.elim (fun a => v (σ (.inl a))) (fun i => v (σ (.inr i))) = v ∘ σ := by
    funext x
    cases x <;> rfl

  induction φ generalizing β with
  | falsum => rfl
  | equal t s =>
    simp only [encode, Formula.realize_iExs, Formula.realize_inf, realize_value,
      BoundedFormula.Realize,env]
    exact ⟨fun ⟨_,ht,hs⟩ => ht.symm.trans hs,fun h => ⟨fun _ => _,rfl,h⟩⟩
  | rel r ts =>
    simp only [encode, Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf,
      realize_value, Formula.realize_rel, BoundedFormula.Realize,env]
    constructor
    · rintro ⟨args,eq,h⟩
      change ∀ i, args i = (ts i).realize (v ∘ σ) at eq
      rw [funext eq] at h
      exact h
    · intro h
      exact ⟨_,fun _ => rfl,h⟩
  | imp p q hp hq => exact imp_congr (hp σ v) (hq σ v)
  | all p ih =>
    simp only [encode, Formula.realize_iAlls, ih, BoundedFormula.realize_all]
    have args (f : Unit → M) :
        (fun i => Sum.elim v f (underBinder σ (.inr i))) =
        Fin.snoc (fun i => v (σ (.inr i))) (f ()) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [underBinder]
    simp only [args]
    exact ⟨fun h a => h (fun _ => a),fun h f => h (f ())⟩

noncomputable def encodeSentence (φ : L.Sentence) : (lang (GraphSymbol L)).Sentence :=
  encode φ (Sum.elim id Fin.elim0)

theorem sentence_encode (φ : L.Sentence) (M : Type*) [Nonempty M] [L.Structure M] :
    Sentence.Realize (graphWorld L M).Carrier (encodeSentence φ) ↔ Sentence.Realize M φ := by
  apply (realize_encode φ (Sum.elim id Fin.elim0) (default : Empty → M)).trans
  unfold Sentence.Realize Formula.Realize
  rw [Subsingleton.elim (fun i : Fin 0 => (default : Empty → M) (Sum.elim id Fin.elim0 (.inr i))) default]
  rfl

/-- Original-language FO is contained in the graph interpretation of the abstract logic. -/
theorem contains_on_graphs {L : Language.{u,v}} {A : AbstractLogic.{max u v,w,s}} (hf : A.FO_LE)
    (ψ : L.Sentence) : ∃ φ : A.Sentence (GraphSymbol L), ∀ (M : Type w) [Nonempty M] [L.Structure M],
    A.Holds φ (graphWorld L M) ↔ Sentence.Realize M ψ := by
  obtain ⟨φ,hφ⟩ := hf _ (encodeSentence ψ)
  exact ⟨φ,fun M _ _ => (hφ (graphWorld L M)).trans (sentence_encode ψ M)⟩

end Lindstrom.GraphSymbol
