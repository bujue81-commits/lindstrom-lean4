module
public import Lindstrom.FirstOrderInstance

@[expose] public section
open FirstOrder FirstOrder.Language
namespace Lindstrom

variable {R : Vocabulary} {α : Type*}

def domainOf (W : World R) (p : R 1) : (lang R).Substructure W.Carrier :=
  ⟨{x | W.rel p (fun _ => x)}, fun f => nomatch f⟩

def Relativization (A : AbstractLogic) := ∀ R (p : R 1) (φ : A.Sentence R),
  ∃ ψ : A.Sentence R, ∀ (W : World R) (_hne : Nonempty (domainOf W p)),
    A.Holds ψ W ↔ A.Holds φ (World.pack R (domainOf W p))

def guard (p : R 1) : {k : ℕ} → (lang R).BoundedFormula α k → (lang R).BoundedFormula α k
  | _, .falsum => .falsum
  | _, .equal a b => .equal a b
  | _, .rel r ts => .rel r ts
  | _, .imp φ ψ => .imp (guard p φ) (guard p ψ)
  | k, .all φ => .all (.imp (.rel p (fun _ => .var (.inr (Fin.last k)))) (guard p φ))

theorem realize_guard (W : World R) (p : R 1) {k : ℕ} (φ : (lang R).BoundedFormula α k)
    (v : α → domainOf W p) (xs : Fin k → domainOf W p) :
    (guard p φ).Realize (Subtype.val ∘ v) (Subtype.val ∘ xs) ↔ φ.Realize v xs := by
  let e := (domainOf W p).subtype
  change (guard p φ).Realize (e ∘ v) (e ∘ xs) ↔ _
  induction φ with
  | falsum => rfl
  | equal =>
    simp only [guard, BoundedFormula.Realize, ← Sum.comp_elim, HomClass.realize_term,
      EmbeddingLike.apply_eq_iff_eq e]
  | rel =>
    simp only [guard, BoundedFormula.Realize, ← Sum.comp_elim, HomClass.realize_term]
    exact StrongHomClass.map_rel e _ _
  | imp _ _ ih₁ ih₂ => simp only [guard, BoundedFormula.realize_imp, ih₁, ih₂]
  | all θ ih =>
    simp only [guard, BoundedFormula.realize_all, BoundedFormula.realize_imp]
    constructor
    · intro h a
      apply (ih (Fin.snoc xs a)).1
      rw [Fin.comp_snoc]
      apply h
      simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr, Fin.snoc_last]
      exact a.property
    · intro h a ha
      have hp : W.rel p (fun _ => a) := by
        simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr, Fin.snoc_last] at ha
        exact ha
      have hv := (ih (Fin.snoc xs ⟨a,hp⟩)).2 (h ⟨a,hp⟩)
      rwa [Fin.comp_snoc] at hv

theorem fo_relativization : Relativization FirstOrderLogic := by
  intro R p φ
  refine ⟨guard p φ, fun W hne => ?_⟩
  apply Iff.trans _ (World.realize_pack R (domainOf W p) φ).symm
  have h := realize_guard W p φ (default : Empty → domainOf W p) (default : Fin 0 → domainOf W p)
  rwa [Subsingleton.elim (Subtype.val ∘ (default : Empty → domainOf W p)) default,
    Subsingleton.elim (Subtype.val ∘ (default : Fin 0 → domainOf W p)) default] at h

end Lindstrom
