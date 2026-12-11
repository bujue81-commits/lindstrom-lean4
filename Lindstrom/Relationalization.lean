module
public import Lindstrom.Main

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom
universe u v w s
/-- Argument zero of a graph relation is the value, as in Mathlib's Formula.graph. -/
inductive GraphSymbol (L : Language.{u,v}) : ℕ → Type (max u v)
  | relation {n} (r : L.Relations n) : GraphSymbol L n
  | graph {n} (f : L.Functions n) : GraphSymbol L (n+1)

abbrev graphWorld (L : Language) (M : Type*) [Nonempty M] [L.Structure M] : World (GraphSymbol L) where
  Carrier := M
  inhabited := inferInstance
  rel := fun {_} r xs => match r with
    | .relation r => Structure.RelMap r xs
    | .graph f => xs 0 = Structure.funMap f (fun i => xs i.succ)

namespace GraphSymbol
scoped instance structureOnGraph (L : Language) (M : Type*) [Nonempty M] [L.Structure M] :
    (lang (GraphSymbol L)).Structure M := (graphWorld L M).structureOn
variable {L : Language} {α : Type*}

def varTerm : (lang (GraphSymbol L)).Term α → L.Term α
  | .var x => .var x
  | .func f _ => nomatch f

private theorem realize_varTerm {M : Type*} [Nonempty M] [L.Structure M]
    (t : (lang (GraphSymbol L)).Term α) (v : α → M) :
    (varTerm t).realize v = t.realize (M := (graphWorld L M).Carrier) v := by
  cases t with
  | var => rfl
  | func f _ => exact nomatch f

def decode : {k : ℕ} → (lang (GraphSymbol L)).BoundedFormula α k → L.BoundedFormula α k
  | _, .falsum => .falsum
  | _, .equal a b => .equal (varTerm a) (varTerm b)
  | _, .rel (.relation r) ts => .rel r (fun i => varTerm (ts i))
  | _, .rel (.graph f) ts => .equal (varTerm (ts 0)) (.func f (fun i => varTerm (ts i.succ)))
  | _, .imp φ ψ => .imp (decode φ) (decode ψ)
  | _, .all φ => .all (decode φ)

theorem realize_decode {M : Type*} [Nonempty M] [L.Structure M] {k : ℕ}
    (φ : (lang (GraphSymbol L)).BoundedFormula α k) (v : α → M) (xs : Fin k → M) :
    (decode φ).Realize v xs ↔ φ.Realize (M := (graphWorld L M).Carrier) v xs := by
  induction φ with
  | falsum => rfl
  | equal => simp only [decode,BoundedFormula.Realize,realize_varTerm]
  | rel r ts =>
    cases r <;> simp only [decode,BoundedFormula.Realize,realize_varTerm,Term.realize] <;> rfl
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ _) (ih₂ _)
  | all _ ih => exact forall_congr' fun a => ih (Fin.snoc xs a)

theorem sentence_decode (L : Language) (φ : (lang (GraphSymbol L)).Sentence)
    (M : Type*) [Nonempty M] [L.Structure M] :
    Sentence.Realize M (decode φ) ↔ Sentence.Realize (graphWorld L M).Carrier φ :=
  realize_decode φ _ _

/-- Translate back to the original language, including when the graph is unary (a constant). -/
theorem lindstrom_on_graphs {L : Language.{u,v}} {A : AbstractLogic.{max u v,w,s}}
    (hi : A.IsoInvariant) (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.FO_LE) (hc : A.Compactness) (ls : A.CountableModelProperty)
    (φ : A.Sentence (GraphSymbol L)) :
    ∃ ψ : L.Sentence, ∀ (M : Type w) [Nonempty M] [L.Structure M],
      A.Holds φ (graphWorld L M) ↔ Sentence.Realize M ψ := by
  obtain ⟨θ,hθ⟩ := lindstrom_first_theorem hi he hr hb hf hc ls _ φ
  exact ⟨decode θ,fun M _ _ => (hθ (graphWorld L M)).trans (sentence_decode L θ M).symm⟩

end GraphSymbol
end Lindstrom
