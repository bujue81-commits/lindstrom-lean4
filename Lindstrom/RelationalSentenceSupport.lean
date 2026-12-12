module
public import Lindstrom.FiniteReduct

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom.RelationalSentenceSupport
variable {R S : Vocabulary} {α : Type*}

/-- The relation symbols occurring syntactically in a relational formula. -/
noncomputable def symbols : {n : ℕ} → (lang R).BoundedFormula α n → Finset (RelSymbol R)
  | _, .falsum | _, .equal _ _ => ∅
  | _, .rel r _ => {⟨_,r⟩}
  | _, .imp p q => by
    classical
    exact symbols p ∪ symbols q
  | _, .all p => symbols p

def transferTerm : (lang R).Term α → (lang S).Term α
  | .var i => .var i
  | .func f _ => nomatch f

def restrict (F : Finset (RelSymbol R)) :
    {n : ℕ} → (p : (lang R).BoundedFormula α n) → symbols p ⊆ F →
      (lang (Subvocab F)).BoundedFormula α n
  | _, .falsum, _ => .falsum
  | _, .equal x y, _ => .equal (transferTerm x) (transferTerm y)
  | _, .rel r args, h => .rel ⟨r,h (Finset.mem_singleton_self _)⟩ (fun i => transferTerm (args i))
  | _, .imp p q, h => by
    classical
    exact .imp (restrict F p (fun _ hi => h (Finset.mem_union_left _ hi)))
      (restrict F q (fun _ hi => h (Finset.mem_union_right _ hi)))
  | _, .all p, h => .all (restrict F p h)

theorem realize_transferTerm {M : Type*} [(lang R).Structure M] [(lang S).Structure M]
    (p : (lang R).Term α) (v : α → M) :
    (transferTerm (S := S) p).realize v = p.realize v := by
  cases p with
  | var => rfl
  | func f _ => exact nomatch f

theorem realize_restrict (F : Finset (RelSymbol R)) (W : World R)
    {n : ℕ} (p : (lang R).BoundedFormula α n) (h : symbols p ⊆ F)
    (v : α → W.Carrier) (xs : Fin n → W.Carrier) :
    p.Realize v xs ↔ (restrict F p h).Realize (M := (W.reduct (includeRel F)).Carrier) v xs := by
  let _ : (lang (Subvocab F)).Structure W.Carrier := (W.reduct (includeRel F)).structureOn
  induction p with
  | falsum => rfl
  | equal x y =>
    simp only [restrict, BoundedFormula.Realize]
    exact iff_of_eq (congrArg₂ Eq
      (realize_transferTerm (S := Subvocab F) x (Sum.elim v xs)).symm
      (realize_transferTerm (S := Subvocab F) y (Sum.elim v xs)).symm)
  | rel r args =>
    simp only [restrict, BoundedFormula.Realize]
    exact iff_of_eq (congrArg (W.rel r) (funext fun i =>
      (realize_transferTerm (S := Subvocab F) (args i) (Sum.elim v xs)).symm))
  | imp p q ihp ihq =>
    simp only [restrict, BoundedFormula.realize_imp]
    exact imp_congr (ihp _ xs) (ihq _ xs)
  | all p ih =>
    simp only [restrict, BoundedFormula.realize_all]
    exact forall_congr' fun x => ih h (Fin.snoc xs x)

/-- A Mathlib sentence can be expressed directly in its finite reduct.
The translation requires no comparison of the symbol and carrier universes. -/
theorem sentence_on_reduct (φ : (lang R).Sentence) :
    ∃ (F : Finset (RelSymbol R)) (ψ : (lang (Subvocab F)).Sentence),
      ∀ W : World R, Sentence.Realize W.Carrier φ ↔ Sentence.Realize (W.reduct (includeRel F)).Carrier ψ :=
  ⟨symbols φ,restrict (symbols φ) φ (fun _ h => h),
    fun W => realize_restrict (symbols φ) W φ (fun _ h => h) default default⟩

end Lindstrom.RelationalSentenceSupport
