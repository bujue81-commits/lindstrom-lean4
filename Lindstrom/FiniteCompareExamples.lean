module
public import Lindstrom.FiniteCompare
public import Lindstrom.NativeRankZero
public meta import Lindstrom.FiniteCompare
public meta import Lindstrom.ExecutableAtoms
public meta import Lindstrom.TermDepth
public meta import Lindstrom.QuantifierRank
public meta import Mathlib.ModelTheory.Basic

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom.FiniteCompare.Examples

private def noFunctions (L : Language) (h : ∀ n, IsEmpty (L.Functions n)) :
    Enumeration (Σ n, L.Functions n) :=
  ⟨[],fun s => False.elim ((h s.1).false s.2)⟩

private def noRelations (L : Language) (h : ∀ n, IsEmpty (L.Relations n)) :
    Enumeration (Symbol L) :=
  ⟨[],fun s => False.elim ((h s.1).false s.2)⟩

private def emptySignature : Signature Language.empty :=
  ⟨noFunctions _ (fun _ => inferInstanceAs (IsEmpty Empty)),
    noRelations _ (fun _ => inferInstanceAs (IsEmpty Empty))⟩

private def chainSignature : Signature NativeRankZero.vocabulary := by
  refine ⟨⟨[⟨0,.base⟩,⟨1,.step⟩],?_⟩,
    noRelations _ (fun _ => inferInstanceAs (IsEmpty Empty))⟩
  rintro ⟨_,f⟩
  cases f <;> simp

private def chainTerm {k : ℕ} : NativeRankZero.vocabulary.Term (Empty ⊕ Fin k) → String
  | .var (.inl e) => nomatch e
  | .var (.inr i) => s!"x{i.val}"
  | .func .base _ => "c"
  | .func .step ts => "f(" ++ chainTerm (ts 0) ++ ")"

private def showChainFormula : {k : ℕ} → NativeRankZero.vocabulary.BoundedFormula Empty k → String
  | _, .falsum => "⊥"
  | _, .equal t s => chainTerm t ++ " = " ++ chainTerm s
  | _, .rel r _ => nomatch r
  | _, .imp p q => "(" ++ showChainFormula p ++ " → " ++ showChainFormula q ++ ")"
  | k, .all p => s!"∀ x{k}, " ++ showChainFormula p

private def compareChains (d n : ℕ) : Option NativeRankZero.vocabulary.Sentence :=
  let _ : NativeRankZero.vocabulary.Structure (Fin 2) := NativeRankZero.chain 1
  let _ : NativeRankZero.vocabulary.Structure (Fin 3) := NativeRankZero.chain 2
  compareSentence chainSignature (Enumeration.fin 2) (Enumeration.fin 3)
    (fun r _ => nomatch r) (fun r _ => nomatch r) d n

private def compareSets (m n rank : ℕ) : Option Language.empty.Sentence :=
  let _ : Language.empty.Structure (Fin m) := Language.emptyStructure
  let _ : Language.empty.Structure (Fin n) := Language.emptyStructure
  compareSentence emptySignature (Enumeration.fin m) (Enumeration.fin n)
    (fun r _ => nomatch r) (fun r _ => nomatch r) 0 rank

inductive Flag : ℕ → Type
  | on : Flag 0

abbrev flagLanguage : Language := ⟨fun _ => Empty, Flag⟩

private def flagSignature : Signature flagLanguage := by
  refine ⟨noFunctions _ (fun _ => inferInstanceAs (IsEmpty Empty)),⟨[⟨0,.on⟩],?_⟩⟩
  rintro ⟨_,r⟩
  cases r
  simp

private def compareFlags : Option flagLanguage.Sentence :=
  let _ : flagLanguage.Structure (Fin 1) := { RelMap := fun _ _ => True }
  let _ : flagLanguage.Structure (Fin 2) := { RelMap := fun _ _ => False }
  compareSentence flagSignature (Enumeration.fin 1) (Enumeration.fin 2)
    (fun _ _ => isTrue trivial) (fun _ _ => isFalse id) 0 0

#eval (compareChains 2 0).isNone
#eval (compareChains 3 0).map showChainFormula
#eval (compareSets 2 3 2).isNone
#eval (compareSets 2 3 3).map (fun φ => (quantifierRank φ,formulaTermDepth φ))
#eval (compareSets 0 1 1).map quantifierRank
#eval (compareSets 1 0 1).map quantifierRank
#eval compareFlags.map (fun φ => (quantifierRank φ,formulaTermDepth φ))

end Lindstrom.FiniteCompare.Examples


