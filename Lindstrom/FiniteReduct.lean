module
public import Lindstrom.FirstOrderInstance
public import Lindstrom.CharacteristicFormula

@[expose] public section
open FirstOrder FirstOrder.Language
namespace Lindstrom

variable {R : Vocabulary}
def Subvocab (F : Finset (RelSymbol R)) : Vocabulary :=
  fun n => {r : R n // (⟨n,r⟩ : RelSymbol R) ∈ F}

def includeRel (F : Finset (RelSymbol R)) (n : ℕ) (r : Subvocab F n) : R n := r.val

instance (F : Finset (RelSymbol R)) : Finite (Symbol (lang (Subvocab F))) := by
  let embed : Symbol (lang (Subvocab F)) → F := fun ⟨n,r⟩ => ⟨⟨n,r.val⟩,r.property⟩
  apply Finite.of_injective embed
  rintro ⟨n,r,hr⟩ ⟨m,s,hs⟩ h
  have he := congrArg Subtype.val h
  change (⟨n,r⟩ : RelSymbol R) = ⟨m,s⟩ at he
  cases he
  rfl

def reductProfile (F : Finset (RelSymbol R)) (n : ℕ) (W : World R) :=
  profile (L := lang (Subvocab F)) n (Fin.elim0 : Fin 0 → (W.reduct (includeRel F)).Carrier)

/-- Abstract sentences stay in the original vocabulary throughout the argument. -/
theorem rank_counterexamples {A : AbstractLogic} (φ : A.Sentence R)
    (notFO : ¬ ∃ ψ : (lang R).Sentence, ∀ W, A.Holds φ W ↔ Sentence.Realize W.Carrier ψ)
    (F : Finset (RelSymbol R)) (n : ℕ) :
    ∃ V W, reductProfile F n V = reductProfile F n W ∧ A.Holds φ V ∧ ¬ A.Holds φ W := by
  classical
  by_contra! h
  apply notFO
  let carrier (W : World R) := (W.reduct (includeRel F)).Carrier
  let _ (W : World R) : (lang (Subvocab F)).Structure (carrier W) :=
    (W.reduct (includeRel F)).structureOn
  obtain ⟨ψ,hψ⟩ := sentence_of_profile_invariant (L := lang (Subvocab F)) carrier
    (A.Holds φ) n (fun V W eq hv => h V W eq hv)
  exact ⟨(relHom (includeRel F)).onSentence ψ, fun W =>
    (hψ W).trans (realize_reduct (includeRel F) ψ W).symm⟩

theorem holds_of_support_iso {A : AbstractLogic} (hi : A.IsoInvariant)
    {φ : A.Sentence R} {F : Finset (RelSymbol R)} (hf : Supports A φ F)
    (V W : World R) (e : (V.reduct (includeRel F)).Carrier ≃[lang (Subvocab F)]
      (W.reduct (includeRel F)).Carrier) : A.Holds φ V ↔ A.Holds φ W := by
  let U : World R := ⟨W.Carrier,W.inhabited,fun {_} r xs => V.rel r (e.symm ∘ xs)⟩
  let iso : V.Carrier ≃[lang R] U.Carrier :=
    { e.toEquiv with
      map_fun' := fun f => nomatch f
      map_rel' := fun r xs => by
        change V.rel r (fun i => e.symm (e (xs i))) ↔ V.rel r xs
        exact iff_of_eq (congrArg (V.rel r) (funext fun i => e.toEquiv.left_inv (xs i))) }
  apply (hi R φ V U iso).trans
  apply hf W.Carrier W.inhabited U.rel W.rel
  rintro ⟨n,r⟩ hr xs
  exact (StrongHomClass.map_rel e.symm (⟨r,hr⟩ : Subvocab F n) xs)

end Lindstrom
