module
public import Lindstrom.NativeLogic

@[expose] public section
open FirstOrder FirstOrder.Language
namespace Lindstrom.Native

variable {L : Language}

def agreeFO (r : RelSymbol (GraphSymbol L)) : (L.sum L).Sentence :=
  let ψ : L.BoundedFormula Empty r.1 :=
    GraphSymbol.decode (.rel r.2 (fun i => .var (.inr i)))
  (((LHom.sumInl : L →ᴸ L.sum L).onBoundedFormula ψ).iff
    ((LHom.sumInr : L →ᴸ L.sum L).onBoundedFormula ψ)).alls

theorem realize_agreeFO (M : Model (L.sum L)) (r : RelSymbol (GraphSymbol L)) :
    Sentence.Realize M.Carrier (agreeFO r) ↔
      ∀ xs, (@graphWorld L M.Carrier M.nonempty (M.reduct LHom.sumInl).structureOn).rel r.2 xs ↔
        (@graphWorld L M.Carrier M.nonempty (M.reduct LHom.sumInr).structureOn).rel r.2 xs := by
  unfold agreeFO Sentence.Realize
  rw [BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_iff]
  cases r with
  | mk k r => cases r <;> rfl

theorem finiteOccurrence_of_compact {A : Logic} (hc : A.Compactness)
    (he : A.ExpansionInvariant) (hb : A.BoolClosed) (hf : A.FO_LE) : FiniteOccurrence A := by
  classical
  intro L φ
  obtain ⟨l,hl⟩ := he LHom.sumInl LHom.sumInl_injective φ
  obtain ⟨r,hr⟩ := he (LHom.sumInr : L →ᴸ L.sum L) LHom.sumInr_injective φ
  obtain ⟨nr,hn⟩ := hb.1 _ r
  obtain ⟨bad,hd⟩ := hb.2 _ l nr
  choose eqv heq using fun i : RelSymbol (GraphSymbol L) => hf _ (agreeFO i)
  let f : Option (RelSymbol (GraphSymbol L)) → A.Sentence (L.sum L) := Option.elim' bad eqv
  have impossible : ¬ ∃ M, ∀ i, A.Holds (f i) M := by
    rintro ⟨M,hM⟩
    have agree (r : RelSymbol (GraphSymbol L)) := (realize_agreeFO M r).1 ((heq r M).1 (hM (some r)))
    have same : M.reduct LHom.sumInl = M.reduct LHom.sumInr := by
      have hf : (fun n => @(M.reduct LHom.sumInl).structureOn.funMap n) =
          (fun n => @(M.reduct LHom.sumInr).structureOn.funMap n) := by
        funext n f xs
        have h := (agree ⟨n+1,.graph f⟩ (Fin.cons ((M.reduct LHom.sumInl).structureOn.funMap f xs) xs))
        exact h.1 rfl
      have hr : (fun n => @(M.reduct LHom.sumInl).structureOn.RelMap n) =
          (fun n => @(M.reduct LHom.sumInr).structureOn.RelMap n) := by
        funext n r xs
        exact propext (agree ⟨n,.relation r⟩ xs)
      have sameStructure : (M.reduct LHom.sumInl).structureOn = (M.reduct LHom.sumInr).structureOn :=
        congrArg₂ (fun f r => Language.Structure.mk (fun {n} => f n) (fun {n} => r n)) hf hr
      exact congrArg (fun st => Model.mk M.Carrier M.nonempty st) sameStructure
    obtain ⟨yes,no⟩ := (hd M).1 (hM none)
    exact (hn M).1 no ((hr M).2 (same ▸ (hl M).1 yes : A.Holds φ (M.reduct LHom.sumInr)))
  have small : ∃ F : Finset (Option (RelSymbol (GraphSymbol L))),
      ¬ ∃ M, ∀ i ∈ F, A.Holds (f i) M := by
    by_contra! h
    exact impossible (hc.family f h)
  obtain ⟨F,hF⟩ := small
  let support := F.biUnion (fun i => i.elim ∅ (fun r => {r}))
  refine ⟨support, ?_⟩
  intro X hne a b hagree
  have forward (c d : L.Structure X) (agree : GraphAgree c d support)
      (yes : A.Holds φ ⟨X,hne,c⟩) : A.Holds φ ⟨X,hne,d⟩ := by
    by_contra no
    let M : Model (L.sum L) := ⟨X,hne,{
      funMap := fun {_} => Sum.elim c.funMap d.funMap
      RelMap := fun {_} => Sum.elim c.RelMap d.RelMap }⟩
    apply hF
    refine ⟨M, ?_⟩
    intro i hi
    cases i with
    | none => exact (hd M).2 ⟨(hl M).2 yes, (hn M).2 (fun h => no ((hr M).1 h))⟩
    | some p => exact (heq p M).2 ((realize_agreeFO M p).2
        (agree p (Finset.mem_biUnion.mpr ⟨some p,hi,Finset.mem_singleton_self p⟩)))
  exact ⟨forward a b hagree, forward b a (fun p hp xs => (hagree p hp xs).symm)⟩

def graphOf (M : Model L) : World (GraphSymbol L) :=
  @graphWorld L M.Carrier M.nonempty M.structureOn

theorem rank_counterexamples {A : Logic} (φ : A.Sentence L)
    (nd : ¬ ∃ ψ : L.Sentence, ∀ M, A.Holds φ M ↔ Sentence.Realize M.Carrier ψ)
    (F : Finset (RelSymbol (GraphSymbol L))) (n : ℕ) :
    ∃ M N, reductProfile F n (graphOf M) = reductProfile F n (graphOf N) ∧
      A.Holds φ M ∧ ¬ A.Holds φ N := by
  classical
  by_contra! h
  apply nd
  let carrier (M : Model L) := ((graphOf M).reduct (includeRel F)).Carrier
  let _ (M : Model L) : (lang (Subvocab F)).Structure (carrier M) :=
    ((graphOf M).reduct (includeRel F)).structureOn
  obtain ⟨ψ,hψ⟩ := sentence_of_profile_invariant (L := lang (Subvocab F)) carrier
    (A.Holds φ) n (fun M N eq hp => h M N eq hp)
  let θ := (relHom (includeRel F)).onSentence ψ
  exact ⟨GraphSymbol.decode θ, fun M => (hψ M).trans
    ((realize_reduct (includeRel F) ψ (graphOf M)).symm.trans
      (GraphSymbol.sentence_decode L θ M.Carrier).symm)⟩

theorem holds_of_support_iso {A : Logic} (hi : A.IsoInvariant)
    {φ : A.Sentence L} {F : Finset (RelSymbol (GraphSymbol L))} (hf : Supports φ F)
    (M N : Model L)
    (e : ((graphOf M).reduct (includeRel F)).Carrier ≃[lang (Subvocab F)]
      ((graphOf N).reduct (includeRel F)).Carrier) : A.Holds φ M ↔ A.Holds φ N := by
  let equiv : M.Carrier ≃ N.Carrier := e.toEquiv
  let U : Model L := ⟨N.Carrier,N.nonempty,equiv.inducedStructure⟩
  apply (hi L φ M U equiv.inducedStructureEquiv).trans
  apply hf N.Carrier N.nonempty U.structureOn N.structureOn
  rintro ⟨n,r⟩ hr xs
  cases r with
  | relation r => exact StrongHomClass.map_rel e.symm (⟨.relation r,hr⟩ : Subvocab F _) xs
  | graph f =>
    have h := StrongHomClass.map_rel e.symm (⟨.graph f,hr⟩ : Subvocab F _) xs
    change (e.symm (xs 0) = M.structureOn.funMap f (fun i => e.symm (xs i.succ))) ↔
      xs 0 = N.structureOn.funMap f (fun i => xs i.succ) at h
    let a := M.structureOn.funMap f (fun i => equiv.symm (xs i.succ))
    change (xs 0 = equiv a) ↔ xs 0 = N.structureOn.funMap f (fun i => xs i.succ)
    have ev : equiv.symm (xs 0) = a ↔ xs 0 = N.structureOn.funMap f (fun i => xs i.succ) := h
    exact (_root_.Equiv.symm_apply_eq equiv).symm.trans ev

end Lindstrom.Native
