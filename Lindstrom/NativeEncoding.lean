module
public import Lindstrom.NativeRelativization

@[expose] public section
open FirstOrder FirstOrder.Language
namespace Lindstrom.Native
open Lindstrom.Encoding

inductive Tag : ℕ → Type
  | domain (side : Bool) : Tag 1
  | level (i : Option ℕ) : Tag 1
  | graph : Tag 3

abbrev Code (L : Language) := (L.sum L).sum (lang Tag)

variable {L : Language}

def nativeCopy (s : Bool) : L →ᴸ Code L :=
  LHom.sumInl.comp (if s then LHom.sumInr else LHom.sumInl)

def sideMap (s : Bool) : Marked L →ᴸ Code L where
  onFunction := fun {_n} x => match x with
    | .inl f => (nativeCopy s).onFunction f
    | .inr f => nomatch f
  onRelation := fun {n} x => match x with
    | .inl r => (nativeCopy s).onRelation r
    | .inr .domain => .inr (.domain s)

theorem sideMap_injective (s : Bool) : (sideMap (L := L) s).Injective := by
  constructor
  · intro n f g h
    cases f with
    | inr e => exact nomatch e
    | inl f =>
      cases g with
      | inr e => exact nomatch e
      | inl g =>
        cases s
        · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj h))
        · exact congrArg Sum.inl (Sum.inr.inj (Sum.inl.inj h))
  · intro n r t h
    cases r with
    | inl r =>
      cases t with
      | inl t =>
        cases s <;> cases h <;> rfl
      | inr x =>
        cases x
        cases s <;> cases h
    | inr x =>
      cases x
      cases t with
      | inl t => cases s <;> cases h
      | inr y => cases y; rfl

def project (n : ℕ) : Aux (GraphSymbol L) n → GraphSymbol (Code L) n
  | .copy s (.relation r) => .relation ((nativeCopy s).onRelation r)
  | .copy s (.graph f) => .graph ((nativeCopy s).onFunction f)
  | .domain s => .relation (.inr (.domain s))
  | .level i => .relation (.inr (.level i))
  | .graph => .relation (.inr .graph)

def read (M : Model (Code L)) : World (Aux (GraphSymbol L)) := (graphOf M).reduct project

theorem read_clause {A : Logic} (hf : A.FO_LE) (p : Clause (Aux (GraphSymbol L)) Empty) :
    A.Describes (fun (M : Model (Code L)) => p.eval (read M) default) := by
  let θ := (relHom project).onSentence p.formula
  obtain ⟨ψ,hψ⟩ := hf _ (GraphSymbol.decode θ)
  exact ⟨ψ,fun M => (hψ M).trans ((GraphSymbol.sentence_decode _ θ M.Carrier).trans
    ((realize_reduct project p.formula (graphOf M)).trans (p.sentence_correct (read M))))⟩

def side (M : Model (Code L)) (s : Bool) := M.reduct (sideMap s)

theorem copy_rel (M : Model (Code L)) (s : Bool) (r : GraphSymbol L n) (xs : Fin n → M.Carrier) :
    (read M).rel (.copy s r) xs ↔ (graphOf (side M s)).rel (markGraph r) xs := by
  cases r <;> rfl

noncomputable def closureFormula {n} (f : L.Functions n) : (Marked L).Sentence :=
  let args : Fin n → (Marked L).Term (Empty ⊕ Fin n) := fun i => .var (.inr i)
  ((BoundedFormula.iInf (fun i : Fin n => .rel domainRel (fun _ => args i))).imp
    (.rel domainRel (fun _ => .func (.inl f) args))).alls

noncomputable def closureClause : GraphSymbol (Marked L) n → (Marked L).Sentence
  | .relation _ => ⊤
  | .graph (.inl f) => closureFormula f
  | .graph (.inr f) => nomatch f

noncomputable def closedSentence (F : Finset (RelSymbol (GraphSymbol (Marked L)))) :
    (Marked L).Sentence := Formula.iInf (fun r : F => closureClause r.val.2)

theorem eval_closed (M : Model (Marked L)) (F : Finset (RelSymbol (GraphSymbol (Marked L)))) :
    Sentence.Realize M.Carrier (closedSentence F) ↔ KeepsClosed M F := by
  unfold closedSentence Sentence.Realize
  rw [Formula.realize_iInf]
  constructor
  · intro H n f hf
    have h := H ⟨⟨n+1,.graph (.inl f)⟩,hf⟩
    unfold closureClause closureFormula at h
    rw [BoundedFormula.realize_alls] at h
    simpa only [BoundedFormula.realize_imp,BoundedFormula.realize_iInf,BoundedFormula.Realize,
      Term.realize,Sum.elim_inr,domain,Set.mem_ofPred_eq] using h
  · intro H r
    obtain ⟨⟨n,r⟩,hr⟩ := r
    cases r with
    | relation => exact Formula.realize_top.2 trivial
    | graph f =>
      cases f with
      | inr f => exact nomatch f
      | inl f =>
        unfold closureClause closureFormula
        rw [BoundedFormula.realize_alls]
        simpa only [BoundedFormula.realize_imp,BoundedFormula.realize_iInf,BoundedFormula.Realize,
      Term.realize,Sum.elim_inr,domain,Set.mem_ofPred_eq] using H _ f hr

theorem closure_describes {A : Logic} (hf : A.FO_LE) (s : Bool)
    (F : Finset (RelSymbol (GraphSymbol (Marked L)))) :
    A.Describes (fun (M : Model (Code L)) => KeepsClosed (side M s) F) := by
  obtain ⟨p,hp⟩ := hf _ ((sideMap s).onSentence (closedSentence F))
  exact ⟨p,fun M => (hp M).trans ((M.realize_reduct (sideMap s) _).trans (eval_closed (side M s) F))⟩

/-- Replace the active-code predicate in a native auxiliary model. -/
def markActive (M : Model (Code L)) (P : M.Carrier → Prop) : Model (Code L) where
  Carrier := M.Carrier
  nonempty := M.nonempty
  structureOn := {
    funMap := M.structureOn.funMap
    RelMap := fun {_} r xs => match r with
      | .inr (.level none) => P (xs 0)
      | .inr (.level (some k)) => M.structureOn.RelMap (.inr (.level (some k))) xs
      | .inr (.domain s) => M.structureOn.RelMap (.inr (.domain s)) xs
      | .inr .graph => M.structureOn.RelMap (.inr .graph) xs
      | .inl r => M.structureOn.RelMap (.inl r) xs }

theorem read_markActive (M : Model (Code L)) (P : M.Carrier → Prop) :
    read (markActive M P) = Encoding.markActive (read M) P := by
  have h : (fun n => @(read (markActive M P)).rel n) =
      (fun n => @(Encoding.markActive (read M) P).rel n) := by
    funext n r xs
    cases r with
    | copy s r => cases r <;> cases s <;> rfl
    | level j => cases j <;> rfl
    | domain s => rfl
    | graph => rfl
  exact congrArg (fun r => World.mk M.Carrier M.nonempty (fun {n} => r n)) h

theorem side_markActive (M : Model (Code L)) (P : M.Carrier → Prop) (s : Bool) :
    side (markActive M P) s = side M s := by
  have h : (fun n => @(side (markActive M P) s).structureOn.RelMap n) =
      (fun n => @(side M s).structureOn.RelMap n) := by
    funext n r xs
    cases r with
    | inl r => cases s <;> rfl
    | inr r => cases r; rfl
  exact congrArg (fun r => Model.mk M.Carrier M.nonempty
    { funMap := (side M s).structureOn.funMap, RelMap := fun {n} => r n }) h

def activate (M : Model (Code L)) : Model (Code L) :=
  markActive M (fun p => ∃ k : ℕ, marked (read M) (.level (some k)) p)

theorem read_activate (M : Model (Code L)) :
    read (activate M) = Encoding.activate (read M) :=
  read_markActive M _

theorem side_activate (M : Model (Code L)) (s : Bool) : side (activate M) s = side M s :=
  side_markActive M _ s

end Lindstrom.Native
