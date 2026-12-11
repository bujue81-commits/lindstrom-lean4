module
public import Lindstrom.NativeSupport

@[expose] public section
open FirstOrder FirstOrder.Language
namespace Lindstrom.Native

inductive Mark : ℕ → Type
  | domain : Mark 1

abbrev Marked (L : Language) := L.sum (lang Mark)
abbrev domainRel {L : Language} : (Marked L).Relations 1 := .inr .domain

variable {L : Language}

def domain (M : Model (Marked L)) : Set M.Carrier :=
  {x | M.structureOn.RelMap domainRel (fun _ => x)}

def restrict (M : Model (Marked L)) (hne : Nonempty (domain M))
    (hc : ∀ n (f : L.Functions n) (xs : Fin n → M.Carrier), (∀ i, xs i ∈ domain M) →
      M.structureOn.funMap (.inl f) xs ∈ domain M) : Model L :=
  ⟨domain M,hne,{
    funMap := fun {n} f xs => ⟨M.structureOn.funMap (.inl f) (Subtype.val ∘ xs),
      hc n f _ (fun i => (xs i).property)⟩
    RelMap := fun r xs => M.structureOn.RelMap (.inl r) (Subtype.val ∘ xs) }⟩

/-- Relativization to a fresh unary predicate whose extension is a nonempty substructure. -/
def Relativization (A : Logic) :=
  ∀ L (φ : A.Sentence L), ∃ ψ : A.Sentence (Marked L),
    ∀ (M : Model (Marked L)) (hne : Nonempty (domain M))
      (hc : ∀ n (f : L.Functions n) (xs : Fin n → M.Carrier), (∀ i, xs i ∈ domain M) →
        M.structureOn.funMap (.inl f) xs ∈ domain M),
      A.Holds ψ M ↔ A.Holds φ (restrict M hne hc)

abbrev markGraph {n} (r : GraphSymbol L n) : GraphSymbol (Marked L) n :=
  match r with
  | .relation r => .relation (.inl r)
  | .graph f => .graph (.inl f)

def markSymbol (r : RelSymbol (GraphSymbol L)) : RelSymbol (GraphSymbol (Marked L)) :=
  ⟨r.1,markGraph r.2⟩

/-- Preserve the finitely many relevant functions. Others take one value in the domain. -/
noncomputable def repair (M : Model (Marked L)) (hne : Nonempty (domain M))
    (F : Finset (RelSymbol (GraphSymbol (Marked L)))) : Model (Marked L) := by
  classical
  exact ⟨M.Carrier,M.nonempty,{
    RelMap := M.structureOn.RelMap
    funMap := fun {n} f xs => if (⟨n+1,.graph f⟩ : RelSymbol (GraphSymbol (Marked L))) ∈ F then
      M.structureOn.funMap f xs else (Classical.choice hne).val }⟩

theorem repair_agree (M : Model (Marked L)) (hne : Nonempty (domain M))
    (F : Finset (RelSymbol (GraphSymbol (Marked L)))) :
    GraphAgree M.structureOn (repair M hne F).structureOn F := by
  intro r hr xs
  rcases r with ⟨_,r⟩
  cases r with
  | relation => rfl
  | graph f =>
    change xs 0 = M.structureOn.funMap f _ ↔ xs 0 = (repair M hne F).structureOn.funMap f _
    classical
    change (_ ↔ xs 0 = if _ ∈ F then _ else _)
    rw [ite_eq_left hr]

def KeepsClosed (M : Model (Marked L)) (F : Finset (RelSymbol (GraphSymbol (Marked L)))) :=
  ∀ n (f : L.Functions n), ⟨n+1,GraphSymbol.graph (.inl f)⟩ ∈ F →
    ∀ xs : Fin n → M.Carrier, (∀ i, xs i ∈ domain M) →
      M.structureOn.funMap (.inl f) xs ∈ domain M

theorem repair_closed (M : Model (Marked L)) (hne : Nonempty (domain M))
    (F : Finset (RelSymbol (GraphSymbol (Marked L)))) (h : KeepsClosed M F) :
    ∀ n (f : L.Functions n) (xs : Fin n → M.Carrier), (∀ i, xs i ∈ domain (repair M hne F)) →
      (repair M hne F).structureOn.funMap (.inl f) xs ∈ domain (repair M hne F) := by
  classical
  intro n f xs hxs
  by_cases hf : (⟨n+1,.graph (.inl f)⟩ : RelSymbol (GraphSymbol (Marked L))) ∈ F
  · change (repair M hne F).structureOn.funMap (.inl f) xs ∈ domain M
    change (if _ ∈ F then _ else _) ∈ domain M
    rw [ite_eq_left hf]
    exact h n f hf xs hxs
  · change (repair M hne F).structureOn.funMap (.inl f) xs ∈ domain M
    change (if _ ∈ F then _ else _) ∈ domain M
    rw [ite_eq_right hf]
    exact (Classical.choice hne).property

/-- Restrict the repaired model. Its carrier is the original marked subtype. -/
noncomputable def repairedSide (M : Model (Marked L)) (hne : Nonempty (domain M))
    (F : Finset (RelSymbol (GraphSymbol (Marked L)))) (h : KeepsClosed M F) : Model L :=
  restrict (repair M hne F) hne (repair_closed M hne F h)

theorem repaired_graph (M : Model (Marked L)) (hne : Nonempty (domain M))
    (F : Finset (RelSymbol (GraphSymbol (Marked L)))) (h : KeepsClosed M F)
    (r : RelSymbol (GraphSymbol L)) (hr : markSymbol r ∈ F)
    (xs : Fin r.1 → (repairedSide M hne F h).Carrier) :
    (graphOf (repairedSide M hne F h)).rel r.2 xs ↔
      (graphOf M).rel (markGraph r.2) (Subtype.val ∘ xs) := by
  rcases r with ⟨_,r⟩
  cases r with
  | relation => rfl
  | graph f =>
    change xs 0 = (repairedSide M hne F h).structureOn.funMap f _ ↔
      (xs 0).val = M.structureOn.funMap (.inl f) _
    apply Subtype.ext_iff.trans
    change (xs 0).val = (repair M hne F).structureOn.funMap (.inl f) _ ↔ _
    classical
    change ((xs 0).val = if _ ∈ F then _ else _) ↔ _
    have hm : (⟨_,GraphSymbol.graph (.inl f)⟩ : RelSymbol (GraphSymbol (Marked L))) ∈ F := hr
    exact iff_of_eq (congrArg ((xs 0).val = ·) (ite_eq_left hm))

end Lindstrom.Native
