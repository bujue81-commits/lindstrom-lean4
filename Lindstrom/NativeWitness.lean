module
public import Lindstrom.NativeEncoding

@[expose] public section
open FirstOrder FirstOrder.Language
namespace Lindstrom.Native
open Lindstrom.Encoding

variable {L : Language} (M N : Model L)

namespace NativeWitness
abbrev V := graphOf M
abbrev U := graphOf N

noncomputable def model (F : Finset (RelSymbol (GraphSymbol L))) (d : ℕ) : Model (Code L) :=
  let W := Witness.world (V M) (U N) F d
  ⟨W.Carrier,W.inhabited,{
    funMap := fun {_} x xs => match x with
      | .inl (.inl f) => Witness.left (V M) (U N)
          (M.structureOn.funMap f (Witness.projL (V M) (U N) ∘ xs))
      | .inl (.inr f) => Witness.right (V M) (U N)
          (N.structureOn.funMap f (Witness.projR (V M) (U N) ∘ xs))
      | .inr x => nomatch x
    RelMap := fun {_} r xs => match r with
      | .inl (.inl r) => W.rel (.copy false (.relation r)) xs
      | .inl (.inr r) => W.rel (.copy true (.relation r)) xs
      | .inr (.domain s) => W.rel (.domain s) xs
      | .inr (.level i) => W.rel (.level i) xs
      | .inr .graph => W.rel .graph xs }⟩

variable {M N} {F : Finset (RelSymbol (GraphSymbol L))} {d : ℕ}

local notation "C" => model M N F d
local notation "W" => Witness.world (V M) (U N) F d

theorem closed_left (n) (f : L.Functions n) (xs : Fin n → (model M N F d).Carrier) :
    (side C false).structureOn.funMap (.inl f) xs ∈ domain (side C false) := ⟨_,rfl⟩
theorem closed_right (n) (f : L.Functions n) (xs : Fin n → (model M N F d).Carrier) :
    (side C true).structureOn.funMap (.inl f) xs ∈ domain (side C true) := ⟨_,rfl⟩

theorem nonempty_left : Nonempty (domain (side C false)) := Witness.left_nonempty
theorem nonempty_right : Nonempty (domain (side C true)) := Witness.right_nonempty

noncomputable def leftIso :
    M.Carrier ≃[L] (restrict (side C false) nonempty_left (fun n f xs _ => closed_left n f xs)).Carrier where
  toEquiv := Witness.leftIso (V := V M) (U := U N) (F := F) (d := d) |>.toEquiv
  map_fun' _ _ := rfl
  map_rel' _ _ := Iff.rfl

noncomputable def rightIso :
    N.Carrier ≃[L] (restrict (side C true) nonempty_right (fun n f xs _ => closed_right n f xs)).Carrier where
  toEquiv := Witness.rightIso (V := V M) (U := U N) (F := F) (d := d) |>.toEquiv
  map_fun' _ _ := rfl
  map_rel' _ _ := Iff.rfl

theorem copy_left (r : GraphSymbol L n) (xs : Fin n → (model M N F d).Carrier)
    (hm : ∀ i, marked W (.domain false) (xs i)) :
    (read C).rel (.copy false r) xs ↔ (W).rel (.copy false r) xs := by
  cases r with
  | relation => rfl
  | graph f =>
    obtain ⟨a,ha⟩ := hm 0
    change xs 0 = Witness.left (V M) (U N) (M.structureOn.funMap f _) ↔
      Witness.projL (V M) (U N) (xs 0) = M.structureOn.funMap f _
    constructor
    · exact congrArg (Witness.projL (V M) (U N))
    · intro h
      exact ha.trans (congrArg (Witness.left (V M) (U N))
        ((congrArg (Witness.projL (V M) (U N)) ha).symm.trans h))

theorem copy_right (r : GraphSymbol L n) (xs : Fin n → (model M N F d).Carrier)
    (hm : ∀ i, marked W (.domain true) (xs i)) :
    (read C).rel (.copy true r) xs ↔ (W).rel (.copy true r) xs := by
  cases r with
  | relation => rfl
  | graph f =>
    obtain ⟨b,hb⟩ := hm 0
    change xs 0 = Witness.right (V M) (U N) (N.structureOn.funMap f _) ↔
      Witness.projR (V M) (U N) (xs 0) = N.structureOn.funMap f _
    constructor
    · exact congrArg (Witness.projR (V M) (U N))
    · intro h
      exact hb.trans (congrArg (Witness.right (V M) (U N))
        ((congrArg (Witness.projR (V M) (U N)) hb).symm.trans h))

theorem start (eq : reductProfile F d (V M) = reductProfile F d (U N)) :
    ∃ p, marked (read C) (.level (some 0)) p := Witness.start eq

theorem good_transfer (p : (model M N F d).Carrier) (h : GoodAt W F p) :
    GoodAt (read C) F p := by
  obtain ⟨he,hr⟩ := h
  refine ⟨he,?_⟩
  intro r hrF xs ys linked'
  have sorts (i : Fin r.1) : marked W (.domain false) (xs i) ∧ marked W (.domain true) (ys i) := by
    have edge : Witness.graph (V M) (U N) p (xs i) (ys i) := linked' i
    obtain ⟨_,a,b,_,ha,hb,_⟩ := edge
    exact ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  exact (copy_left r.2 xs (fun i => (sorts i).1)).trans
    ((hr r hrF xs ys linked').trans (copy_right r.2 ys (fun i => (sorts i).2)).symm)

theorem step {k} (h : k < d) : StepAt (read C) F k (k+1 : ℕ) := by
  intro p hp
  obtain ⟨hg,hl,hr⟩ := Witness.stepAt (V := V M) (U := U N) (F := F) h p hp
  exact ⟨good_transfer p hg,hl,hr⟩

end NativeWitness
end Lindstrom.Native
