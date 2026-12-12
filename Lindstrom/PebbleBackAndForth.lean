module
public import Lindstrom.PotentialIsomorphism
public import Lindstrom.VariableFragment

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom
universe u v w
variable {R : Vocabulary.{u}} {k : ℕ} {V : World.{u,v} R} {U : World.{u,w} R}

/-- Atomic agreement of the two assignments of the pebble names. -/
structure PebbleAtoms (V : World R) (U : World R)
    (xs : Fin k → V.Carrier) (ys : Fin k → U.Carrier) : Prop where
  equality : ∀ i j, xs i = xs j ↔ ys i = ys j
  relation : ∀ n (r : R n) (i : Fin n → Fin k), V.rel r (xs ∘ i) ↔ U.rel r (ys ∘ i)

/-- A nonempty system of paired assignments, with moves that replace one
named pebble. All names are assigned, and several names may share an element. -/
structure PebbleSystem (k : ℕ) (V : World R) (U : World R) where
  positions : (Fin k → V.Carrier) → (Fin k → U.Carrier) → Prop
  inhabited : ∃ xs ys, positions xs ys
  atoms : ∀ xs ys, positions xs ys → PebbleAtoms V U xs ys
  forth : ∀ xs ys, positions xs ys → ∀ i x, ∃ y, positions (Function.update xs i x) (Function.update ys i y)
  back : ∀ xs ys, positions xs ys → ∀ i y, ∃ x, positions (Function.update xs i x) (Function.update ys i y)

namespace PebbleSystem

theorem realize (S : PebbleSystem k V U) (φ : VariableFormula R k)
    {xs : Fin k → V.Carrier} {ys : Fin k → U.Carrier} (h : S.positions xs ys) :
    VariableFormula.Realize V xs φ ↔ VariableFormula.Realize U ys φ := by
  induction φ generalizing xs ys with
  | falsum => rfl
  | equal i j => exact (S.atoms xs ys h).equality i j
  | rel r args => exact (S.atoms xs ys h).relation _ r args
  | imp p q ihp ihq => exact imp_congr (ihp h) (ihq h)
  | all i p ih =>
    constructor
    · intro hv y
      obtain ⟨x,hxy⟩ := S.back xs ys h i y
      exact (ih hxy).1 (hv x)
    · intro hu x
      obtain ⟨y,hxy⟩ := S.forth xs ys h i x
      exact (ih hxy).2 (hu y)

/-- An unrestricted back-and-forth system can play with any finite number
of named pebbles. -/
def of_partialIsoSystem (S : PartialIsoSystem (lang R) V.Carrier U.Carrier) : PebbleSystem k V U where
  positions xs ys := ∃ g ∈ S.graphs, ∀ i, g (xs i) (ys i)
  inhabited := by
    obtain ⟨g,hg⟩ := S.inhabited
    let x := Classical.choice V.inhabited
    obtain ⟨h,hh,_,y,hxy⟩ := S.forth g hg x
    exact ⟨fun _ => x,fun _ => y,h,hh,fun _ => hxy⟩
  atoms := by
    rintro xs ys ⟨g,hg,h⟩
    have iso := S.partialIso g hg
    exact ⟨fun i j => iso.equality (h i) (h j),fun _ r i => iso.relation r _ _ (fun j => h (i j))⟩
  forth := by
    rintro xs ys ⟨g,hg,h⟩ i x
    obtain ⟨q,hq,inc,y,hxy⟩ := S.forth g hg x
    refine ⟨y,q,hq,fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      simpa using hxy
    · simpa [hj] using inc _ _ (h j)
  back := by
    rintro xs ys ⟨g,hg,h⟩ i y
    obtain ⟨q,hq,inc,x,hxy⟩ := S.back g hg y
    refine ⟨x,q,hq,fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      simpa using hxy
    · simpa [hj] using inc _ _ (h j)

end PebbleSystem

def World.PebbleEquivalent (k : ℕ) (V : World R) (U : World R) : Prop :=
  Nonempty (PebbleSystem k V U)

theorem World.PotentiallyIsomorphic.pebbleEquivalent {V U : World R}
    (h : V.PotentiallyIsomorphic U) (k : ℕ) : V.PebbleEquivalent k U :=
  h.map PebbleSystem.of_partialIsoSystem

theorem World.PebbleEquivalent.realize_sentence (h : V.PebbleEquivalent k U)
    (φ : VariableFormula.Sentence R k) :
    Sentence.Realize V.Carrier φ.toFirstOrder ↔ Sentence.Realize U.Carrier φ.toFirstOrder := by
  obtain ⟨S⟩ := h
  obtain ⟨xs,ys,hxy⟩ := S.inhabited
  exact (φ.realize_iff_at V xs).trans ((S.realize φ.val hxy).trans (φ.realize_iff_at U ys).symm)

end Lindstrom
