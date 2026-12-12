module
public import Lindstrom.PebbleBackAndForth
public import Lindstrom.SemanticTypes
public import Lindstrom.VariableSupport

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom
universe u v w
variable {R : Vocabulary.{u}} {k : ℕ} {V : World.{u,v} R} {U : World.{u,w} R}

namespace VariableFormula

theorem scoped_univ (p : VariableFormula R k) : p.Scoped Set.univ := by
  induction p <;> simp [Scoped, *]

def conjunction (ps : List (VariableFormula R k)) : VariableFormula R k :=
  ps.foldr VariableFormula.and VariableFormula.falsum.not

theorem realize_conjunction (W : World R) (v : Fin k → W.Carrier) (ps : List (VariableFormula R k)) :
    Realize W v (conjunction ps) ↔ ∀ p ∈ ps, Realize W v p := by
  induction ps with
  | nil => simp [conjunction, Realize]
  | cons p ps ih =>
    change Realize W v (p.and (conjunction ps)) ↔ _
    simp [ih]

def Sentence.neg (p : Sentence R k) : Sentence R k := ⟨p.val.not,⟨p.property,trivial⟩⟩

theorem Sentence.realize_neg (W : World R) (p : Sentence R k) :
    FirstOrder.Language.Sentence.Realize W.Carrier p.neg.toFirstOrder ↔
      ¬ FirstOrder.Language.Sentence.Realize W.Carrier p.toFirstOrder := by
  let v : Fin k → W.Carrier := fun _ => Classical.choice W.inhabited
  rw [Sentence.realize_iff_at W p.neg v, Sentence.realize_iff_at W p v]
  exact Iff.rfl

def existsClosure (p : VariableFormula R k) : Sentence R k :=
  (universalClosure p.not p.not.scoped_univ).neg

theorem realize_existsClosure (W : World R) (p : VariableFormula R k) :
    FirstOrder.Language.Sentence.Realize W.Carrier (existsClosure p).toFirstOrder ↔
      ∃ v, Realize W v p := by
  classical
  simp [existsClosure, Sentence.realize_neg, realize_universalClosure]

/-- A finite diagram records which of the indexed formulas are true. -/
noncomputable def diagram [Finite I] (f : I → VariableFormula R k) (s : Set I) :
    VariableFormula R k := by
  classical
  let := Fintype.ofFinite I
  exact conjunction (Finset.univ.toList.map fun i => if i ∈ s then f i else (f i).not)

theorem realize_diagram {I : Type*} [Finite I] (W : World R) (v : Fin k → W.Carrier)
    (f : I → VariableFormula R k) (s : Set I) :
    Realize W v (diagram f s) ↔ ∀ i, (Realize W v (f i) ↔ i ∈ s) := by
  classical
  unfold diagram
  simp only [realize_conjunction, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · intro h i
    have hi := h _ ⟨i,rfl⟩
    by_cases hm : i ∈ s <;> simpa [hm] using hi
  · rintro h _ ⟨i,rfl⟩
    have hi := h i
    by_cases hm : i ∈ s <;> simpa [hm] using hi

end VariableFormula

/-- The finite-round pebble game. At each round either player may
replace the value of one variable name. -/
def PebbleAt (V : World R) (U : World R) : ℕ → (Fin k → V.Carrier) → (Fin k → U.Carrier) → Prop
  | 0, xs, ys => PebbleAtoms V U xs ys
  | n+1, xs, ys => PebbleAtoms V U xs ys ∧
      (∀ i x, ∃ y, PebbleAt V U n (Function.update xs i x) (Function.update ys i y)) ∧
      (∀ i y, ∃ x, PebbleAt V U n (Function.update xs i x) (Function.update ys i y))

namespace PebbleAt

theorem atoms {d : ℕ} {xs : Fin k → V.Carrier} {ys : Fin k → U.Carrier}
    (h : PebbleAt V U d xs ys) : PebbleAtoms V U xs ys := by
  cases d with
  | zero => exact h
  | succ d => exact h.1

theorem down {d : ℕ} {xs : Fin k → V.Carrier} {ys : Fin k → U.Carrier}
    (h : PebbleAt V U (d+1) xs ys) : PebbleAt V U d xs ys := by
  induction d generalizing xs ys with
  | zero => exact h.1
  | succ d ih =>
    refine ⟨h.1,fun i x => ?_,fun i y => ?_⟩
    · obtain ⟨y,hh⟩ := h.2.1 i x
      exact ⟨y,ih hh⟩
    · obtain ⟨x,hh⟩ := h.2.2 i y
      exact ⟨x,ih hh⟩

theorem mono {d e : ℕ} {xs : Fin k → V.Carrier} {ys : Fin k → U.Carrier}
    (he : PebbleAt V U e xs ys) (h : d ≤ e) : PebbleAt V U d xs ys :=
  (antitone_nat_of_succ_le (f := fun n => PebbleAt V U n xs ys) (fun _ h => down h)) h he

end PebbleAt

namespace PebbleProfile

open VariableFormula

def Atom.formula : Lindstrom.Atom (lang R) k → VariableFormula R k
  | .inl (i,j) => .equal i j
  | .inr ⟨s,i⟩ => .rel s.2 i

abbrev atomic (W : World R) (v : Fin k → W.Carrier) : Set (Lindstrom.Atom (lang R) k) :=
  {a | Realize W v (Atom.formula a)}

/-- Record the atomic type and, for each pebble, the lower profiles obtainable
by changing just that pebble's value. -/
def TypeOf (R : Vocabulary.{u}) (k : ℕ) : ℕ → Type u
  | 0 => Set (Lindstrom.Atom (lang R) k)
  | n+1 => Set (Lindstrom.Atom (lang R) k) × (Fin k → Set (TypeOf R k n))

instance atom_finite [Finite (RelSymbol R)] : Finite (Lindstrom.Atom (lang R) k) :=
  @Lindstrom.atomFinite (lang R) (inferInstanceAs (Finite (RelSymbol R))) k

instance [Finite (RelSymbol R)] (n : ℕ) : Finite (TypeOf R k n) := by
  induction n with
  | zero => unfold TypeOf; infer_instance
  | succ n ih =>
    let : Finite (TypeOf R k n) := ih
    unfold TypeOf
    infer_instance

def profile (W : World R) : (n : ℕ) → (Fin k → W.Carrier) → TypeOf R k n
  | 0, v => atomic W v
  | n+1, v => (atomic W v, fun i => Set.range (fun x => profile W n (Function.update v i x)))

noncomputable def characteristic [Finite (RelSymbol R)] : (n : ℕ) → TypeOf R k n → VariableFormula R k
  | 0, s => diagram Atom.formula s
  | n+1, (s,p) => (diagram Atom.formula s).and
      (diagram (fun q : Fin k × TypeOf R k n => (characteristic n q.2).ex q.1) {q | q.2 ∈ p q.1})

theorem realize_characteristic [Finite (RelSymbol R)] (W : World R) (n : ℕ)
    (v : Fin k → W.Carrier) (q : TypeOf R k n) :
    Realize W v (characteristic n q) ↔ profile W n v = q := by
  induction n generalizing v with
  | zero =>
    change Set (Lindstrom.Atom (lang R) k) at q
    change Realize W v (diagram Atom.formula q) ↔ atomic W v = q
    rw [realize_diagram, Set.ext_iff]
    rfl
  | succ n ih =>
    obtain ⟨s,p⟩ := q
    rw [characteristic, realize_and, realize_diagram, realize_diagram]
    simp only [realize_ex, ih, Set.mem_ofPred_eq]
    change _ ↔ (atomic W v, fun i => Set.range (fun x => profile W n (Function.update v i x))) = (s,p)
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨atoms,steps⟩
      exact ⟨Set.ext atoms,funext fun i => Set.ext fun t => steps (i,t)⟩
    · rintro ⟨atoms,steps⟩
      exact ⟨Set.ext_iff.1 atoms,fun q => Set.ext_iff.1 (congrFun steps q.1) q.2⟩

theorem atomic_agreement {xs : Fin k → V.Carrier} {ys : Fin k → U.Carrier}
    (h : atomic V xs = atomic U ys) : PebbleAtoms V U xs ys := by
  exact ⟨fun i j => Set.ext_iff.1 h (.inl (i,j)),
    fun n r i => Set.ext_iff.1 h (.inr ⟨⟨n,r⟩,i⟩)⟩

theorem pebbleAt_of_profile {n : ℕ} {xs : Fin k → V.Carrier} {ys : Fin k → U.Carrier}
    (h : profile V n xs = profile U n ys) : PebbleAt V U n xs ys := by
  induction n generalizing xs ys with
  | zero => exact atomic_agreement h
  | succ n ih =>
    obtain ⟨hat,hn⟩ := Prod.mk.inj h
    refine ⟨atomic_agreement hat,fun i x => ?_,fun i y => ?_⟩
    · have hx : profile V n (Function.update xs i x) ∈
          Set.range (fun y => profile U n (Function.update ys i y)) := by
        rw [← congrFun hn i]
        exact Set.mem_range_self x
      obtain ⟨y,hy⟩ := hx
      exact ⟨y,ih hy.symm⟩
    · have hy : profile U n (Function.update ys i y) ∈
          Set.range (fun x => profile V n (Function.update xs i x)) := by
        rw [congrFun hn i]
        exact Set.mem_range_self y
      obtain ⟨x,hx⟩ := hy
      exact ⟨x,ih hx⟩

/-- If a class is constant on each realized profile, it has a description
with only the `k` pebble names. -/
theorem sentence_of_profile_invariant [Finite (RelSymbol R)] (P : World.{u,w} R → Prop) (n : ℕ)
    (inv : ∀ (V U : World.{u,w} R) (xs : Fin k → V.Carrier) (ys : Fin k → U.Carrier),
      profile V n xs = profile U n ys → P V → P U) :
    ∃ p : VariableFormula.Sentence R k, ∀ W, P W ↔ Sentence.Realize W.Carrier p.toFirstOrder := by
  classical
  let := Fintype.ofFinite (TypeOf R k n)
  let good (t : TypeOf R k n) := ∃ (W : World.{u,w} R) (xs : Fin k → W.Carrier), profile W n xs = t ∧ P W
  let ps := (Finset.univ.filter good).toList.map (fun t => (characteristic n t).not)
  refine ⟨existsClosure (conjunction ps).not,fun W => ?_⟩
  rw [realize_existsClosure]
  simp only [realize_not, realize_conjunction, ps, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro h
    let xs : Fin k → W.Carrier := fun _ => Classical.choice W.inhabited
    exact ⟨xs,fun neg =>
      neg _ ⟨profile W n xs,⟨W,xs,rfl,h⟩,rfl⟩ ((realize_characteristic W n xs _).2 rfl)⟩
  · rintro ⟨xs,hxs⟩
    have hg : good (profile W n xs) := by
      by_contra h
      apply hxs
      rintro _ ⟨q,hq,rfl⟩ hRealize
      exact h ((realize_characteristic W n xs q).1 hRealize ▸ hq)
    obtain ⟨U,ys,eq,hU⟩ := hg
    exact inv U W ys xs eq hU

theorem finite_round_counterexamples [Finite (RelSymbol R)] (P : World.{u,w} R → Prop)
    (nd : ¬ ∃ p : VariableFormula.Sentence R k, ∀ W, P W ↔ Sentence.Realize W.Carrier p.toFirstOrder)
    (n : ℕ) : ∃ (V U : World.{u,w} R) (xs : Fin k → V.Carrier) (ys : Fin k → U.Carrier),
      PebbleAt V U n xs ys ∧ P V ∧ ¬ P U := by
  classical
  by_contra! h
  apply nd
  apply sentence_of_profile_invariant P n
  intro V U xs ys he hv
  exact h V U xs ys (pebbleAt_of_profile he) hv

end PebbleProfile
end Lindstrom
