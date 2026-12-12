module
public import Lindstrom.PebbleProfiles
public import Lindstrom.FirstOrderInstance
public import Mathlib.ModelTheory.Ultraproducts
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Finset.Max

@[expose] public section
open FirstOrder FirstOrder.Language Filter

namespace Lindstrom.PebbleUltraproduct
universe u v w
variable {R : Vocabulary.{u}} {k : ℕ}

noncomputable def ultrafilter : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)

noncomputable abbrev IndexFilter : Filter ℕ := (ultrafilter : Filter ℕ)

theorem eventually_ge (n : ℕ) : ∀ᶠ i in IndexFilter, n ≤ i :=
  (Filter.eventually_ge_atTop n).filter_mono (Ultrafilter.of_le _)

/-- Simultaneous eventual choices for a descending sequence of requirements.
At index `i`, use the strongest satisfiable requirement among the first
`i + 1` requirements. -/
theorem choose_eventually {M : ℕ → Type v} [∀ i, Nonempty (M i)]
    (P : ℕ → ∀ i, M i → Prop)
    (mono : ∀ d e, d ≤ e → ∀ i x, P e i x → P d i x)
    (sat : ∀ d, ∀ᶠ i in IndexFilter, ∃ x, P d i x) :
    ∃ f : (i : ℕ) → M i, ∀ d, ∀ᶠ i in IndexFilter, P d i (f i) := by
  classical
  let candidates (i : ℕ) := (Finset.range (i+1)).filter (fun n => ∃ x, P n i x)
  have witness (i : ℕ) (h : (candidates i).Nonempty) : ∃ x, P ((candidates i).max' h) i x :=
    (Finset.mem_filter.1 (Finset.max'_mem (candidates i) h)).2
  let f (i : ℕ) : M i :=
    if h : (candidates i).Nonempty then (witness i h).choose else Classical.choice inferInstance
  refine ⟨f,fun d => ?_⟩
  filter_upwards [sat d,eventually_ge d] with i hd hle
  have hm : d ∈ candidates i := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hle),hd⟩
  let h : (candidates i).Nonempty := ⟨d,hm⟩
  have hmax : d ≤ (candidates i).max' h := Finset.le_max' _ _ hm
  simpa only [f,dite_eq_left h] using mono d _ hmax i _ (witness i h).choose_spec

abbrev Carrier (V : ℕ → World.{u,v} R) := IndexFilter.Product (fun i => (V i).Carrier)

noncomputable def world (V : ℕ → World.{u,v} R) : World.{u,v} R := by
  let _ (i : ℕ) : (lang R).Structure (V i).Carrier := (V i).structureOn
  let _ (i : ℕ) : Nonempty (V i).Carrier := (V i).inhabited
  exact World.pack R (Carrier V)

noncomputable def rep (V : ℕ → World.{u,v} R) (s : ∀ i, (V i).Carrier) : (world V).Carrier :=
  Quotient.mk'' s

theorem exists_rep (V : ℕ → World.{u,v} R) (x : (world V).Carrier) : ∃ s, rep V s = x :=
  Quotient.exists_rep x

theorem realize_sentence (V : ℕ → World.{u,v} R) (φ : (lang R).Sentence) :
    Sentence.Realize (world V).Carrier φ ↔ ∀ᶠ i in IndexFilter, Sentence.Realize (V i).Carrier φ := by
  let _ (i : ℕ) : (lang R).Structure (V i).Carrier := (V i).structureOn
  let _ (i : ℕ) : Nonempty (V i).Carrier := (V i).inhabited
  exact (World.realize_pack R (Carrier V) φ).trans
    (Ultraproduct.sentence_realize (u := ultrafilter) (M := fun i => (V i).Carrier) φ)

theorem realize_variable (V : ℕ → World.{u,v} R) (xs : Fin k → ∀ i, (V i).Carrier)
    (p : VariableFormula R k) :
    VariableFormula.Realize (world V) (rep V ∘ xs) p ↔
      ∀ᶠ i in IndexFilter, VariableFormula.Realize (V i) (fun j => xs j i) p := by
  let _ (i : ℕ) : (lang R).Structure (V i).Carrier := (V i).structureOn
  let _ (i : ℕ) : Nonempty (V i).Carrier := (V i).inhabited
  have first := (VariableFormula.realize_compile (world V) (rep V ∘ xs) p).symm
  have los : p.compile.Realize (rep V ∘ xs) ↔
      ∀ᶠ i in IndexFilter, p.compile.Realize (fun j => xs j i) := by
    change @Formula.Realize (lang R) (Carrier V) (world V).structureOn _ p.compile (rep V ∘ xs) ↔ _
    rw [show (world V).structureOn = (inferInstance : (lang R).Structure (Carrier V)) from
      World.pack_structure R (Carrier V)]
    exact Ultraproduct.realize_formula_cast (u := ultrafilter) (M := fun i => (V i).Carrier) p.compile xs
  exact first.trans (los.trans (Filter.eventually_congr (Filter.Eventually.of_forall fun i =>
    VariableFormula.realize_compile (V i) (fun j => xs j i) p)))

theorem atoms_of_eventually (V : ℕ → World.{u,v} R) (U : ℕ → World.{u,w} R)
    (xs : Fin k → ∀ i, (V i).Carrier) (ys : Fin k → ∀ i, (U i).Carrier)
    (h : ∀ᶠ i in IndexFilter, PebbleAtoms (V i) (U i) (fun j => xs j i) (fun j => ys j i)) :
    PebbleAtoms (world V) (world U) (rep V ∘ xs) (rep U ∘ ys) := by
  have comparison (φ : VariableFormula R k)
      (compareAt : ∀ i, PebbleAtoms (V i) (U i) (fun j => xs j i) (fun j => ys j i) →
        (VariableFormula.Realize (V i) (fun j => xs j i) φ ↔
          VariableFormula.Realize (U i) (fun j => ys j i) φ)) :
      VariableFormula.Realize (world V) (rep V ∘ xs) φ ↔
        VariableFormula.Realize (world U) (rep U ∘ ys) φ :=
    (realize_variable V xs φ).trans
      ((Filter.eventually_congr (h.mono compareAt)).trans (realize_variable U ys φ).symm)
  exact ⟨fun i j => comparison (.equal i j) (fun _ h => h.equality i j),
    fun _ r a => comparison (.rel r a) (fun _ h => h.relation _ r a)⟩

theorem update_apply {M : ℕ → Type*} (xs : Fin k → ∀ i, M i) (j : Fin k) (x : ∀ i, M i) (n : ℕ) :
    (fun l => Function.update xs j x l n) = Function.update (fun l => xs l n) j (x n) := by
  exact Function.comp_update (fun f => f n) xs j x

/-- From witnesses surviving successively longer finite games, the
ultraproducts admit a single infinite back-and-forth system. -/
theorem pebbleEquivalent (V : ℕ → World.{u,v} R) (U : ℕ → World.{u,w} R)
    (xs : ∀ n, Fin k → (V n).Carrier) (ys : ∀ n, Fin k → (U n).Carrier)
    (h : ∀ n, PebbleAt (V n) (U n) n (xs n) (ys n)) :
    (world V).PebbleEquivalent k (world U) := by
  let _ (i : ℕ) : Nonempty (V i).Carrier := (V i).inhabited
  let _ (i : ℕ) : Nonempty (U i).Carrier := (U i).inhabited
  refine ⟨{
    positions := fun a b =>
      ∃ (x : Fin k → ∀ i, (V i).Carrier) (y : Fin k → ∀ i, (U i).Carrier),
        a = rep V ∘ x ∧ b = rep U ∘ y ∧
        ∀ d, ∀ᶠ n in IndexFilter, PebbleAt (V n) (U n) d (fun j => x j n) (fun j => y j n)
    inhabited := ⟨rep V ∘ (fun j n => xs n j),rep U ∘ (fun j n => ys n j),
      (fun j n => xs n j),(fun j n => ys n j),rfl,rfl,fun d =>
        (eventually_ge d).mono (fun n hn => (h n).mono hn)⟩
    atoms := ?_
    forth := ?_
    back := ?_ }⟩
  · rintro _ _ ⟨x,y,rfl,rfl,hm⟩
    exact atoms_of_eventually V U x y ((hm 0).mono fun _ h0 => h0.atoms)
  · rintro _ _ ⟨x,y,rfl,rfl,hm⟩ j a
    obtain ⟨a,rfl⟩ := exists_rep V a
    let P (d n : ℕ) (b : (U n).Carrier) :=
      PebbleAt (V n) (U n) d (Function.update (fun l => x l n) j (a n))
        (Function.update (fun l => y l n) j b)
    obtain ⟨b,hb⟩ := choose_eventually P (fun _ _ le _ _ h => h.mono le)
      (fun d => (hm (d+1)).mono fun n h => h.2.1 j (a n))
    refine ⟨rep U b, Function.update x j a, Function.update y j b,
      (Function.comp_update _ _ _ _).symm,(Function.comp_update _ _ _ _).symm,fun d => ?_⟩
    simpa only [update_apply] using hb d
  · rintro _ _ ⟨x,y,rfl,rfl,hm⟩ j b
    obtain ⟨b,rfl⟩ := exists_rep U b
    let P (d n : ℕ) (a : (V n).Carrier) :=
      PebbleAt (V n) (U n) d (Function.update (fun l => x l n) j a)
        (Function.update (fun l => y l n) j (b n))
    obtain ⟨a,ha⟩ := choose_eventually P (fun _ _ le _ _ h => h.mono le)
      (fun d => (hm (d+1)).mono fun n h => h.2.2 j (b n))
    refine ⟨rep V a, Function.update x j a, Function.update y j b,
      (Function.comp_update _ _ _ _).symm,(Function.comp_update _ _ _ _).symm,fun d => ?_⟩
    simpa only [update_apply] using ha d

end Lindstrom.PebbleUltraproduct
