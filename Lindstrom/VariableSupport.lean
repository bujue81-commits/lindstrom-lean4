module
public import Lindstrom.VariableFragment

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom
universe u w s
namespace VariableFormula
variable {R : Vocabulary} {k : ℕ}

def universals (indices : List (Fin k)) (p : VariableFormula R k) : VariableFormula R k :=
  indices.foldr all p

theorem scoped_universals (indices : List (Fin k)) (p : VariableFormula R k) (S : Set (Fin k))
    (h : p.Scoped (S ∪ {i | i ∈ indices})) : (universals indices p).Scoped S := by
  induction indices generalizing S with
  | nil => simpa [universals] using h
  | cons i is ih =>
    change (universals is p).Scoped (insert i S)
    apply ih
    have eq : insert i S ∪ {j | j ∈ is} = S ∪ {j | j ∈ i :: is} := by
      ext j
      simp [or_left_comm, or_assoc]
    rw [eq]
    exact h

theorem realize_universals (W : World R) (indices : List (Fin k)) (p : VariableFormula R k)
    (v : Fin k → W.Carrier) : Realize W v (universals indices p) ↔
      ∀ z, (∀ j ∉ indices, z j = v j) → Realize W z p := by
  induction indices generalizing v with
  | nil =>
    exact ⟨fun h z agree => funext (fun j => agree j (List.not_mem_nil)) ▸ h,
      fun h => h v (fun _ _ => rfl)⟩
  | cons i is ih =>
    change (∀ x, Realize W (Function.update v i x) (universals is p)) ↔ _
    simp only [ih]
    constructor
    · intro h z agree
      apply h (z i) z
      intro j hj
      by_cases eq : j = i
      · subst j
        simp
      · simpa [eq] using agree j (by simp [eq,hj])
    · intro h x z agree
      apply h z
      intro j hj
      have hji : j ≠ i := fun eq => hj (List.mem_cons.mpr (Or.inl eq))
      have hjs : j ∉ is := fun mem => hj (List.mem_cons.mpr (Or.inr mem))
      simpa [hji] using agree j hjs

/-- Universally bind every variable name from the fragment's alphabet. -/
def universalClosure (p : VariableFormula R k) (h : p.Scoped Set.univ) : Sentence R k :=
  ⟨universals (List.finRange k) p, scoped_universals _ _ _ (by simpa using h)⟩

theorem realize_universalClosure (W : World R) (p : VariableFormula R k) (h : p.Scoped Set.univ) :
    FirstOrder.Language.Sentence.Realize W.Carrier (universalClosure p h).toFirstOrder ↔
      ∀ v, Realize W v p := by
  rw [Sentence.realize_iff_at W _ (fun _ => Classical.choice W.inhabited)]
  change Realize W _ (universals _ p) ↔ _
  rw [realize_universals]
  simp

/-- Compare both copies of one relation using only as many names as its arity. -/
def agreement {r : RelSymbol R} (h : r.1 ≤ k) : Sentence (Copies R) k :=
  universalClosure ((rel (.inl r.2) (Fin.castLE h)).iff (rel (.inr r.2) (Fin.castLE h)))
    (by simp [VariableFormula.iff, VariableFormula.and, VariableFormula.not, Scoped])

theorem realize_agreement (W : World (Copies R)) {r : RelSymbol R} (h : r.1 ≤ k) :
    FirstOrder.Language.Sentence.Realize W.Carrier (agreement h).toFirstOrder ↔
      ∀ xs, W.rel (.inl r.2) xs ↔ W.rel (.inr r.2) xs := by
  unfold agreement
  rw [realize_universalClosure]
  simp only [realize_iff, Realize]
  constructor
  · intro agree xs
    classical
    let f := Fin.castLE h
    let v := Function.extend f xs (fun _ => Classical.choice W.inhabited)
    have hv : v ∘ f = xs :=
      funext ((Fin.castLE_injective h).extend_apply xs (fun _ => Classical.choice W.inhabited))
    simpa only [← hv] using agree v
  · intro agree v
    exact agree (v ∘ Fin.castLE h)

end VariableFormula

/-- Full compactness gives finite semantic support even when the logic only
contains the fragment with enough variables to compare individual relations. -/
theorem finiteSupport_of_compact_variableLE {A : AbstractLogic.{u,w,s}} {R : Vocabulary.{u}} {k m : ℕ}
    (hc : A.CompactnessOn (Copies R)) (he : A.ExpansionInvariant) (hb : A.BoolClosed) (hf : A.VariableLE k m)
    (bound : ArityBound R m) (enough : m ≤ k) (φ : A.Sentence R) : ∃ F, Supports A φ F := by
  apply finiteSupport_of_agreement hc he hb _ φ
  intro i
  have h := (bound i.2).trans enough
  obtain ⟨ψ,hψ⟩ := hf _ bound.copies (VariableFormula.agreement (r := i) h)
  exact ⟨ψ,fun W => (hψ W).trans (VariableFormula.realize_agreement W h)⟩

end Lindstrom
