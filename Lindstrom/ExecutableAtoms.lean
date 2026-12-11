module
public import Lindstrom.NativeProfiles

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom.FiniteCompare
variable {L : Language} {α : Type*}

/-- A computable enumeration, with a proof that it covers the type. -/
structure Enumeration (α : Type*) where
  elements : List α
  complete : ∀ a, a ∈ elements

def Enumeration.fin (n : ℕ) : Enumeration (Fin n) :=
  ⟨List.finRange n,List.mem_finRange⟩

/-- Explicit lists also work for signatures whose arities are represented by
dependent types. Their order determines which counterexample is returned first. -/
structure Signature (L : Language) where
  functions : Enumeration (Σ n, L.Functions n)
  relations : Enumeration (Symbol L)

theorem Enumeration.finite (e : Enumeration α) : Finite α := by
  classical
  let f : e.elements.toFinset → α := Subtype.val
  exact Finite.of_surjective f (fun a => ⟨⟨a,List.mem_toFinset.2 (e.complete a)⟩,rfl⟩)

theorem Signature.finite_symbols (signature : Signature L) : Finite L.Symbols := by
  let _ := signature.functions.finite
  let _ := signature.relations.finite
  unfold Language.Symbols
  infer_instance

/-- Enumerate tuples without using an ordering or decidable equality on their entries. -/
def tuples (values : List α) : (k : ℕ) → List (Fin k → α)
  | 0 => [Fin.elim0]
  | k+1 => (tuples values k).flatMap fun xs => values.map fun a => Fin.snoc xs a

theorem mem_tuples {values : List α} {k : ℕ} (xs : Fin k → α)
    (h : ∀ i, xs i ∈ values) : xs ∈ tuples values k := by
  induction k with
  | zero =>
    rw [Subsingleton.elim xs Fin.elim0]
    exact List.mem_singleton_self _
  | succ k ih =>
    apply List.mem_flatMap.2
    refine ⟨Fin.init xs,ih _ (fun i => h i.castSucc),?_⟩
    exact List.mem_map.2 ⟨xs (Fin.last k),h _,Fin.snoc_init_self xs⟩

/-- Enumerate all terms up to the depth bound, carrying the bound in a proof field. -/
def terms (signature : Signature L) (vars : Enumeration α) : (d : ℕ) →
    List (TermsAtDepth L α d)
  | 0 => vars.elements.map fun a => ⟨.var a,le_rfl⟩
  | d+1 =>
    (vars.elements.map fun a => ⟨.var a,Nat.zero_le _⟩) ++
      signature.functions.elements.flatMap fun ⟨n,f⟩ =>
        (tuples (terms signature vars d) n).map fun ts =>
          ⟨.func f (fun i => (ts i).val),(termDepth_func_le f _).2 fun i => (ts i).property⟩

theorem mem_terms (signature : Signature L) (vars : Enumeration α) (d : ℕ)
    (t : TermsAtDepth L α d) : t ∈ terms signature vars d := by
  induction d with
  | zero =>
    obtain ⟨t,ht⟩ := t
    cases t with
    | var a => exact List.mem_map.2 ⟨a,vars.complete a,rfl⟩
    | func f args => exact False.elim (Nat.not_succ_le_zero _ ht)
  | succ d ih =>
    obtain ⟨t,ht⟩ := t
    cases t with
    | var a => exact List.mem_append_left _ (List.mem_map.2 ⟨a,vars.complete a,rfl⟩)
    | func f args =>
      apply List.mem_append_right
      refine List.mem_flatMap.2 ⟨⟨_,f⟩,signature.functions.complete _,?_⟩
      let ts := fun i => (⟨args i,(termDepth_func_le f args).1 ht i⟩ : TermsAtDepth L α d)
      exact List.mem_map.2 ⟨ts,mem_tuples ts (fun i => ih (ts i)),rfl⟩

def variableEnumeration (k : ℕ) : Enumeration (Empty ⊕ Fin k) where
  elements := (List.finRange k).map Sum.inr
  complete := by
    rintro (e | i)
    · exact nomatch e
    · exact List.mem_map.2 ⟨i,List.mem_finRange i,rfl⟩

def atoms (signature : Signature L) (d k : ℕ) : List (NativeProfile.Atom L d k) :=
  let ts := terms signature (variableEnumeration k) d
  (ts.flatMap fun t => ts.map fun s => .inl (t,s)) ++
    signature.relations.elements.flatMap fun r =>
      (tuples ts r.1).map fun args => .inr ⟨r,args⟩

theorem mem_atoms (signature : Signature L) {d k : ℕ} (a : NativeProfile.Atom L d k) :
    a ∈ atoms signature d k := by
  rcases a with ⟨t,s⟩ | ⟨r,args⟩
  · apply List.mem_append_left
    exact List.mem_flatMap.2 ⟨t,mem_terms _ _ _ _,List.mem_map.2 ⟨s,mem_terms _ _ _ _,rfl⟩⟩
  · apply List.mem_append_right
    exact List.mem_flatMap.2 ⟨r,signature.relations.complete r,
      List.mem_map.2 ⟨args,mem_tuples args (fun i => mem_terms _ _ _ _),rfl⟩⟩

end Lindstrom.FiniteCompare

