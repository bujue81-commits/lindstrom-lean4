module
public import Lindstrom.PebbleBackAndForth
public import Lindstrom.Relativization

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom
universe u v w
variable {R S : Vocabulary.{u}} {k : ℕ} {V : World.{u,v} R} {U : World.{u,w} R}

namespace VariableFormula

/-- Nonemptiness of a unary relation uses a single variable name. -/
def inhabitedRelation (r : R 1) (i : Fin k) : Sentence R k :=
  ⟨(rel r (fun _ => i)).ex i,⟨⟨fun _ => Set.mem_insert _ _,trivial⟩,trivial⟩⟩

theorem realize_inhabitedRelation (W : World R) (r : R 1) (i : Fin k) :
    FirstOrder.Language.Sentence.Realize W.Carrier (inhabitedRelation r i).toFirstOrder ↔
      Nonempty (domainOf W r) := by
  rw [Sentence.realize_iff_at W _ (fun _ => Classical.choice W.inhabited)]
  change Realize W _ ((rel r (fun _ => i)).ex i) ↔ _
  rw [realize_ex]
  simp only [Realize, Function.comp_def, Function.update_self]
  exact ⟨fun ⟨x,hx⟩ => ⟨⟨x,hx⟩⟩,fun ⟨x⟩ => ⟨x,x.property⟩⟩

end VariableFormula

namespace PebbleSystem

/-- Forgetting symbols preserves a pebble system, even when the symbol map
identifies distinct relation symbols. -/
def reduct (f : ∀ n, R n → S n) {V : World.{u,v} S} {U : World.{u,w} S}
    (B : PebbleSystem k V U) : PebbleSystem k (V.reduct f) (U.reduct f) where
  positions := B.positions
  inhabited := B.inhabited
  atoms xs ys h := ⟨(B.atoms xs ys h).equality,fun n r i => (B.atoms xs ys h).relation n (f n r) i⟩
  forth := B.forth
  back := B.back

theorem unary_agreement (B : PebbleSystem k V U) (r : R 1)
    {xs : Fin k → V.Carrier} {ys : Fin k → U.Carrier}
    (h : B.positions xs ys) (i : Fin k) :
    V.rel r (fun _ => xs i) ↔ U.rel r (fun _ => ys i) :=
  (B.atoms xs ys h).relation 1 r (fun _ => i)

theorem place_in_domain (B : PebbleSystem k V U) (r : R 1) (a : domainOf V r)
    (names : Finset (Fin k)) :
    ∃ xs ys, B.positions xs ys ∧
      ∀ i ∈ names, V.rel r (fun _ => xs i) ∧ U.rel r (fun _ => ys i) := by
  classical
  induction names using Finset.induction_on with
  | empty =>
    obtain ⟨xs,ys,h⟩ := B.inhabited
    exact ⟨xs,ys,h,fun i hi => (Finset.notMem_empty i hi).elim⟩
  | @insert i names hi ih =>
    obtain ⟨xs,ys,h,placed⟩ := ih
    obtain ⟨b,hb⟩ := B.forth xs ys h i a.val
    have ha' : V.rel r (fun _ => a.val) := a.property
    have ha : V.rel r (fun _ => Function.update xs i a.val i) := by
      simpa only [Function.update_self] using ha'
    refine ⟨_,_,hb,fun j hj => ?_⟩
    by_cases eq : j = i
    · subst j
      exact ⟨ha,(B.unary_agreement r hb i).1 ha⟩
    · exact (by simpa [eq] using placed j ((Finset.mem_insert.1 hj).resolve_left eq))

/-- Restrict both sides to their nonempty domains defined by the same unary
symbol. Matching moves stay in the domains by atomic agreement. -/
def relativize (B : PebbleSystem k V U) (r : R 1)
    [Nonempty (domainOf V r)] [Nonempty (domainOf U r)] :
    PebbleSystem k (World.pack R (domainOf V r)) (World.pack R (domainOf U r)) where
  positions xs ys := B.positions (Subtype.val ∘ xs) (Subtype.val ∘ ys)
  inhabited := by
    obtain ⟨xs,ys,h,placed⟩ := B.place_in_domain r (Classical.choice inferInstance) Finset.univ
    exact ⟨fun i => ⟨xs i,(placed i (Finset.mem_univ i)).1⟩,
      fun i => ⟨ys i,(placed i (Finset.mem_univ i)).2⟩,h⟩
  atoms := by
    intro xs ys h
    have a := B.atoms _ _ h
    refine ⟨fun i j => ?_,fun n r is => a.relation n r is⟩
    exact ⟨fun e => Subtype.ext ((a.equality i j).1 (congrArg Subtype.val e)),
      fun e => Subtype.ext ((a.equality i j).2 (congrArg Subtype.val e))⟩
  forth := by
    intro xs ys h i a
    change Fin k → domainOf V r at xs
    change Fin k → domainOf U r at ys
    change ↥(domainOf V r) at a
    obtain ⟨b,hb⟩ := B.forth (Subtype.val ∘ xs) (Subtype.val ∘ ys) h i a.val
    have ha' : V.rel r (fun _ => a.val) := a.property
    have inside : U.rel r (fun _ => b) := by
      simpa only [Function.update_self] using
        (B.unary_agreement r hb i).1 (by simpa only [Function.update_self] using ha')
    refine ⟨⟨b,inside⟩,?_⟩
    change B.positions (Subtype.val ∘ Function.update xs i a)
      (Subtype.val ∘ Function.update ys i (⟨b,inside⟩ : domainOf U r))
    simpa only [Function.comp_update] using hb
  back := by
    intro xs ys h i b
    change Fin k → domainOf V r at xs
    change Fin k → domainOf U r at ys
    change ↥(domainOf U r) at b
    obtain ⟨a,ha⟩ := B.back (Subtype.val ∘ xs) (Subtype.val ∘ ys) h i b.val
    have hb' : U.rel r (fun _ => b.val) := b.property
    have inside : V.rel r (fun _ => a) := by
      simpa only [Function.update_self] using
        (B.unary_agreement r ha i).2 (by simpa only [Function.update_self] using hb')
    refine ⟨⟨a,inside⟩,?_⟩
    change B.positions (Subtype.val ∘ Function.update xs i (⟨a,inside⟩ : domainOf V r))
      (Subtype.val ∘ Function.update ys i b)
    simpa only [Function.comp_update] using ha

end PebbleSystem

theorem World.PebbleEquivalent.reduct {V : World.{u,v} S} {U : World.{u,w} S}
    (h : V.PebbleEquivalent k U) (f : ∀ n, R n → S n) :
    (V.reduct f).PebbleEquivalent k (U.reduct f) :=
  h.map (PebbleSystem.reduct f)

theorem World.PebbleEquivalent.nonempty_domain_iff (h : V.PebbleEquivalent k U) (r : R 1) (i : Fin k) :
    Nonempty (domainOf V r) ↔ Nonempty (domainOf U r) :=
  (VariableFormula.realize_inhabitedRelation V r i).symm.trans
    ((h.realize_sentence (VariableFormula.inhabitedRelation r i)).trans
      (VariableFormula.realize_inhabitedRelation U r i))

theorem World.PebbleEquivalent.relativize (h : V.PebbleEquivalent k U) (r : R 1)
    [Nonempty (domainOf V r)] [Nonempty (domainOf U r)] :
    (World.pack R (domainOf V r)).PebbleEquivalent k (World.pack R (domainOf U r)) :=
  h.map (fun B => B.relativize r)

end Lindstrom
