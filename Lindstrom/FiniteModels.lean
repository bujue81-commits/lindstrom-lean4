module
public import Lindstrom.FiniteLevels
public import Lindstrom.InternalModels

@[expose] public section
open FirstOrder FirstOrder.Language
open scoped FirstOrder
namespace Lindstrom.Encoding
universe u w
variable {R : Vocabulary.{u}} (V U : World.{u,w} R)

namespace Witness
abbrev Carrier (d : ℕ) := V.Carrier ⊕ U.Carrier ⊕ (V.Carrier → U.Carrier → Prop) ⊕ Fin (d+1)
abbrev left {d} (a : V.Carrier) : Carrier V U d := .inl a
abbrev right {d} (b : U.Carrier) : Carrier V U d := .inr (.inl b)
abbrev code {d} (g : V.Carrier → U.Carrier → Prop) : Carrier V U d := .inr (.inr (.inl g))
abbrev index {d} (k : Fin (d+1)) : Carrier V U d := .inr (.inr (.inr k))

noncomputable def projL {d} : Carrier V U d → V.Carrier
  | .inl a => a
  | .inr _ => Classical.arbitrary _
noncomputable def projR {d} : Carrier V U d → U.Carrier
  | .inr (.inl b) => b
  | _ => Classical.arbitrary _

def graph {d} (p x y : Carrier V U d) := ∃ g a b,
  p = code V U g ∧ x = left V U a ∧ y = right V U b ∧ g a b

theorem graph_code {d} (g : V.Carrier → U.Carrier → Prop) (x y : Carrier V U d) :
    graph V U (code V U g) x y ↔ ∃ a b, x = left V U a ∧ y = right V U b ∧ g a b := by
  simp [graph,code]

noncomputable def world (F : Finset (RelSymbol R)) (d : ℕ) : World (Aux R) where
  Carrier := Carrier V U d
  inhabited := inferInstance
  rel := fun {_} sym xs => match sym with
    | .copy false r => V.rel r (projL V U ∘ xs)
    | .copy true r => U.rel r (projR V U ∘ xs)
    | .domain false => ∃ a, xs 0 = left V U a
    | .domain true => ∃ b, xs 0 = right V U b
    | .level none => False
    | .level (some k) => ∃ g, xs 0 = code V U g ∧ @AtLevel (lang (Subvocab F)) V.Carrier U.Carrier
        (V.reduct (includeRel F)).structureOn (U.reduct (includeRel F)).structureOn d k g
    | .graph => graph V U (xs 0) (xs 1) (xs 2)

variable {V U} {F : Finset (RelSymbol R)} {d : ℕ}
local notation "W" => world V U F d

theorem left_nonempty : Nonempty (domainOf W (.domain false)) :=
  ⟨⟨left V U (Classical.arbitrary _),_,rfl⟩⟩
theorem right_nonempty : Nonempty (domainOf W (.domain true)) :=
  ⟨⟨right V U (Classical.arbitrary _),_,rfl⟩⟩

noncomputable def leftIso : V.Carrier ≃[lang R] (sideWorld W false left_nonempty).Carrier where
  toFun a := ⟨left V U a,a,rfl⟩
  invFun x := projL V U x.val
  left_inv _ := rfl
  right_inv x := by
    obtain ⟨a,ha⟩ := x.property
    exact Subtype.ext ((congrArg (fun z => left V U (projL V U z)) ha).trans ha.symm)
  map_fun' f := nomatch f
  map_rel' _ _ := Iff.rfl

noncomputable def rightIso : U.Carrier ≃[lang R] (sideWorld W true right_nonempty).Carrier where
  toFun b := ⟨right V U b,b,rfl⟩
  invFun x := projR V U x.val
  left_inv _ := rfl
  right_inv x := by
    obtain ⟨b,hb⟩ := x.property
    exact Subtype.ext ((congrArg (fun z => right V U (projR V U z)) hb).trans hb.symm)
  map_fun' f := nomatch f
  map_rel' _ _ := Iff.rfl

theorem start (eq : reductProfile F d V = reductProfile F d U) :
    ∃ p, marked W (.level (some 0)) p := by
  obtain ⟨g,hg⟩ := initial_level (L := lang (Subvocab F))
    (M := (V.reduct (includeRel F)).Carrier) (N := (U.reduct (includeRel F)).Carrier) eq
  exact ⟨code V U g,g,rfl,hg⟩

theorem stepAt {k} (lt : k < d) : StepAt W F k (k+1 : ℕ) := by
  rintro _ ⟨g,rfl,hg⟩
  let V' := V.reduct (includeRel F)
  let U' := U.reduct (includeRel F)
  have lvl : @AtLevel (lang (Subvocab F)) V'.Carrier U'.Carrier V'.structureOn U'.structureOn d k g := hg
  have iso := level_good lvl
  have edge_iff (q : V.Carrier → U.Carrier → Prop) (x y : Carrier V U d) :
      linked W (code V U q) x y ↔ ∃ a b, x = left V U a ∧ y = right V U b ∧ q a b :=
    graph_code V U q x y
  have extendEdge {q : V.Carrier → U.Carrier → Prop} (inc : ∀ a b, g a b → q a b) :
      ∀ x y, linked W (code V U g) x y → linked W (code V U q) x y := by
    intro x y h
    obtain ⟨a,b,rfl,rfl,hab⟩ := (edge_iff _ _ _).1 h
    exact (edge_iff _ _ _).2 ⟨_,_,rfl,rfl,inc _ _ hab⟩
  constructor
  · constructor
    · intro a b x y ax by'
      obtain ⟨a',x',rfl,rfl,hax⟩ := (edge_iff _ _ _).1 ax
      obtain ⟨b',y',rfl,rfl,hby⟩ := (edge_iff _ _ _).1 by'
      constructor
      · intro heq
        exact congrArg (right V U) ((iso.equality hax hby).1 (Sum.inl.inj heq))
      · intro heq
        exact congrArg (left V U) ((iso.equality hax hby).2 (Sum.inl.inj (Sum.inr.inj heq)))
    · intro r hr xs ys hx
      choose a b ha hb hab using fun i => (edge_iff _ _ _).1 (hx i)
      have hrel := iso.relation (⟨r.2,hr⟩ : Subvocab F r.1) a b hab
      change V.rel r.2 (projL V U ∘ xs) ↔ U.rel r.2 (projR V U ∘ ys)
      rwa [show projL V U ∘ xs = a by funext i; exact congrArg (projL V U) (ha i),
        show projR V U ∘ ys = b by funext i; exact congrArg (projR V U) (hb i)]
  · constructor
    · rintro _ ⟨a,rfl⟩
      obtain ⟨q,hq,inc,b,mem⟩ := level_forth lvl lt a
      exact ⟨code V U q,right V U b,⟨q,rfl,hq⟩,⟨b,rfl⟩,extendEdge inc,
        (edge_iff _ _ _).2 ⟨a,b,rfl,rfl,mem⟩⟩
    · rintro _ ⟨b,rfl⟩
      obtain ⟨q,hq,inc,a,mem⟩ := level_back lvl lt b
      exact ⟨code V U q,left V U a,⟨q,rfl,hq⟩,⟨a,rfl⟩,extendEdge inc,
        (edge_iff _ _ _).2 ⟨a,b,rfl,rfl,mem⟩⟩

end Witness
end Lindstrom.Encoding
