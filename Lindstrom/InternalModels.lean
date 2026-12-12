module
public import Lindstrom.Encoding
public import Lindstrom.PotentialIsomorphism

@[expose] public section
open FirstOrder FirstOrder.Language
open scoped FirstOrder
namespace Lindstrom.Encoding
universe u w s
variable {R : Vocabulary.{u}} {A : AbstractLogic.{u,w,s}}

def copyMap (s : Bool) (n : ℕ) (r : R n) : Aux R n := .copy s r
def sideWorld (W : World (Aux R)) (s : Bool) (hne : Nonempty (domainOf W (.domain s))) : World R :=
  (World.pack _ (domainOf W (.domain s))).reduct (copyMap s)

def Opposes (A : AbstractLogic) (φ : A.Sentence R) (W : World (Aux R)) :=
  ∃ h₀ h₁, A.Holds φ (sideWorld W false h₀) ∧ ¬ A.Holds φ (sideWorld W true h₁)

def Describes (A : AbstractLogic) {S} (P : World S → Prop) :=
  ∃ φ : A.Sentence S, ∀ W, A.Holds φ W ↔ P W

theorem Describes.and {S} {P Q : World S → Prop} (hp : Describes A P) (hq : Describes A Q)
    (hb : A.BoolClosed) : Describes A (fun W => P W ∧ Q W) := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq⟩ := hq
  obtain ⟨r,hr⟩ := hb.2 _ p q
  exact ⟨r,fun W => (hr W).trans (and_congr (hp W) (hq W))⟩

theorem clause_describes {S} (hf : A.FO_LE) (p : Clause S Empty) :
    Describes A (fun W => p.eval W default) := by
  obtain ⟨φ,hφ⟩ := hf _ p.formula
  exact ⟨φ,fun W => (hφ W).trans (p.sentence_correct W)⟩

theorem opposes_describes (he : A.ExpansionInvariant) (hr : Relativization A)
    (hb : A.BoolClosed) (hf : A.FO_LE) (φ : A.Sentence R) :
    Describes A (Opposes A φ) := by
  have side (s : Bool) : ∃ p : A.Sentence (Aux R), ∀ W h,
      A.Holds p W ↔ A.Holds φ (sideWorld W s h) := by
    obtain ⟨f,hf⟩ := he _ _ (copyMap s) (fun n _ _ h => by cases h; rfl) φ
    obtain ⟨p,hp⟩ := hr _ (.domain s) f
    exact ⟨p,fun W h => (hp W h).trans (hf _)⟩
  obtain ⟨p,hp⟩ := side false
  obtain ⟨q,hq⟩ := side true
  obtain ⟨neg,hneg⟩ := hb.1 _ q
  let dom (s : Bool) : Clause (Aux R) Empty := Clause.ex (unary (.domain s) newVar)
  have d (s : Bool) : Describes A (fun W : World (Aux R) => Nonempty (domainOf W (.domain s))) := by
    obtain ⟨f,h⟩ := clause_describes hf (dom s)
    refine ⟨f,fun W => (h W).trans ?_⟩
    exact ⟨fun ⟨x,hx⟩ => ⟨⟨x,hx⟩⟩,fun ⟨x⟩ => ⟨x,x.property⟩⟩
  have hpq := (Describes.and (A := A) (P := A.Holds p) (Q := A.Holds neg)
    ⟨p,fun _ => Iff.rfl⟩ ⟨neg,fun _ => Iff.rfl⟩ hb)
  obtain ⟨f,hf⟩ := ((d false).and (d true) hb).and hpq hb
  refine ⟨f,fun W => (hf W).trans ?_⟩
  exact ⟨fun ⟨⟨a,b⟩,l,r⟩ => ⟨a,b,(hp W a).1 l,fun h => (hneg W).1 r ((hq W b).2 h)⟩,
    fun ⟨a,b,l,r⟩ => ⟨⟨a,b⟩,(hp W a).2 l,(hneg W).2 (fun h => r ((hq W b).1 h))⟩⟩

def GoodAt (W : World (Aux R)) (F : Finset (RelSymbol R)) (p : W.Carrier) :=
  (∀ a b x y, linked W p a x → linked W p b y → (a=b ↔ x=y)) ∧
  ∀ r ∈ F, ∀ xs ys, (∀ i, linked W p (xs i) (ys i)) →
    (W.rel (.copy false r.2) xs ↔ W.rel (.copy true r.2) ys)

def StepAt (W : World (Aux R)) (F : Finset (RelSymbol R)) (i j : Option ℕ) :=
  ∀ p, marked W (.level i) p → GoodAt W F p ∧ ExtendsAt W false j p ∧ ExtendsAt W true j p

theorem eval_step (W : World (Aux R)) (F : Finset (RelSymbol R)) (i j : Option ℕ) :
    (step F i j).eval W default ↔ StepAt W F i j := by
  simp only [step, Clause.all, Clause.imp, Clause.conj, eval_good, eval_extend]
  rfl

/-- Reinterpret the reserved active predicate, leaving the two side structures unchanged. -/
def markActive (W : World (Aux R)) (P : W.Carrier → Prop) : World (Aux R) where
  Carrier := W.Carrier
  inhabited := W.inhabited
  rel := fun {_} r xs => match r with
    | .level none => P (xs 0)
    | .level (some k) => W.rel (.level (some k)) xs
    | .domain s => W.rel (.domain s) xs
    | .copy s r => W.rel (.copy s r) xs
    | .graph => W.rel .graph xs

/-- Reinterpret the reserved predicate as the union of all actual levels. -/
def activate (W : World (Aux R)) : World (Aux R) :=
  markActive W (fun p => ∃ k : ℕ, marked W (.level (some k)) p)

theorem activate_step {W : World (Aux R)} {F : Finset (RelSymbol R)}
    (h : ∀ k : ℕ, StepAt W F k (k+1 : ℕ)) : StepAt (activate W) F none none := by
  rintro p ⟨k,hk⟩
  obtain ⟨good,left,right⟩ := h k p hk
  refine ⟨good,?_,?_⟩
  · intro a ha
    obtain ⟨q,b,hq,hb,inc,link⟩ := left a ha
    exact ⟨q,b,⟨k+1,hq⟩,hb,inc,link⟩
  · intro b hb
    obtain ⟨q,a,hq,ha,inc,link⟩ := right b hb
    exact ⟨q,a,⟨k+1,hq⟩,ha,inc,link⟩

theorem active_potentiallyIsomorphic {W : World (Aux R)} {F : Finset (RelSymbol R)}
    (h₀ : Nonempty (domainOf W (.domain false))) (h₁ : Nonempty (domainOf W (.domain true)))
    (hi : ∃ p, marked W (.level none) p) (hs : StepAt W F none none) :
    ((sideWorld W false h₀).reduct (includeRel F)).PotentiallyIsomorphic
      ((sideWorld W true h₁).reduct (includeRel F)) := by
  let V := (sideWorld W false h₀).reduct (includeRel F)
  let U := (sideWorld W true h₁).reduct (includeRel F)
  let P := {p : W.Carrier // marked W (.level none) p}
  have : Nonempty P := ⟨⟨hi.choose,hi.choose_spec⟩⟩
  let G (p : P) (a : V.Carrier) (b : U.Carrier) := linked W p a.val b.val
  refine ⟨PartialIsoSystem.of_family (L := lang (Subvocab F)) G ?_ ?_ ?_⟩
  · intro p
    obtain ⟨he,hr⟩ := (hs _ p.property).1
    constructor
    · intro a b x y hax hby
      exact Subtype.ext_iff.trans ((he a.val b.val x.val y.val hax hby).trans Subtype.ext_iff.symm)
    · intro n r xs ys hG
      exact hr ⟨n,r.val⟩ r.property _ _ hG
  · intro p a
    obtain ⟨q,b,hq,hb,inc,link⟩ := (hs _ p.property).2.1 a.val a.property
    exact ⟨⟨q,hq⟩,fun _ _ => inc _ _,⟨b,hb⟩,link⟩
  · intro p b
    obtain ⟨q,a,hq,ha,inc,link⟩ := (hs _ p.property).2.2 b.val b.property
    exact ⟨⟨q,hq⟩,fun _ _ => inc _ _,⟨a,ha⟩,link⟩

theorem active_iso {W : World (Aux R)} [Countable W.Carrier] {F : Finset (RelSymbol R)}
    (h₀ : Nonempty (domainOf W (.domain false))) (h₁ : Nonempty (domainOf W (.domain true)))
    (hi : ∃ p, marked W (.level none) p) (hs : StepAt W F none none) :
    Nonempty (((sideWorld W false h₀).reduct (includeRel F)).Carrier ≃[lang (Subvocab F)]
      ((sideWorld W true h₁).reduct (includeRel F)).Carrier) := by
  let V := (sideWorld W false h₀).reduct (includeRel F)
  let U := (sideWorld W true h₁).reduct (includeRel F)
  let : Countable V.Carrier := inferInstanceAs (Countable (domainOf W (.domain false)))
  let : Countable U.Carrier := inferInstanceAs (Countable (domainOf W (.domain true)))
  exact (World.potentiallyIsomorphic_iff_iso_of_countable (V := V) (U := U)).1
    (active_potentiallyIsomorphic h₀ h₁ hi hs)

end Lindstrom.Encoding
