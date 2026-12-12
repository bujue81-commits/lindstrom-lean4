module
public import Lindstrom.RelationExpressions

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom

/-- Binary coding symbols used to decode partial maps. A pair code links to
one element on each side, and map codes are linked to their pair codes. -/
structure PairEncoding (R : Vocabulary) where
  leftSort : R 1
  rightSort : R 1
  leftLink : R 2
  rightLink : R 2
  member : R 2
  next : R 2

namespace PairEncoding
open RelationExpression
variable {R : Vocabulary}

def side (C : PairEncoding R) (right : Bool) : R 1 :=
  if right then C.rightSort else C.leftSort

def endpoint (C : PairEncoding R) (right : Bool) : RelationExpression R :=
  (atom (if right then C.rightLink else C.leftLink)).comp (.test (C.side right))

theorem eval_endpoint (C : PairEncoding R) (W : World R) (right : Bool) (p x : W.Carrier) :
    (C.endpoint right).Eval W p x ↔
      W.rel (if right then C.rightLink else C.leftLink) ![p,x] ∧
        W.rel (C.side right) (fun _ => x) := by
  unfold endpoint
  change (∃ y, W.rel _ ![p,y] ∧ (y = x ∧ W.rel _ (fun _ => y))) ↔ _
  constructor
  · rintro ⟨_,h,rfl,hs⟩
    exact ⟨h,hs⟩
  · rintro ⟨h,hs⟩
    exact ⟨x,h,rfl,hs⟩

/-- Decode the graph belonging to a map code. -/
def Graph (C : PairEncoding R) (W : World R) (f x y : W.Carrier) : Prop :=
  ∃ p, W.rel C.member ![f,p] ∧ (C.endpoint false).Eval W p x ∧ (C.endpoint true).Eval W p y

/-- Every pair code of the old map must also belong to its successor. -/
def extensionClause (C : PairEncoding R) : VariableFormula.Sentence R 3 :=
  inclusion ((atom C.next).converse.comp (.atom C.member)) (.atom C.member)

theorem realize_extension (C : PairEncoding R) (W : World R) :
    Sentence.Realize W.Carrier C.extensionClause.toFirstOrder ↔
      ∀ f g p, W.rel C.next ![f,g] → W.rel C.member ![f,p] → W.rel C.member ![g,p] := by
  rw [extensionClause, realize_inclusion]
  constructor
  · intro h f g p step mem
    exact h g p ⟨f,step,mem⟩
  · rintro h g p ⟨f,step,mem⟩
    exact h f g p step mem

theorem graph_extension (C : PairEncoding R) (W : World R)
    (h : Sentence.Realize W.Carrier C.extensionClause.toFirstOrder) {f g : W.Carrier}
    (step : W.rel C.next ![f,g]) :
    ∀ ⦃x y⦄, C.Graph W f x y → C.Graph W g x y := by
  rintro x y ⟨p,mem,hx,hy⟩
  exact ⟨p,(C.realize_extension W).1 h f g p step mem,hx,hy⟩

/-- On an edge from an old map to a map in the target level, cover the
specified side. A member of the new map must have both endpoints. -/
def coverageClause (C : PairEncoding R) (source target : R 1) (right : Bool) :
    VariableFormula.Sentence R 3 :=
  inclusion
    ((test source).comp (top.comp (.test (C.side right))))
    (((atom C.next).comp (.test target)).comp
      ((atom C.member).comp ((C.endpoint (!right)).domain.comp (C.endpoint right))))

theorem realize_coverage (C : PairEncoding R) (W : World R) (source target : R 1) (right : Bool) :
    Sentence.Realize W.Carrier (C.coverageClause source target right).toFirstOrder ↔
      ∀ f x, W.rel source (fun _ => f) → W.rel (C.side right) (fun _ => x) →
        ∃ g p y, W.rel C.next ![f,g] ∧ W.rel target (fun _ => g) ∧ W.rel C.member ![g,p] ∧
          (C.endpoint right).Eval W p x ∧ (C.endpoint (!right)).Eval W p y := by
  rw [coverageClause, realize_inclusion]
  constructor
  · intro h f x source target
    obtain ⟨g,⟨g',edge,rfl,level⟩,p,mem,p',⟨rfl,y,other⟩,here⟩ :=
      h f x ⟨f,⟨rfl,source⟩,x,trivial,rfl,target⟩
    exact ⟨g',p,y,edge,level,mem,here,other⟩
  · rintro h f x ⟨z,⟨hz,source⟩,w,_,hw,target⟩
    subst z
    subst w
    obtain ⟨g,p,y,edge,level,mem,here,other⟩ := h f x source target
    exact ⟨g,⟨g,edge,rfl,level⟩,p,mem,p,⟨rfl,y,other⟩,here⟩

/-- Three-variable sentences for extension and both directions of a step.
They imply the required extensions of the decoded graphs. -/
theorem graph_step (C : PairEncoding R) (W : World R) (source target : R 1)
    (inc : Sentence.Realize W.Carrier C.extensionClause.toFirstOrder)
    (forth : Sentence.Realize W.Carrier (C.coverageClause source target false).toFirstOrder)
    (back : Sentence.Realize W.Carrier (C.coverageClause source target true).toFirstOrder)
    {f : W.Carrier} (level : W.rel source (fun _ => f)) :
    (∀ x, W.rel C.leftSort (fun _ => x) →
      ∃ g y, W.rel target (fun _ => g) ∧ (∀ a b, C.Graph W f a b → C.Graph W g a b) ∧
        C.Graph W g x y) ∧
    (∀ y, W.rel C.rightSort (fun _ => y) →
      ∃ g x, W.rel target (fun _ => g) ∧ (∀ a b, C.Graph W f a b → C.Graph W g a b) ∧
        C.Graph W g x y) := by
  constructor
  · intro x hx
    obtain ⟨g,p,y,edge,atLevel,mem,hl,hr⟩ := (C.realize_coverage W source target false).1 forth f x level hx
    exact ⟨g,y,atLevel,fun _ _ h => C.graph_extension W inc edge h,⟨p,mem,hl,hr⟩⟩
  · intro y hy
    obtain ⟨g,p,x,edge,atLevel,mem,hr,hl⟩ := (C.realize_coverage W source target true).1 back f y level hy
    exact ⟨g,x,atLevel,fun _ _ h => C.graph_extension W inc edge h,⟨p,mem,hl,hr⟩⟩

/-- An endpoint is unique whenever it is present. -/
def endpointClause (C : PairEncoding R) (right : Bool) : VariableFormula.Sentence R 3 :=
  inclusion ((C.endpoint right).converse.comp (C.endpoint right)) .diagonal

theorem realize_endpointClause (C : PairEncoding R) (W : World R) (right : Bool) :
    Sentence.Realize W.Carrier (C.endpointClause right).toFirstOrder ↔
      ∀ p x y, (C.endpoint right).Eval W p x → (C.endpoint right).Eval W p y → x = y := by
  rw [endpointClause, realize_inclusion]
  constructor
  · intro h p x y hx hy
    exact h x y ⟨p,hx,hy⟩
  · rintro h x y ⟨p,hx,hy⟩
    exact h p x y hx hy

/-- Relate two pair codes whenever they belong to a common map code. -/
def commonMap (C : PairEncoding R) : RelationExpression R :=
  (atom C.member).converse.comp (.atom C.member)

/-- Pull a relation on a side back to a relation on pair codes. -/
def pullback (C : PairEncoding R) (right : Bool) (p : RelationExpression R) : RelationExpression R :=
  (C.endpoint right).comp (p.comp (C.endpoint right).converse)

theorem eval_pullback (C : PairEncoding R) (W : World R) (right : Bool) (p : RelationExpression R)
    (h : Sentence.Realize W.Carrier (C.endpointClause right).toFirstOrder)
    {a b x y : W.Carrier} (hx : (C.endpoint right).Eval W a x) (hy : (C.endpoint right).Eval W b y) :
    (C.pullback right p).Eval W a b ↔ p.Eval W x y := by
  have unique := (C.realize_endpointClause W right).1 h
  constructor
  · rintro ⟨x',hx',y',hs,hy'⟩
    rwa [unique a x' x hx' hx, unique b y' y hy' hy] at hs
  · intro hs
    exact ⟨x,hx,y,hs,hy⟩

/-- Two inclusion clauses express agreement on a relation between jointly
matched pairs. The diagonal expresses equality and tests express unary relations. -/
def preservationClauses (C : PairEncoding R) (p q : RelationExpression R) :
    VariableFormula.Sentence R 3 × VariableFormula.Sentence R 3 :=
  let l := C.pullback false p
  let r := C.pullback true q
  (inclusion (C.commonMap.meet l) r, inclusion (C.commonMap.meet r) l)

theorem graph_preserves (C : PairEncoding R) (W : World R) (p q : RelationExpression R)
    (leftUnique : Sentence.Realize W.Carrier (C.endpointClause false).toFirstOrder)
    (rightUnique : Sentence.Realize W.Carrier (C.endpointClause true).toFirstOrder)
    (lr : Sentence.Realize W.Carrier (C.preservationClauses p q).1.toFirstOrder)
    (rl : Sentence.Realize W.Carrier (C.preservationClauses p q).2.toFirstOrder)
    {f x x' y y' : W.Carrier} (first : C.Graph W f x y) (second : C.Graph W f x' y') :
    p.Eval W x x' ↔ q.Eval W y y' := by
  obtain ⟨a,ha,hax,hay⟩ := first
  obtain ⟨b,hb,hbx,hby⟩ := second
  have related : C.commonMap.Eval W a b := ⟨f,ha,hb⟩
  have left := C.eval_pullback W false p leftUnique hax hbx
  have right := C.eval_pullback W true q rightUnique hay hby
  have forward := (realize_inclusion W _ _).1 lr
  have backward := (realize_inclusion W _ _).1 rl
  exact ⟨fun h => right.1 (forward a b ⟨related,left.2 h⟩),
    fun h => left.1 (backward a b ⟨related,right.2 h⟩)⟩

/-- Completeness of the relation clauses when every member code has both endpoints. -/
theorem realize_preservation_of_graph (C : PairEncoding R) (W : World R) (p q : RelationExpression R)
    (leftUnique : Sentence.Realize W.Carrier (C.endpointClause false).toFirstOrder)
    (rightUnique : Sentence.Realize W.Carrier (C.endpointClause true).toFirstOrder)
    (total : ∀ f a, W.rel C.member ![f,a] →
      ∃ x y, (C.endpoint false).Eval W a x ∧ (C.endpoint true).Eval W a y)
    (preserves : ∀ f x x' y y', C.Graph W f x y → C.Graph W f x' y' →
      (p.Eval W x x' ↔ q.Eval W y y')) :
    Sentence.Realize W.Carrier (C.preservationClauses p q).1.toFirstOrder ∧
      Sentence.Realize W.Carrier (C.preservationClauses p q).2.toFirstOrder := by
  have agreement (a b : W.Carrier) (h : C.commonMap.Eval W a b) :
      (C.pullback false p).Eval W a b ↔ (C.pullback true q).Eval W a b := by
    obtain ⟨f,ha,hb⟩ := h
    obtain ⟨x,y,hax,hay⟩ := total f a ha
    obtain ⟨x',y',hbx,hby⟩ := total f b hb
    exact (C.eval_pullback W false p leftUnique hax hbx).trans
      ((preserves f x x' y y' ⟨a,ha,hax,hay⟩ ⟨b,hb,hbx,hby⟩).trans
        (C.eval_pullback W true q rightUnique hay hby).symm)
  exact ⟨(realize_inclusion W _ _).2 (fun a b h => (agreement a b h.1).1 h.2),
    (realize_inclusion W _ _).2 (fun a b h => (agreement a b h.1).2 h.2)⟩

end PairEncoding
end Lindstrom
