module
public import Lindstrom.ExecutableAtoms

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom.FiniteCompare
variable {L : Language} {M N : Type*} [L.Structure M] [L.Structure N]
variable {d n k : ℕ} {xs : Fin k → M} {ys : Fin k → N}

abbrev RelationDecision (L : Language) (M : Type*) [L.Structure M] :=
  ∀ {a : ℕ} (r : L.Relations a) (args : Fin a → M), Decidable (Structure.RelMap r args)

/-- A returned formula is true on the left and false on the right. -/
structure Separator (d n : ℕ) (xs : Fin k → M) (ys : Fin k → N) where
  formula : L.BoundedFormula Empty k
  rank : quantifierRank formula ≤ n
  depth : formulaTermDepth formula ≤ d
  trueLeft : formula.Realize Empty.elim xs
  falseRight : ¬ formula.Realize Empty.elim ys

/-- Only the branch tag and the counterexample, when present, are data. -/
inductive Verdict (P : Prop) (Witness : Type*) where
  | agrees : P → Verdict P Witness
  | differs : Witness → Verdict P Witness

abbrev Result (d n : ℕ) (xs : Fin k → M) (ys : Fin k → N) :=
  Verdict (NativeProfile.profile (L := L) d n xs = NativeProfile.profile d n ys)
    (Separator (L := L) d n xs ys)

private theorem rank_not (p : L.BoundedFormula Empty k) : quantifierRank p.not = quantifierRank p :=
  Nat.max_zero _
private theorem termDepth_not (p : L.BoundedFormula Empty k) :
    formulaTermDepth p.not = formulaTermDepth p := Nat.max_zero _
private theorem rank_conj (p q : L.BoundedFormula Empty k) :
    quantifierRank (p ⊓ q) = max (quantifierRank p) (quantifierRank q) := by
  change quantifierRank (p.imp q.not).not = _
  rw [rank_not,quantifierRank,rank_not]
private theorem rank_ex (p : L.BoundedFormula Empty (k+1)) :
    quantifierRank p.ex = quantifierRank p + 1 := by
  change quantifierRank p.not.all.not = quantifierRank p + 1
  rw [rank_not,quantifierRank,rank_not]

def Separator.swap (s : Separator (L := L) d n xs ys) : Separator (L := L) d n ys xs :=
  ⟨s.formula.not,by rw [rank_not]; exact s.rank,
    by rw [termDepth_not]; exact s.depth,
    (BoundedFormula.realize_not).2 s.falseRight,
    fun h => (BoundedFormula.realize_not).1 h s.trueLeft⟩

def Result.swap (r : Result (L := L) d n xs ys) : Result (L := L) d n ys xs :=
  match r with
  | .agrees h => .agrees h.symm
  | .differs s => .differs s.swap

def Result.formula? (r : Result (L := L) d n xs ys) : Option (L.BoundedFormula Empty k) :=
  match r with
  | .agrees _ => none
  | .differs s => some s.formula

private def atomDecision [DecidableEq M] (rel : RelationDecision L M) (xs : Fin k → M)
    (a : NativeProfile.Atom L d k) : Decidable ((NativeProfile.test d a).Realize Empty.elim xs) :=
  match a with
  | .inl (p,q) => inferInstanceAs (Decidable
      (p.val.realize (Sum.elim Empty.elim xs) = q.val.realize (Sum.elim Empty.elim xs)))
  | .inr ⟨r,ts⟩ => rel r.2 (fun i => (ts i).val.realize (Sum.elim Empty.elim xs))

private def testAtom [DecidableEq M] [DecidableEq N]
    (lm : RelationDecision L M) (ln : RelationDecision L N) (a : NativeProfile.Atom L d k) :
    Verdict ((NativeProfile.test d a).Realize Empty.elim xs ↔ (NativeProfile.test d a).Realize Empty.elim ys)
      (Separator (L := L) d 0 xs ys) := by
  let p := NativeProfile.test d a
  let _ : Decidable (p.Realize Empty.elim xs) := atomDecision lm xs a
  let _ : Decidable (p.Realize Empty.elim ys) := atomDecision ln ys a
  if hm : p.Realize Empty.elim xs then
    if hn : p.Realize Empty.elim ys then
      exact .agrees (iff_of_true hm hn)
    else
      exact .differs ⟨p,(NativeProfile.rank_test a).le,NativeProfile.depth_test a,hm,hn⟩
  else
    if hn : p.Realize Empty.elim ys then
      exact .differs (Separator.swap ⟨p,(NativeProfile.rank_test a).le,NativeProfile.depth_test a,hn,hm⟩)
    else
      exact .agrees (iff_of_false hm hn)

private def scanAtoms [DecidableEq M] [DecidableEq N] (lm : RelationDecision L M)
    (ln : RelationDecision L N) : (tests : List (NativeProfile.Atom L d k)) →
    Verdict (∀ a ∈ tests, (NativeProfile.test d a).Realize Empty.elim xs ↔
      (NativeProfile.test d a).Realize Empty.elim ys) (Separator (L := L) d 0 xs ys)
  | [] => .agrees (by simp)
  | a :: rest =>
    match testAtom lm ln a with
    | .differs s => .differs s
    | .agrees h =>
      match scanAtoms lm ln rest with
      | .differs s => .differs s
      | .agrees t => .agrees (by
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact h
        · exact t b hb)

private def compareAtoms [DecidableEq M] [DecidableEq N] (signature : Signature L)
    (lm : RelationDecision L M) (ln : RelationDecision L N) :
    Verdict (AtomicBasis.atomicType (NativeProfile.test (L := L) d) xs =
      AtomicBasis.atomicType (NativeProfile.test (L := L) d) ys) (Separator (L := L) d 0 xs ys) :=
  match scanAtoms lm ln (atoms signature d k) with
  | .agrees h => .agrees (Set.ext fun a => h a (mem_atoms signature a))
  | .differs s => .differs s

/-- A formula for one left position that rejects every listed reply. -/
private structure Obstruction (d n : ℕ) (xs : Fin k → M) (ys : Fin k → N) (a : M) (replies : List N) where
  formula : L.BoundedFormula Empty (k+1)
  rank : quantifierRank formula ≤ n
  depth : formulaTermDepth formula ≤ d
  trueLeft : formula.Realize Empty.elim (Fin.snoc xs a)
  rejects : ∀ b ∈ replies, ¬ formula.Realize Empty.elim (Fin.snoc ys b)

private def scanReplies (a : M) (reply : ∀ b : N, Result (L := L) d n (Fin.snoc xs a) (Fin.snoc ys b)) :
    (replies : List N) → Verdict (∃ b ∈ replies,
      NativeProfile.profile (L := L) d n (Fin.snoc xs a) = NativeProfile.profile d n (Fin.snoc ys b))
      (Obstruction (L := L) d n xs ys a replies)
  | [] => .differs ⟨⊤,Nat.zero_le _,Nat.zero_le _,by simp,by simp⟩
  | b :: rest =>
    match reply b with
    | .agrees h => .agrees ⟨b,List.mem_cons_self,h⟩
    | .differs s =>
      match scanReplies a reply rest with
      | .agrees h => .agrees (by
        obtain ⟨b,hb,eq⟩ := h
        exact ⟨b,List.mem_cons_of_mem _ hb,eq⟩)
      | .differs t =>
        .differs ⟨s.formula ⊓ t.formula,
          (rank_conj _ _).trans_le (max_le s.rank t.rank),
          (depth_conj _ _).trans_le (max_le s.depth t.depth),
          BoundedFormula.realize_inf.2 ⟨s.trueLeft,t.trueLeft⟩,by
            intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · exact fun h => s.falseRight (BoundedFormula.realize_inf.1 h).1
            · exact fun h => t.rejects x hx (BoundedFormula.realize_inf.1 h).2⟩

private def scanMoves (right : Enumeration N)
    (reply : ∀ (a : M) (b : N), Result (L := L) d n (Fin.snoc xs a) (Fin.snoc ys b)) :
    (moves : List M) → Verdict (∀ a ∈ moves, ∃ b : N,
      NativeProfile.profile (L := L) d n (Fin.snoc xs a) = NativeProfile.profile d n (Fin.snoc ys b))
      (Separator (L := L) d (n+1) xs ys)
  | [] => .agrees (by simp)
  | a :: rest =>
    match scanReplies a (reply a) right.elements with
    | .differs o => .differs ⟨o.formula.ex,
        (rank_ex _).trans_le (Nat.succ_le_succ o.rank),(depth_ex _).trans_le o.depth,
        BoundedFormula.realize_ex.2 ⟨a,o.trueLeft⟩,
        fun h => by
          obtain ⟨b,hb⟩ := BoundedFormula.realize_ex.1 h
          exact o.rejects b (right.complete b) hb⟩
    | .agrees h =>
      match scanMoves right reply rest with
      | .differs s => .differs s
      | .agrees t => .agrees (by
          intro b hb
          rcases List.mem_cons.1 hb with rfl | hb
          · obtain ⟨c,_,eq⟩ := h
            exact ⟨c,eq⟩
          · exact t b hb)

private theorem profile_succ_eq
    (h : AtomicBasis.atomicType (NativeProfile.test (L := L) d) xs =
      AtomicBasis.atomicType (NativeProfile.test (L := L) d) ys)
    (forth : ∀ a : M, ∃ b : N,
      NativeProfile.profile (L := L) d n (Fin.snoc xs a) = NativeProfile.profile d n (Fin.snoc ys b))
    (back : ∀ b : N, ∃ a : M,
      NativeProfile.profile (L := L) d n (Fin.snoc ys b) = NativeProfile.profile d n (Fin.snoc xs a)) :
    NativeProfile.profile (L := L) d (n+1) xs = NativeProfile.profile d (n+1) ys := by
  refine congrArg₂ Prod.mk h (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := forth a
    exact ⟨b,hb.symm⟩
  · rintro _ ⟨b,rfl⟩
    obtain ⟨a,ha⟩ := back b
    exact ⟨a,ha.symm⟩

/-- Compare a pointed pair of finite structures by descending through their
possible replies. The output carries either agreement or an oriented separator. -/
@[no_expose] def compare [DecidableEq M] [DecidableEq N] (signature : Signature L)
    (left : Enumeration M) (right : Enumeration N) (lm : RelationDecision L M) (ln : RelationDecision L N)
    (d : ℕ) : (n : ℕ) → {k : ℕ} → (xs : Fin k → M) → (ys : Fin k → N) → Result (L := L) d n xs ys
  | 0, _, xs, ys =>
    match compareAtoms (xs := xs) (ys := ys) signature lm ln with
    | .agrees h => .agrees h
    | .differs s => .differs s
  | n+1, _, xs, ys =>
    match compareAtoms (xs := xs) (ys := ys) (d := d) signature lm ln with
    | .differs s => .differs ⟨s.formula,s.rank.trans (Nat.zero_le _),s.depth,s.trueLeft,s.falseRight⟩
    | .agrees h =>
      let replies (a : M) (b : N) :=
        compare signature left right lm ln d n (Fin.snoc xs a) (Fin.snoc ys b)
      match scanMoves right replies left.elements with
      | .differs s => .differs s
      | .agrees forth =>
        match scanMoves left (fun b a => (replies a b).swap) right.elements with
        | .differs s => .differs s.swap
        | .agrees back =>
          .agrees (profile_succ_eq h (fun a => forth a (left.complete a)) (fun b => back b (right.complete b)))

theorem Result.none_iff (r : Result (L := L) d n xs ys) :
    r.formula? = none ↔ NativeProfile.profile (L := L) d n xs = NativeProfile.profile d n ys := by
  cases r with
  | agrees h => exact ⟨fun _ => h,fun _ => rfl⟩
  | differs s =>
    constructor
    · intro eq
      cases eq
    · intro h
      exact False.elim (s.falseRight
        ((NativeProfile.profile_preserves s.formula xs ys h s.rank s.depth).1 s.trueLeft))

theorem Result.some_correct (r : Result (L := L) d n xs ys) {φ : L.BoundedFormula Empty k}
    (h : r.formula? = some φ) :
    quantifierRank φ ≤ n ∧ formulaTermDepth φ ≤ d ∧
      φ.Realize Empty.elim xs ∧ ¬ φ.Realize Empty.elim ys := by
  cases r with
  | agrees h' => cases h
  | differs s =>
    change some s.formula = some φ at h
    cases Option.some.inj h
    exact ⟨s.rank,s.depth,s.trueLeft,s.falseRight⟩

/-- Compare closed sentences. Use `none` for agreement and `some φ` for
a first-order sentence true only in the left input. -/
def compareSentence [DecidableEq M] [DecidableEq N] (signature : Signature L)
    (left : Enumeration M) (right : Enumeration N) (lm : RelationDecision L M) (ln : RelationDecision L N)
    (d n : ℕ) : Option L.Sentence :=
  (compare signature left right lm ln d n Fin.elim0 Fin.elim0).formula?

theorem compareSentence_none_iff [DecidableEq M] [DecidableEq N] (signature : Signature L)
    (left : Enumeration M) (right : Enumeration N) (lm : RelationDecision L M) (ln : RelationDecision L N)
    (d n : ℕ) :
    compareSentence signature left right lm ln d n = none ↔
      ∀ φ : L.Sentence, quantifierRank φ ≤ n → formulaTermDepth φ ≤ d →
        (Sentence.Realize M φ ↔ Sentence.Realize N φ) := by
  let _ := signature.finite_symbols
  unfold compareSentence
  rw [Result.none_iff,NativeProfile.profile_eq_iff_bounded_agreement]
  simp only [EF.sentence_realize_iff_zero]

theorem compareSentence_some_correct [DecidableEq M] [DecidableEq N] (signature : Signature L)
    (left : Enumeration M) (right : Enumeration N) (lm : RelationDecision L M) (ln : RelationDecision L N)
    {d n : ℕ} {φ : L.Sentence} (h : compareSentence signature left right lm ln d n = some φ) :
    quantifierRank φ ≤ n ∧ formulaTermDepth φ ≤ d ∧ Sentence.Realize M φ ∧ ¬ Sentence.Realize N φ := by
  obtain ⟨rank,depth,yes,no⟩ := Result.some_correct (compare signature left right lm ln d n _ _) h
  exact ⟨rank,depth,(EF.sentence_realize_iff_zero φ).1 yes,fun h => no ((EF.sentence_realize_iff_zero φ).2 h)⟩

end Lindstrom.FiniteCompare

