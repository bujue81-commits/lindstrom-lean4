module
public import Lindstrom.GraphSystem
public import Lindstrom.SemanticTypes

@[expose] public section
open FirstOrder FirstOrder.Language
namespace Lindstrom
variable {L : Language} {M N : Type*} [L.Structure M] [L.Structure N]

def tupleGraph {k : ℕ} (xs : Fin k → M) (ys : Fin k → N) (a : M) (b : N) :=
  ∃ i, xs i = a ∧ ys i = b

theorem profile_atomic {n k : ℕ} {xs : Fin k → M} {ys : Fin k → N}
    (h : profile (L := L) n xs = profile n ys) : atomicType (L := L) xs = atomicType ys := by
  cases n with
  | zero => exact h
  | succ n => exact congrArg Prod.fst h

theorem tupleGraph_good {n k : ℕ} {xs : Fin k → M} {ys : Fin k → N}
    (h : profile (L := L) n xs = profile n ys) : IsPartialIso (L := L) (tupleGraph xs ys) := by
  have same := Set.ext_iff.1 (profile_atomic h)
  constructor
  · rintro _ _ _ _ ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩
    exact same (.inl (i,j))
  · intro m r as bs hg
    choose idx ha hb using hg
    have heq := same (.inr ⟨⟨m,r⟩,idx⟩)
    change Structure.RelMap r (fun j => xs (idx j)) ↔ Structure.RelMap r (fun j => ys (idx j)) at heq
    simpa only [ha,hb] using heq

def AtLevel (L : Language) {M N : Type*} [L.Structure M] [L.Structure N]
    (height k : ℕ) (g : M → N → Prop) :=
  ∃ (xs : Fin k → M) (ys : Fin k → N),
    profile (L := L) (height-k) xs = profile (height-k) ys ∧ g = tupleGraph xs ys

theorem initial_level {d} (h : profile (L := L) d (Fin.elim0 : Fin 0 → M) =
    profile d (Fin.elim0 : Fin 0 → N)) : ∃ g, AtLevel (M := M) (N := N) L d 0 g :=
  ⟨_,Fin.elim0,Fin.elim0,h,rfl⟩

theorem level_good {d k} {g : M → N → Prop} (h : AtLevel L d k g) :
    IsPartialIso (L := L) g := by
  obtain ⟨xs,ys,eq,rfl⟩ := h
  exact tupleGraph_good eq

theorem tupleGraph_extends {k} (xs : Fin k → M) (ys : Fin k → N) (a : M) (b : N) :
    (∀ x y, tupleGraph xs ys x y → tupleGraph (Fin.snoc xs a) (Fin.snoc ys b) x y) ∧
    tupleGraph (Fin.snoc xs a) (Fin.snoc ys b) a b := by
  constructor
  · rintro _ _ ⟨i,rfl,rfl⟩
    exact ⟨i.castSucc,Fin.snoc_castSucc _ _ _,Fin.snoc_castSucc _ _ _⟩
  · exact ⟨Fin.last _,Fin.snoc_last _ _,Fin.snoc_last _ _⟩

theorem level_forth {d k} {g : M → N → Prop} (h : AtLevel L d k g) (lt : k < d) (a : M) :
    ∃ q, AtLevel L d (k+1) q ∧ (∀ x y, g x y → q x y) ∧ ∃ b, q a b := by
  obtain ⟨xs,ys,eq,rfl⟩ := h
  rw [show d-k = (d-(k+1))+1 by omega] at eq
  obtain ⟨b,eq'⟩ := match_extension eq a
  obtain ⟨inc,mem⟩ := tupleGraph_extends xs ys a b
  exact ⟨_,⟨_,_,eq'.symm,rfl⟩,inc,b,mem⟩

theorem level_back {d k} {g : M → N → Prop} (h : AtLevel L d k g) (lt : k < d) (b : N) :
    ∃ q, AtLevel L d (k+1) q ∧ (∀ x y, g x y → q x y) ∧ ∃ a, q a b := by
  obtain ⟨xs,ys,eq,rfl⟩ := h
  rw [show d-k = (d-(k+1))+1 by omega] at eq
  obtain ⟨a,eq'⟩ := match_extension eq.symm b
  obtain ⟨inc,mem⟩ := tupleGraph_extends xs ys a b
  exact ⟨_,⟨_,_,eq',rfl⟩,inc,a,mem⟩

end Lindstrom
