module
public import Lindstrom.NativeProjectiveFiniteness
public import Lindstrom.GuardedArithmeticCode

@[expose] public section
open FirstOrder FirstOrder.Language

namespace Lindstrom.Native
universe u v w s
open FiniteArithmetic.MarkedCodec (Marker VocabularyWithMarker)

abbrev WithArithmetic (L : Language.{u,v}) := L.sum (lang FiniteArithmetic.Symbol.{v})

variable {L : Language.{u,v}} {A : Logic.{u,v,w,s}}

/-- The arithmetic language with its unary marker is embedded into the
native auxiliary language. The input has no function symbols. -/
def markedArithmeticMap (p : L.Relations 1) : lang VocabularyWithMarker.{v} →ᴸ WithArithmetic L where
  onFunction := fun {_} f => nomatch f
  onRelation := fun {_} r => match r with
    | .inl .mark => .inl p
    | .inr r => .inr r

def markerWorld (V : Model.{u,v,w} L) (p : L.Relations 1) : World.{v,w} Marker :=
  ⟨V.Carrier,V.nonempty,fun {_} .mark xs => V.structureOn.RelMap p xs⟩

def arithmeticWorld (M : Model.{u,v,w} (WithArithmetic L)) (p : L.Relations 1) :
    World.{v,w} VocabularyWithMarker :=
  ⟨M.Carrier,M.nonempty,fun {_} r => M.structureOn.RelMap ((markedArithmeticMap p).onRelation r)⟩

def guardedArithmeticSentence (p : L.Relations 1) (ψ : (lang FiniteArithmetic.Symbol.{v}).Sentence) :
    (WithArithmetic L).Sentence :=
  (markedArithmeticMap p).onSentence (guardedInput Marker.mark ψ)

/-- Restrict the arithmetic reduct. No restriction of the original
native structure to the unary projection is needed. -/
theorem realize_guardedArithmeticSentence (M : Model.{u,v,w} (WithArithmetic L))
    (p : L.Relations 1) (h : Nonempty (UnaryDomain (M.reduct LHom.sumInl) p))
    (ψ : (lang FiniteArithmetic.Symbol.{v}).Sentence) :
    Sentence.Realize M.Carrier (guardedArithmeticSentence p ψ) ↔
      Sentence.Realize (projected (arithmeticWorld M p) Marker.mark h).Carrier ψ := by
  let : (lang VocabularyWithMarker.{v}).Structure M.Carrier := (arithmeticWorld M p).structureOn
  let : (markedArithmeticMap p).IsExpansionOn M.Carrier :=
    { map_onRelation := fun _ _ => rfl }
  exact ((markedArithmeticMap p).realize_onSentence M.Carrier (guardedInput Marker.mark ψ)).trans
    (realize_guardedInput (arithmeticWorld M p) Marker.mark h ψ)

/-- Insert the finite-model input on the selected subset, keeping all
native interpretations on the full carrier. -/
def insertArithmetic (V : Model.{u,v,w} L) (p : L.Relations 1)
    (U : World.{v,w} FiniteArithmetic.Symbol) (e : U.Carrier ≃ UnaryDomain V p) :
    Model.{u,v,w} (WithArithmetic L) :=
  let W := Lindstrom.insertInput (markerWorld V p) Marker.mark U e
  ⟨V.Carrier,V.nonempty,{
    funMap := fun {_} f xs => match f with
      | .inl f => V.structureOn.funMap f xs
      | .inr f => nomatch f
    RelMap := fun {_} r xs => match r with
      | .inl r => V.structureOn.RelMap r xs
      | .inr r => W.rel (.inr r) xs }⟩

theorem insertArithmetic_reduct (V : Model.{u,v,w} L) (p : L.Relations 1)
    (U : World.{v,w} FiniteArithmetic.Symbol) (e : U.Carrier ≃ UnaryDomain V p) :
    (insertArithmetic V p U e).reduct LHom.sumInl = V := rfl

theorem insertArithmetic_world (V : Model.{u,v,w} L) (p : L.Relations 1)
    (U : World.{v,w} FiniteArithmetic.Symbol) (e : U.Carrier ≃ UnaryDomain V p) :
    arithmeticWorld (insertArithmetic V p U e) p =
      Lindstrom.insertInput (markerWorld V p) Marker.mark U e := by
  have h : (fun n => @(arithmeticWorld (insertArithmetic V p U e) p).rel n) =
      (fun n => @(Lindstrom.insertInput (markerWorld V p) Marker.mark U e).rel n) := by
    funext n r xs
    cases r with
    | inl r => cases r; rfl
    | inr r => rfl
  exact congrArg (fun r => World.mk V.Carrier V.nonempty (fun {n} => r n)) h

theorem finiteValid_iff_nativeGuarded {p : L.Relations 1} {χ : A.Sentence L}
    (hχ : ProjectivelyDefinesFiniteness p χ) (ψ : (lang FiniteArithmetic.Symbol.{v}).Sentence) :
    FiniteValid.{v,w} FiniteArithmetic.Symbol ψ ↔
    ∀ M : Model (WithArithmetic L), A.Holds χ (M.reduct LHom.sumInl) →
      Sentence.Realize M.Carrier (guardedArithmeticSentence p ψ) := by
  constructor
  · intro h M hm
    obtain ⟨hne,hfin⟩ := hχ.1 (M.reduct LHom.sumInl) hm
    exact (realize_guardedArithmeticSentence M p hne ψ).2 (h _ hfin)
  · intro h U hU
    let := Fintype.ofFinite U.Carrier
    have hn : 0 < Fintype.card U.Carrier := Fintype.card_pos
    let d := Fintype.card U.Carrier - 1
    obtain ⟨V,hV,⟨f⟩⟩ := hχ.2 d
    let e := ((Fintype.equivFin U.Carrier).trans (finCongr (show Fintype.card U.Carrier = d+1 by
      dsimp [d]; omega))).trans f
    let M := insertArithmetic V p U e
    have hM : A.Holds χ (M.reduct LHom.sumInl) := hV
    let hin : Nonempty (UnaryDomain (M.reduct LHom.sumInl) p) := e.nonempty_congr.mp inferInstance
    have model := (realize_guardedArithmeticSentence M p hin ψ).1 (h M hM)
    have e' := Lindstrom.insertInputIso (markerWorld V p) Marker.mark U e
    have eWorld := insertArithmetic_world V p U e
    have hr (W : World VocabularyWithMarker.{v}) :
        (∃ hne : Nonempty (domainOf W (.inl Marker.mark)),
          Sentence.Realize (projected W Marker.mark hne).Carrier ψ) →
          (∀ hne : Nonempty (domainOf W (.inl Marker.mark)),
            Sentence.Realize (projected W Marker.mark hne).Carrier ψ) := by
      rintro ⟨_,hs⟩ _
      exact hs
    have decoded : ∃ hne : Nonempty (domainOf (arithmeticWorld M p) (.inl Marker.mark)),
        Sentence.Realize (projected (arithmeticWorld M p) Marker.mark hne).Carrier ψ :=
      ⟨hin,model⟩
    change ∃ hne : Nonempty (domainOf (arithmeticWorld (insertArithmetic V p U e) p) (.inl Marker.mark)),
      Sentence.Realize (projected (arithmeticWorld (insertArithmetic V p U e) p) Marker.mark hne).Carrier ψ
      at decoded
    rw [eWorld] at decoded
    exact (StrongHomClass.realize_sentence e' ψ).2 (hr _ decoded _)

end Lindstrom.Native
