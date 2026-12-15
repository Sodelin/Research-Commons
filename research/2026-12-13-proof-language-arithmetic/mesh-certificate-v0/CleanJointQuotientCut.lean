import CleanQuotientNamedCut
import NamedJointQuotient
set_option autoImplicit false
namespace CleanJointQuotientCut
open ModulusZone (Value)
open RelationalTail (Family)
open WindowSlope (le)
open NamedContinuity (Center)
open NamedGraph (Agree)
open RationalProgram (Away)
open FiniteHornerModulus (eval)
open WindowOscillation (InWindow)
open CleanQuotientNamedCut (point congr)
variable {a b : Value} {X Y U V : Family} {n : Int}

def divided (cs ds : List Value) (ab : le a b) (hn : 0<n)
    (h : ∀ x, InWindow x a b → Away n (eval x ds)) (cx : Center a b X) (cy : Center a b Y) :
    CutHost.Point :=
  let f := NamedJointQuotient.completion cs ds ab hn h cx cy
  point f.1 f.2

theorem divided_congr (cs ds : List Value) (ab : le a b) (hn : 0<n)
    (h : ∀ x, InWindow x a b → Away n (eval x ds))
    (cx : Center a b X) (cy : Center a b Y) (cu : Center a b U) (cv : Center a b V)
    (xu : Agree X U) (yv : Agree Y V) :
    CutHost.Same (divided cs ds ab hn h cx cy) (divided cs ds ab hn h cu cv) := by
  have f := NamedJointQuotient.completion cs ds ab hn h cx cy
  have g := NamedJointQuotient.completion cs ds ab hn h cu cv
  exact congr f.1 g.1 f.2 g.2 (NamedJointQuotient.congr cs ds hn h cx cy cu cv xu yv)

def checked (cs ds : List Value) (ab : le a b) {s : RationalProgram.Tree}
    (ok : RationalProgram.verify a b s (.recip n (QuotientPacket.expression ds)) = true)
    (cx : Center a b X) (cy : Center a b Y) : CutHost.Point :=
  let p := NamedJointQuotient.checked cs ds ab ok cx cy
  point p.1 p.2

#print axioms divided
#print axioms divided_congr
#print axioms checked
end CleanJointQuotientCut
