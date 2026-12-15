import QuotientNamedCut
import CleanCut
import NamedQuotient
set_option autoImplicit false
namespace CleanQuotientNamedCut
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy)
open WindowSlope (le)
open NamedGraph (Agree)
open NamedContinuity (Center)
open WindowOscillation (InWindow)
open FiniteHornerModulus (eval)
open RationalProgram (Away)

def point {X : Family} (s : Supply X) (c : Cauchy X) : CutHost.Point :=
  CutHost.value (CleanCut.cut s c)

theorem congr {X Y : Family} (sx : Supply X) (sy : Supply Y)
    (cx : Cauchy X) (cy : Cauchy Y) (e : Agree X Y) :
    CutHost.Same (point sx cx) (point sy cy) :=
  QuotientNamedCut.same_cuts sx sy e

def quotient {a b : Value} {X : Family} {n : Int} (cs ds : List Value) (ab : le a b)
    (hn : 0<n) (h : ∀ x, InWindow x a b → Away n (eval x ds)) (cx : Center a b X) :
    CutHost.Point :=
  let f := NamedQuotient.completion cs ds ab hn h cx
  point f.1 f.2.1

theorem quotient_congr {a b : Value} {X Y : Family} {n : Int}
    (cs ds : List Value) (ab : le a b)
    (hn : 0<n) (h : ∀ x, InWindow x a b → Away n (eval x ds))
    (cx : Center a b X) (cy : Center a b Y) (e : Agree X Y) :
    CutHost.Same (quotient cs ds ab hn h cx) (quotient cs ds ab hn h cy) := by
  have f := NamedQuotient.completion cs ds ab hn h cx
  have g := NamedQuotient.completion cs ds ab hn h cy
  exact congr f.1 g.1 f.2.1 g.2.1 (f.2.2.2 Y _ cy g.2.2.1 e)

#print axioms point
#print axioms congr
#print axioms quotient
#print axioms quotient_congr
end CleanQuotientNamedCut
