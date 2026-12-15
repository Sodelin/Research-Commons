import HornerPacket
import FiniteHornerDerivative
set_option autoImplicit false
namespace FiniteHornerRecovery
open ModulusZone (Value)
open WindowSlope (le)
open AdjacentSplice (Same same_trans Sat)
open RelationalTail (Family Late Cauchy Supply Lower Upper)
open WindowAddition (window)
open FiniteHornerModulus (eval)

def derivativeGraph (cs : List Value) (x y : Value) :=
  Same (eval x (FiniteHornerDerivative.derivative cs)) y

theorem graph (cs : List Value) (x y : Value) :
    PolynomialPacket.G (HornerPacket.packet cs) x y ↔ derivativeGraph cs x y := by
  have q := FiniteHornerDerivative.diagonal x cs
  exact ⟨fun h=>same_trans q.symm h,fun h=>same_trans q h⟩

theorem window_mono {G H : Value → Value → Prop} {a b x : Value} {n : Nat}
    (e : ∀ x y, G x y → H x y) (w : window G a b n x) : window H a b n x := by
  obtain ⟨p,pa,pb,A,fine,rfl⟩ := w
  have ok (i : Nat) (hi : i<p.last) :
      Sat H ⟨A.tag i,p.stock,p.stockPos⟩ ⟨A.val i,A.S,A.pos⟩ := by
    obtain ⟨u,v,t,k,l⟩ := A.valid i hi
    exact ⟨u,v,e _ _ t,k,l⟩
  exact ⟨p,pa,pb,⟨A.S,A.pos,A.h,A.tag,A.val,A.inside,A.mesh,ok⟩,fine,rfl⟩

theorem transport {P : Value → Family} {G H : Value → Value → Prop} {a b : Value}
    (g : ∀ x y, G x y ↔ H x y) (s : Supply (window G a b))
    (p : GaugeOrdinary.Conclusion P G a b) : GaugeOrdinary.Conclusion P H a b := by
  have f {n x} (h : Late (window G a b) n x) : Late (window H a b) n x := by
    obtain ⟨i,k,t⟩ := h
    exact ⟨i,k,window_mono (fun x y => (g x y).mp) t⟩
  have r {n x} (h : Late (window H a b) n x) : Late (window G a b) n x := by
    obtain ⟨i,k,t⟩ := h
    exact ⟨i,k,window_mono (fun x y => (g x y).mpr) t⟩
  have sh : Supply (window H a b) := fun n => let ⟨x,h⟩ := s n; ⟨x,f h⟩
  have ch : Cauchy (window H a b) := by
    intro k hk
    obtain ⟨i,w⟩ := p.1 k hk
    exact ⟨i,fun x y q t=>w x y (r q) (r t)⟩
  refine ⟨ch,CleanCut.cut sh ch,?_⟩
  intro x
  have low : Lower (window H a b) x ↔ Lower (window G a b) x :=
    ⟨fun ⟨k,h,i,z⟩=>⟨k,h,i,fun y t=>z y (f t)⟩,fun ⟨k,h,i,z⟩=>⟨k,h,i,fun y t=>z y (r t)⟩⟩
  have high : Upper (window H a b) x ↔ Upper (window G a b) x :=
    ⟨fun ⟨k,h,i,z⟩=>⟨k,h,i,fun y t=>z y (f t)⟩,fun ⟨k,h,i,z⟩=>⟨k,h,i,fun y t=>z y (r t)⟩⟩
  exact ⟨low.trans (p.2.2 x).1,high.trans (p.2.2 x).2⟩

theorem ordinary (cs : List Value) {a b : Value} (ab : le a b) :
    GaugeOrdinary.Conclusion (PolynomialPacket.P (HornerPacket.packet cs)) (derivativeGraph cs) a b := by
  let p := HornerPacket.packet cs
  have q := GaugeWindow.supplied ab (FiniteTiltFTC.adapted ab (HornerPacket.atlas cs ab))
    (PolynomialPacket.supplied p a b)
  have e : Supply (window (PolynomialPacket.G p) a b) :=
    fun n => let ⟨x,h⟩ := q n; ⟨x,GaugeWindow.inclusion h⟩
  exact transport (graph cs) e (HornerPacket.ordinary cs ab)

#print axioms graph
#print axioms window_mono
#print axioms transport
#print axioms ordinary
end FiniteHornerRecovery
