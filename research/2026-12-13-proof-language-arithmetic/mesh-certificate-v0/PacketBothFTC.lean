import PacketDiagonalControl
import RationalProgramFTC
import QuotientNamedCut
set_option autoImplicit false
namespace PacketBothFTC
open ModulusZone (Value)
open WindowSlope (le)
open CutAudit (lt)
open WindowPacket (Packet)
open WindowOscillation (InWindow)
open RelationalTail (Lower Upper)
open RationalDensity (Uniform Dense)
open RationalProgram (Result)
open RealGrid (guess)
open RealWindow (Span readings)
open FiniteIntervalBounds (Bounded)
open SignedOrderCore PairArithmetic
variable {a b : Value}

theorem dense (p : Packet a b) : Dense (WindowPacket.G p) a b :=
  fun x _ _ ax xb l r => ⟨x,p.sec x x,ax,xb,l,r,rfl⟩

theorem uniform (p : Packet a b) : Uniform (WindowPacket.G p) a b := by
  intro j hj
  obtain ⟨i,f⟩ := p.modulus j hj
  refine ⟨_,positive i,?_⟩
  intro x y v w ax xb ay yb g h e
  have t := f x x y y ⟨ax,xb⟩ ⟨ax,xb⟩ ⟨ay,yb⟩ ⟨ay,yb⟩ e e
  exact ⟨fun s => t.1 (GaugeReplay.carrySep g.symm h.symm s),
    fun s => t.2 (GaugeReplay.carrySep h.symm g.symm s)⟩

theorem forward (p : Packet a b) (ab : lt a b) : Result (WindowPacket.G p) a b := by
  let G := WindowPacket.G p
  have g := dense p
  have u := uniform p
  have d := OrdinaryTag.supply.mpr ⟨ab,g⟩
  have r := MixedMesh.cauchy (weak ab) u
  have b' := OrdinarySqueeze.promote d
  have t := ((OrdinarySqueeze.criterion ab).mpr ⟨b',CleanCut.cut b' r⟩).2
  exact ⟨d,t,fun _ _ span => RealWindow.restriction d t span,fun T e =>
    WindowFTC.derivative d t e (RationalDensity.thin (weak ab) g u T.L T.U ⟨T.core,e⟩)⟩

def change (a b : Value) (P : Value → Value) (X Y : CutHost.Point) :=
  PrimitiveIncrement.difference (NamedQuotient.name a b P (guess Y))
    (NamedQuotient.name a b P (guess X))

theorem centers {X Y : CutHost.Point} (s : Span a b X Y) : NamedContinuity.Center a b (guess X) ∧ NamedContinuity.Center a b (guess Y) :=
  ⟨⟨(RealGrid.ready X).1,(RealGrid.ready X).2,fun q hq => RealGrid.lower (s.1 q hq),
      fun q hq => RealGrid.upper (CutHost.right.mp (CutHost.trans s.2.1 (CutHost.right.mpr (s.2.2 q hq))))⟩,
   ⟨(RealGrid.ready Y).1,(RealGrid.ready Y).2,
      fun q hq => RealGrid.lower (CutHost.left.mp (CutHost.trans (CutHost.left.mpr (s.1 q hq)) s.2.1)),
      fun q hq => RealGrid.upper (s.2.2 q hq)⟩⟩

theorem endpoints (p : Packet a b) (ab : lt a b) (cP : CompletedPacket.ValueMod p.val a b)
    {X Y : CutHost.Point} (s : Span a b X Y) (q : Value) :
    (Lower (readings (WindowPacket.G p) a b X Y) q ↔ Lower (change a b p.val X Y) q) ∧
    (Upper (readings (WindowPacket.G p) a b X Y) q ↔ Upper (change a b p.val X Y) q) := by
  have r := (forward p ab).2.2.1 X Y s
  have c := centers s
  have sx := NamedQuotient.supply (weak ab) c.1 p.val
  have sy := NamedQuotient.supply (weak ab) c.2 p.val
  exact QuotientNamedCut.same_cuts r.1 (PrimitiveIncrement.supply sy sx)
    (CompletedPacket.completed p cP s) q

theorem both (p : Packet a b) (ab : lt a b) {M : Int} (hm : 0<M)
    (h : ∀ x, InWindow x a b → Bounded M (p.sec x x)) :
    Result (WindowPacket.G p) a b ∧ ∀ X Y, Span a b X Y → ∀ q : Value,
      (Lower (readings (WindowPacket.G p) a b X Y) q ↔ Lower (change a b p.val X Y) q) ∧
      (Upper (readings (WindowPacket.G p) a b X Y) q ↔ Upper (change a b p.val X Y) q) :=
  ⟨forward p ab,fun _ _ s q => endpoints p ab (PacketDiagonalControl.value_mod p hm h) s q⟩

#print axioms dense
#print axioms uniform
#print axioms forward
#print axioms centers
#print axioms endpoints
#print axioms both
end PacketBothFTC
