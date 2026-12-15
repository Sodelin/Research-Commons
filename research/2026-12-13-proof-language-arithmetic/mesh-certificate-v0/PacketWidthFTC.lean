import WidthRemainderFTC
import PacketBothFTC
set_option autoImplicit false
namespace PacketWidthFTC
open ModulusZone (Value)
open RationalDensity (Graph Dense Uniform)
open WindowPacket (Packet)
open WindowOscillation (InWindow)
open WindowSlope (le area)
open CutAudit (lt)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open RelationalTail (Sep)
open MovingWindow (Near)
open SignedOrderCore PairArithmetic
open LengthWeightedGrid (inverse_rank)
open OrdinaryFreeSeam (Integrates)
open RealWindow (Span readings)
open CompletedPacket (increment)
variable {a b x y t u v : Value} {H : Graph}

def Admitted (p : Packet a b) (H : Graph) :=
  ∀ t w, InWindow t a b → H t w → Same (p.sec t t) w

private theorem high_add (x : Value) (m : Int) (hm : 0<m) :
    GaugeBalls.high x m hm = add x (inverse_rank m hm) := by
  dsimp only [GaugeBalls.high,add,AdjacentSplice.plus,inverse_rank]
  congr 1
  · rw [timesComm m x.v,Int.one_mul]
  · exact timesComm _ _

private theorem cap {m : Int} (hm : 0<m) (n : Near m x y) :
    le x (add y (inverse_rank m hm)) ∧ le y (add x (inverse_rank m hm)) := by
  have a := ((GaugeBalls.interval hm).mpr n).2
  have b := ((GaugeBalls.interval hm).mpr ⟨n.2,n.1⟩).2
  rw [high_add] at a b
  exact ⟨weak a,weak b⟩

private theorem scale_le (xy : lt x y) (uv : le u v) : le (area x y u) (area x y v) := by
  have d : 0<AdjacentSplice.delta y x := (gap _ _).mp xy
  have f : AdjacentSplice.delta y x * (u.v*v.d) ≤ AdjacentSplice.delta y x * (v.v*u.d) := scale d uv
  have q := scale (mulPos y.pos x.pos) f
  dsimp only [le,area]
  simp only [slide,timesComm,switch] at q ⊢
  exact q

theorem width_local (p : Packet a b) (h : Admitted p H) : WidthRemainderFTC.LocalWidth p.val H a b := by
  intro m hm
  obtain ⟨n,md⟩ := p.modulus m hm
  have hn : 0<Int.ofNat n+1 := positive n
  refine ⟨Int.ofNat n+1,hn,?_⟩
  intro x y t w ax yb xy fine xt ty tag
  have hx : InWindow x a b := ⟨ax,Spike.Stack.transV (weak xy) yb⟩
  have hy : InWindow y a b := ⟨Spike.Stack.transV ax (weak xy),yb⟩
  have ht : InWindow t a b := ⟨Spike.Stack.transV ax xt,Spike.Stack.transV ty yb⟩
  have xt' : Near (Int.ofNat n+1) x t :=
    ⟨fun e=>fine (CutMesh.right hn ty e),fun e=>noLt xt (RelationalTail.pos hn e)⟩
  have yt' : Near (Int.ofNat n+1) y t :=
    ⟨fun e=>noLt ty (RelationalTail.pos hn e),fun e=>fine (CutMesh.left hn xt e)⟩
  have s := md x y t t hx hy ht ht xt' yt'
  have o := h t w ht tag
  have s' : Near m (p.sec x y) w :=
    ⟨fun q=>s.1 (GaugeReplay.carrySep rfl o.symm q),fun q=>s.2 (GaugeReplay.carrySep o.symm rfl q)⟩
  have ⟨p1,p2⟩ := cap hm s'
  have exact' := p.change x y hx hy
  exact ⟨GaugeReplay.carryLe rfl
    (same_trans (GaugeLedger.linear _ _ _ _) (GaugeReplay.carryAdd exact' rfl)) (scale_le xy p2),
    GaugeReplay.carryLe exact' (GaugeLedger.linear _ _ _ _) (scale_le xy p1)⟩

theorem uniform (p : Packet a b) (h : Admitted p H) : Uniform H a b := by
  intro j hj
  obtain ⟨i,f⟩ := p.modulus j hj
  refine ⟨_,positive i,?_⟩
  intro x y v w ax xb ay yb g r e
  have z := f x x y y ⟨ax,xb⟩ ⟨ax,xb⟩ ⟨ay,yb⟩ ⟨ay,yb⟩ e e
  have t := h x v ⟨ax,xb⟩ g
  have u := h y w ⟨ay,yb⟩ r
  exact ⟨fun s=>z.1 (GaugeReplay.carrySep t.symm u.symm s),
    fun s=>z.2 (GaugeReplay.carrySep u.symm t.symm s)⟩

theorem integrable (p : Packet a b) (ab : lt a b) (h : Admitted p H) (d : Dense H a b) : Integrates H a b := by
  have s := OrdinaryTag.supply.mpr ⟨ab,d⟩
  exact ⟨s,((OrdinarySqueeze.criterion ab).mpr
    ⟨OrdinarySqueeze.promote s,CleanCut.cut (OrdinarySqueeze.promote s) (MixedMesh.cauchy (weak ab) (uniform p h))⟩).2⟩

theorem represented (p : Packet a b) (ab : lt a b) (h : Admitted p H) (d : Dense H a b)
    {X Y : CutHost.Point} (s : Span a b X Y) :
    NamedGraph.Agree (readings H a b X Y)
      (PrimitiveIncrement.difference (RationalCancellationTransfer.image p.val a b Y)
        (RationalCancellationTransfer.image p.val a b X)) :=
  WidthRemainderFTC.local_represented (integrable p ab h d) (width_local p h) s

theorem concrete (p : Packet a b) (ab : lt a b) {X Y : CutHost.Point} (s : Span a b X Y) :
    NamedGraph.Agree (readings (WindowPacket.G p) a b X Y)
      (PrimitiveIncrement.difference (RationalCancellationTransfer.image p.val a b Y)
        (RationalCancellationTransfer.image p.val a b X)) :=
  represented p ab (fun _ _ _ h=>h) (PacketBothFTC.dense p) s

theorem guarded_quotient (cs ds : List Value) (ab : lt a b) {n : Int} (hn : 0<n)
    (guard : ∀ z, InWindow z a b → RationalProgram.Away n (FiniteHornerModulus.eval z ds))
    {X Y : CutHost.Point} (s : Span a b X Y) :
    NamedGraph.Agree (readings (QuotientPacket.slope cs ds) a b X Y)
      (PrimitiveIncrement.difference (RationalCancellationTransfer.image (QuotientPacket.val cs ds) a b Y)
        (RationalCancellationTransfer.image (QuotientPacket.val cs ds) a b X)) :=
  concrete (QuotientPacket.packet cs ds hn guard) ab s

#print axioms guarded_quotient
#print axioms width_local
#print axioms uniform
#print axioms integrable
#print axioms represented
#print axioms concrete
end PacketWidthFTC
