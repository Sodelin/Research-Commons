import PacketBothFTC
import FreePlan
set_option autoImplicit false
namespace KinkReverseFTC
open ModulusZone (Value)
open WindowSlope (le)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open RelationalTail (Family Supply Cauchy Late Lower Upper lower_cutoff)
open NamedGraph (Agree constant)
open MovingWindow (Near atom)
open EndpointMotion (add)
open OrientedCut (neg)
open AdjacentSplice (Same)
open MixedMesh (base stage)
open OrdinaryTag (ordinary)
open WindowPacket (Packet)
variable {a b c : Value} {j : Int}

private theorem castLe {i j : Nat} (p : i≤j) : Int.ofNat i≤Int.ofNat j := by
  induction p with
  | refl => exact refl _
  | @step j _ ih =>
    have t := orderJoin ih (weak (show (0:Int)<1 from positive 0))
    rw [Int.add_zero] at t
    exact t

private theorem local_near (p : Packet a b) (hj : 0<j) :
    ∃ n, ∀ z, Late (base (WindowPacket.G p) a b) n z → Near j z (PacketMeshExact.increment p a b) := by
  obtain ⟨e,he,u⟩ := PacketMeshExact.uniform p j hj
  obtain ⟨i,ei⟩ := oneRep he
  change e=stage i at ei
  refine ⟨i,?_⟩
  rintro z ⟨l,il,g,r⟩
  have h : stage i≤stage l := orderJoin (castLe il) (refl _)
  exact u _ (ei.symm ▸ h) a b z (refl _) (refl _) ⟨g,r⟩

def graph (p : Packet a b) (q : Packet b c) :=
  FreeSeam.glue b (WindowPacket.G p) (WindowPacket.G q)

def increment (p : Packet a b) (q : Packet b c) := add (q.val c) (neg (p.val a))

theorem increment_splice (p : Packet a b) (q : Packet b c) (e : Same (p.val b) (q.val b)) :
    Same (add (PacketMeshExact.increment p a b) (PacketMeshExact.increment q b c)) (increment p q) := by
  unfold PacketMeshExact.increment increment
  have t := GaugeReplay.carryAdd
    (show Same (add (p.val b) (neg (p.val a))) (add (q.val b) (neg (p.val a))) from GaugeReplay.carryAdd e rfl)
    (show Same (add (q.val c) (neg (q.val b))) _ from rfl)
  refine AdjacentSplice.same_trans t ?_
  rw [Spike.Stack.assoc,←Spike.Stack.assoc (neg (p.val a)),Spike.Stack.symV (neg (p.val a)),←Spike.Stack.assoc]
  exact Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel _ _

theorem base_exact (p : Packet a b) (q : Packet b c) (ab : lt a b) (bc : lt b c)
    (seam : Same (p.val b) (q.val b)) :
    Supply (base (graph p q) a c) ∧ Cauchy (base (graph p q) a c) ∧
    Agree (base (graph p q) a c) (constant (increment p q)) := by
  have g := PacketBothFTC.dense p
  have h := PacketBothFTC.dense q
  obtain ⟨⟨_,s,w,_,_⟩,_⟩ := FreePlan.join
    (FreePlan.continuous ab g (PacketBothFTC.uniform p)) (FreePlan.continuous bc h (PacketBothFTC.uniform q))
  refine ⟨s,w,?_⟩
  have near (j : Int) (hj : 0<j) : ∃ n, ∀ v, Late (base (graph p q) a c) n v → Near j v (increment p q) := by
    have j2 : 0<2*j := mulPos (show (0:Int)<2 from positive 1) hj
    have j4 : 0<2*(2*j) := mulPos (show (0:Int)<2 from positive 1) j2
    obtain ⟨l,f⟩ := local_near p j4
    obtain ⟨r,g'⟩ := local_near q j4
    obtain ⟨n,u⟩ := NamedContinuity.close_of_agree (show Agree _ _ from ⟨w,w⟩) j2
    obtain ⟨x,y,hx,hy,z⟩ := FreeAddition.exact (weak ab) (weak bc) g h (n+(l+r))
    have h1 := f x (lower_cutoff (Nat.le_trans (Nat.le_add_right l r) (Nat.le_add_left (l+r) n)) hx)
    have h2 := g' y (lower_cutoff (Nat.le_trans (Nat.le_add_left r l) (Nat.le_add_left (l+r) n)) hy)
    have h3 : Near (2*j) (add x y) (add (PacketMeshExact.increment p a b) (PacketMeshExact.increment q b c)) :=
      ⟨CircleCompletion.joinNear h1.1 h2.1,CircleCompletion.joinNear h1.2 h2.2⟩
    refine ⟨n,fun v hv => ?_⟩
    have t := TubeAtlas.near_join (u v _ hv (lower_cutoff (Nat.le_add_right n (l+r)) z)) h3
    have e := increment_splice p q seam
    exact ⟨fun d => t.1 (GaugeReplay.carrySep rfl e.symm d),fun d => t.2 (GaugeReplay.carrySep e.symm rfl d)⟩
  constructor <;> intro j hj <;> obtain ⟨n,t⟩ := near j hj <;> refine ⟨n,?_⟩
  · rintro v _ hv ⟨_,_,rfl⟩
    exact (t v hv).2
  rintro _ v ⟨_,_,rfl⟩ hv
  exact (t v hv).1

theorem ordinary_exact (p : Packet a b) (q : Packet b c) (ab : lt a b) (bc : lt b c)
    (seam : Same (p.val b) (q.val b)) :
    Supply (ordinary (graph p q) a c) ∧ CutShape.IsCut (ordinary (graph p q) a c) ∧
    ∀ z, (Lower (ordinary (graph p q) a c) z ↔ Lower (constant (increment p q)) z) ∧
      (Upper (ordinary (graph p q) a c) z ↔ Upper (constant (increment p q)) z) := by
  have ac := CutHost.embed.mp (CutHost.trans (CutHost.embed.mpr ab) (CutHost.embed.mpr bc))
  obtain ⟨s,w,e⟩ := base_exact p q ab bc seam
  obtain ⟨t,k⟩ := (OrdinarySqueeze.criterion ac).mpr ⟨s,CleanCut.cut s w⟩
  refine ⟨t,k,fun z=>?_⟩
  have r := OrdinarySqueeze.agreement t k z
  have h := FixedSorted.both s (show Supply (constant (increment p q)) from fun n=>⟨_,n,Nat.le_refl _,rfl⟩) e z
  exact ⟨r.1.trans h.1,r.2.trans h.2⟩

#print axioms increment_splice
#print axioms base_exact
#print axioms ordinary_exact

def localize (p : PolynomialPacket.Packet) : Packet a b :=
  ⟨p.val,p.sec,p.respect,p.diagonal,fun x y _ _ =>p.change x y,p.modulus a b⟩

def left : Packet (atom (-1)) (atom 0) := localize (HornerPacket.packet [atom 0])
def right : Packet (atom 0) (atom 1) := localize (HornerPacket.packet [atom 0,atom 1])

theorem fixture :
    Supply (ordinary (graph left right) (atom (-1)) (atom 1)) ∧
    CutShape.IsCut (ordinary (graph left right) (atom (-1)) (atom 1)) ∧
    ∀ z, (Lower (ordinary (graph left right) (atom (-1)) (atom 1)) z ↔ Lower (constant (atom 1)) z) ∧
      (Upper (ordinary (graph left right) (atom (-1)) (atom 1)) z ↔ Upper (constant (atom 1)) z) := by
  have t := ordinary_exact left right (show lt (atom (-1)) (atom 0) from (by change (-1:Int)<0; decide))
    (show lt (atom 0) (atom 1) from (by change (0:Int)<1; decide)) (show Same (left.val (atom 0)) (right.val (atom 0)) from rfl)
  exact t

theorem two_ordinates : graph left right (atom 0) (atom 0) ∧ graph left right (atom 0) (atom 1) :=
  ⟨.inl ⟨refl _,rfl⟩,.inr ⟨refl _,rfl⟩⟩

#print axioms fixture
#print axioms two_ordinates

theorem graph_formula (x v : Value) :
    graph left right x v ↔
      (le x (atom 0) ∧ Same (atom 0) v) ∨ (le (atom 0) x ∧ Same (atom 1) v) := by
  change (le x (atom 0) ∧ Same ((add (atom 0) (RealLinear.mul x (atom 0)))) v) ∨
      (le (atom 0) x ∧ Same (FiniteHornerSecant.secant x x [atom 0,atom 1]) v) ↔ _
  have az (z : Int) : 0+z=z := by rw [comm,Int.add_zero]
  have mz (z : Int) : z*0=0 := by rw [timesComm,zeroTimes]
  have e : Same (add (atom 0) (RealLinear.mul x (atom 0))) (atom 0) := by
    dsimp only [Same,add,AdjacentSplice.plus,RealLinear.mul,atom]
    rw [zeroTimes,mz,zeroTimes,Int.add_zero,zeroTimes,zeroTimes]
  have f : Same (FiniteHornerSecant.secant x x [atom 0,atom 1]) (atom 1) := by
    dsimp only [Same,FiniteHornerSecant.secant,FiniteHornerModulus.eval,add,AdjacentSplice.plus,RealLinear.mul,atom]
    have one (z : Int) : z*1=z := by rw [timesComm,Int.one_mul]
    rw [one,zeroTimes,Int.one_mul,one,az,Int.one_mul,one,mz,az,mz,zeroTimes,Int.add_zero,one]
  constructor
  · rintro (⟨p,q⟩|⟨p,q⟩)
    · exact .inl ⟨p,AdjacentSplice.same_trans e.symm q⟩
    exact .inr ⟨p,AdjacentSplice.same_trans f.symm q⟩
  rintro (⟨p,q⟩|⟨p,q⟩)
  · exact .inl ⟨p,AdjacentSplice.same_trans e q⟩
  exact .inr ⟨p,AdjacentSplice.same_trans f q⟩

#print axioms graph_formula
end KinkReverseFTC
