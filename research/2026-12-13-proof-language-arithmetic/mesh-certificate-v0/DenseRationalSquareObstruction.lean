import RationalSquareObstruction1555
import DenseConstantIntegral1600
set_option autoImplicit false
namespace DenseRationalSquareObstruction
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open RationalDensity (Graph Dense)
open RationalSquareObstruction (OddTag twiceOddStock squarePulled)
open WindowSlope (le area)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open MovingWindow (atom)
open OrdinaryFreeSeam (Integrates)
open OrdinaryTag (Sum ordinary)
open RelationalTail (Supply)
variable {x y z : Value}

private theorem lelt (h : le x y) (q : lt y z) : lt x z := by
  have f := scale z.pos h
  have g := ltScale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact weakStrict f g

private theorem ltle (h : lt x y) (q : le y z) : lt x z := by
  have f := ltScale z.pos h
  have g := scale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact tri f g

theorem odd_between (l u : Value) (p : 0≤l.v) (h : lt l u) :
    ∃ t,lt l t ∧ lt t u ∧ OddTag t := by
  let c : Int := 4*l.v+2
  let n : Int := c*u.d+1
  have cp : 0≤4*l.v := Int.mul_nonneg (by decide) p
  have hc : 0<c := weakStrict cp (Int.lt_add_of_pos_right _ (by decide : (0:Int)<2))
  have hn : 0<n := by
    dsimp [n]
    have k := mulPos hc u.pos
    exact weakStrict (weak k) (Int.lt_add_of_pos_right _ (by decide : (0:Int)<1))
  let a : Nat := 2*(n*l.v+l.v).toNat+1
  let b : Nat := 4*(n*l.d).toNat+1
  have ap : a%2=1 := Nat.mul_add_mod 2 _ 1
  have bp : b%2=1 := by
    change (4*(n*l.d).toNat+1)%2=1
    rw [show (4:Nat)=2*2 from rfl,Nat.mul_assoc]
    exact Nat.mul_add_mod 2 _ 1
  have bh : 0<b := Nat.zero_lt_succ _
  let t := twiceOddStock a b bh
  have va : t.v = (4*n)*l.v+c := by
    have na : 0≤n*l.v+l.v :=
      Int.add_nonneg (Int.mul_nonneg (weak hn) p) p
    change Int.ofNat (2*a) = _
    dsimp [a,c]
    rw [Int.natCast_mul,Int.natCast_add,Int.natCast_mul,Int.toNat_of_nonneg na]
    change 2*(2*(n*l.v+l.v)+1) = 4*n*l.v+(4*l.v+2)
    rw [slide 4 n,distribute 2 _ 1,←slide 2 2,show (2:Int)*2=4 from rfl,distribute 4,asc,Int.mul_one]
  have vb : t.d = (4*n)*l.d+1 := by
    have nb : 0≤n*l.d := weak (mulPos hn l.pos)
    change Int.ofNat b = _
    dsimp [b]
    rw [Int.natCast_add,Int.natCast_mul,Int.toNat_of_nonneg nb,Int.mul_assoc]
    rfl
  have lo : lt l t := by
    change l.v*t.d < t.v*l.d
    rw [va,vb,Int.mul_add,Int.add_mul,Int.mul_one,
      show l.v*(4*n*l.d) = (4*n*l.v)*l.d by rw [timesComm l.v,slide (4*n) l.d, timesComm l.d l.v,←slide]]
    have cl : c ≤ c*l.d := by
      have d : (1:Int)≤l.d := Int.lt_iff_add_one_le.mp l.pos
      have f := Int.mul_le_mul_of_nonneg_left d (weak hc)
      rw [Int.mul_one] at f
      exact f
    have lc : l.v < c := by
      have l4 := Int.mul_le_mul_of_nonneg_right (show (1:Int)≤4 by decide) p
      rw [Int.one_mul] at l4
      exact weakStrict l4 (Int.lt_add_of_pos_right _ (by decide : (0:Int)<2))
    exact Int.add_lt_add_left (tri lc cl) _
  have hi : lt t u := by
    change t.v*u.d < u.v*t.d
    rw [va,vb, (Int.add_mul ((4*n)*l.v) c u.d),
      (Int.mul_add u.v ((4*n)*l.d) 1),Int.mul_one,
      slide (4*n) l.v u.d,
      switch u.v (4*n) l.d]
    have s : l.v*u.d+1≤u.v*l.d := by
      exact Int.lt_iff_add_one_le.mp h
    have f := Int.mul_le_mul_of_nonneg_left s (weak (mulPos (by decide : (0:Int)<4) hn))
    rw [Int.mul_add,Int.mul_one] at f
    have up : 0<u.v := by
      have ne := Int.mul_nonneg p (weak u.pos)
      have g : 0<u.v*l.d := weakStrict ne h
      exact ltUnscale l.pos (by rw [timesComm l.d 0,zeroTimes,timesComm l.d u.v]; exact g)
    have e : n ≤ 4*n := by
      have f := Int.mul_le_mul_of_nonneg_right (show (1:Int)≤4 by decide) (weak hn)
      rw [Int.one_mul] at f
      exact f
    have cn : c*u.d<n := Int.lt_add_of_pos_right _ (by decide : (0:Int)<1)
    exact tri (Int.add_lt_add_left (tri cn e) _)
      (tri f (by apply Int.le_of_lt; exact Int.lt_add_of_pos_right _ up))
  exact ⟨t,lo,hi,a,b,bh,ap,bp,rfl⟩

def graph (c : Value) : Graph := fun t w=>OddTag t ∧ Same w c

private theorem trim_left {t p q : Value} (pt : lt p t) (at' : le (atom 1) t)
    (tb : le t (atom 4)) (tq : lt t q) :
    ∃ l, 0≤l.v ∧ le (atom 1) l ∧ le p l ∧ lt l (atom 4) ∧ lt l q := by
  by_cases e : p.v*(atom 1).d < (atom 1).v*p.d
  · exact ⟨atom 1,by decide,refl _,weak e,(by change (1:Int)<4; decide),lelt at' tq⟩
  · have f : le (atom 1) p := order e
    have h : 0≤p.v := by
      change 1*p.d≤p.v*1 at f
      rw [Int.one_mul,Int.mul_one] at f
      exact tri (weak p.pos) f
    exact ⟨p,h,f,refl _,ltle pt tb,CutHost.embed.mp (CutHost.trans (CutHost.embed.mpr pt) (CutHost.embed.mpr tq))⟩

theorem dense (c : Value) : Dense (graph c) (atom 1) (atom 4) := by
  intro t p q at' tb pt tq
  obtain ⟨l,nn,al,pl,lb,lq⟩ := trim_left pt at' tb tq
  by_cases h : q.v*(atom 4).d < (atom 4).v*q.d
  · obtain ⟨z,lz,zq,g⟩ := odd_between l q nn lq
    exact ⟨z,c,weak (lelt al lz),weak (CutHost.embed.mp (CutHost.trans (CutHost.embed.mpr zq) (CutHost.embed.mpr h))),
      lelt pl lz,zq,g,rfl⟩
  · obtain ⟨z,lz,zb,g⟩ := odd_between l (atom 4) nn lb
    exact ⟨z,c,weak (lelt al lz),weak zb,lelt pl lz,ltle zb (order h),g,rfl⟩

theorem exact_integral (c : Value) :
    NamedGraph.Agree (ordinary (graph c) (atom 1) (atom 4))
      (NamedGraph.constant (area (atom 1) (atom 4) c)) :=
  DenseConstantIntegral.agreement (fun _ _ g=>g.2)

theorem integrable (c : Value) : Integrates (graph c) (atom 1) (atom 4) :=
  DenseConstantIntegral.integrates (by change (1:Int)<4; decide) (dense c) (fun _ _ g=>g.2)

theorem square_failure (c : Value) :
    Integrates (graph c) (atom 1) (atom 4) ∧
    ¬Supply (ordinary (squarePulled (graph c)) (atom 1) (atom 2)) :=
  ⟨integrable c,RationalSquareObstruction.no_readout (fun _ _ h=>h.1) _ _⟩

theorem unit_fixture :
    NamedGraph.Agree (ordinary (graph (atom 1)) (atom 1) (atom 4))
      (NamedGraph.constant (atom 3)) ∧
    Integrates (graph (atom 1)) (atom 1) (atom 4) ∧
    ¬Supply (ordinary (squarePulled (graph (atom 1))) (atom 1) (atom 2)) :=
  ⟨exact_integral (atom 1),square_failure (atom 1)⟩

#print axioms odd_between
#print axioms dense
#print axioms exact_integral
#print axioms integrable
#print axioms square_failure
#print axioms unit_fixture
end DenseRationalSquareObstruction
