import OrdinaryFootprint
import SpikeBudget
set_option autoImplicit false
namespace FootprintUnion
open ModulusZone (Value)
open OrdinaryFootprint (Foot Vanishes)
open MovingWindow (atom)
open EndpointMotion (add)
open AdjacentSplice (Same delta same_trans)
open WindowSlope (area)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep)
open Spike.Stack (assoc symV)

private theorem area_zero (x y : Value) : Same (area x y (atom 0)) (atom 0) := by
  change delta y x * 0 * 1 = 0 * _
  rw [Int.mul_zero,zeroTimes,zeroTimes]

private theorem add_zero (x : Value) : Same (add x (atom 0)) x := by
  change (x.v*1+0*x.d)*x.d=x.v*(x.d*1)
  rw [timesComm x.v 1,Int.one_mul,zeroTimes,Int.add_zero,timesComm x.d 1,Int.one_mul]

private theorem alternate (a b c d : Value) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [assoc a b _,←assoc b c d,symV b c,assoc c b d,←assoc a c _]

theorem partition {E F : Value → Prop} {k : Int} {a b w : Value}
    (h : Foot (fun x=>E x ∨ F x) k a b w) :
    ∃ u v, Foot E k a b u ∧ Foot F k a b v ∧ Same w (add u v) := by
  induction h with
  | @skip x y t p q l r =>
    exact ⟨_,_,.skip p q l r,.skip p q l r,
      same_trans (add_zero (area x y (atom 0))).symm
        (GaugeReplay.carryAdd rfl (area_zero x y).symm)⟩
  | @mark x y t p q l r o =>
    rcases o with e|f
    · exact ⟨_,_,.mark p q l r e,.skip p q l r,
        same_trans (add_zero (area x y (atom 1))).symm
          (GaugeReplay.carryAdd rfl (area_zero x y).symm)⟩
    refine ⟨_,_,.skip p q l r,.mark p q l r f,?_⟩
    rw [symV]
    exact same_trans (add_zero (area x y (atom 1))).symm
      (GaugeReplay.carryAdd rfl (area_zero x y).symm)
  | join _ _ l r =>
    obtain ⟨u,v,p,q,e⟩ := l
    obtain ⟨x,y,s,t,f⟩ := r
    exact ⟨_,_,.join p s,.join q t,alternate u v x y ▸ GaugeReplay.carryAdd e f⟩

private theorem translate (k : Int) (x y z : Value) :
    Sep k (add x z) (add y z) → Sep k x y := by
  have e (a b c : Int) : a+c-(b+c)=a-b := by
    rw [Int.sub_eq_add_neg,flipSum,shuffle,inverse,Int.add_zero]; rfl
  dsimp only [RelationalTail.Sep,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,Spike.Stack.mix y.v,Spike.Stack.mix x.v,
    Spike.Stack.mix z.v y.d,Spike.Stack.mix z.v x.d,
    e,←subTimes,←slide k,Spike.Stack.mix x.d z.d,timesComm (x.d*y.d),timesComm (k*_)]
  exact fun h => unscale (mulPos z.pos z.pos) h

private theorem combine {j : Int} {u v : Value}
    (a : ¬Sep (2*j) (atom 0) u) (b : ¬Sep (2*j) (atom 0) v) :
    ¬Sep j (atom 0) (add u v) := by
  intro s
  rcases RelationalTail.split s u with p|q
  · exact a p
  have h : Sep (2*j) (add (atom 0) u) (add v u) := by
    rw [symV (atom 0) u,symV v u]
    exact GaugeReplay.carrySep (add_zero u).symm rfl q
  exact b (translate _ _ _ _ h)

theorem union {a b : Value} {E F : Value → Prop}
    (e : Vanishes E a b) (f : Vanishes F a b) :
    Vanishes (fun x=>E x ∨ F x) a b := by
  intro j hj
  have p := mulPos (positive 1) hj
  obtain ⟨m,l⟩ := e (2*j) p
  obtain ⟨n,r⟩ := f (2*j) p
  refine ⟨m+n,?_⟩
  intro i hi w hw sep
  obtain ⟨u,v,s,t,q⟩ := partition hw
  exact combine (l i (Nat.le_trans (Nat.le_add_right _ _) hi) u s)
    (r i (Nat.le_trans (Nat.le_add_left _ _) hi) v t) (GaugeReplay.carrySep rfl q sep)

#print axioms area_zero
#print axioms add_zero
#print axioms alternate
#print axioms partition
#print axioms union
end FootprintUnion
