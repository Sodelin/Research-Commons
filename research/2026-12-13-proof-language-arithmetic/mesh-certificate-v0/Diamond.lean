import Polygon
import ArcCrossScale
import ArcReceiptSupply
import SquarePeriod
set_option autoImplicit false
namespace Diamond
open GaussianCleared SquarePeriod TriangleResidual Polygon Slit
open DirectContourSums

theorem cancel {D : Int} {x y : G} (hd : 0<D)
    (e : mul x (D,D)=mul y (D,D)) : x=y := by
  have p := congrArg Prod.fst e
  have q := congrArg Prod.snd e
  simp only [mul] at p q
  apply Prod.ext <;> apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hd) <;> omega

def reading (D R : Int) (n i : Nat) := cell R n i (sc D E) (sc D N)

-- Multiplication by D+iD maps the right side onto the E→N side
-- in cleared midpoint coordinates; the same stock is retained.
theorem mapped {D R : Int} {n i : Nat} (hd : 0<D) (h : Realized D R n E N) (hi : i<n) :
    TriangleResidual.pay R ((n:Int),2*(i:Int)+1-n) (0,2) (reading D R n i) := by
  have p := (h i hi).2
  have a : z n i (sc D E) (sc D N) = mul ((n:Int),2*(i:Int)+1-n) (D,D) := by
    apply Prod.ext <;> simp only [show (2:Int)=1+1 by rfl,z,sc,E,N,add,mul,Int.mul_zero,Int.mul_one,
      Int.add_zero,Int.zero_add,Int.sub_mul,Int.add_mul,Int.mul_add,Int.mul_sub,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] <;> omega
  have b : twice (sub (sc D N) (sc D E)) = mul (0,2) (D,D) := by
    apply Prod.ext <;> simp only [twice,add,sub,sc,E,N,mul,Int.mul_zero,Int.zero_mul,Int.mul_one] <;> omega
  unfold TriangleResidual.pay at p ⊢
  rw [a,b,←TriangleResidual.assoc,←TriangleResidual.assoc (R,0)] at p
  exact cancel hd p

def ord (n i : Nat) : Int := 2*(i:Int)+1-n

theorem components {D R : Int} {n i : Nat} (hd : 0<D) (h : Realized D R n E N) (hi : i<n) :
    let f := reading D R n i
    let t := ord n i
    QuarterArcBridge.den n t*f.1=2*R*t ∧ QuarterArcBridge.den n t*f.2=2*R*n := by
  have e := mapped hd h hi
  have p := congrArg (fun w => mul w (conj ((n:Int),ord n i))) e
  change mul (mul (reading D R n i) ((n:Int),ord n i)) (conj ((n:Int),ord n i)) =
    mul (mul (R,0) (0,2)) (conj ((n:Int),ord n i)) at p
  rw [TriangleResidual.assoc,inv_exact] at p
  have a := congrArg Prod.fst p
  have b := congrArg Prod.snd p
  simp only [mul,conj,Int.zero_mul,Int.mul_zero,Int.sub_zero,Int.zero_add,Int.add_zero,
    Int.zero_sub,Int.mul_neg,Int.neg_neg,Int.mul_comm R 2] at a b
  rw [Int.neg_zero,Int.zero_add] at b
  dsimp only [QuarterArcBridge.den]
  rw [Int.mul_comm _ (reading D R n i).1,Int.mul_comm _ (reading D R n i).2]
  exact ⟨a,b⟩

theorem mirror {D R : Int} {n i : Nat} (hd : 0<D) (h : Realized D R n E N) (hi : i<n) :
    (reading D R n (n-i-1)).1= -(reading D R n i).1 ∧
    (reading D R n (n-i-1)).2=(reading D R n i).2 := by
  have a := components hd h hi
  have b := components hd h (show n-i-1<n by omega)
  dsimp only at a b
  rw [show ord n (n-i-1)= -ord n i by unfold ord;omega] at b
  have e : QuarterArcBridge.den n (-ord n i)=QuarterArcBridge.den n (ord n i) := by
    unfold QuarterArcBridge.den;rw [Int.neg_mul,Int.mul_neg,Int.neg_neg]
  rw [e,Int.mul_neg] at b
  have nz : QuarterArcBridge.den n (ord n i) ≠ 0 := Int.ne_of_gt (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (show (0:Int)<n by omega) (show (0:Int)<n by omega)) (square (ord n i)))
  constructor <;> apply Int.eq_of_mul_eq_mul_left nz
  · rw [b.1,Int.mul_neg,a.1]
  · rw [b.2,a.2]

theorem rotate (D R : Int) (n : Nat) (im : Bool) (a b : G) :
    Polygon.q D R n im (turn a) (turn b)=Polygon.q D R n im a b := by
  unfold Polygon.q line
  apply total_eq
  intro i _
  dsimp only
  have t : z n i (sc D (turn a)) (sc D (turn b))=turn (z n i (sc D a) (sc D b)) := by
    apply Prod.ext <;> simp only [z,add,turn,sc,Int.mul_neg] <;> omega
  have u : twice (sub (sc D (turn b)) (sc D (turn a)))=turn (twice (sub (sc D b) (sc D a))) := by
    apply Prod.ext <;> simp only [twice,sub,add,turn,sc,Int.mul_neg] <;> omega
  unfold cell
  rw [t,u]
  generalize z n i (sc D a) (sc D b) = y
  generalize twice (sub (sc D b) (sc D a)) = x
  rw [show normSq (turn y)=normSq y by simp only [normSq,turn,Int.neg_mul,Int.mul_neg,Int.neg_neg,Int.add_comm]]
  generalize R/normSq y = r
  apply congrArg (part im)
  apply Prod.ext <;> simp only [mul,conj,turn,Int.neg_zero,Int.add_zero,Int.sub_zero,Int.zero_mul,Int.mul_neg,Int.neg_mul,Int.neg_neg] <;> omega

theorem period_four (D R : Int) (n : Nat) (im : Bool) :
    Slit.period (Polygon.q D R n im)=4*Polygon.q D R n im E N := by
  have a : Polygon.q D R n im N W=Polygon.q D R n im E N := rotate D R n im E N
  have b : Polygon.q D R n im W S=Polygon.q D R n im N W := rotate D R n im N W
  have c : Polygon.q D R n im S E=Polygon.q D R n im W S := rotate D R n im W S
  unfold Slit.period;omega

theorem real_zero {D R : Int} {n : Nat} (hd : 0<D) (h : Realized D R n E N) :
    Slit.period (Polygon.q D R n false)=0 := by
  rw [period_four]
  let f := fun i => (reading D R n i).1
  have t := total_eq (fun i => f (n-i-1)) (fun i => (-1)*f i) n (by
    intro i hi
    dsimp only [f]
    rw [Int.neg_mul,Int.one_mul];exact (mirror hd h hi).1)
  rw [Polygon.flip,TriangleResidual.scale_total,Int.neg_mul,Int.one_mul] at t
  change 4*total f n=0
  omega

def node (n i : Nat) : Int := if i=0 then 0 else 2*(i:Int)-((n%2:Nat):Int)
def tag (n i : Nat) := ord n (n/2+i)
def count (n : Nat) := n-n/2

theorem cells (n i : Nat) :
    0≤node n i ∧ node n i≤tag n i ∧ tag n i≤node n (i+1) ∧ node n (i+1)-node n i≤2 := by
  have eq : tag n i=2*(i:Int)+1-((n%2:Nat):Int) := by unfold tag ord;omega
  rw [eq]
  unfold node
  rw [if_neg (Nat.succ_ne_zero i)]
  have p : 0≤((n%2:Nat):Int) := Int.ofNat_nonneg _
  have q : ((n%2:Nat):Int)≤1 := by omega
  rw [Int.natCast_add,Int.natCast_one]
  cases i with
  | zero =>
    rw [if_pos rfl,Int.natCast_zero]
    exact (show ∀ x : Int, 0≤x → x≤1 →
      0≤(0:Int) ∧ 0≤2*0+1-x ∧ 2*0+1-x≤2*(0+1)-x ∧ 2*(0+1)-x-0≤2 from
      fun x px qx => by refine ⟨?_,?_,?_,?_⟩ <;> omega) _ p q
  | succ i =>
    rw [if_neg (Nat.succ_ne_zero i)]
    have hi : 1≤((i+1:Nat):Int) := by omega
    exact (show ∀ j x : Int, 0≤x → x≤1 → 1≤j →
      0≤2*j-x ∧ 2*j-x≤2*j+1-x ∧ 2*j+1-x≤2*(j+1)-x ∧ 2*(j+1)-x-(2*j-x)≤2 from
      fun j x px qx hj => by refine ⟨?_,?_,?_,?_⟩ <;> omega) _ _ p q hi

theorem split_sum (f : Nat → Int) (s t : Nat) :
    total f (s+t)=total f s+total (fun i => f (s+i)) t := by
  induction t with
  | zero => simp [total]
  | succ t ih => rw [←Nat.add_assoc,total,ih,total];omega

theorem collapse (f : Nat → Int) (n : Nat) (h : ∀ i, i<n → f (n-i-1)=f i) :
    total f n=total (fun i => (node n (i+1)-node n i)*f (n/2+i)) (count n) := by
  let m := n/2
  let t := n%2
  let g := fun i => f (m+i)
  let w := fun i => (node n (i+1)-node n i)*f (m+i)
  have d : total f m=total (fun i => f (m+t+i)) m := by
    rw [←Polygon.flip f m]
    apply total_eq
    intro i hi
    dsimp only
    rw [←h (m-i-1) (by unfold m at *;omega)]
    congr 1
    unfold m t at *
    omega
  have b : total f n=total f m + total g (t+m) := by
    have p := split_sum f m (t+m)
    rwa [show m+(t+m)=n by unfold m t;omega] at p
  have c : total g (t+m)=total g t+total f m := by
    rw [split_sum g t m,d]
    unfold g
    simp only [Nat.add_assoc]
  have u : total w t=total g t := by
    have v : t=0 ∨ t=1 := by unfold t;omega
    rcases v with v|v
    · rw [v];rfl
    · have r : n%2=1 := v
      rw [v]
      simp [total,w,g,node,r]
  have l : total (fun i => w (t+i)) m=2*total f m := by
    rw [d,←TriangleResidual.scale_total]
    apply total_eq
    intro i _
    have e : node n (t+i+1)-node n (t+i)=2 := by
      unfold node t
      split <;> split <;> omega
    dsimp only [w]
    rw [e,Nat.add_assoc]
  change _=total w (count n)
  rw [show count n=t+m by unfold count t m;omega,split_sum w t m,l,u,b,c]
  omega

theorem same_sum (f : Nat → Int) (n : Nat) : total f n=QuarterArcBridge.total f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,QuarterArcBridge.total,ih]

open QuarterArcBridge (SpeedReceipt den actual_bracket speed_receipts_exist tag_in_same_bracket)

theorem read_band {D R : Int} {n : Nat} (hd : 0<D) (hr : 0<R) (hn : 0<n)
    (h : Realized D R n E N) :
    ∃ Q : Int, 0<Q ∧ ∃ s : Nat → Int,
      (∀ i, i≤count n → SpeedReceipt n Q (node n i) (s i)) ∧
      let f := fun i => node n (i+1)-node n i
      let L := QuarterArcBridge.lower f s (count n)
      let U := QuarterArcBridge.upper f s (count n)
      let V := Polygon.q D R n true E N
      R*L≤((n:Int)*Q)*V ∧ ((n:Int)*Q)*V≤R*U ∧ U-L≤2*Q := by
  have hp : 0<(n:Int) := by omega
  obtain ⟨q,hq,t,c⟩ := speed_receipts_exist (node n) (count n) n hp
  let s := fun i => t i*R
  have rc (i : Nat) (hi : i≤count n) : SpeedReceipt n (q*R) (node n i) (s i) := by
    have e := QuarterArcBridge.receipt_scale _ _ _ _ 1 R (Int.le_of_lt hr) (c i hi)
    rwa [Int.mul_one,Int.mul_one] at e
  have hm (i : Nat) (_ : i<count n) := Int.le_trans (cells n i).2.1 (cells n i).2.2.1
  have e : node n (count n)=n := by unfold node count;split <;> omega
  have w := actual_bracket (node n) s (count n) n (q*R) 2 hp rfl e (fun i _ => (cells n i).1) hm
    (fun i _ => (cells n i).2.2.2) rc
  let f := fun i => (reading D R n i).2
  let y := fun i => ((n:Int)*q)*f (n/2+i)
  have rv (i : Nat) (hi : i<count n) : SpeedReceipt n (q*R) (tag n i) (y i) := by
    have j : den n (tag n i)*f (n/2+i)=2*R*n := (components hd h (show n/2+i<n by unfold count at hi;omega)).2
    have p : 0<den n (tag n i) := Int.add_pos_of_pos_of_nonneg (Int.mul_pos hp hp) (square _)
    have k := Int.mul_pos (Int.mul_pos (by decide : (0:Int)<2) hr) hp
    refine ⟨Int.mul_nonneg (Int.le_of_lt (Int.mul_pos hp hq)) ?_,?_⟩
    · apply Int.le_of_mul_le_mul_left _ p
      rw [j,Int.mul_zero];exact Int.le_of_lt k
    · unfold y
      rw [Int.mul_left_comm,j]
      simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  have each (i : Nat) (hi : i<count n) := tag_in_same_bracket _ _ _ _ _ _ _ _ hp
    (cells n i).1 (cells n i).2.1 (cells n i).2.2.1 (rc i (by omega)) (rc (i+1) (by omega)) (rv i hi)
  let z := fun i => (node n (i+1)-node n i)*y i
  have a := Int.mul_le_mul_of_nonneg_left (QuarterArcBridge.total_le _ z _ (fun i hi => (each i hi).1)) (Int.le_of_lt hr)
  have b := Int.mul_le_mul_of_nonneg_left (QuarterArcBridge.total_le z _ _ (fun i hi => (each i hi).2)) (Int.le_of_lt hr)
  have sum : R*QuarterArcBridge.total z (count n) = ((n:Int)*(q*R))*Polygon.q D R n true E N := by
    change _=((n:Int)*(q*R))*total f n
    rw [collapse f n (fun i hi => (mirror hd h hi).2),←same_sum]
    have g := TriangleResidual.scale_total (fun i => (node n (i+1)-node n i)*f (n/2+i)) (count n) ((n:Int)*q)
    have zz : total z (count n)=((n:Int)*q)*total (fun i => (node n (i+1)-node n i)*f (n/2+i)) (count n) := by
      rw [←g];apply total_eq;intro i _;dsimp only [z,y];rw [Int.mul_left_comm]
    rw [zz]
    simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  rw [sum] at a b
  exact ⟨_,Int.mul_pos hq hr,s,rc,a,b,w⟩

#print axioms mapped
#print axioms real_zero
#print axioms period_four
#print axioms read_band
end Diamond
