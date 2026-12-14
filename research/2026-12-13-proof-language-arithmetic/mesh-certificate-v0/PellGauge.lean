import GaugeGrid
import PellAudit
set_option autoImplicit false
namespace PellGauge
open ModulusZone (Value)
open PellAudit (defect bit)
open GaugeWindow (Cover)
open AdjacentSplice (Same)
open SignedOrderCore PairArithmetic

def a : Value := ⟨1,1,positive 0⟩
def b : Value := ⟨2,1,positive 0⟩
def inside (x : Value) := x.d≤x.v ∧ x.v≤2*x.d
def near (x y : Value) (m : Nat) :=
  (Int.ofNat m+1)*(x.v*y.d-y.v*x.d)<x.d*y.d ∧
  (Int.ofNat m+1)*(y.v*x.d-x.v*y.d)<x.d*y.d
def radius (x : Value) (m : Nat) :=
  ∀ y, inside y → near x y m → (defect x<0 ↔ defect y<0)

private theorem lower {x : Value} (h : inside x) (z : defect x=0) :
    x.d<x.v ∧ x.v<2*x.d := by
  unfold inside at h
  unfold defect at z
  have d := Int.mul_pos x.pos x.pos
  constructor
  · by_cases e : x.d=x.v
    · rw [←e] at z; omega
    · omega
  · by_cases e : x.v=2*x.d
    · rw [e,Int.mul_assoc,Int.mul_left_comm x.d 2] at z; omega
    · omega

theorem irrational (x : Value) (h : inside x) : defect x≠0 := by
  intro z
  obtain ⟨l,r⟩ := lower h z
  let y : Value := ⟨2*x.d-x.v,x.v-x.d,by omega⟩
  have e : defect y=0 := by
    have g : defect y= -defect x := by
      simp only [defect,y,show (2:Int)=1+1 by rfl,Int.add_mul,Int.mul_add,Int.mul_one,
        Int.one_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
      omega
    rw [g,z,Int.neg_zero]
  have p : 0<y.v := by dsimp [y]; omega
  have u : inside y := by
    have m := y.pos
    unfold defect at e
    constructor
    · by_cases t : y.d≤y.v
      · exact t
      · have i := Int.mul_lt_mul_of_pos_left (show y.v<y.d by omega) p
        have j := Int.mul_lt_mul_of_pos_right (show y.v<y.d by omega) m
        have k := Int.mul_pos m m
        omega
    · by_cases t : y.v≤2*y.d
      · exact t
      · have i := Int.mul_lt_mul_of_pos_left (show 2*y.d<y.v by omega) p
        have j := Int.mul_lt_mul_of_pos_right (show 2*y.d<y.v by omega) m
        have k := Int.mul_pos m m
        rw [Int.mul_left_comm] at i
        rw [Int.mul_assoc] at j
        omega
  exact irrational y u e
termination_by x.d.toNat
decreasing_by omega
#print axioms irrational

private theorem norm (x y : Value) :
    (x.v*y.d-y.v*x.d)*(x.v*y.d+y.v*x.d) =
      defect x*(y.d*y.d)-defect y*(x.d*x.d) := by
  simp only [defect,Int.add_mul,Int.mul_add,Int.mul_sub,Int.sub_mul,
    Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  omega

private theorem bound {x y : Value} {k u : Int}
    (hx : inside x) (hy : inside y) (hk : 4*(x.d*x.d)≤k)
    (h : k*u < x.d*y.d) :
    u*(x.v*y.d+y.v*x.d)<y.d*y.d := by
  have a := rightScale y.pos hx.1
  have b := rightScale x.pos hy.1
  have c := rightScale y.pos hx.2
  have d := rightScale x.pos hy.2
  rw [slide] at c d
  rw [timesComm y.d x.d] at b d
  have p := mulPos x.pos y.pos
  have r : 0<x.v*y.d+y.v*x.d := by omega
  have t := Int.mul_lt_mul_of_pos_right h r
  have w := scale p (show x.v*y.d+y.v*x.d≤4*(x.d*y.d) by omega)
  have s := rightScale (mulPos y.pos y.pos) hk
  have z : 0<x.d*x.d := mulPos x.pos x.pos
  apply ltUnscale (show 0<k by omega)
  rw [←slide k u]
  apply Int.lt_of_lt_of_le t
  apply tri w
  simp only [slide,timesComm,switch] at s ⊢
  exact s

theorem positive_radius (x : Value) (h : inside x) : ∃ m, radius x m := by
  let m := (4*(x.d*x.d)).toNat
  refine ⟨m,?_⟩
  intro y hy z
  have k : 4*(x.d*x.d)≤Int.ofNat m+1 := by dsimp [m]; omega
  have l := bound h hy k z.1
  have r := bound h hy k z.2
  rw [norm] at l
  rw [comm (x.v*y.d),norm y x] at r
  have xx := mulPos x.pos x.pos
  have yy := mulPos y.pos y.pos
  have w := irrational x h
  constructor
  · intro i
    by_cases q : defect y<0
    · exact q
    · have t := rightScale xx (order q)
      have e := rightScale yy (show defect x≤ -1 by omega)
      rw [zeroTimes] at t
      rw [Int.neg_mul,Int.one_mul] at e
      omega
  · intro i
    by_cases q : defect x<0
    · exact q
    · have t := rightScale xx (weak i)
      have e := rightScale yy (show 1≤defect x by omega)
      rw [zeroTimes] at t
      rw [Int.one_mul] at e
      omega
#print axioms positive_radius

private theorem step_near {t u D : Int} {m : Nat} (p : 0<D)
    (l : (Int.ofNat m+1)*(t-u)<D) (r : (Int.ofNat m+1)*(u-t)<D) :
    near ⟨t,D,p⟩ ⟨u,D,p⟩ m := by
  unfold near
  dsimp
  rw [←subTimes,←subTimes,←slide,←slide]
  constructor
  · rw [timesComm _ D];exact ltScale p l
  · rw [timesComm _ D];exact ltScale p r

private theorem reverse_side {t u D : Int} {m : Nat} (p : 0<D) (ord : t≤u) :
    (Int.ofNat m+1)*(t-u)<D := by
  have h := scale (positive m) (orderJoin ord (refl (-u)))
  rw [inverse,Int.mul_zero] at h
  exact weakStrict h p

private theorem mono (p : CoordinateStocks.Native) {i j : Nat} (h : i≤j) (t : j≤p.last) :
    p.node i ≤ p.node j := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero h]; exact refl _
  | succ j ih =>
    cases Nat.eq_or_lt_of_le h with
    | inl e => rw [e];exact refl _
    | inr e => exact tri (ih (Nat.le_of_lt_succ e) (Nat.le_of_lt t)) (p.ordered _ t)

theorem no_cover (G : Value → Value → Prop) : ¬Cover G a b radius := by
  intro h
  obtain ⟨p,pa,pb,A,_,grid⟩ := h 0
  have first : p.node 0=p.stock := by
    change p.node 0*1=1*p.stock at pa
    rw [timesComm,Int.one_mul,Int.one_mul] at pa
    exact pa
  have last : p.node p.last=2*p.stock := by
    change p.node p.last*1=2*p.stock at pb
    rw [timesComm,Int.one_mul] at pb
    exact pb
  let v := fun i => (⟨p.node i,p.stock,p.stockPos⟩ : Value)
  have box (i : Nat) (hi : i≤p.last) : inside (v i) := by
    have r := mono p hi (Nat.le_refl _)
    have l := mono p (Nat.zero_le _) hi
    rw [first] at l
    rw [last] at r
    exact ⟨l,r⟩
  have d := mulPos p.stockPos p.stockPos
  have below (i : Nat) (hi : i≤p.last) : defect (v i)<0 := by
    induction i with
    | zero =>
      dsimp [v,defect]
      rw [first,show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]
      have e := orderJoin (refl (p.stock*p.stock)) d
      rw [comm 0,Int.add_zero] at e
      have t := orderJoin e (refl (-(p.stock*p.stock+p.stock*p.stock)))
      rw [inverse,asc,comm 1,←asc] at t
      exact t
    | succ i ih =>
      obtain ⟨m,r,l,u⟩ := grid i hi
      obtain ⟨il,ir⟩ := A.inside i hi
      have left := r (v i) (box i (Nat.le_of_lt hi))
        (step_near p.stockPos l (reverse_side p.stockPos il))
      have right := r (v (i+1)) (box (i+1) hi)
        (step_near p.stockPos (reverse_side p.stockPos ir) u)
      exact right.mp (left.mpr (ih (Nat.le_of_lt hi)))
  have f := below p.last (Nat.le_refl _)
  dsimp [v,defect] at f
  rw [last,slide,switch p.stock 2] at f
  have e := mulPos (positive 1) d
  have z := orderJoin (weak e) (refl (2*(p.stock*p.stock)))
  rw [comm 0,Int.add_zero,←distributeLeft] at z
  have t := orderJoin z (refl (-(2*(p.stock*p.stock))))
  rw [inverse] at t
  rw [←slide 2 2] at f
  exact noLt t f
#print axioms no_cover
theorem recode {x y z : Value} {m : Nat} (e : Same x y) (h : near y z m) : near x z m := by
  unfold Same at e
  obtain ⟨l,r⟩ := h
  have d := ltScale x.pos l
  have u := ltScale x.pos r
  have v : y.d*(x.v*z.d)=x.d*(y.v*z.d) := by
    rw [←slide,timesComm y.d x.v,e,timesComm y.v x.d,slide]
  constructor
  · apply ltUnscale y.pos
    rw [switch y.d _,timesSub,v,switch y.d z.v,timesComm y.d x.d,
      ←switch x.d z.v,←timesSub,←switch x.d,switch y.d x.d]
    exact d
  · apply ltUnscale y.pos
    rw [switch y.d _,timesSub,v,switch y.d z.v,timesComm y.d x.d,
      ←switch x.d z.v,←timesSub,←switch x.d,switch y.d x.d]
    exact u

theorem stable (x y : Value) (m : Nat) (r : radius x m) (e : Same x y) : radius y m := by
  intro z h g
  have t := r z h (recode e g)
  unfold Same at e
  have p : defect x*(y.d*y.d)=defect y*(x.d*x.d) := by
    have k := congrArg (fun a : Int => a*a) e
    dsimp at k
    unfold defect
    rw [subTimes,subTimes]
    simp only [slide,switch,timesComm] at k ⊢
    rw [k]
  have w : defect y<0 ↔ defect x<0 := by
    constructor
    · intro s
      have q := ltScale (mulPos x.pos x.pos) s
      rw [Int.mul_zero,timesComm,←p,timesComm] at q
      exact ltUnscale (mulPos y.pos y.pos) (by rw [Int.mul_zero];exact q)
    · intro s
      have q := ltScale (mulPos y.pos y.pos) s
      rw [Int.mul_zero,timesComm,p,timesComm] at q
      exact ltUnscale (mulPos x.pos x.pos) (by rw [Int.mul_zero];exact q)
  exact w.trans t

theorem no_chains : ¬∀ n, GaugeChain.Chain a b radius n :=
  fun h => no_cover (fun _ y => y.v=0)
    (GaugeChain.cover h stable (fun _ _ _ => ⟨⟨0,1,positive 0⟩,AdjacentSplice.includes rfl⟩))

#print axioms recode
#print axioms stable
#print axioms no_chains
end PellGauge
