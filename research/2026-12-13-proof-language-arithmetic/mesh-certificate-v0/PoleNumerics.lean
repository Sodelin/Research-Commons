import PoleBrackets
set_option autoImplicit false
namespace SimplePole
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open PlanarFTC (Vector)
open PlanarAlgebra (EqV)
open PlaneTaylor (pt chain check check_iff)
open SegmentFTC (along)
open SegmentMesh (plus coord)
open AdjacentSplice (Same same_trans)
open PolygonMesh (Path Smooth Chords)
open MixedMesh (stage)
open RelationalTail (Family Late Supply Cauchy Lower Upper)
open StepMesh (Grid)
open MovingWindow (atom)
open EndpointMotion (add)
open WindowSlope (le)
open CutAudit (lt)
open GaugeLedger (unit telescope)
variable {c m n k : Int} {u w : Vector} {j : Nat}


open WindowSlope (area)
open AdjacentSplice (delta)
open RelationalTail (Sep)
variable {x y z l r : Value}
private theorem sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _


private theorem assoc (x y z : Value) : add (add x y) z=add x (add y z) := by
  dsimp only [add,AdjacentSplice.plus]
  congr 1
  · rw [distributeLeft,distributeLeft,slide,slide y.v,asc,switch z.v x.d,
      timesComm x.d z.d,←slide y.v,timesComm x.d (z.v*y.d)]
  · exact slide _ _ _


open GaugeReplay (carryArea carryAdd carryLe)
def node (n i : Nat) : Value := ⟨Int.ofNat i,Int.ofNat (n+1),positive n⟩

-- n encodes n+1 cells. Each summand is 8(n+1)/((n+1)^2 + i^2).
def term (n i : Nat) : Value :=
  ⟨8*Int.ofNat (n+1),mag (node n i),pos (node n i)⟩

def subtotal (n : Nat) : Nat → Value
  | 0 => atom 0
  | i+1 => add (subtotal n i) (term n (i+1))

def lower (n : Nat) := add (subtotal n n) (error4 (positive n))
def upper (n : Nat) := add (lower n) (error4 (positive n))

theorem nodeStep (n i : Nat) :
    delta (node n (i+1)) (node n i)=Int.ofNat (n+1) := by
  dsimp only [delta,node]
  rw [next,Int.sub_eq_add_neg,comm _ (Int.ofNat _),asc,PairArithmetic.inverse,Int.add_zero]

theorem nodeOrder (n i : Nat) : le (node n i) (node n (i+1)) :=
  weak ((SignedOrderCore.gap _ _).mpr (show 0<delta (node n (i+1)) (node n i) by
    rw [nodeStep];exact positive n))

theorem transportK (h : Same x y) : Same (K x).2 (K y).2 := by
  have e := congrArg (fun a : Int => a*a) h
  dsimp only at e
  change x.d*x.d*(y.v*y.v+y.d*y.d)=y.d*y.d*(x.v*x.v+x.d*x.d)
  have d := congrArg (fun a : Int => a+(x.d*x.d*(y.d*y.d))) e.symm
  dsimp only at d
  simp only [distribute,timesComm,slide,switch] at d ⊢
  exact d

theorem termEval (n i j : Nat) (hx : Same x (node n i)) (hy : Same y (node n (i+1)))
    (hz : Same z (node n j)) :
    Same (eight (area x y (K z).2)) (term n j) := by
  have q := carryArea hx hy (transportK hz)
  have d {x y : Value} (r : Same x y) : Same (twice x) (twice y) := carryAdd r r
  apply same_trans (d (d (d q)))
  apply same_trans (eightCode _)
  dsimp only [Same,area,term]
  rw [nodeStep]
  dsimp only [K,PlanarAlgebra.pack,node]
  apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _

private theorem first (n : Nat) : Same (atom 0) (node n 0) := by
  change 0*Int.ofNat (n+1)=0*1
  rw [zeroTimes,zeroTimes]

private theorem empty (t : Value) : Same t (add (atom 0) t) := by
  change t.v*(1*t.d)=(0*t.d+t.v*1)*t.d
  rw [Int.one_mul,zeroTimes,comm 0,Int.add_zero,timesComm t.v 1,Int.one_mul]

private theorem emptySep (x y : Value) : ¬Sep 0 x y := by
  intro b
  unfold RelationalTail.Sep at b
  rw [zeroTimes] at b
  exact noLt b (mulPos x.pos y.pos)

theorem finite (n i : Nat) (hy : Same y (node n (i+1))) :
    ∃ g : Grid 0 (atom 0) y,
      Same (loSum g) (subtotal n (i+1)) ∧
      Same (hiSum g) (add (subtotal n i) (term n 0)) := by
  induction i generalizing y with
  | zero =>
    have l := carryLe (first n).symm hy.symm (nodeOrder n 0)
    exact ⟨.leaf l (emptySep _ _),
      same_trans (termEval n 0 1 (first n) hy hy) (empty _),
      same_trans (termEval n 0 0 (first n) hy (first n)) (empty _)⟩
  | succ i ih =>
    have q : Same (node n (i+1)) (node n (i+1)) := rfl
    obtain ⟨g,a,b⟩ := ih q
    have l := carryLe q hy.symm (nodeOrder n (i+1))
    refine ⟨.join g (.leaf l (emptySep _ _)),carryAdd a (termEval n (i+1) (i+2) q hy hy),?_⟩
    have f := carryAdd b (termEval n (i+1) (i+1) q hy q)
    rw [assoc _ (term n 0),sym (term n 0),←assoc] at f
    exact f

theorem endpoints (n : Nat) :
    Same (term n (n+1)) (error4 (positive n)) ∧
    Same (term n 0) (add (error4 (positive n)) (error4 (positive n))) := by
  let m := Int.ofNat (n+1)
  constructor
  · change 8*m*m=4*(m*m+m*m)
    rw [slide,distribute,←distributeLeft];rfl
  change 8*m*(m*m)=(4*m+4*m)*(0*0+m*m)
  rw [zeroTimes,comm 0,Int.add_zero,←distributeLeft];rfl

theorem certified (n : Nat) :
    ∃ g : Grid 0 (atom 0) (atom 1),
      Same (loSum g) (lower n) ∧ Same (hiSum g) (upper n) := by
  have last : Same (atom 1) (node n (n+1)) := timesComm _ _
  obtain ⟨g,l,h⟩ := finite n n last
  obtain ⟨a,b⟩ := endpoints n
  refine ⟨g,same_trans l (carryAdd rfl a),?_⟩
  unfold upper lower
  rw [assoc]
  exact same_trans h (carryAdd rfl b)

#print axioms nodeStep
#print axioms nodeOrder
#print axioms transportK
#print axioms termEval
#print axioms finite
#print axioms endpoints
#print axioms certified

-- The cutoff is exact: the two rational receipts differ by 4/(n+1).
theorem sharp (n : Nat) (k : Int) :
    Sep k (lower n) (upper n) ↔ Int.ofNat (n+1) ≤ 4*k := by
  let x := lower n
  change x.d*(x.d*Int.ofNat (n+1))≤k*((x.v*Int.ofNat (n+1)+4*x.d)*x.d-x.v*(x.d*Int.ofNat (n+1))) ↔ _
  rw [distributeLeft,slide,timesComm (Int.ofNat (n+1)) x.d,Int.sub_eq_add_neg,comm (_+_) (-_),
      ←asc,comm (-_),inverse,comm,Int.add_zero,slide 4,switch k 4,←slide 4]
  rw [timesComm (4*k),slide]
  exact ⟨fun h => unscale x.pos (unscale x.pos h),fun h => scale x.pos (scale x.pos h)⟩

theorem tight (hk : 0<k) {n : Nat} (e : 8*k=Int.ofNat (n+1)) :
    ¬Sep k (lower n) (upper n) := by
  intro h
  have f := (sharp n k).mp h
  rw [←e,timesComm 8,timesComm 4] at f
  exact noLt f (ltScale hk (show (4:Int)<8 by decide))

theorem often (n m : Nat) :
    ∃ x, Late integral m x ∧ le (lower n) x ∧ le x (upper n) := by
  obtain ⟨g,a,b⟩ := certified n
  obtain ⟨h,l,u⟩ := refine_grid (refl _) g (stage m)
  exact ⟨_,⟨m,Nat.le_refl _,h,rfl⟩,carryLe a rfl l,carryLe rfl b u⟩

theorem encloses (n : Nat) :
    ¬Upper imag (lower n) ∧ ¬Lower imag (upper n) := by
  constructor
  · intro h
    obtain ⟨k,hk,m,r⟩ := (tests _).2.mp h
    obtain ⟨x,s,l,_⟩ := often n m
    exact noLt l (RelationalTail.pos hk (r _ s))
  intro h
  obtain ⟨k,hk,m,r⟩ := (tests _).1.mp h
  obtain ⟨x,s,_,u⟩ := often n m
  exact noLt u (RelationalTail.pos hk (r _ s))

theorem exactTests (p : Value) :
    (Lower imag p ↔ ∃ n, lt p (lower n)) ∧ (Upper imag p ↔ ∃ n, lt (upper n) p) := by
  obtain ⟨s,c⟩ := (PolygonChord.polygon square ready (-1) false).1
  constructor
  · constructor
    · intro h
      obtain ⟨k,hk,m,b⟩ := (tests _).1.mp h
      obtain ⟨n,e⟩ := oneRep (mulPos (positive 7) hk)
      obtain ⟨x,r,_,u⟩ := often n m
      by_cases t : p.v*(lower n).d<(lower n).v*p.d
      · exact ⟨n,t⟩
      exact False.elim (tight hk e (CutMesh.left hk (order t)
        (CutMesh.right hk u (b _ r))))
    rintro ⟨n,h⟩
    exact (RelationalTail.located s c h).resolve_right (encloses n).1
  constructor
  · intro h
    obtain ⟨k,hk,m,b⟩ := (tests _).2.mp h
    obtain ⟨n,e⟩ := oneRep (mulPos (positive 7) hk)
    obtain ⟨x,r,l,_⟩ := often n m
    by_cases t : (upper n).v*p.d<p.v*(upper n).d
    · exact ⟨n,t⟩
    exact False.elim (tight hk e (CutMesh.right hk (order t)
      (CutMesh.left hk l (b _ r))))
  rintro ⟨n,h⟩
  exact (RelationalTail.located s c h).resolve_left (encloses n).2

def certify (n : Nat) (p q : Value) : Bool :=
  let l := lower n
  let u := upper n
  decide (p.v*l.d<l.v*p.d ∧ u.v*q.d<q.v*u.d)

theorem sound {n : Nat} {p q : Value} (h : certify n p q=true) :
    Lower imag p ∧ Upper imag q := by
  unfold certify at h
  have t := of_decide_eq_true h
  exact ⟨(exactTests _).1.mpr ⟨n,t.1⟩,(exactTests _).2.mpr ⟨n,t.2⟩⟩


theorem complete {p q : Value} (l : Lower imag p) (u : Upper imag q) :
    ∃ m : Int, 0<m ∧ ∀ n, m<Int.ofNat (n+1) → certify n p q=true := by
  obtain ⟨i,hi,r,b⟩ := (tests _).1.mp l
  obtain ⟨j,hj,s,c⟩ := (tests _).2.mp u
  have a := mulPos (positive 3) hi
  have d := mulPos (positive 3) hj
  have m : ∃ t : Int, 0<t ∧ 4*i≤t ∧ 4*j≤t := by
    by_cases f : 4*i<4*j
    · exact ⟨_,d,weak f,refl _⟩
    exact ⟨_,a,refl _,order f⟩
  obtain ⟨t,ht,e,f⟩ := m
  refine ⟨t,ht,?_⟩
  intro n h
  apply decide_eq_true
  constructor
  · obtain ⟨x,r,_,v⟩ := often n r
    by_cases w : p.v*(lower n).d<(lower n).v*p.d
    · exact w
    exact False.elim (noLt ((sharp n i).mp (CutMesh.left hi (order w)
      (CutMesh.right hi v (b x r)))) (weakStrict e h))
  obtain ⟨x,s,v,_⟩ := often n s
  by_cases w : (upper n).v*q.d<q.v*(upper n).d
  · exact w
  exact False.elim (noLt ((sharp n j).mp (CutMesh.right hj (order w)
    (CutMesh.left hj v (c x s)))) (weakStrict f h))

#print axioms sharp
#print axioms complete
#print axioms tight
#print axioms often
#print axioms encloses
#print axioms exactTests
#print axioms sound
def hundred (x : Int) : Value := ⟨x,100,positive 99⟩
#eval certify 999 (hundred 628) (hundred 629)
#eval certify 9 (hundred 628) (hundred 629)

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1200000 in
theorem two_places : Lower imag (hundred 628) ∧ Upper imag (hundred 629) :=
  sound (n:=999) (by decide +kernel)
#print axioms two_places
end SimplePole
