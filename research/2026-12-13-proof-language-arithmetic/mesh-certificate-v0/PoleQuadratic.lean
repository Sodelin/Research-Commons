import PoleFast
set_option autoImplicit false
namespace PoleAngle
open SimplePole (K mag eight loSum hiSum lower8 upper8 imag)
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


open SimplePole (node nodeOrder nodeStep)
def Budget (c t : Int) (a b : Value) := c*delta b a ≤ t*(a.d*b.d)
def cube (k : Int) := k*k*k

theorem increment (n i : Nat) :
    delta (arcU n i) (arcL n i) = 8*cube (base n) := by
  have a := unitLaw (node n i) (node n (i+1))
  unfold d at a
  rw [nodeStep] at a
  dsimp only [delta,arcU,arcL,cube,base]
  rw [a,distribute]
  rw [Int.sub_eq_add_neg,comm,←asc,comm (-_),←slide]
  rw [←slide 8 (Int.ofNat (n+1)) (p _ _),inverse,comm 0,Int.add_zero,slide,slide]

private theorem ge {a b : Int} (e : 0≤b) : a≤b+a := by
  have f := orderJoin e (refl a)
  rw [comm 0,Int.add_zero] at f
  exact f

theorem cell_bound (n i : Nat) :
    Budget (cube (base n)) 8 (arcL n i) (arcU n i) := by
  let N := base n
  have f : 0<N*N := mulPos (positive n) (positive n)
  have b (i j : Nat) : 0≤Int.ofNat i*Int.ofNat j := Int.NonNeg.mk (i*j)
  have c (i : Nat) : N*N≤mag (node n i) := ge (b i i)
  have w : N*N≤p (node n i) (node n (i+1)) := by
    unfold p
    rw [comm]
    exact ge (b i (i+1))
  have a := tri (rightScale f (c i)) (scale (SimplePole.pos _) (c (i+1)))
  have z := tri (rightScale f a)
    (scale (mulPos (SimplePole.pos _) (SimplePole.pos _)) w)
  unfold Budget
  rw [increment]
  have r := scale (positive 7) z
  dsimp only [cube,N,arcL,arcU] at r ⊢
  change 8*_ ≤ 8*_ at r
  simp only [slide,switch,timesComm] at r ⊢
  exact r

theorem add_delta (x y l r : Value) :
    delta (add y r) (add x l) =
      delta y x*(l.d*r.d) + delta r l*(x.d*y.d) := by
  dsimp only [delta,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,←subJoin,subTimes,subTimes]
  apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _

theorem merge {a b : Int} (u : Budget c a x y) (v : Budget c b l r) :
    Budget c (a+b) (add x l) (add y r) := by
  unfold Budget
  rw [add_delta,distribute,distributeLeft]
  have f := orderJoin (rightScale (mulPos l.pos r.pos) u) (rightScale (mulPos x.pos y.pos) v)
  unfold Budget at *
  dsimp only [add,AdjacentSplice.plus]
  simp only [slide,switch,timesComm] at f ⊢
  exact f

theorem bound (n i : Nat) :
    Budget (cube (base n)) (Int.ofNat (i+1)*8) (total arcL n i) (total arcU n i) := by
  induction i with
  | zero => rw [show Int.ofNat (0+1)*8=8 from rfl]; exact cell_bound n _
  | succ i ih =>
    rw [next]
    exact merge ih (cell_bound n _)

theorem quadratic (n : Nat) :
    Budget (base n*base n) 8 (lo n) (hi n) := by
  have q := bound n n
  unfold Budget cube at q
  rw [timesComm (_*_) (base n),slide,slide (Int.ofNat _) 8] at q
  exact unscale (positive n) q

#print axioms increment
#print axioms cell_bound
#print axioms add_delta
#print axioms merge
#print axioms bound
#print axioms quadratic

theorem narrow (hk : 0<k) {n : Nat} (h : 8*k < base n*base n) :
    ¬Sep k (lo n) (hi n) := by
  intro e
  have f := scale hk (quadratic n)
  have g := scale (mulPos (positive n) (positive n)) e
  have t := ltScale (mulPos (lo n).pos (hi n).pos) h
  unfold delta base at *
  simp only [slide,switch,timesComm] at f g t
  exact noLt (tri g f) t

#print axioms narrow

theorem contains (n : Nat) :
    ¬Upper imag (lo n) ∧ ¬Lower imag (hi n) := by
  obtain ⟨a,b⟩ := guard (grid n)
  constructor
  · rintro ⟨k,hk,r,h⟩
    exact a ⟨k,hk,r,fun x e => GaugeReplay.carrySep rfl (pad_same _).symm (h x e)⟩
  rintro ⟨k,hk,r,h⟩
  exact b ⟨k,hk,r,fun x e => GaugeReplay.carrySep (pad_same _).symm rfl (h x e)⟩

-- Every pair of genuine strict tests eventually passes the same Boolean check.
theorem complete (l : Lower imag x) (u : Upper imag y) :
    ∃ m : Int, 0<m ∧ ∀ n, m<base n*base n → check n x y=true := by
  obtain ⟨i,hi',r,b⟩ := l
  obtain ⟨j,hj,s,c⟩ := u
  have z : ∃ t : Int, 0<t ∧ 8*(2*i)≤t ∧ 8*(2*j)≤t := by
    by_cases f : 8*(2*i)<8*(2*j)
    · exact ⟨_,mulPos (positive 7) (mulPos (positive 1) hj),weak f,refl _⟩
    exact ⟨_,mulPos (positive 7) (mulPos (positive 1) hi'),refl _,order f⟩
  obtain ⟨t,ht,e,f⟩ := z
  refine ⟨t,ht,?_⟩
  intro n h
  obtain ⟨a,d⟩ := contains n
  apply decide_eq_true
  constructor
  · by_cases g : x.v*(lo n).d<(lo n).v*x.d
    · exact g
    apply False.elim
    apply d
    refine ⟨_,mulPos (positive 1) hi',r,?_⟩
    intro v q
    exact (RelationalTail.split (CutMesh.left hi' (order g) (b _ q)) (hi n)).resolve_left
      (narrow (mulPos (positive 1) hi') (weakStrict e h))
  by_cases g : (hi n).v*y.d<y.v*(hi n).d
  · exact g
  apply False.elim
  apply a
  refine ⟨_,mulPos (positive 1) hj,s,?_⟩
  intro v q
  exact (RelationalTail.split (CutMesh.right hj (order g) (c _ q)) (lo n)).resolve_right
    (narrow (mulPos (positive 1) hj) (weakStrict f h))

theorem criterion (x y : Value) :
    Lower imag x ∧ Upper imag y ↔ ∃ n, check n x y=true := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨m,h,e⟩ := complete a b
    obtain ⟨n,rfl⟩ := oneRep h
    have t : Int.ofNat (n+1)<Int.ofNat (n+2) := refl _
    have v := rightScale (positive (n+1)) (show 1≤Int.ofNat (n+2) from positive _)
    rw [Int.one_mul] at v
    exact ⟨n+1,e _ (tri t v)⟩
  rintro ⟨_,a⟩
  exact verify a

#print axioms contains
#print axioms complete
#print axioms criterion
end PoleAngle
