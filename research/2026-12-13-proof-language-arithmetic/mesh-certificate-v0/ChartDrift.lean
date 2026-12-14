import CircleLookup
set_option autoImplicit false
namespace ChartChord
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep)
open CutHost (Point Same)
open CircleCover (Axis front lateral pullback)
open CircleSigned (Snap Readout)
open CircleChart (sq Vertex Top Bottom vertex)
open GaugeLedger (unit)
variable {k n : Int} {x y u v : Value} {a b c d : Int}

structure Site where
  x : Point
  y : Point

structure Code (P : Site) where
  axis : Axis
  param : Point
  read : Readout (front P.x P.y axis) (lateral P.x P.y axis) param

def index : Axis → Nat
  | .east => 0
  | .north => 1
  | .west => 2
  | .south => 3

variable {P Q : Site} {R S : Vertex}

def SameSite (P Q : Site) := Same P.x Q.x ∧ Same P.y Q.y

def Seen (k : Int) (P : Site) (R : Vertex) :=
  Snap k P.x ⟨R.num.1,R.den,R.pos⟩ ∧ Snap k P.y ⟨R.num.2,R.den,R.pos⟩

def Shot (k : Int) (C : Code P) (R : Vertex) :=
  ∃ t, Snap (2*(8*k)) C.param t ∧ R = vertex (index C.axis) t

theorem supply (C : Code P) (hk : 0<k) : ∃ R, Shot k C R := by
  obtain ⟨t,e⟩ := CircleSigned.sample C.read.1 (mulPos (positive 1) (mulPos (positive 7) hk))
  exact ⟨_,_,e,rfl⟩

theorem cover (a : CircleSigned.Domain P.x) (b : CircleSigned.Domain P.y)
    (e : CircleSigned.Norm P.x P.y) : Nonempty (Code P) := by
  obtain ⟨i,h⟩ := CircleCover.total a b e
  obtain ⟨t,r,_⟩ := h.2.2
  exact ⟨i,t,r⟩

theorem world {C : Code P} (hk : 0<k) (s : Shot k C R) : Seen k P R := by
  obtain ⟨i,T,g⟩ := C
  obtain ⟨t,p,rfl⟩ := s
  obtain ⟨_,a,b⟩ := g.2 _ hk _ p
  have w := CircleSigned.nonnegative a
  cases i
  · exact ⟨w,b⟩
  · exact ⟨pullback b,w⟩
  · exact ⟨pullback w,pullback b⟩
  · change Snap k P.x ⟨- - (CircleChart.Y t),_,_⟩ ∧ _
    rw [Int.neg_neg]
    exact ⟨b,pullback w⟩

theorem copy {A B : Point} (h : Same A B) (s : Snap k A x) : Snap k B x := by
  obtain ⟨l,r,⟨u,p,t⟩,v,q,e⟩ := s
  exact ⟨l,r,⟨u,(h u).2.mp p,t⟩,v,(h v).1.mp q,e⟩

private theorem abs_sq (h : 0<b) (e : a≤b) (f : -a≤b) : sq a≤sq b := by
  by_cases p : 0<a
  · exact tri (scale p e) (rightScale h e)
  have m := negOrder (order p)
  rw [Int.neg_zero] at m
  have t := tri (CircleChart.scale0 m f) (rightScale h f)
  rw [timesComm (-a),timesNeg,timesComm (-a) a,timesNeg,Int.neg_neg] at t
  exact t

private theorem axis_bound {A : Point} (hk : 0<k)
    (e : Snap (2*(8*k)) A x) (g : Snap (2*(8*k)) A y) :
    32*sq ((y.v*x.d-x.v*y.d)*k) ≤ sq (y.d*x.d) := by
  have p := mulPos (positive 7) hk
  have u := order (fun h => CircleSigned.nearer p e g (weak h))
  have v := order (fun h => CircleSigned.nearer p g e (weak h))
  rw [timesComm x.d] at u
  rw [←diff,timesNeg] at v
  have q := abs_sq (mulPos y.pos x.pos) u v
  apply tri (rightScale' (CircleChart.nn ((y.v*x.d-x.v*y.d)*k))
    (show (32:Int)≤8*8 by decide))
  unfold sq at q ⊢
  simp only [slide,switch,timesComm] at q ⊢
  exact q
  where rightScale' {a b c : Int} (p : 0≤a) (h : b≤c) : b*a≤c*a := by
          rw [timesComm,timesComm c]
          exact CircleChart.scale0 p h

theorem drift (hk : 0<k) (h : SameSite P Q)
    (e : Seen (2*(8*k)) P R) (g : Seen (2*(8*k)) Q S) : Top R S (unit hk) := by
  have a := axis_bound hk (copy h.1 e.1) g.1
  have b := axis_bound hk (copy h.2 e.2) g.2
  refine ⟨?_,?_⟩
  · change 0≤1*(S.den*R.den)
    rw [Int.one_mul]
    exact weak (mulPos S.pos R.pos)
  dsimp only [unit,CircleChart.dx]
  rw [Int.one_mul]
  have d := orderJoin a b
  rw [←distribute,show (32:Int)=2*16 from rfl,slide] at d
  apply unscale (show (0:Int)<2 from positive 1)
  rw [show (2:Int)=1+1 from rfl,distributeLeft 1 1 (sq _),Int.one_mul]
  exact d

#print axioms supply
#print axioms cover
#print axioms world
#print axioms copy
#print axioms drift
end ChartChord
