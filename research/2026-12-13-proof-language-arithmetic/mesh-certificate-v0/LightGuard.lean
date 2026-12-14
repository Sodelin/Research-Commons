import PlaneDistance
set_option autoImplicit false
namespace LightGuard
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open PlanarFTC (Vector)
open PlanarAlgebra (A B D norm one quotient)
open PoleFixture (Box In)
open SegmentFTC (along)
open MovingWindow (atom)
open WindowSlope (le)
open PlaneTaylor (denom Safe inv Clear)
variable {p v z : Vector} {x y a b t : Value} {k n c d u r i j m : Int}

private theorem nt (a b : Int) : (-a)*b= -(a*b) := by rw [timesComm,timesNeg,timesComm]

def line (u r : Int) (t : Value) := u*t.d+r*t.v
def Match (i j : Int) := (0<i ∧ 0<j) ∨ (0< -i ∧ 0< -j)
def Gap (d k i : Int) := d≤k*i ∨ d≤k*(-i)

private theorem shift {x y : Int} : x+y≤0 ↔ y≤ -x := by
  constructor
  · intro h
    have e := orderJoin h (refl (-x))
    rw [comm x y,asc,inverse,Int.add_zero,comm 0,Int.add_zero] at e
    exact e
  intro h
  have e := orderJoin (refl x) h
  rw [inverse] at e
  exact e

private theorem shift' {x y : Int} : 0≤x+y ↔ -x≤y := by
  constructor
  · intro h
    have e := orderJoin h (refl (-x))
    rw [comm x y,asc,inverse,Int.add_zero,comm 0,Int.add_zero] at e
    exact e
  intro h
  have e := orderJoin (refl x) h
  rw [inverse] at e
  exact e

private theorem negate (u r : Int) (t : Value) : line (-u) (-r) t = -line u r t := by
  rw [line,nt,nt,line,flipSum]

private theorem turn (i j : Int) : Match (-i) (-j) ↔ Match i j := by
  unfold Match
  rw [Int.neg_neg,Int.neg_neg]
  exact ⟨fun h => h.symm,fun h => h.symm⟩

private theorem addCap (i : Int) (h : 0<j) : i≤i+j := by
  have e := orderJoin (refl i) (weak h)
  rw [Int.add_zero] at e
  exact e

private theorem step (p : 0<r) (g : le a b) :
    line u r a*b.d ≤ line u r b*a.d := by
  have e := scale p g
  unfold line
  rw [distributeLeft,distributeLeft,slide,slide,slide,slide,timesComm a.d b.d]
  exact orderJoin (refl _) e

private theorem clear (p : 0<r) (e : Match (line u r a) (line u r b)) (h : In a b t) :
    Gap t.d (a.d+b.d) (line u r t) := by
  rcases e with ⟨g,_⟩|⟨_,g⟩
  · have f := rightScale t.pos (show 1≤line u r a from g)
    rw [Int.one_mul] at f
    have b' := tri f (step p h.1)
    rw [timesComm _ a.d] at b'
    exact .inl (tri b' (rightScale (reflectPos a.pos (tri t.pos b')) (addCap _ b.pos)))
  have f := rightScale t.pos (show 1≤ -line u r b from g)
  rw [Int.one_mul,nt] at f
  have b' := tri f (negOrder (step p h.2))
  rw [timesComm _ b.d,←timesNeg] at b'
  exact .inr (tri b' (rightScale (reflectPos b.pos (tri t.pos b')) (by rw [comm a.d];exact addCap _ a.pos)))

private theorem root (p : 0<r) (ab : le a b) (e : ¬Match (line u r a) (line u r b)) :
    ∃ t, In a b t ∧ line u r t=0 := by
  have d := order (show ¬0<line u r a from fun g =>
    e (.inl ⟨g,reflectPos a.pos (by rw [timesComm];exact tri (by rw [timesComm];exact mulPos b.pos g) (step p ab))⟩))
  have f : 0≤line u r b := by
    by_cases g : 0< -line u r b
    · have v := negOrder (step p ab (u:=u))
      rw [timesComm _ a.d,←timesNeg,timesComm _ b.d,←timesNeg] at v
      exact False.elim (e (.inr ⟨reflectPos b.pos (tri (mulPos a.pos g) v),g⟩))
    have h := negOrder (order g)
    rw [Int.neg_zero,Int.neg_neg] at h
    exact h
  have h := shift.mp d
  have w := shift'.mp f
  refine ⟨⟨-u,r,p⟩,⟨?_,?_⟩,?_⟩
  · change a.v*r ≤ (-u)*a.d
    rw [timesComm,nt];exact h
  · change (-u)*b.d ≤ b.v*r
    rw [nt,timesComm b.v];exact w
  change u*r+r*(-u)=0
  rw [timesNeg,timesComm r,inverse]


private theorem signs (u : Int) : 0<u ∨ 0< -u ∨ u=0 := by
  by_cases h : 0<u
  · exact .inl h
  by_cases f : 0< -u
  · exact .inr (.inl f)
  have j := negOrder (order f)
  rw [Int.neg_zero,Int.neg_neg] at j
  exact .inr (.inr (anti (order h) j))

private theorem zeroSlope (u : Int) (x : Value) : line u 0 x=u*x.d := by
  rw [line,zeroTimes,Int.add_zero]

theorem separation (e : Match (line u r a) (line u r b)) (h : In a b t) :
    Gap t.d (a.d+b.d) (line u r t) := by
  rcases signs r with p|p|p
  · exact clear p e h
  · have g : Match (line (-u) (-r) a) (line (-u) (-r) b) := by
      rw [negate,negate];exact (turn _ _).mpr e
    have q := clear p g h
    rw [negate,Gap,Int.neg_neg] at q
    exact q.symm
  subst r
  rw [zeroSlope] at e ⊢
  have C := tri a.pos (addCap _ b.pos)
  have z (v : Int) (hv : 0<v) : t.d≤(a.d+b.d)*(v*t.d) := by
    have q := rightScale t.pos (show 1≤(a.d+b.d)*v from mulPos C hv)
    rw [Int.one_mul,slide] at q
    exact q
  rcases e with ⟨g,_⟩|⟨g,_⟩
  · rw [timesComm] at g
    exact .inl (z _ (reflectPos a.pos g))
  rw [timesComm,←timesNeg] at g
  apply Or.inr
  rw [←nt]
  exact z _ (reflectPos a.pos g)

theorem collision (ab : le a b) (e : ¬Match (line u r a) (line u r b)) :
    ∃ t, In a b t ∧ line u r t=0 := by
  rcases signs r with p|p|p
  · exact root p ab e
  · have g : ¬Match (line (-u) (-r) a) (line (-u) (-r) b) := by
      rw [negate,negate];exact fun h => e ((turn _ _).mp h)
    obtain ⟨t,h,f⟩ := root p ab g
    have v := congrArg Neg.neg f
    rw [negate,Int.neg_neg,Int.neg_zero] at v
    exact ⟨t,h,v⟩
  subst r
  rw [zeroSlope,zeroSlope u b] at e
  rcases signs u with q|q|q
  · exact False.elim (e (.inl ⟨mulPos q a.pos,mulPos q b.pos⟩))
  · exact False.elim (e (.inr ⟨by rw [←nt];exact mulPos q a.pos,by rw [←nt];exact mulPos q b.pos⟩))
  exact ⟨a,⟨refl _,ab⟩,by rw [zeroSlope,q,zeroTimes]⟩

theorem stockMatch {h g : Int} (ph : 0<h) (pg : 0<g) :
    Match (h*i) (g*j) ↔ Match i j := by
  unfold Match
  rw [←timesNeg,←timesNeg]
  exact ⟨fun t => t.imp (fun q => ⟨reflectPos ph q.1,reflectPos pg q.2⟩)
    (fun q => ⟨reflectPos ph q.1,reflectPos pg q.2⟩),
    fun t => t.imp (fun q => ⟨mulPos ph q.1,mulPos pg q.2⟩) (fun q => ⟨mulPos ph q.1,mulPos pg q.2⟩)⟩

theorem scaled (pk : 0<k) (e : Gap d c i) (pd : 0<d) : Gap (k*d*d) (k*c) (d*i) := by
  have h (v : Int) (s : d≤c*v) : k*d*d ≤ k*c*(d*v) := by
    rw [slide,slide,switch c d]
    exact scale pk (scale pd s)
  rcases e with g|g
  · exact .inl (h _ g)
  exact .inr (by rw [←timesNeg];exact h _ g)

#print axioms separation
#print axioms collision
#print axioms stockMatch
#print axioms scaled
end LightGuard
