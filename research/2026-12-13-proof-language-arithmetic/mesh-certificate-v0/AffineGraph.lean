import SatLip
set_option autoImplicit false
namespace AffineGraph
open ModulusZone SignedOrderCore PairArithmetic AdjacentSplice
open ArbitraryTag (Lip)
open LipschitzGrid (affine)

def graph (s t : Int) (x y : Value) : Prop := Same (affine s t x) y

def magnitude (s : Int) := if s<0 then -s else s

theorem supply (s t : Int) (x : Value) : ∃ y, graph s t x y := ⟨affine s t x,rfl⟩

theorem tilt (s t : Int) (x y : Value) :
    delta (affine s t x) (affine s t y) = s*delta x y := by
  have cancel (a b c : Int) : a+c-(b+c)=a-b := by
    rw [Int.sub_eq_add_neg,flipSum,comm (-b),asc,←asc c,inverse,comm 0,Int.add_zero]
    rfl
  dsimp only [delta,affine]
  rw [distributeLeft,distributeLeft,slide,slide t,slide s,slide t,timesComm y.d x.d,cancel,timesSub]

private theorem mono {m a b : Int} (h : 0≤m) (p : a≤b) : m*a≤m*b := by
  by_cases e : 0<m
  · exact scale e p
  rw [anti (order e) h,zeroTimes,zeroTimes]
  exact refl _

private theorem signed {s t H : Int} (lo : -H≤t) (hi : t≤H) : s*t≤magnitude s*H := by
  unfold magnitude
  by_cases neg : s<0
  · rw [if_pos neg]
    have a := negOrder (weak neg)
    rw [Int.neg_zero] at a
    have b := negOrder lo
    rw [Int.neg_neg] at b
    have q := mono a b
    rw [timesNeg,timesComm (-s) t,timesNeg,Int.neg_neg,timesComm t s] at q
    exact q
  rw [if_neg neg]
  exact mono (order neg) hi

private def raw (s t : Int) (x y : Value) := y=affine s t x

private theorem raw_lip (s t : Int) : Lip (raw s t) (magnitude s) := by
  intro x y u v hu hv H lo hi
  unfold raw at hu hv
  subst u v
  change x.d*y.d*delta (affine s t x) (affine s t y) ≤ x.d*y.d*(magnitude s*H)
  rw [tilt]
  exact scale (mulPos x.pos y.pos) (signed lo hi)

theorem lip (s t : Int) : Lip (graph s t) (magnitude s) := by
  intro x y u v hu hv
  exact lip_sat (raw_lip s t) x y u v ⟨x,affine s t x,rfl,rfl,hu⟩ ⟨y,affine s t y,rfl,rfl,hv⟩

#print axioms supply
#print axioms tilt
#print axioms lip
end AffineGraph
