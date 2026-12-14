import SpikePopcorn
set_option autoImplicit false
namespace Spike
open ModulusZone (Value)
open AdjacentSplice (Same delta)
open WindowSlope (le area)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open PrimitiveChord (Error merge)
open GaugeLedger (unit)
open RelationalTail (Late Sep Supply Cauchy)
open OrdinaryTag (Sum)
open MovingWindow (Near)
open RationalAnchor (At)
open RationalDensity (Dense Graph)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open CutShape (IsCut)
open GaugeReplay (carryLe carryAdd)
open RelationalTail (Family lower_cutoff Lower Upper)
open NamedGraph (Agree)
open GaugeReplay (carrySep carryArea carryLt)
open GaugeBalls (low high interval)
open IncrementFTC (weight)
open PrimitiveIncrement (difference)
variable {a b x y z u v t w : Value} {k j m : Int} {G : Graph} {P : Value → Family} {n : Nat}

open FamilyFTC (Total trans)
open TubeFTC (solid Solid center graph NameGraph stageLe)
open RateGate (Ready)
open PiecewiseMesh (pair assemble)
open RationalDensity (Band)
open PrimitiveRate (formed)
open MetricChart (Close)
open GridReadout (Tube)
variable {H : NameGraph} {U V : Family}

open FamilyFTC (sym shiftSep extension)
open CutHost (Point)
open RealGrid (guess)
open RealWindow (Span)
open MovingWindow (atom)
open FreeSeam (Block Box)
variable {X Y Z T : Point} {l r p q : Value}

variable {S : Family}

open CutHost (rat less)
open ClosureTag (Inside)
variable {A B : Point}

open MovingSeam (PlusCuts)
variable {C : Point} {W L R : Family}

open TubeSlope (Shadows)
open TubeFTC (Accept Exact Domain clip)
variable {K : NameGraph}

open TubeFTC (Secants)
open RelationalTail (mid)
variable {E : Value → Value → Prop}


open FamilyFTC (changeAt)
open TubeSlope (oriented)
open NamedContinuity (clip join reverse close_of_agree)


open TubePatch (Field supplied)
open RealGrid (score Tagged Fine)
variable {Q D : Field}



open TubeDivision (WeakRun WeakDivisions Gauge)
open TubePatch (smaller larger)
variable {R : Gauge}


variable {i o : Int} {f g : Nat → Int}
variable {D : Plan} {c : Int}

variable {F J : Data}


open RationalProgram.Fixed (optimal interior index select selected)

variable {p' q' : Nat}
private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]

private theorem monotone (x : Value) (h : le y z) : le (add x y) (add x z) := by
  dsimp only [le,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix x.v y.d,mix x.v z.d,timesComm z.d y.d,
    timesComm x.d z.d,timesComm x.d y.d,mix y.v x.d z.d,mix z.v x.d y.d]
  exact orderJoin (refl _) (rightScale (mulPos x.pos x.pos) h)

private theorem ze (x : Value) : add (atom 0) x=x := by
  have ex {r s : Value} (i : r.v=s.v) (j : r.d=s.d) : r=s := by
    cases r;cases s;dsimp only at i j;cases i;cases j;rfl
  apply ex <;> dsimp only [atom,add,AdjacentSplice.plus]
  · rw [zeroTimes,comm,Int.add_zero,timesComm _ 1,Int.one_mul]
  exact Int.one_mul _


-- Upper bound on the actual completed sum, not a rounded outer read.
theorem upper (hk : 0<k) (n : Nat) (h : Mesh popcorn k (rat x) (rat y) S) :
    ¬Lower S (budget (bank n) (2*mass (bank n)) hk (positive n) x y) := by
  obtain ⟨U,u,g⟩ := estimate hk (positive n) (route n) h
  rintro ⟨j,hj,r,l⟩
  obtain ⟨i,v⟩ := (ready u).2 j hj
  obtain ⟨m,p⟩ := g (r+i)
  obtain ⟨s,w,a,b,d⟩ := p _ _ (RealGrid.fixed _ m) (RealGrid.fixed _ m)
  let t := budget (bank n) (2*mass (bank n)) hk (positive n) x y
  have e : Sep j (add (atom 0) t) (add w t) := by
    rw [ze]
    exact CutMesh.right hj d.1 (l _ (lower_cutoff (Nat.le_add_right _ _) a))
  have z := (shiftSep _ _ _ _).mp e
  obtain ⟨f,c,q⟩ := flatZero u i
  have x : Same (atom 0) f := by
    dsimp only [Same,atom]
    rw [q,zeroTimes,zeroTimes]
  exact v _ _ (lower_cutoff (Nat.le_add_left _ _) b) c (carrySep x rfl z)

private theorem mult {a b : Int} (p : 0≤a) (q : 0≤b) : 0≤a*b := by
  by_cases e : 0<a
  · have f := scale e q
    rw [timesComm a 0,zeroTimes] at f
    exact f
  rw [anti (order e) p,zeroTimes]
  exact refl _

theorem nonneg (h : Mesh popcorn k X Y S) (n : Nat) :
    ∃ v, Late S n v ∧ 0≤v.v := by
  induction h with
  | @leaf X Y T Z xy f t z =>
    have z' : ∃ v, Late (guess Z) n v ∧ 0≤v.v := by
      rcases z with e|⟨_,_,_,_,e⟩
      · exact ⟨_,pointread e n,refl _⟩
      exact ⟨_,pointread e n,weak (positive 0)⟩
    obtain ⟨v,o,p⟩ := z'
    obtain ⟨j,hj,m,g⟩ := WindowRate.wide xy
    obtain ⟨x,l⟩ := RealGrid.supply X (n+m)
    obtain ⟨y,r⟩ := RealGrid.supply Y (n+m)
    have s := Nat.le_add_left m n
    have d := weak ((gap _ _).mp (RelationalTail.pos hj
      (g _ _ (lower_cutoff s l) (lower_cutoff s r))))
    have b := Nat.le_add_right n m
    exact ⟨_,⟨n,Nat.le_refl _,x,y,v,lower_cutoff b l,lower_cutoff b r,o,rfl⟩,mult d p⟩
  | join _ _ l r =>
    obtain ⟨v,hv,f⟩ := l
    obtain ⟨w,hw,g⟩ := r
    exact ⟨_,assemble hv hw,orderJoin (mult f (weak w.pos)) (mult g (weak v.pos))⟩

theorem lower (h : Mesh popcorn k X Y S) : ¬Upper S (atom 0) := by
  rintro ⟨i,hi,n,g⟩
  obtain ⟨v,h,d⟩ := nonneg h n
  have p := RelationalTail.pos hi (g _ h)
  dsimp only [atom] at p
  rw [timesComm _ 1,Int.one_mul,zeroTimes] at p
  exact noLt d p

def cap (n : Nat) (hk : 0<k) : Value :=
  add (unit (positive n)) ⟨4*Int.ofNat n,k,hk⟩

theorem bounded (n : Nat) (hk : 0<k) (x0 : le (atom 0) x) (y1 : le y (atom 1))
    (h : Mesh popcorn k (rat x) (rat y) S) :
    (¬Upper S (atom 0)) ∧ ¬Lower S (cap n hk) := by
  have a : le (area x y (unit (positive n))) (unit (positive n)) := by
    dsimp only [le,atom] at x0 y1
    rw [zeroTimes,timesComm x.v 1,Int.one_mul] at x0
    rw [timesComm y.v 1,Int.one_mul,Int.one_mul] at y1
    have i := orderJoin (rightScale x.pos y1) (refl (-(x.v*y.d)))
    have d := orderJoin (refl (y.d*x.d)) (rightScale y.pos x0)
    rw [zeroTimes,Int.add_zero] at d
    have p := orderJoin d (refl (-(x.v*y.d)))
    rw [asc,inverse,Int.add_zero] at p
    have q : delta y x ≤ y.d*x.d := tri i p
    dsimp only [le,area,unit]
    rw [timesComm (delta _ _) 1,Int.one_mul,Int.one_mul]
    exact rightScale (positive n) q
  have b : le (fee (bank n) (2*mass (bank n)) hk) ⟨4*Int.ofNat n,k,hk⟩ := by
    have u := rightScale hk (scale (show (0:Int)<2 from positive 1) (economical n))
    dsimp only [le,fee]
    rw [←slide (2:Int) (2*Int.ofNat n),←slide (2:Int) 2,show (2:Int)*2=4 from rfl] at u
    simp only [slide,timesComm,switch] at u ⊢
    exact u
  have c : le (budget (bank n) (2*mass (bank n)) hk (positive n) x y) (cap n hk) := by
    unfold budget
    apply FamilyFTC.trans (monotone _ b)
    unfold cap
    rw [sym,sym (unit _)]
    exact monotone _ a
  exact ⟨lower h,fun ⟨j,hj,m,t⟩ => upper hk n h
    ⟨j,hj,m,fun v e => CutMesh.left hj c (t v e)⟩⟩


theorem square (n : Nat) (hn : 0<Int.ofNat n) (x0 : le (atom 0) x) (y1 : le y (atom 1))
    (h : Mesh popcorn (2*Int.ofNat n*Int.ofNat n) (rat x) (rat y) S) :
    (¬Upper S (atom 0)) ∧ ¬Lower S ⟨3,Int.ofNat n,hn⟩ := by
  have hk : 0<2*Int.ofNat n*Int.ofNat n := mulPos (mulPos (positive 1) hn) hn
  obtain ⟨l,u⟩ := bounded n hk x0 y1 h
  have a : le (unit (positive n)) (unit hn) := by
    dsimp only [le,unit]
    rw [Int.one_mul,Int.one_mul]
    exact weak (show Int.ofNat n<Int.ofNat (n+1) from refl _)
  have b : le ⟨4*Int.ofNat n,_,hk⟩ ⟨2,Int.ofNat n,hn⟩ := by
    dsimp only [le]
    rw [←slide,←slide (2:Int) 2]
    exact refl _
  have c : le (cap n hk) (add (unit hn) ⟨2,Int.ofNat n,hn⟩) := by
    unfold cap
    apply FamilyFTC.trans (monotone _ b)
    rw [sym,sym (unit hn)]
    exact monotone _ a
  have d : le (add (unit hn) ⟨2,Int.ofNat n,hn⟩) ⟨3,Int.ofNat n,hn⟩ := by
    dsimp only [le,add,AdjacentSplice.plus,unit]
    rw [←distributeLeft,slide]
    exact refl _
  exact ⟨l,fun ⟨j,hj,m,t⟩ => u
    ⟨j,hj,m,fun v e => CutMesh.left hj (FamilyFTC.trans c d) (t v e)⟩⟩

#print axioms square
#print axioms upper
#print axioms nonneg
#print axioms lower
#print axioms bounded
end Spike
