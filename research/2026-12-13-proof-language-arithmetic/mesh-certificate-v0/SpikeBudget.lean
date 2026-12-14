import SpikePaint
set_option autoImplicit false
namespace Spike.Stack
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



variable {I : Type} {F J : Data} {tag : I → Point} {cost : I → Value}
  {l₀ r₀ l₁ r₁ : Bool} {a₀ a₁ : Bool → Value} {U₀ U₁ : Bool → I → Prop}
  {H₀ H₁ : I → Prop} {d e : Value}
theorem symV (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _


theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]

theorem monotone {z : Value} (x : Value) (h : le y z) : le (add x y) (add x z) := by
  dsimp only [le,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix x.v y.d,mix x.v z.d,timesComm z.d y.d,
    timesComm x.d z.d,timesComm x.d y.d,mix y.v x.d z.d,mix z.v x.d y.d]
  exact orderJoin (refl _) (rightScale (mulPos x.pos x.pos) h)


theorem assoc (x y z : Value) : add (add x y) z=add x (add y z) := by
  dsimp only [add,AdjacentSplice.plus]
  congr 1
  · rw [distributeLeft,distributeLeft,slide,slide y.v,asc,switch z.v x.d,
      timesComm x.d z.d,←slide y.v,timesComm x.d (z.v*y.d)]
  · exact slide _ _ _

theorem transV {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)

theorem both {z : Value} {r : Value} (h : le x y) (q : le z r) : le (add x z) (add y r) := by
  apply transV (monotone x q)
  rw [symV x r,symV y r]
  exact monotone r h


theorem asle (h : Same x y) : le x y := by
  unfold Same at h
  unfold le
  rw [h]
  exact refl _

theorem exchange (a b c d : Value) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [assoc,←assoc b,symV b c,assoc c,←assoc]


theorem ze (x : Value) : add (atom 0) x=x := by
  have ex {r s : Value} (i : r.v=s.v) (j : r.d=s.d) : r=s := by
    cases r;cases s;dsimp only at i j;cases i;cases j;rfl
  apply ex <;> dsimp only [atom,add,AdjacentSplice.plus]
  · rw [zeroTimes,comm,Int.add_zero,timesComm _ 1,Int.one_mul]
  exact Int.one_mul _


def coin (x : Value) : Plan := ⟨0,fun _ => rat (atom 0),fun _ => 0,fun _ _ => refl _,x.d,x.pos⟩
def Dual (S V : Family) (X Y : Point) (e : Value) (hk : 0<k) (hj : 0<j) :=
  Sync S V X Y (coin e) e.v hk hj

theorem fee_plus (hk : 0<k) (x y : Value) :
    Same (add (fee (coin x) x.v hk) (fee (coin y) y.v hk))
      (fee (coin (add x y)) (add x y).v hk) := by
  dsimp only [Same,add,fee,coin,AdjacentSplice.plus]
  apply anti <;> simp only [distribute,distributeLeft,slide,switch,timesComm] <;> exact refl _

theorem join_pad (hk : 0<k) (hj : 0<j)
    (l : Pad v w (budget (coin d) d.v hk hj x y))
    (r : Pad p q (budget (coin e) e.v hk hj y z)) :
    Pad (add v p) (add w q) (budget (coin (add d e)) (add d e).v hk hj x z) := by
  apply inflate (combine l r)
  unfold budget
  rw [exchange]
  exact asle (carryAdd (GaugeLedger.telescope _ _ _ _) (fee_plus hk _ _))

theorem promote (hk : 0<k) (hj : 0<j) (l : le x y) :
    le (budget (coin x) x.v hk hj a b) (budget (coin y) y.v hk hj a b) := by
  apply monotone
  dsimp only [le,fee,coin]
  rw [switch x.v k,switch y.v k]
  exact scale hk l

theorem pay_sum (l : Bool) (x : Value) : add (pay l x false) (pay l x true)=x := by
  cases l
  · change add x (atom 0)=x
    rw [symV,ze]
  exact ze x

theorem sum_dual (hk : 0<k) (hj : 0<j)
    (h : Dual S U X T d hk hj) (g : Dual V W T Y e hk hj) :
    Dual (pair S V) (pair U W) X Y (add d e) hk hj := by
  intro n
  obtain ⟨i,a⟩ := h n
  obtain ⟨j,b⟩ := g n
  obtain ⟨y,s⟩ := RealGrid.supply T (i+j)
  refine ⟨i+j,?_⟩
  intro x z hx hz
  have m := Nat.le_add_right i j
  have o := Nat.le_add_left j i
  obtain ⟨v,w,l,r,e⟩ := a _ _ (lower_cutoff m hx) (lower_cutoff m s)
  obtain ⟨t,q,u,h,f⟩ := b _ _ (lower_cutoff o s) (lower_cutoff o hz)
  exact ⟨_,_,assemble l u,assemble r h,join_pad hk hj e f⟩

theorem cap_dual (hk : 0<k) (hj : 0<j)
    (h : Dual S U X Y d hk hj) (r : le d e) : Dual S U X Y e hk hj := by
  intro n
  obtain ⟨m,g⟩ := h n
  refine ⟨m,?_⟩
  intro x y hx hy
  obtain ⟨u,w,a,b,t⟩ := g x y hx hy
  exact ⟨_,_,a,b,inflate t (promote hk hj r)⟩

#print axioms fee_plus
#print axioms join_pad
#print axioms promote
#print axioms pay_sum
#print axioms sum_dual
#print axioms cap_dual
end Spike.Stack
