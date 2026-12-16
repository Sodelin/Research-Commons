import NamedBivariatePolynomial0030
set_option autoImplicit false
namespace CoefficientPole.NamedTernaryPolynomial0215
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Below Late)
open NamedGraph (constant Agree)
open NamedContinuity (Center approximate clip reverse join close_of_agree)
open MetricChart (Close)
open MovingWindow (Near atom)
open WindowOscillation (InWindow)
open SignedOrderCore (positive mulPos weak oneRep)
open FiniteIntervalBounds (Bounded bounded_add bounded_mul)
open FiniteModulusSum (monotone)
open EndpointMotion (add)
open OrientedCut (neg)
local notation "M" => RealLinear.mul

abbrev Expr := Value → Value → Value → Value

structure Control (F : Expr) (a b : Value) : Prop where
  bound : ∃ R : Int, 0<R ∧ ∀ x y z, InWindow x a b → InWindow y a b → InWindow z a b → Bounded R (F x y z)
  near : ∀ j : Int, 0<j → ∃ i : Int, 0<i ∧
    ∀ x y z u v w, InWindow x a b → InWindow y a b → InWindow z a b →
      InWindow u a b → InWindow v a b → InWindow w a b →
      Near i x u → Near i y v → Near i z w → Near j (F x y z) (F u v w)

variable {a b : Value} {F G : Expr}

theorem Control.product (f : Control F a b) (g : Control G a b) :
    Control (fun x y z => M (F x y z) (G x y z)) a b := by
  obtain ⟨p,P,FP⟩ := f.bound
  obtain ⟨q,Q,GQ⟩ := g.bound
  refine ⟨⟨p*q,mulPos P Q,fun x y z X Y Z => bounded_mul (weak P) (weak Q) (FP x y z X Y Z) (GQ x y z X Y Z)⟩,?_⟩
  intro j J
  have J2 := mulPos (positive 1) J
  obtain ⟨m,MP,T⟩ := f.near ((2*j)*q) (mulPos J2 Q)
  obtain ⟨n,NP,U⟩ := g.near ((2*j)*p) (mulPos J2 P)
  have A := Int.le_max_left m n
  have B := Int.le_max_right m n
  refine ⟨max m n,Int.lt_of_lt_of_le MP A,fun x y z u v w X Y Z V W U0 D E H => ?_⟩
  exact FiniteProductModulus.bounded_product_near J (FP u v w V W U0) (GQ x y z X Y Z)
    (T x y z u v w X Y Z V W U0 (monotone MP A D) (monotone MP A E) (monotone MP A H))
    (U x y z u v w X Y Z V W U0 (monotone NP B D) (monotone NP B E) (monotone NP B H))

theorem Control.sum (f : Control F a b) (g : Control G a b) :
    Control (fun x y z => add (F x y z) (G x y z)) a b := by
  obtain ⟨p,P,FP⟩ := f.bound
  obtain ⟨q,Q,GQ⟩ := g.bound
  refine ⟨⟨p+q,Int.add_pos P Q,fun x y z X Y Z => bounded_add (FP x y z X Y Z) (GQ x y z X Y Z)⟩,?_⟩
  intro j J
  have J2 := mulPos (positive 1) J
  obtain ⟨m,MP,T⟩ := f.near (2*j) J2
  obtain ⟨n,NP,U⟩ := g.near (2*j) J2
  have A := Int.le_max_left m n
  have B := Int.le_max_right m n
  refine ⟨max m n,Int.lt_of_lt_of_le MP A,fun x y z u v w X Y Z V W U0 D E H => ?_⟩
  have L := T x y z u v w X Y Z V W U0 (monotone MP A D) (monotone MP A E) (monotone MP A H)
  have R := U x y z u v w X Y Z V W U0 (monotone NP B D) (monotone NP B E) (monotone NP B H)
  exact ⟨CircleCompletion.joinNear L.1 R.1,CircleCompletion.joinNear L.2 R.2⟩

private theorem boundNeg {x : Value} {P : Int} (H : Bounded P x) : Bounded P (neg x) := by
  obtain ⟨L,U⟩ := H
  change -P*x.d≤x.v*1 at L
  change x.v*1≤P*x.d at U
  change -P*x.d≤-x.v*1 ∧ -x.v*1≤P*x.d
  simp only [Int.mul_one,Int.neg_mul] at *
  exact ⟨Int.neg_le_neg U,by simpa only [Int.neg_neg] using Int.neg_le_neg L⟩

theorem Control.reflect (f : Control F a b) :
    Control (fun x y z => neg (F x y z)) a b := by
  obtain ⟨p,P,FP⟩ := f.bound
  refine ⟨⟨p,P,fun x y z X Y Z => boundNeg (FP x y z X Y Z)⟩,?_⟩
  intro j J
  obtain ⟨m,MP,T⟩ := f.near j J
  refine ⟨m,MP,fun x y z u v w X Y Z V W U0 D E H => ?_⟩
  have U := T x y z u v w X Y Z V W U0 D E H
  exact ⟨fun E => U.2 (OrientedCut.reflected.mp E),fun E => U.1 (OrientedCut.reflected.mp E)⟩

theorem first : Control (fun x _ _ => x) a b := by
  obtain ⟨p,P,H⟩ := CubicTiltFTC.major a b
  exact ⟨⟨p,P,fun x _ _ X _ _ => H x X⟩,fun j J => ⟨j,J,fun _ _ _ _ _ _ _ _ _ _ _ _ E _ _ => E⟩⟩

theorem second : Control (fun _ y _ => y) a b := by
  obtain ⟨p,P,H⟩ := CubicTiltFTC.major a b
  exact ⟨⟨p,P,fun _ y _ _ Y _ => H y Y⟩,fun j J => ⟨j,J,fun _ _ _ _ _ _ _ _ _ _ _ _ _ E _ => E⟩⟩

theorem third : Control (fun _ _ z => z) a b := by
  obtain ⟨p,P,H⟩ := CubicTiltFTC.major a b
  exact ⟨⟨p,P,fun _ _ z _ _ Z => H z Z⟩,fun j J => ⟨j,J,fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ E => E⟩⟩


def evaluate (a b : Value) (F : Expr) (X Y Z : Family) : Family :=
  fun i v => ∃ x y z, InWindow x a b ∧ InWindow y a b ∧ InWindow z a b ∧
    Close (Int.ofNat i+1) X (constant x) ∧ Close (Int.ofNat i+1) Y (constant y) ∧
      Close (Int.ofNat i+1) Z (constant z) ∧ v=F x y z

variable {X Y Z X' Y' Z' : Family}

theorem supply (O : WindowSlope.le a b) (HX : Center a b X) (HY : Center a b Y) (HZ : Center a b Z) :
    Supply (evaluate a b F X Y Z) := by
  intro i
  obtain ⟨x,XL,XU,XH⟩ := approximate O HX (positive i)
  obtain ⟨y,YL,YU,YH⟩ := approximate O HY (positive i)
  obtain ⟨z,ZL,ZU,ZH⟩ := approximate O HZ (positive i)
  exact ⟨F x y z,i,Nat.le_refl _,x,y,z,⟨XL,XU⟩,⟨YL,YU⟩,⟨ZL,ZU⟩,XH,YH,ZH,rfl⟩

private theorem samplesNear {x y : Value} {m : Int} (P : 0<m)
    (S : Supply X) (T : Supply X') (A : Agree X X')
    (p : Close (2*(2*m)) X (constant x)) (q : Close (2*(2*m)) X' (constant y)) :
    Near m x y := by
  have P2 := mulPos (positive 1) P
  have P4 := mulPos (positive 1) P2
  have R := join T (close_of_agree A P4) q
  have L : 2*m≤2*(2*m) := by omega
  obtain ⟨i,I⟩ := join S (reverse (clip P2 L p)) R
  exact I x y ⟨i,Nat.le_refl _,rfl⟩ ⟨i,Nat.le_refl _,rfl⟩

theorem transport (C : Control F a b)
    (SX : Supply X) (SX' : Supply X') (SY : Supply Y) (SY' : Supply Y')
    (SZ : Supply Z) (SZ' : Supply Z')
    (AX : Agree X X') (AY : Agree Y Y') (AZ : Agree Z Z') :
    Below (evaluate a b F X Y Z) (evaluate a b F X' Y' Z') := by
  intro j J
  obtain ⟨m,P,U⟩ := C.near j J
  have W := mulPos (positive 1) (mulPos (positive 1) P)
  obtain ⟨i,I⟩ := oneRep W
  change 2*(2*m)=Int.ofNat i+1 at I
  refine ⟨i,?_⟩
  rintro _ _ ⟨r,R,x,y,z,Wx,Wy,Wz,Cx,Cy,Cz,rfl⟩ ⟨s,S,u,v,w,Wu,Wv,Ww,Cu,Cv,Cw,rfl⟩
  have R' : 2*(2*m) ≤ Int.ofNat r+1 := I ▸ Int.add_le_add_right (Int.ofNat_le.mpr R) _
  have S' : 2*(2*m) ≤ Int.ofNat s+1 := I ▸ Int.add_le_add_right (Int.ofNat_le.mpr S) _
  exact (U x y z u v w Wx Wy Wz Wu Wv Ww
    (samplesNear P SX SX' AX (clip W R' Cx) (clip W S' Cu))
    (samplesNear P SY SY' AY (clip W R' Cy) (clip W S' Cv))
    (samplesNear P SZ SZ' AZ (clip W R' Cz) (clip W S' Cw))).2

theorem congr (C : Control F a b)
    (SX : Supply X) (SX' : Supply X') (SY : Supply Y) (SY' : Supply Y')
    (SZ : Supply Z) (SZ' : Supply Z')
    (AX : Agree X X') (AY : Agree Y Y') (AZ : Agree Z Z') :
    Agree (evaluate a b F X Y Z) (evaluate a b F X' Y' Z') :=
  ⟨transport C SX SX' SY SY' SZ SZ' AX AY AZ,
   transport C SX' SX SY' SY SZ' SZ ⟨AX.2,AX.1⟩ ⟨AY.2,AY.1⟩ ⟨AZ.2,AZ.1⟩⟩

theorem completion (C : Control F a b) (O : WindowSlope.le a b)
    (HX : Center a b X) (HY : Center a b Y) (HZ : Center a b Z) :
    Supply (evaluate a b F X Y Z) ∧ Cauchy (evaluate a b F X Y Z) :=
  ⟨supply O HX HY HZ,transport C HX.1 HX.1 HY.1 HY.1 HZ.1 HZ.1
    ⟨HX.2.1,HX.2.1⟩ ⟨HY.2.1,HY.2.1⟩ ⟨HZ.2.1,HZ.2.1⟩⟩


open RationalProgram (Away inv inv_box inv_near)

def quotient (F G : Expr) : Expr := fun x y z => M (F x y z) (inv (G x y z))

def TailAway (G : Expr) (a b : Value) (X Y Z : Family) (n : Int) : Prop :=
  ∃ i : Nat, ∀ d, Late (evaluate a b G X Y Z) i d → Away n d

/-- The reciprocal stock may fail at early readings; only sufficiently
    late joint readings are guarded. -/
theorem quotientComplete (O : WindowSlope.le a b) (HX : Center a b X)
    (HY : Center a b Y) (HZ : Center a b Z) (CF : Control F a b) (CG : Control G a b)
    {n : Int} (N : 0<n) (guard : TailAway G a b X Y Z n) :
    Supply (evaluate a b (quotient F G) X Y Z) ∧ Cauchy (evaluate a b (quotient F G) X Y Z) := by
  refine ⟨supply O HX HY HZ,?_⟩
  obtain ⟨M0,P,FB⟩ := CF.bound
  have CA := (completion CF O HX HY HZ).2
  have CB := (completion CG O HX HY HZ).2
  obtain ⟨i,H⟩ := guard
  intro j J
  have D := mulPos (positive 1) J
  obtain ⟨l,A⟩ := CA ((2*j)*n) (mulPos D N)
  obtain ⟨r,B⟩ := CB (((2*j)*M0)*(n*n)) (mulPos (mulPos D P) (mulPos N N))
  let t := i+l+r
  refine ⟨t,?_⟩
  rintro _ _ ⟨h,T,x,y,z,WX,WY,WZ,CX,CY,CZ,rfl⟩ ⟨s,U,u,v,w,WU,WV,WW,CU,CV,CW,rfl⟩
  have one (f : Expr) : Late (evaluate a b f X Y Z) t (f x y z) :=
    ⟨h,T,x,y,z,WX,WY,WZ,CX,CY,CZ,rfl⟩
  have two (f : Expr) : Late (evaluate a b f X Y Z) t (f u v w) :=
    ⟨s,U,u,v,w,WU,WV,WW,CU,CV,CW,rfl⟩
  have il : i ≤ t := Nat.le_trans (Nat.le_add_right i l) (Nat.le_add_right (i+l) r)
  have ll : l ≤ t := Nat.le_trans (Nat.le_add_left l i) (Nat.le_add_right (i+l) r)
  have rl : r ≤ t := Nat.le_add_left r (i+l)
  have W1 := H _ (RelationalTail.lower_cutoff il (one G))
  have W2 := H _ (RelationalTail.lower_cutoff il (two G))
  have A1 := RelationalTail.lower_cutoff ll (one F)
  have A2 := RelationalTail.lower_cutoff ll (two F)
  have B1 := RelationalTail.lower_cutoff rl (one G)
  have B2 := RelationalTail.lower_cutoff rl (two G)
  exact (FiniteProductModulus.bounded_product_near J (FB u v w WU WV WW)
    (inv_box N W1) ⟨A _ _ A2 A1,A _ _ A1 A2⟩
    (inv_near N W1 W2 ⟨B _ _ B2 B1,B _ _ B1 B2⟩)).2

#print axioms supply
#print axioms completion
#print axioms congr
#print axioms quotientComplete
end CoefficientPole.NamedTernaryPolynomial0215
