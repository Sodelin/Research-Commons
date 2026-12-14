import Init
import PairArithmetic
set_option autoImplicit false
namespace ModulusZone

structure Value where
  v : Int
  d : Int
  pos : 0<d
structure Sample where
  L : Int
  U : Int
  Q : Int
  E : Int
  pos : 0<Q
  err : 0≤E

def Base (z : Sample) (s : Value) :=
  z.L*s.d≤z.Q*s.v ∧ z.Q*s.v≤z.U*s.d

def Near (z : Sample) (s y : Value) :=
  let Δ := z.Q*(y.v*s.d-s.v*y.d)
  let G := z.E*(s.d*y.d);
  -G≤Δ ∧ Δ≤G

def InBand (z : Sample) (y : Value) :=
  (z.L-z.E)*y.d≤z.Q*y.v ∧ z.Q*y.v≤(z.U+z.E)*y.d

open PairArithmetic

private theorem oneRep {x : Int} (h : 0<x) : ∃ k : Nat, x = Int.ofNat (k+1) := by
  obtain ⟨n,p⟩ := Int.le.dest_sub (show (1:Int) ≤ x from h)
  refine ⟨n,?_⟩
  have q := congrArg (fun a : Int => a+1) p
  dsimp only at q
  rw [Int.sub_eq_add_neg,asc,comm (-1),inverse,Int.add_zero] at q
  exact q

private theorem tri {a b c : Int} (p : a≤b) (q : b≤c) : a≤c := by
  obtain ⟨k,h⟩ := Int.le.dest_sub p
  obtain ⟨l,g⟩ := Int.le.dest_sub q
  change Int.NonNeg (c-a)
  rw [←close a b c,h,g]
  exact Int.NonNeg.mk (k+l)

private theorem timesNeg (x y : Int) : x*(-y) = -(x*y) := by
  have h : x*y+x*(-y)=0 := by rw [←distribute,inverse,Int.mul_zero]
  calc
    _ = x*(-y)+0 := (Int.add_zero _).symm
    _ = x*(-y)+(x*y+ -(x*y)) := by rw [inverse]
    _ = -(x*y) := by rw [←asc,comm _ (x*y),h,comm 0,Int.add_zero]

private theorem timesSub (x y z : Int) : x*(y-z) = x*y-x*z := by
  rw [Int.sub_eq_add_neg,distribute,timesNeg];rfl

private theorem slide (x y z : Int) : x*y*z=x*(y*z) := by
  cases x with
  | ofNat k => exact (natTimes k _ _).symm
  | negSucc k =>
    rw [Int.negSucc_eq, timesComm _ y,timesNeg,timesComm _ z,timesNeg,
        timesComm _ (y*z),timesNeg,timesComm y (↑k+1),
        timesComm z, timesComm (y*z)]
    exact congrArg Neg.neg (natTimes (k+1) y z).symm

private theorem scale {x a b : Int} (hp : 0<x) (p : a≤b) : x*a≤x*b := by
  obtain ⟨k,rfl⟩ := oneRep hp
  obtain ⟨n,q⟩ := Int.le.dest_sub p
  change Int.NonNeg (Int.ofNat (k+1)*b-Int.ofNat (k+1)*a)
  rw [←timesSub,q]
  exact Int.NonNeg.mk ((k+1)*n)

private theorem reflectNonneg {x a : Int} (hp : 0<x) (p : Int.NonNeg (x*a)) :
    Int.NonNeg a := by
  obtain ⟨k,rfl⟩ := oneRep hp
  cases a with
  | ofNat n => exact Int.NonNeg.mk _
  | negSucc m =>
    change Int.NonNeg (Int.negOfNat ((k+1)*(m+1))) at p
    rw [Nat.mul_succ] at p
    change Int.NonNeg (Int.negSucc ((k+1)*m+k)) at p
    cases p

private theorem unscale {x a b : Int} (hp : 0<x) (p : x*a≤x*b) : a≤b := by
  apply reflectNonneg hp
  rw [timesSub]
  exact p

theorem crossSide {A B P Q v d : Int} (p : 0<P) (q : 0<Q) (r : 0<d)
    (a : A*d ≤ P*v) (b : Q*v ≤ B*d) : A*Q ≤ B*P := by
  have m := scale q a
  have n := scale p b
  rw [←slide, timesComm Q A, ←slide, timesComm Q P, slide P Q] at m
  rw [←slide P B, timesComm P B] at n
  apply unscale r
  rw [timesComm d,timesComm d]
  exact tri m n

private theorem lower {a b c e : Int} (p : a≤b) (q : -e≤c-b) : a-e≤c := by
  have r := orderJoin p q
  rw [Int.sub_eq_add_neg,comm c] at r
  rw [←asc,inverse,comm 0,Int.add_zero] at r
  exact r

private theorem upper {a b c e : Int} (p : b≤a) (q : c-b≤e) : c≤a+e := by
  have r := orderJoin p q
  rw [Int.sub_eq_add_neg, comm c,←asc,inverse,comm 0,Int.add_zero] at r
  exact r

private theorem switch (a b c : Int) : a*(b*c)=b*(a*c) := by
  rw [←slide,timesComm a b,slide]

private theorem rightScale {x a b : Int} (hp : 0<x) (p : a≤b) : a*x≤b*x := by
  rw [timesComm _ x,timesComm _ x]
  exact scale hp p

private theorem subTimes (x y z : Int) : (x-y)*z=x*z-y*z := by
  rw [timesComm,timesSub,timesComm z x,timesComm z y]

private theorem gap (x y : Int) : (x < y) ↔ (0 < y-x) := by
  change Int.NonNeg (y-(x+1)) ↔ Int.NonNeg (y-x-1)
  rw [Int.sub_eq_add_neg,flipSum,←asc]
  exact Iff.rfl

private theorem positive (n : Nat) : (0:Int)<Int.ofNat (n+1) := by
  change Int.NonNeg ((Int.ofNat n+1)-1)
  rw [comm (Int.ofNat n),Int.sub_eq_add_neg,asc, comm (Int.ofNat n), ←asc, inverse,comm 0, Int.add_zero]
  exact Int.NonNeg.mk _

private theorem mulPos {x y : Int} (p : 0<x) (q : 0<y) : 0<x*y := by
  obtain ⟨k,rfl⟩ := oneRep p
  obtain ⟨l,rfl⟩ := oneRep q
  change 0<Int.ofNat ((k+1)*(l+1))
  rw [Nat.mul_succ]
  exact positive _

private theorem reflectPos {x a : Int} (p : 0<x) (q : 0<x*a) : 0<a := by
  obtain ⟨k,h⟩ := oneRep q
  have h0 : Int.NonNeg (x*a) := h.symm ▸ Int.NonNeg.mk _
  cases reflectNonneg p h0 with
  | mk n =>
    cases n with
    | zero =>
      change x*0 = _ at h
      rw [Int.mul_zero] at h
      cases h
    | succ n => exact positive n

private theorem ltScale {x a b : Int} (p : 0<x) (q : a<b) : x*a<x*b := by
  apply (gap _ _).mpr
  rw [←timesSub]
  exact mulPos p ((gap _ _).mp q)

private theorem ltUnscale {x a b : Int} (p : 0<x) (q : x*a<x*b) : a<b := by
  have r := (gap _ _).mp q
  rw [←timesSub] at r
  exact (gap _ _).mpr (reflectPos p r)

private theorem weakStrict {a b c : Int} (p : a≤b) (q : b<c) : a<c :=
  tri (orderJoin p (show (1:Int)≤1 from Int.NonNeg.mk 0)) q


theorem inflate {z : Sample} {s y : Value} (h : Base z s) (m : Near z s y) :
    InBand z y := by
  have l := rightScale y.pos h.1
  have u := rightScale y.pos h.2
  unfold Near at m
  dsimp only at m
  rw [timesSub,←slide,←slide,←slide] at m
  unfold InBand
  constructor
  · apply unscale s.pos
    rw [timesComm s.d, timesComm s.d, subTimes,subTimes]
    rw [slide z.L, slide z.E, timesComm y.d s.d, ←slide, ←slide]
    exact lower l m.1
  · apply unscale s.pos
    rw [timesComm s.d, timesComm s.d,distributeLeft,distributeLeft]
    rw [slide z.U,slide z.E, timesComm y.d s.d, ←slide, ←slide]
    exact upper u m.2

#print axioms inflate

def Cross (z w : Sample) :=
  (z.L-z.E)*w.Q ≤ (w.U+w.E)*z.Q ∧ (w.L-w.E)*z.Q ≤ (z.U+z.E)*w.Q

theorem overlap {z w : Sample} {y : Value} (h : InBand z y) (g : InBand w y) :
    Cross z w := by
  exact ⟨crossSide z.pos w.pos y.pos h.1 g.2, crossSide w.pos z.pos y.pos g.1 h.2⟩

#print axioms crossSide
#print axioms overlap

-- Every point in a certified zone, including unsampled points. Indices
-- may bundle unrelated meshes, stock levels, and arbitrary local radii.
theorem all_points {X I : Type} (f : X → Value) (s : I → X)
    (zone : I → X → Prop) (z : I → Sample)
    (base : ∀ i, Base (z i) (f (s i)))
    (modulus : ∀ i x, zone i x → Near (z i) (f (s i)) (f x)) :
    (∀ i x, zone i x → InBand (z i) (f x)) ∧
    (∀ i j x, zone i x → zone j x → Cross (z i) (z j)) := by
  have h (i : I) (x : X) (p : zone i x) := inflate (base i) (modulus i x p)
  exact ⟨h,fun i j x a b => overlap (h i x a) (h j x b)⟩

-- A sufficiently narrow certificate controls every pair simultaneously.
theorem local_diameter {z : Sample} {x y : Value} (h : InBand z x) (g : InBand z y)
    {k : Int} (hk : 0<k) (fine : k*((z.U+z.E)-(z.L-z.E))<z.Q) :
    k*(x.v*y.d-y.v*x.d)<x.d*y.d := by
  have a := rightScale y.pos h.2
  have b := rightScale x.pos g.1
  rw [slide,slide] at a
  rw [slide, slide, timesComm y.d x.d] at b
  have c := orderJoin a (negOrder b)
  change z.Q*(x.v*y.d)-z.Q*(y.v*x.d) ≤
    (z.U+z.E)*(x.d*y.d)-(z.L-z.E)*(x.d*y.d) at c
  rw [←timesSub,←subTimes] at c
  have d := ltScale (mulPos x.pos y.pos) fine
  rw [timesComm (x.d*y.d), timesComm (x.d*y.d), slide k] at d
  apply ltUnscale z.pos
  rw [switch z.Q k]
  exact weakStrict (scale hk c) d

-- Openness is used only to pass the selected narrow zone to a neighborhood.
-- The witness depends on the requested precision and point, never on y.
theorem neighborhoods {X I : Type} (f : X → Value) (zone : I → X → Prop)
    (nbhd : X → (X → Prop) → Prop) (z : I → Sample)
    (valid : ∀ i x, zone i x → InBand (z i) (f x))
    (narrow : ∀ x k, 0<k → ∃ i, zone i x ∧ nbhd x (zone i) ∧
      k*(((z i).U+(z i).E)-((z i).L-(z i).E))<(z i).Q) :
    ∀ x k, 0<k → ∃ i, zone i x ∧ nbhd x (zone i) ∧
      ∀ y, zone i y →
        let t := k*((f x).v*(f y).d-(f y).v*(f x).d)
        let D := (f x).d*(f y).d;
        -D<t ∧ t<D := by
  intro x k hk
  obtain ⟨i,h,n,r⟩ := narrow x k hk
  refine ⟨i,h,n,?_⟩
  intro y hy
  have a := local_diameter (valid i x h) (valid i y hy) hk r
  have b := local_diameter (valid i y hy) (valid i x h) hk r
  dsimp only
  rw [timesComm (f y).d (f x).d] at b
  refine ⟨?_,a⟩
  have w := (gap _ _).mp b
  apply (gap _ _).mpr
  rw [Int.sub_eq_add_neg, Int.neg_neg,comm]
  rw [Int.sub_eq_add_neg, ←timesNeg, Int.sub_eq_add_neg, flipSum,
      Int.neg_neg, comm (-(_ * _))] at w
  exact w

#print axioms neighborhoods
#print axioms all_points
#print axioms local_diameter
end ModulusZone
