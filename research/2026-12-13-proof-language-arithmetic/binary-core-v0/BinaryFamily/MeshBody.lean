import BinaryFamily.Body

namespace FreeProofAction

theorem splice_reflect_x {a b : Body} (h : splice a b = a) : b=.x := by
  cases b with
  | x => rfl
  | app b => exact False.elim (no_proper_append a b h)

theorem scale_cancel_positive {u v m : Body} (hm : m≠.x)
    (h : substituteArrow u m = substituteArrow v m) : u=v := by
  have noGrowth : ∀ a b d : Body, splice a (.app d) = b →
      substituteArrow a m = substituteArrow b m → False := by
    intro a b d hab hs
    rw [←hab,scale_splice] at hs
    exact applied_product_ne_x d m hm (splice_reflect_x hs.symm)
  rcases cut_compare u v with ⟨w,hw⟩ | ⟨w,hw⟩
  · have hs := (cut_iff_splice u v w).mp hw
    cases w with
    | x => exact (splice_zero_right u).symm.trans hs
    | app w => exact False.elim (noGrowth u v w hs h)
  · have hs := (cut_iff_splice v u w).mp hw
    cases w with
    | x => exact hs.symm.trans (splice_zero_right v)
    | app w => exact False.elim (noGrowth v u w hs h.symm)

theorem signed_eq_refl (p n : Body) : SignedEq p n p n := rfl
theorem signed_eq_symm {p n a b : Body} (h : SignedEq p n a b) : SignedEq a b p n :=
  h.symm

theorem signed_eq_trans {p n a b c d : Body}
    (h : SignedEq p n a b) (k : SignedEq a b c d) : SignedEq p n c d := by
  unfold SignedEq at *
  apply suffix_unique (u := b) rfl
  symm
  calc
    splice b (splice p d) = splice (splice p b) d := by
      rw [←splice_assoc b p d,splice_comm b p]
    _ = splice (splice a n) d := by rw [h]
    _ = splice n (splice a d) := by rw [splice_comm a n,splice_assoc]
    _ = splice n (splice c b) := by rw [k]
    _ = splice b (splice c n) := by
      rw [←splice_assoc n c b,splice_comm (splice n c) b,splice_comm n c]

inductive Polar
  | zero
  | forward (t : Body)
  | backward (t : Body)

def terms : Polar → Body × Body
  | .zero => (.x,.x)
  | .forward t => (.app t,.x)
  | .backward t => (.x,.app t)

def normal : Body → Body → Polar
  | .x, .x => .zero
  | .app p, .x => .forward p
  | .x, .app n => .backward n
  | .app p, .app n => normal p n

def PolarEq (s t : Polar) : Prop :=
  SignedEq (terms s).1 (terms s).2 (terms t).1 (terms t).2

theorem normal_sound (p n : Body) :
    SignedEq p n (terms (normal p n)).1 (terms (normal p n)).2 := by
  induction p generalizing n with
  | x => cases n <;> rfl
  | app p ih =>
    cases n with
    | x => rfl
    | app n =>
      unfold SignedEq at *
      change Body.app (splice p (terms (normal p n)).2) =
        splice (terms (normal p n)).1 (.app n)
      rw [splice_right_app]
      exact congrArg Body.app (ih n)

theorem polar_eq_unique {s t : Polar} (h : PolarEq s t) : s=t := by
  cases s with
  | zero =>
    cases t with
    | zero => rfl
    | forward t =>
      change Body.x = Body.app (splice t .x) at h
      cases h
    | backward t =>
      change Body.app t = Body.x at h
      cases h
  | forward s =>
    cases t with
    | zero =>
      change Body.app (splice s .x) = Body.x at h
      cases h
    | forward t =>
      change splice (.app s) .x = splice (.app t) .x at h
      rw [splice_zero_right,splice_zero_right] at h
      exact congrArg Polar.forward (Body.app.inj h)
    | backward t =>
      change Body.app (splice s (.app t)) = Body.x at h
      cases h
  | backward s =>
    cases t with
    | zero =>
      change Body.x = Body.app s at h
      cases h
    | forward t =>
      change Body.x = Body.app (splice t (.app s)) at h
      cases h
    | backward t =>
      change Body.app t = Body.app s at h
      exact congrArg Polar.backward (Body.app.inj h.symm)

theorem normal_eq_iff_signed_eq (p n a b : Body) :
    normal p n = normal a b ↔ SignedEq p n a b := by
  constructor
  · intro h
    have hn := normal_sound p n
    rw [h] at hn
    exact signed_eq_trans hn (signed_eq_symm (normal_sound a b))
  · intro h
    exact polar_eq_unique
      (signed_eq_trans (signed_eq_symm (normal_sound p n))
        (signed_eq_trans h (normal_sound a b)))

/-- Nonnegative fraction equality as an exact relation on raw pairs.
No quotient object or ordinary natural number is assumed. -/
structure DenotedPair where
  numerator : Body
  denominator : Body
  positive : denominator≠.x

def CrossEq (a b : DenotedPair) : Prop :=
  substituteArrow a.numerator b.denominator = substituteArrow b.numerator a.denominator

theorem cross_refl (a : DenotedPair) : CrossEq a a := rfl

theorem cross_symm {a b : DenotedPair} (h : CrossEq a b) : CrossEq b a := h.symm

theorem scale_swap_last (x y z : Body) :
    substituteArrow (substituteArrow x y) z =
      substituteArrow (substituteArrow x z) y := by
  rw [substitute_assoc x y z,substitute_assoc x z y,scale_comm y z]

theorem cross_trans {a b c : DenotedPair} (h : CrossEq a b) (k : CrossEq b c) :
    CrossEq a c := by
  unfold CrossEq at *
  apply scale_cancel_positive (m := b.denominator) b.positive
  calc
    substituteArrow (substituteArrow a.numerator c.denominator) b.denominator =
      substituteArrow (substituteArrow a.numerator b.denominator) c.denominator := scale_swap_last ..
    _ = substituteArrow (substituteArrow b.numerator a.denominator) c.denominator := by rw [h]
    _ = substituteArrow (substituteArrow b.numerator c.denominator) a.denominator := scale_swap_last ..
    _ = substituteArrow (substituteArrow c.numerator b.denominator) a.denominator := by rw [k]
    _ = substituteArrow (substituteArrow c.numerator a.denominator) b.denominator := scale_swap_last ..

theorem signed_eq_scale (m : Body) {p n a b : Body} (h : SignedEq p n a b) :
    SignedEq (substituteArrow p m) (substituteArrow n m)
      (substituteArrow a m) (substituteArrow b m) := by
  unfold SignedEq at *
  rw [←scale_splice,←scale_splice,h]

theorem signed_eq_reflect_scale {m p n a b : Body} (hm : m≠.x)
    (h : SignedEq (substituteArrow p m) (substituteArrow n m)
      (substituteArrow a m) (substituteArrow b m)) : SignedEq p n a b := by
  unfold SignedEq at *
  rw [←scale_splice,←scale_splice] at h
  exact scale_cancel_positive hm h

structure SignedDenotedPair where
  forward : Body
  backward : Body
  denominator : Body
  positive : denominator≠.x

def SignedCrossEq (a b : SignedDenotedPair) : Prop :=
  SignedEq (substituteArrow a.forward b.denominator)
    (substituteArrow a.backward b.denominator)
    (substituteArrow b.forward a.denominator)
    (substituteArrow b.backward a.denominator)

theorem signed_cross_refl (a : SignedDenotedPair) : SignedCrossEq a a := rfl

theorem signed_cross_symm {a b : SignedDenotedPair} (h : SignedCrossEq a b) :
    SignedCrossEq b a := signed_eq_symm h

theorem signed_cross_trans {a b c : SignedDenotedPair}
    (h : SignedCrossEq a b) (k : SignedCrossEq b c) : SignedCrossEq a c := by
  unfold SignedCrossEq at *
  apply signed_eq_reflect_scale (m := b.denominator) b.positive
  have h' := signed_eq_scale c.denominator h
  have k' := signed_eq_scale a.denominator k
  rw [scale_swap_last a.forward b.denominator c.denominator,
      scale_swap_last a.backward b.denominator c.denominator] at h'
  rw [scale_swap_last b.forward c.denominator a.denominator,
      scale_swap_last b.backward c.denominator a.denominator,
      scale_swap_last c.forward b.denominator a.denominator,
      scale_swap_last c.backward b.denominator a.denominator] at k'
  exact signed_eq_trans h' k'

#print axioms signed_eq_scale
#print axioms signed_eq_reflect_scale
#print axioms signed_cross_trans
#print axioms scale_cancel_positive
#print axioms signed_eq_trans
#print axioms normal_sound
#print axioms polar_eq_unique
#print axioms normal_eq_iff_signed_eq
#print axioms cross_trans

end FreeProofAction

namespace ProofFractions
open FreeProofAction
local infixl:70 " ** " => substituteArrow
local infixl:65 " ++b " => splice

structure Fraction where
  numerator : Body
  denominator : Body
  nonzero : denominator ≠ .x

def Agree (a b : Fraction) : Prop :=
  a.numerator ** b.denominator = b.numerator ** a.denominator

theorem nonzero_product {a b : Body} (ha : a ≠ .x) (hb : b ≠ .x) :
    a ** b ≠ .x := by
  cases a with
  | x => exact False.elim (ha rfl)
  | app a => exact applied_product_ne_x a b hb

def multiply (a b : Fraction) : Fraction :=
  ⟨a.numerator ** b.numerator, a.denominator ** b.denominator,
    nonzero_product a.nonzero b.nonzero⟩

def add (a b : Fraction) : Fraction :=
  ⟨(a.numerator ** b.denominator) ++b (b.numerator ** a.denominator),
    a.denominator ** b.denominator, nonzero_product a.nonzero b.nonzero⟩

theorem swap_mid (a b c : Body) : a ** b ** c = a ** c ** b := by
  rw [substitute_assoc,scale_comm b c,←substitute_assoc]

theorem shuffle (a b c d : Body) :
    (a ** b) ** (c ** d) = (a ** c) ** (b ** d) := by
  rw [←substitute_assoc,swap_mid a b c,substitute_assoc]

theorem agree_refl (a : Fraction) : Agree a a := rfl
theorem agree_symm {a b : Fraction} (h : Agree a b) : Agree b a := h.symm

/-- The only additional premise for this route to transitivity is
    cancellation of a nonzero common denominator. -/
theorem agree_trans_of_cancel
    (cancel : ∀ {a b m : Body}, m ≠ .x → a ** m = b ** m → a=b)
    {a b c : Fraction} (h : Agree a b) (k : Agree b c) : Agree a c := by
  apply cancel b.nonzero
  unfold Agree at h k
  calc
    a.numerator ** c.denominator ** b.denominator =
        a.numerator ** b.denominator ** c.denominator := swap_mid .. 
    _ = b.numerator ** a.denominator ** c.denominator := by rw [h]
    _ = b.numerator ** c.denominator ** a.denominator := swap_mid ..
    _ = c.numerator ** b.denominator ** a.denominator := by rw [k]
    _ = c.numerator ** a.denominator ** b.denominator := swap_mid ..

theorem multiply_respects {a a' b b' : Fraction}
    (h : Agree a a') (k : Agree b b') : Agree (multiply a b) (multiply a' b') := by
  unfold Agree at h k
  change (a.numerator ** b.numerator) ** (a'.denominator ** b'.denominator) =
    (a'.numerator ** b'.numerator) ** (a.denominator ** b.denominator)
  rw [shuffle a.numerator b.numerator a'.denominator b'.denominator,
      shuffle a'.numerator b'.numerator a.denominator b.denominator, h, k]

theorem align_cross (an bd ad' bd' : Body) :
    (an ** bd) ** (ad' ** bd') = (an ** ad') ** (bd ** bd') := shuffle ..

theorem splice_congr {a b c d : Body} (h : a=c) (k : b=d) :
    splice a b=splice c d := by subst c; subst d; rfl

theorem add_respects {a a' b b' : Fraction}
    (h : Agree a a') (k : Agree b b') : Agree (add a b) (add a' b') := by
  unfold Agree at h k
  change ((a.numerator ** b.denominator) ++b (b.numerator ** a.denominator)) **
      (a'.denominator ** b'.denominator) =
    ((a'.numerator ** b'.denominator) ++b (b'.numerator ** a'.denominator)) **
      (a.denominator ** b.denominator)
  rw [scale_splice,scale_splice]
  apply splice_congr
  · rw [shuffle a.numerator b.denominator a'.denominator b'.denominator,
      shuffle a'.numerator b'.denominator a.denominator b.denominator,
      h,scale_comm b.denominator b'.denominator]
  · rw [scale_comm a'.denominator b'.denominator,scale_comm a.denominator b.denominator,
      shuffle b.numerator a.denominator b'.denominator a'.denominator,
      shuffle b'.numerator a'.denominator b.denominator a.denominator,
      k,scale_comm a.denominator a'.denominator]

#print axioms agree_trans_of_cancel
#print axioms multiply_respects
#print axioms add_respects
end ProofFractions


namespace ProofFractions
theorem agree_trans {a b c : Fraction}
    (h : Agree a b) (k : Agree b c) : Agree a c :=
  agree_trans_of_cancel FreeProofAction.scale_cancel_positive h k

#print axioms agree_trans
end ProofFractions

namespace ProofBodyUnevenMesh
open FreeProofAction

local infixr:65 " +b " => splice
local infixl:70 " *b " => substituteArrow

def meshSquare (u : Body) : Body := u *b u

def meshEnd (a : Body) : List Body → Body
  | [] => a
  | h::hs => meshEnd (a +b h) hs

def meshWidth : List Body → Body
  | [] => .x
  | h::hs => h +b meshWidth hs

def meshLeftArea (a : Body) : List Body → Body
  | [] => .x
  | h::hs => (a *b h) +b meshLeftArea (a +b h) hs

def meshSquares : List Body → Body
  | [] => .x
  | h::hs => meshSquare h +b meshSquares hs

theorem mesh_mul_add (a h k : Body) :
    a *b (h +b k) = (a *b h) +b (a *b k) := by
  rw [scale_comm a (h +b k),scale_splice,scale_comm h a,scale_comm k a]

theorem mesh_double (a : Body) : double *b a = a +b a := by
  change a +b (a +b .x) = a +b a
  rw [splice_zero_right]

theorem mesh_splice_slide (a b c : Body) :
    a +b (b +b c) = b +b (a +b c) := by
  rw [←splice_assoc,splice_comm a b,splice_assoc]

theorem squareStep (a h : Body) :
    meshSquare (a +b h) = meshSquare a +b ((double *b (a *b h)) +b meshSquare h) := by
  unfold meshSquare
  rw [scale_splice,mesh_mul_add a a h,mesh_mul_add h a h,scale_comm h a,mesh_double]
  rw [splice_assoc,splice_assoc (a *b h) (a *b h) (h *b h)]

theorem meshEnd_eq_splice (a : Body) (hs : List Body) :
    meshEnd a hs = a +b meshWidth hs := by
  induction hs generalizing a with
  | nil => exact (splice_zero_right a).symm
  | cons h hs ih =>
    change meshEnd (a +b h) hs = a +b (h +b meshWidth hs)
    rw [ih,splice_assoc]

theorem meshEnd_append (a : Body) (hs ks : List Body) :
    meshEnd a (hs++ks) = meshEnd (meshEnd a hs) ks := by
  induction hs generalizing a with
  | nil => rfl
  | cons h hs ih => exact ih (a +b h)

theorem meshLeftArea_append (a : Body) (hs ks : List Body) :
    meshLeftArea a (hs++ks) = meshLeftArea a hs +b meshLeftArea (meshEnd a hs) ks := by
  induction hs generalizing a with
  | nil => rfl
  | cons h hs ih =>
    change (a *b h) +b meshLeftArea (a +b h) (hs++ks) =
      ((a *b h) +b meshLeftArea (a +b h) hs) +b meshLeftArea (meshEnd (a +b h) hs) ks
    rw [ih,splice_assoc]

theorem meshSquares_append (hs ks : List Body) :
    meshSquares (hs++ks) = meshSquares hs +b meshSquares ks := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    change meshSquare h +b meshSquares (hs++ks) =
      (meshSquare h +b meshSquares hs) +b meshSquares ks
    rw [ih,splice_assoc]

theorem meshSquareTelescopes (a : Body) (hs : List Body) :
    meshSquare (meshEnd a hs) =
      meshSquare a +b ((double *b meshLeftArea a hs) +b meshSquares hs) := by
  induction hs generalizing a with
  | nil =>
    change meshSquare a = meshSquare a +b ((double *b .x) +b .x)
    rw [mul_zero_right,splice_zero_right,splice_zero_right]
  | cons h hs ih =>
    change meshSquare (meshEnd (a +b h) hs) =
      meshSquare a +b ((double *b ((a *b h) +b meshLeftArea (a +b h) hs)) +b
        (meshSquare h +b meshSquares hs))
    rw [ih,squareStep,mesh_mul_add]
    simp only [splice_assoc]
    rw [mesh_splice_slide (meshSquare h) (double *b meshLeftArea (a +b h) hs)]

theorem meshRefineStart_end (a u v : Body) (tail : List Body) :
    meshEnd a (u::v::tail) = meshEnd a ((u +b v)::tail) := by
  change meshEnd ((a +b u) +b v) tail = meshEnd (a +b (u +b v)) tail
  rw [splice_assoc]

theorem meshRefineStart_left (a u v : Body) (tail : List Body) :
    meshLeftArea a (u::v::tail) =
      meshLeftArea a ((u +b v)::tail) +b (u *b v) := by
  change (a *b u) +b (((a +b u) *b v) +b meshLeftArea ((a +b u) +b v) tail) =
    ((a *b (u +b v)) +b meshLeftArea (a +b (u +b v)) tail) +b (u *b v)
  rw [scale_splice,mesh_mul_add,splice_assoc a u v]
  simp only [splice_assoc]
  rw [splice_comm (u *b v) (meshLeftArea (a +b (u +b v)) tail)]

theorem meshRefineStart_defect (u v : Body) (tail : List Body) :
    meshSquares ((u +b v)::tail) = meshSquares (u::v::tail) +b (double *b (u *b v)) := by
  change meshSquare (u +b v) +b meshSquares tail =
    (meshSquare u +b (meshSquare v +b meshSquares tail)) +b (double *b (u *b v))
  rw [squareStep]
  simp only [splice_assoc]
  rw [splice_comm (double *b (u *b v)) (meshSquare v +b meshSquares tail),splice_assoc (meshSquare v)]

theorem meshRefineAt_end (a u v : Body) (pre tail : List Body) :
    meshEnd a (pre++u::v::tail) = meshEnd a (pre++(u +b v)::tail) := by
  rw [meshEnd_append,meshEnd_append,meshRefineStart_end]

theorem meshRefineAt_left (a u v : Body) (pre tail : List Body) :
    meshLeftArea a (pre++u::v::tail) =
      meshLeftArea a (pre++(u +b v)::tail) +b (u *b v) := by
  rw [meshLeftArea_append,meshLeftArea_append,meshRefineStart_left,splice_assoc]

theorem meshRefineAt_defect (u v : Body) (pre tail : List Body) :
    meshSquares (pre++(u +b v)::tail) =
      meshSquares (pre++u::v::tail) +b (double *b (u *b v)) := by
  rw [meshSquares_append,meshSquares_append,meshRefineStart_defect,splice_assoc]

def onScale (n d : Body) (hd : d≠.x) : ProofFractions.Fraction := ⟨n,d,hd⟩

theorem sameScale_add (m n d : Body) (hd : d≠.x) :
    ProofFractions.Agree (ProofFractions.add (onScale m d hd) (onScale n d hd))
      (onScale (m +b n) d hd) := by
  change ((m *b d) +b (n *b d)) *b d = (m +b n) *b (d *b d)
  rw [←scale_splice,substitute_assoc]

/-- Common-denominator exact identity, using cross-agreement only. -/
theorem fractionMeshTelescopes (a d : Body) (hd : d≠.x) (hs : List Body) :
    ProofFractions.Agree
      (ProofFractions.multiply (onScale (meshEnd a hs) d hd) (onScale (meshEnd a hs) d hd))
      (ProofFractions.add
        (ProofFractions.multiply (onScale a d hd) (onScale a d hd))
        (onScale ((double *b meshLeftArea a hs) +b meshSquares hs) (meshSquare d)
          (ProofFractions.nonzero_product hd hd))) := by
  let corr := (double *b meshLeftArea a hs) +b meshSquares hs
  have hd2 : meshSquare d≠.x := ProofFractions.nonzero_product hd hd
  change ProofFractions.Agree (onScale (meshSquare (meshEnd a hs)) (meshSquare d) hd2)
    (ProofFractions.add (onScale (meshSquare a) (meshSquare d) hd2) (onScale corr (meshSquare d) hd2))
  rw [meshSquareTelescopes a hs]
  exact ProofFractions.agree_symm (sameScale_add (meshSquare a) corr (meshSquare d) hd2)

#print axioms squareStep
#print axioms meshEnd_eq_splice
#print axioms meshEnd_append
#print axioms meshLeftArea_append
#print axioms meshSquares_append
#print axioms meshSquareTelescopes
#print axioms meshRefineStart_end
#print axioms meshRefineStart_left
#print axioms meshRefineStart_defect
#print axioms meshRefineAt_end
#print axioms meshRefineAt_left
#print axioms meshRefineAt_defect
#print axioms fractionMeshTelescopes
end ProofBodyUnevenMesh

namespace ProofBodyUnevenMesh
open FreeProofAction
local infixr:65 " +b " => splice
local infixl:70 " *b " => substituteArrow

/-- The native convention doubles each individual left rectangle. -/
def meshRect (a : Body) : List Body → Body
  | [] => .x
  | h::hs => (double *b (a *b h)) +b meshRect (a +b h) hs

theorem meshRect_eq_double_leftArea (a : Body) (hs : List Body) :
    meshRect a hs = double *b meshLeftArea a hs := by
  induction hs generalizing a with
  | nil => exact (mul_zero_right double).symm
  | cons h hs ih =>
    change (double *b (a *b h)) +b meshRect (a +b h) hs =
      double *b ((a *b h) +b meshLeftArea (a +b h) hs)
    rw [ih,mesh_mul_add]

theorem meshRectTelescopes (a : Body) (hs : List Body) :
    meshSquare (meshEnd a hs)=meshSquare a +b (meshRect a hs +b meshSquares hs) := by
  rw [meshRect_eq_double_leftArea]
  exact meshSquareTelescopes a hs

#print axioms meshRect_eq_double_leftArea
#print axioms meshRectTelescopes
end ProofBodyUnevenMesh
