import RationalIntegral
set_option autoImplicit false
namespace RationalProgram
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open WindowSlope (le)
open MovingWindow (Near atom)
open PoleFixture (In Box)
open RelationalTail (Sep)
open AdjacentSplice (Same)
open EndpointMotion (add)
open RealLinear (mul)
variable {a b x y z w : Value} {n m k : Int}

open CutHost (Point)
open ClosureTag (Inside Adheres)
open OrdinaryTag (ordinary)
open RealWindow (readings Span)
open RelationalTail (Supply Lower Upper)
open CutShape (IsCut)
open CutAudit (lt)
open RationalDensity (Graph Uniform Dense)
variable {s : Tree} {f : Form} {G : Graph} {T V X Y Z : Point} {p q t : Value}


open AdjacentSplice (delta)
open WindowSlope (area)
open OrdinaryTag (Sum)
open GaugeBalls (low high)
variable {H : Graph} {i j : Int} {v u : Value}

open MixedMesh (Nearby Raised trace)
open GaugeLedger (unit)
open IntrinsicCharts (compare)
private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)


private theorem error {l : Value} (p : 0<j) (g : ¬Sep j l u) : le u (add l (unit p)) := by
  have h := order (fun e => g (weak e))
  unfold le
  dsimp only [add,AdjacentSplice.plus,unit]
  rw [timesSub] at h
  have e := orderJoin h (refl (j*(l.v*u.d)))
  rw [Int.sub_eq_add_neg,asc,comm (-_),inverse,Int.add_zero] at e
  rw [distributeLeft,Int.one_mul]
  simp only [slide,timesComm,switch] at e ⊢
  rw [comm]
  exact e



private theorem eqle (e : Same x y) : le x y := by
  unfold le
  rw [e]
  exact refl _



open FreeSeam (Block)

private def Wide (k m : Int) (x y : Value) := m * (x.d*y.d) ≤ k*(y.v*x.d-x.v*y.d)
private theorem left (hk : 0<k) (xy : le x y) (s : Wide k m y z) : Wide k m x z := by
  have p := scale x.pos s
  have q := scale (mulPos hk z.pos) xy
  unfold Wide
  apply unscale y.pos
  simp only [timesSub,slide,timesComm,switch] at p q ⊢
  exact tri p (orderJoin (refl _) (negOrder q))

private theorem right (hk : 0<k) (yz : le y z) (s : Wide k m x y) : Wide k m x z := by
  have p := scale z.pos s
  have q := scale (mulPos hk x.pos) yz
  unfold Wide
  apply unscale y.pos
  simp only [timesSub,slide,timesComm,switch] at p q ⊢
  exact tri p (orderJoin q (refl _))

theorem core_sum (ab : lt a b) (h : Safe a b f) (hk : 0<k)
    (g : Samples G a b f) (d : Samples H a b f)
    (fi : resolution a b f k ≤ i) (fj : resolution a b f k ≤ j)
    (ax : le a x) (yb : le y b) (r : Block G a b i x y v) (s : Block H a b j x y u) :
    ¬ Sep k u v := by
  let t := k * delta b a
  have ht := goal_pos ab hk
  have goal : k * delta y x < (t+1)*(y.d*x.d) := by
    by_cases l : k * delta y x < (t+1)*(y.d*x.d)
    · exact l
    have e := order l
    rw [timesComm y.d x.d] at e
    have z := scale ht (show 1≤a.d*b.d from mulPos a.pos b.pos)
    rw [timesComm _ 1,Int.one_mul] at z
    exact False.elim (noLt (refl t) (show t<t from tri (show t<(t+1)*(a.d*b.d) from z)
      (left hk ax (right hk yb e))))
  let m := need a b f (t+1)
  obtain ⟨hm,near⟩ := modulus h ht
  obtain ⟨_,e⟩ := r
  obtain ⟨_,q⟩ := s
  have cross : ∀ x l u, Nearby G a b m x l → Raised H a b m ht x u → le l u := by
    rintro x l u ⟨z,az,zb,gl,e',f'⟩ ⟨r,⟨y,ay,yb,dr,h',i'⟩,rfl⟩
    have tight : Near m z y := ⟨fun bad => (RelationalTail.split bad x).elim f' h',
      fun bad => (RelationalTail.split bad x).elim i' e'⟩
    have c := g.2 _ _ ⟨az,zb⟩ gl
    have o := d.2 _ _ ⟨ay,yb⟩ dr
    exact error ht (fun bad => (near z y ⟨az,zb⟩ ⟨ay,yb⟩ tight).2
      (CutMesh.left ht (eqle o.symm) (CutMesh.right ht (eqle c) bad)))
  have l := (trace e hm fi ht).1
  obtain ⟨_,u',bound⟩ := (trace q hm fj ht).2
  exact GaugeLedger.small hk ht goal (trans (compare cross l u') bound)


def innerRule (a b : Value) (f : Form) (k : Int) (x y : Value) :=
  if x.v*y.d < y.v*x.d then quadrature x y (resolution a b f k).toNat f else atom 0

theorem core (ab : lt a b) (h : Safe a b f) (hk : 0<k)
    (g : Samples G a b f) (fi : resolution a b f k ≤ i)
    (ax : le a x) (xy : lt x y) (yb : le y b) (r : Block G a b i x y v) :
    Near k (innerRule a b f k x y) v := by
  let j := resolution a b f k
  have w := resolves ab h hk
  have e : j ≤ Int.ofNat j.toNat := by rw [recast (n:=j) w]; exact refl _
  have z := OrdinaryTag.embed (tri w e) (run xy j.toNat f) ax yb
  rw [innerRule,if_pos (show x.v*y.d < y.v*x.d from xy)]
  exact ⟨core_sum ab h hk g (full a b f) fi e ax yb r z,
    core_sum ab h hk (full a b f) g e fi ax yb z r⟩

#print axioms core_sum
#print axioms core
end RationalProgram
