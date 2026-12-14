import RationalBrackets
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


def resolution (a b : Value) (f : Form) (k : Int) := 2 * need a b f (k * delta b a + 1)

theorem goal_pos (ab : lt a b) (hk : 0<k) : 0 < k * delta b a + 1 :=
  tri (mulPos hk ((gap _ _).mp ab)) (weak (show k * delta b a < k * delta b a + 1 from refl _))

theorem resolves (ab : lt a b) (h : Safe a b f) (hk : 0<k) : 0<resolution a b f k :=
  mulPos (positive 1) (modulus h (goal_pos ab hk)).1

theorem cross_sum (ab : lt a b) (h : Safe a b f) (hk : 0<k)
    (g : Samples G a b f) (d : Samples H a b f)
    (fi : resolution a b f k ≤ i) (fj : resolution a b f k ≤ j)
    (r : Sum G i a b v) (s : Sum H j a b u) : ¬ Sep k u v := by
  let t := k * delta b a
  have ht := goal_pos ab hk
  have goal : t<(t+1)*(b.d*a.d) := by
    have z := scale ht (show 1≤b.d*a.d from mulPos b.pos a.pos)
    rw [timesComm _ 1,Int.one_mul] at z
    exact z
  let m := need a b f (t+1)
  obtain ⟨hm,near⟩ := modulus h ht
  have w := resolves ab h hk
  obtain ⟨_,e⟩ := OrdinaryTag.embed (tri w fi) r (refl _) (refl _)
  obtain ⟨_,q⟩ := OrdinaryTag.embed (tri w fj) s (refl _) (refl _)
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

theorem independent (ab : lt a b) (h : Safe a b f) (hk : 0<k)
    (g : Samples G a b f) (d : Samples H a b f)
    (fi : resolution a b f k ≤ i) (fj : resolution a b f k ≤ j)
    (r : Sum G i a b v) (s : Sum H j a b u) : Near k v u :=
  ⟨cross_sum ab h hk d g fj fi s r, cross_sum ab h hk g d fi fj r s⟩

#print axioms resolves
#print axioms cross_sum
#print axioms independent
end RationalProgram
