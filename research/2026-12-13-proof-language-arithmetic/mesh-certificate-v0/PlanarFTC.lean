import RationalUniform
import RawRatio
set_option autoImplicit false
namespace PlanarFTC
open ModulusZone (Value)
open RelationalTail (Family Late Supply Cauchy Sep Lower Upper lower_cutoff)
open SignedOrderCore PairArithmetic
open WindowSlope (area)
open AdjacentSplice (Same)
open EndpointMotion (add)
open OrientedCut (neg reverse reflected)
open SignedQuotient (rate Apart)
open MetricChart (Close)
open RateGate (Ready)
open NamedContinuity (Center)
open MovingWindow (Near)
open RationalDensity (Graph Dense Uniform values)
open GaugeBar (Bar)
open CutAudit (lt)
abbrev Plane := Family × Family
abbrev Vector := Value × Value
inductive Op where | id | i | j

def act : Op → Plane → Plane
  | .id, F => F
  | .i, F => (reverse F.2,F.1)
  | .j, F => (F.2,F.1)

def turn : Op → Vector → Vector
  | .id, z => z
  | .i, z => (neg z.2,z.1)
  | .j, z => (z.2,z.1)

theorem squares (z : Vector) :
    turn .i (turn .i z) = (neg z.1,neg z.2) ∧ turn .j (turn .j z) = z := ⟨rfl,rfl⟩

def Read (F : Plane) (n : Nat) (v : Vector) := Late F.1 n v.1 ∧ Late F.2 n v.2
def Fit (x y f g z : Value) := Same (area x y z) (add g (neg f))
-- Both coordinates must use the same two finite abscissae.
def Joint (U : Family) (F : Plane) (V : Family) (G : Plane) (n : Nat) (z : Vector) :=
  ∃ x y f g, Late U n x ∧ Late V n y ∧ Read F n f ∧ Read G n g ∧ ¬Same x y ∧
    Fit x y f.1 g.1 z.1 ∧ Fit x y f.2 g.2 z.2

variable {x y f g z a b : Value} {U V X : Family} {F G Y : Plane} {n : Nat} {v : Vector} {k : Int}

private theorem negative (e : Fit x y f g z) : Fit x y (neg f) (neg g) (neg z) := by
  unfold Fit
  rw [OrientedCut.involution]
  have nt (r s : Int) : (-r)*s = -(r*s) := by rw [timesComm,timesNeg,timesComm]
  dsimp only [Fit,Same,area,add,AdjacentSplice.plus,OrientedCut.neg] at e ⊢
  rw [timesNeg,nt,e,nt f.v,nt g.v,←nt,flipSum,Int.neg_neg]
  
theorem rotate_read (op : Op) (e : Read F n v) : Read (act op F) n (turn op v) := by
  cases op with
  | id => exact e
  | i => exact ⟨OrientedCut.late.mpr ⟨_,e.2,rfl⟩,e.1⟩
  | j => exact ⟨e.2,e.1⟩

theorem rotate (op : Op) (e : Joint U F V G n v) :
    Joint U (act op F) V (act op G) n (turn op v) := by
  obtain ⟨x,y,f,g,u,w,r,s,h,i,j⟩ := e
  refine ⟨_,_,_,_,u,w,rotate_read op r,rotate_read op s,h,?_⟩
  cases op with
  | id => exact ⟨i,j⟩
  | i => exact ⟨negative j,i⟩
  | j => exact ⟨j,i⟩

def Stable (F : Plane) := Ready F.1 ∧ Ready F.2
theorem stable (op : Op) (e : Stable F) : Stable (act op F) := by
  cases op with
  | id => exact e
  | i => exact ⟨⟨OrientedCut.supply e.2.1,OrientedCut.cauchy e.2.2⟩,e.1⟩
  | j => exact ⟨e.2,e.1⟩

theorem synchronize (sf : Supply F.2) (sg : Supply G.2)
    (r : Late (rate U F.1 V G.1) n z) : ∃ t, Joint U F V G n (z,t) := by
  obtain ⟨x,f,y,g,u,h,v,j,e,w⟩ := SignedQuotient.late.mp r
  obtain ⟨p,i⟩ := sf n
  obtain ⟨q,o⟩ := sg n
  obtain ⟨t,s⟩ := RawRatio.exists_ratio e (add q (neg p))
  exact ⟨t,x,y,(f,p),(g,q),u,v,⟨h,i⟩,⟨j,o⟩,e,w,(RawRatio.spec.mp s).2⟩

theorem project (e : Joint U F V G n v) :
    Late (rate U F.1 V G.1) n v.1 ∧ Late (rate U F.2 V G.2) n v.2 := by
  obtain ⟨x,y,f,g,u,w,r,s,h,i,j⟩ := e
  exact ⟨SignedQuotient.late.mpr ⟨_,_,_,_,u,r.1,w,s.1,h,i⟩,
    SignedQuotient.late.mpr ⟨_,_,_,_,u,r.2,w,s.2,h,j⟩⟩

#print axioms rotate
#print axioms stable
#print axioms synchronize
#print axioms project

def back : Op → Vector → Vector
  | .id, z => z
  | .i, z => (z.2,neg z.1)
  | .j, z => (z.2,z.1)

private theorem undo (op : Op) (e : Read (act op F) n v) :
    Read F n (back op v) := by
  cases op with
  | id => exact e
  | j => exact ⟨e.2,e.1⟩
  | i =>
    obtain ⟨z,t,w⟩ := OrientedCut.late.mp e.1
    refine ⟨e.2,?_⟩
    change Late F.2 n (neg v.1)
    rw [show v.1 = neg z from w,OrientedCut.involution]
    exact t

theorem unrotate (op : Op) (e : Joint U (act op F) V (act op G) n v) :
    Joint U F V G n (back op v) := by
  obtain ⟨x,y,f,g,u,w,r,s,h,i,j⟩ := e
  refine ⟨_,_,_,_,u,w,undo op r,undo op s,h,?_⟩
  cases op with
  | id => exact ⟨i,j⟩
  | i => exact ⟨j,negative i⟩
  | j => exact ⟨j,i⟩

def Box (k : Int) (v w : Vector) := Near k v.1 w.1 ∧ Near k v.2 w.2

private theorem box {w : Vector} (op : Op) (e : Box k (back op v) (back op w)) :
    Box k v w := by
  cases op with
  | id => exact e
  | i => exact ⟨⟨fun bad => e.2.2 (reflected.mpr bad),fun bad => e.2.1 (reflected.mpr bad)⟩,e.1⟩
  | j => exact ⟨e.2,e.1⟩

def slopes (U : Family) (F : Plane) (V : Family) (G : Plane) : Plane :=
  (rate U F.1 V G.1,rate U F.2 V G.2)

def Certified (k : Int) (Y : Plane) (U : Family) (F : Plane) (V : Family) (G : Plane) :=
  Stable F ∧ Stable G ∧ (∀ n, ∃ v, Joint U F V G n v) ∧
    (∀ j : Int, 0<j → ∃ n, ∀ v w, Joint U F V G n v → Joint U F V G n w → Box j v w) ∧
    ∃ n, ∀ v w, Read Y n v → Joint U F V G n w → Box k v w

theorem certify (op : Op) (f : Stable F) (g : Stable G) (r : Stable (slopes U F V G))
    (p : Close k Y.1 (rate U F.1 V G.1)) (q : Close k Y.2 (rate U F.2 V G.2)) :
    Certified k (act op Y) U (act op F) V (act op G) := by
  refine ⟨stable op f,stable op g,?_,?_,?_⟩
  · intro n
    obtain ⟨z,h⟩ := r.1.1 n
    obtain ⟨t,e⟩ := synchronize (U:=U) (V:=V) (F:=F) (G:=G) f.2.1 g.2.1 h
    exact ⟨_,rotate op e⟩
  · intro j hj
    obtain ⟨m,i⟩ := r.1.2 j hj
    obtain ⟨n,o⟩ := r.2.2 j hj
    refine ⟨m+n,?_⟩
    intro v w a' b'
    obtain ⟨s,t⟩ := project (unrotate op a')
    obtain ⟨l,u⟩ := project (unrotate op b')
    have s' := lower_cutoff (Nat.le_add_right m n) s
    have l' := lower_cutoff (Nat.le_add_right m n) l
    have t' := lower_cutoff (Nat.le_add_left n m) t
    have u' := lower_cutoff (Nat.le_add_left n m) u
    exact box op ⟨⟨i _ _ l' s',i _ _ s' l'⟩,⟨o _ _ u' t',o _ _ t' u'⟩⟩
  obtain ⟨m,i⟩ := p
  obtain ⟨n,o⟩ := q
  refine ⟨m+n,?_⟩
  intro v w a' b'
  obtain ⟨s,t⟩ := undo op a'
  obtain ⟨l,u⟩ := project (unrotate op b')
  exact box op ⟨i _ _ (lower_cutoff (Nat.le_add_right _ _) s) (lower_cutoff (Nat.le_add_right _ _) l),
    o _ _ (lower_cutoff (Nat.le_add_left _ _) t) (lower_cutoff (Nat.le_add_left _ _) u)⟩

#print axioms unrotate
#print axioms certify

variable {P Q : Graph} {m : Int}
private theorem joint (hk : 0<k) (hm : 0<m) :
    ∃ j : Int, 0<j ∧ ∀ X Y, Close j X Y → Close k X Y ∧ Close m X Y := by
  have u := orderJoin (refl k) (weak hm)
  rw [Int.add_zero] at u
  have v := orderJoin (refl m) (weak hk)
  rw [Int.add_zero,comm m] at v
  exact ⟨_,tri hk u,fun _ _ e => ⟨NamedContinuity.clip hk u e,NamedContinuity.clip hm v e⟩⟩



def Differentiates (a b : Value) (A : Family → Plane) (X : Family) (Y : Plane) :=
  Stable Y ∧ ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧
    ∀ U V, Center a b U → Center a b V → Close m X U → Close m X V → Apart U V →
      ∀ op, Certified k (act op Y) U (act op (A U)) V (act op (A V))

-- One radius for both coordinates and all three operators. The graph
-- samples need not share rational arguments or denominators.
theorem forward (ab : lt a b) (bar : Bar a b)
    (dp : Dense P a b) (hp : RationalDensity.Thin P a b)
    (dq : Dense Q a b) (hq : RationalDensity.Thin Q a b) (cx : Center a b X) :
    Differentiates a b (fun x => (IntrinsicReal.acc (RationalDensity.frame ab bar dp hp) x,
      IntrinsicReal.acc (RationalDensity.frame ab bar dq hq) x)) X
      (values P a b (Lower X) (Upper X),values Q a b (Lower X) (Upper X)) := by
  obtain ⟨u,p⟩ := RationalDensity.forward ab bar dp hp cx
  obtain ⟨v,q⟩ := RationalDensity.forward ab bar dq hq cx
  refine ⟨⟨u,v⟩,?_⟩
  intro k hk
  obtain ⟨i,hi,f⟩ := p k hk
  obtain ⟨j,hj,g⟩ := q k hk
  obtain ⟨m,hm,both⟩ := joint hi hj
  refine ⟨m,hm,?_⟩
  intro U V cu cv xu xv apart op
  obtain ⟨s,t⟩ := both _ _ xu
  obtain ⟨l,r⟩ := both _ _ xv
  obtain ⟨f1,g1,r1,h1⟩ := f U V cu cv s l apart
  obtain ⟨f2,g2,r2,h2⟩ := g U V cu cv t r apart
  exact certify op ⟨f1,f2⟩ ⟨g1,g2⟩ ⟨r1,r2⟩ h1 h2

theorem uniform_forward (ab : lt a b) (bar : Bar a b)
    (dp : Dense P a b) (hp : Uniform P a b)
    (dq : Dense Q a b) (hq : Uniform Q a b) (cx : Center a b X) :
    Differentiates a b (fun x =>
      (IntrinsicReal.acc (RationalDensity.frame ab bar dp (RationalDensity.thin (weak ab) dp hp)) x,
       IntrinsicReal.acc (RationalDensity.frame ab bar dq (RationalDensity.thin (weak ab) dq hq)) x)) X
      (values P a b (Lower X) (Upper X),values Q a b (Lower X) (Upper X)) :=
  forward ab bar dp (RationalDensity.thin (weak ab) dp hp)
    dq (RationalDensity.thin (weak ab) dq hq) cx

#print axioms squares
#print axioms forward
#print axioms uniform_forward
end PlanarFTC
