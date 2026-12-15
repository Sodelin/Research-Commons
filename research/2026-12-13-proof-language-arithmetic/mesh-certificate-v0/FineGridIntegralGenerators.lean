import IntrinsicWindowTransport
import FinitePrefixCalibration
set_option autoImplicit false
namespace FineGridIntegralGenerators
open ModulusZone (Value)
open RationalDensity (Graph)
open ClosureTag (Inside)
open CutHost (Point rat)
open OrdinaryFreeSeam (Integrates)
open OrdinaryTag (ordinary)
open RelationalTail (Sep)
open NamedGraph (Agree)
open WindowSlope (le)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open IntrinsicDirectedAnchor (intrinsic)
variable {a b c d e f x y : Value} {G H : Graph}

inductive Grid (G H : Graph) (k : Int) : Value → Value → Prop
  | leaf {x y} : lt x y → (¬Sep k x y) → Agree (ordinary G x y) (ordinary H x y) → Grid G H k x y
  | join {x y z} : Grid G H k x y → Grid G H k y z → Grid G H k x z

def Cofinal (G H : Graph) (a b : Value) := ∀ k : Int, 0<k → Grid G H k a b
def Site (G H : Graph) (a x : Value) := ∃ k : Int, Grid G H k a x

theorem positive {k : Int} (s : Grid G H k x y) : lt x y := by
  induction s with
  | leaf z _ _ => exact z
  | join _ _ p q => exact TubePatch.smaller p (weak q)

theorem cut {k : Int} (g : Integrates G a b) (h : Integrates H a b)
    (s : Grid G H k x y) (ax : le a x) (yb : le y b) :
    Agree (ordinary G x y) (ordinary H x y) := by
  induction s with
  | leaf _ _ r => exact r
  | @join x z y p q l r =>
    have xz := positive p
    have zy := positive q
    have az := Spike.Stack.transV ax (weak xz)
    have zb := Spike.Stack.transV (weak zy) yb
    exact CalibrationBands.splice g h ax xz zy yb (l ax zb) (r az yb)

theorem hit {x y t l u : Value} {k : Int} (hk : 0<k)
    (m : Grid G H k x y) (xt : le x t) (ty : le t y)
    (lo : Sep k l t) (hi : Sep k t u) :
    ∃ z, lt x z ∧ le z y ∧ lt l z ∧ lt z u ∧ Grid G H k x z := by
  induction m with
  | @leaf x y xy fine a =>
    have ly := RelationalTail.pos hk (CutMesh.right hk ty lo)
    have yu : lt y u := by
      by_cases p : y.v*u.d < u.v*y.d
      · exact p
      · exact False.elim (fine (CutMesh.right hk (order p) (CutMesh.left hk xt hi)))
    exact ⟨y,xy,refl _,ly,yu,.leaf xy fine a⟩
  | @join x m y p q il ir =>
    by_cases z : t.v*m.d<m.v*t.d
    · obtain ⟨u,w,xu,l,r,A⟩ := il xt (weak z)
      exact ⟨u,w,Spike.Stack.transV xu (weak (positive q)),l,r,A⟩
    · obtain ⟨u,w,xu,l,r,A⟩ := ir (order z) ty
      exact ⟨u,TubePatch.larger (weak (positive p)) w,xu,l,r,.join p A⟩

private theorem width {x y : Value} (h : lt x y) : Sep (x.d*y.d) x y := by
  have p := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at p
  exact p

private theorem promote {x y : Value} {i k : Int} (hi : 0<i) (e : i≤k) (h : Sep i x y) :
    Sep k x y :=
  tri h (rightScale ((gap _ _).mp (RelationalTail.pos hi h)) e)

theorem vertices_dense (s : Cofinal G H a b) : DensePrefixes.DenseSites (Site G H a) a b := by
  intro t l u at' tb lt' tu
  have h1 := mulPos l.pos t.pos
  have h2 := mulPos t.pos u.pos
  let k := l.d*t.d+t.d*u.d
  have m := FiniteModulusSum.int_sum (l.d*t.d) (t.d*u.d) h1 h2
  have hk : 0<k := tri h1 m.1
  obtain ⟨z,az,zb,lz,zu,c⟩ := hit hk (s k hk) at' tb
    (promote h1 m.1 (width lt')) (promote h2 m.2 (width tu))
  exact ⟨z,weak az,zb,lz,zu,k,c⟩

theorem rational (g : Integrates G a b) (h : Integrates H a b) (s : Cofinal G H a b) :
    IntrinsicWindowTransport.RationalAgreement G H a b := by
  apply PrefixDeterminesIntegral.intervals g h
  apply DensePrefixes.extends_prefix g h (vertices_dense s)
  rintro y ay yb ⟨k,p⟩
  exact cut g h p (refl _) yb

theorem recover (g : Integrates G a b) (h : Integrates H a b) (s : Cofinal G H a b)
    {X Y : Point} (x : Inside a b X) (y : Inside a b Y) : Agree (intrinsic G x y) (intrinsic H x y) :=
  IntrinsicWindowTransport.same_window g h (rational g h s) x y

theorem overlap (ae : le a e) (fb : le f b) (ce : le c e) (fd : le f d) (ef : lt e f)
    (g : Integrates G a b) (h : Integrates H c d) (s : Cofinal G H e f) {X Y : Point}
    (x : Inside e f X) (y : Inside e f Y) :
    Agree (intrinsic G (IntrinsicWindowTransport.inside_grow ae fb x) (IntrinsicWindowTransport.inside_grow ae fb y))
      (intrinsic H (IntrinsicWindowTransport.inside_grow ce fd x) (IntrinsicWindowTransport.inside_grow ce fd y)) :=
  IntrinsicWindowTransport.overlap ae fb ce fd ef g h
    (rational (IntrinsicNamedAddition.restrict g ae ef fb).1 (IntrinsicNamedAddition.restrict h ce ef fd).1 s) x y

theorem certify {k : Int} {w : Value}
    (s : OrdinaryTag.Sum G k x y w) (i : IntrinsicWindowTransport.RationalAgreement G H a b)
    (ax : le a x) (yb : le y b) : Grid G H k x y := by
  induction s with
  | leaf xy fine _ _ _ => exact .leaf xy fine (i _ _ ax xy yb)
  | @join x z y _ _ p q l r =>
    exact .join (l ax (Spike.Stack.transV (weak (OrdinaryTag.positive_span q)) yb))
      (r (Spike.Stack.transV ax (weak (OrdinaryTag.positive_span p))) yb)

theorem exact (g : Integrates G a b) (h : Integrates H a b) :
    Cofinal G H a b ↔ IntrinsicWindowTransport.RationalAgreement G H a b := by
  refine ⟨rational g h,?_⟩
  intro i k hk
  obtain ⟨w,p⟩ := OrdinaryTag.make (OrdinaryTag.supply.mp g.1).1
    (OrdinaryTag.supply.mp g.1).2 k
  exact certify p i (refl _) (refl _)

#print axioms certify
#print axioms exact
#print axioms cut
#print axioms hit
#print axioms vertices_dense
#print axioms rational
#print axioms recover
#print axioms overlap
end FineGridIntegralGenerators
