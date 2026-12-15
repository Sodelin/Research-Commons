import OrdinaryHeightCriterion
import OrdinarySignedFootprint
import CutSub
set_option autoImplicit false
namespace ConservativeTags
open ModulusZone (Value)
open RationalDensity (Graph)
open WindowSlope (area le)
open SignedOrderCore PairArithmetic
open EndpointMotion (add)
open AdjacentSplice (Same same_trans delta)
open MovingWindow (atom Near)
open RelationalTail (Family Supply Cauchy Late Sep lower_cutoff)
open NamedGraph (Agree constant)
open OrdinaryTag (ordinary Sum)
open OrdinaryFreeSeam (Integrates)
open OrdinaryCutReplacement (SameTests)
open Spike.Stack (exchange symV)
variable {G D : Graph} {a b x y z : Value}

def translate (G D : Graph) : Graph := fun t v => ∃ g d, G t g ∧ D t d ∧ Same v (add g d)

private theorem neutralL (x : Value) : Same (add (atom 0) x) x := by
  dsimp only [Same,add,AdjacentSplice.plus,atom]
  have one (z : Int) : z*1=z := by rw [timesComm,Int.one_mul]
  rw [zeroTimes,Int.one_mul,comm 0,Int.add_zero,one]

private theorem neutral (x : Value) : Same (add x (atom 0)) x := by
  rw [symV]
  exact neutralL x

theorem split {k : Int} (m : Sum (translate G D) k x y z) :
    ∃ u v, Sum G k x y u ∧ Sum D k x y v ∧ Same z (add u v) := by
  induction m with
  | leaf p q l r tag =>
    obtain ⟨u,v,g,d,e⟩ := tag
    exact ⟨_,_,.leaf p q l r g,.leaf p q l r d,same_trans (GaugeReplay.carryArea rfl rfl e)
      (GaugeLedger.linear _ _ _ _)⟩
  | join _ _ a b =>
    obtain ⟨u,v,g,d,e⟩ := a
    obtain ⟨w,s,h,f,r⟩ := b
    refine ⟨_,_,.join g h,.join d f,?_⟩
    rw [exchange]
    exact GaugeReplay.carryAdd e r

theorem includes {k : Int} (zero : ∀ x,D x (atom 0)) (m : Sum G k x y z) :
    Sum (translate G D) k x y z := by
  induction m with
  | leaf p q l r e => exact .leaf p q l r ⟨_,_,e,zero _,(neutral _).symm⟩
  | join _ _ a b => exact .join a b

private theorem zeros_on_shape {F : Graph} {k : Int} (zero : ∀ x,D x (atom 0))
    (m : Sum F k x y z) : ∃ w, Sum D k x y w ∧ Same w (atom 0) := by
  induction m with
  | leaf p q l r _ =>
    refine ⟨_,.leaf p q l r (zero _),?_⟩
    dsimp only [Same,area,atom]
    rw [timesComm _ 0,zeroTimes,zeroTimes,zeroTimes]
  | join _ _ a b =>
    obtain ⟨u,p,e⟩ := a
    obtain ⟨v,q,f⟩ := b
    exact ⟨_,.join p q,same_trans (GaugeReplay.carryAdd e f) rfl⟩

theorem zero_cauchy (zero : ∀ x,D x (atom 0)) (d : Cauchy (ordinary D a b)) :
    ∀ j : Int, 0<j → ∃ n, ∀ w, Late (ordinary D a b) n w → Near j w (atom 0) := by
  intro j hj
  obtain ⟨n,f⟩ := d j hj
  refine ⟨n,?_⟩
  rintro w ⟨i,ni,p⟩
  obtain ⟨v,m,e⟩ := zeros_on_shape zero p
  exact ⟨fun s=>f v w ⟨i,ni,m⟩ ⟨i,ni,p⟩ (GaugeReplay.carrySep rfl e.symm s),
    fun s=>f w v ⟨i,ni,p⟩ ⟨i,ni,m⟩ (GaugeReplay.carrySep e.symm rfl s)⟩

private theorem close_upper (zero : ∀ x,D x (atom 0)) (g : Cauchy (ordinary G a b))
    (d : Cauchy (ordinary D a b)) (j : Int) (hj : 0<j) :
    MetricChart.Close j (ordinary (translate G D) a b) (ordinary G a b) := by
  have j2 := mulPos (show (0:Int)<2 from positive 1) hj
  obtain ⟨n,u⟩ := zero_cauchy zero d (2*j) j2
  obtain ⟨m,v⟩ := NamedContinuity.close_of_agree (show Agree _ _ from ⟨g,g⟩) j2
  refine ⟨n+m,?_⟩
  rintro w q ⟨i,ni,r⟩ h
  obtain ⟨s,t,hs,ht,e⟩ := split r
  have hsn : Late (ordinary G a b) m s :=
    ⟨i,Nat.le_trans (Nat.le_add_left m n) ni,hs⟩
  have htn : Late (ordinary D a b) n t :=
    ⟨i,Nat.le_trans (Nat.le_add_right n m) ni,ht⟩
  have f := v s q hsn (lower_cutoff (Nat.le_add_left m n) h)
  have l := u _ htn
  have sp : Near j (add s t) (add q (atom 0)) :=
    ⟨CircleCompletion.joinNear f.1 l.1,CircleCompletion.joinNear f.2 l.2⟩
  exact ⟨fun h=>sp.1 (GaugeReplay.carrySep e (neutral _).symm h),
    fun h=>sp.2 (GaugeReplay.carrySep (neutral _).symm e h)⟩

theorem sufficient (zero : ∀ x,D x (atom 0)) (g : Integrates G a b) (d : Cauchy (ordinary D a b)) :
    Integrates (translate G D) a b ∧ SameTests G (translate G D) a b := by
  have c := MixedCriterion.law g.2
  have s : Supply (ordinary (translate G D) a b) := by
    intro i
    obtain ⟨v,n,p,q⟩ := g.1 i
    exact ⟨v,n,p,includes zero q⟩
  have cg : Cauchy (ordinary (translate G D) a b) := by
    intro j hj
    have j2 := mulPos (show (0:Int)<2 from positive 1) hj
    obtain ⟨n,f⟩ := close_upper zero c d (2*j) j2
    obtain ⟨v,hv⟩ := g.1 n
    refine ⟨n,fun x y hx hy => ?_⟩
    have p := f x v hx hv
    have q := f y v hy hv
    exact (TubeAtlas.near_join q ⟨p.2,p.1⟩).1
  have e : Agree (ordinary G a b) (ordinary (translate G D) a b) := by
    constructor <;> intro j hj <;> obtain ⟨n,f⟩ := close_upper zero c d j hj <;> refine ⟨n,?_⟩
    · exact fun x y hx hy => (f y x hy hx).1
    exact fun y x hy hx => (f y x hy hx).2
  exact ⟨⟨s,CleanCut.cut s cg⟩,FixedSorted.both g.1 s e⟩

#print axioms split
#print axioms includes
#print axioms zero_cauchy
#print axioms sufficient
end ConservativeTags
