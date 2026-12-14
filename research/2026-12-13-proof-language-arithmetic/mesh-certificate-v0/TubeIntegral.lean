import TubeUniform
set_option autoImplicit false
namespace TubeUniform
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

open MixedMesh (Read Nearby Raised)
open StepMesh (Grid)
open TubeFTC (readings)
variable {c : Value}

private theorem error (p : 0<j) (g : ¬Sep j l u) : le u (add l (unit p)) := by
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



-- Common refinement uses the resolution of a single requested comparison,
-- not a modulus valid for every precision at one fixed graph layer.
theorem control (ac : le a c) (h : Fine H a c) (hj : 0<j) :
    ∃ L M : Int, 0<L ∧ 0<M ∧ ∀ i k, M≤i → M≤k → ∀ (p : Grid i a c) (q : Grid k a c) v w,
      Read (graph H L) a c p v → Read (graph H L) a c q w → ¬Sep j w v := by
  let t := j*delta c a
  have ht : 0<t+1 := by
    have e := orderJoin ac (refl (-(a.v*c.d)))
    rw [inverse] at e
    have d := scale hj e
    rw [timesComm j 0,zeroTimes] at d
    exact weakStrict d (show t<t+1 from refl _)
  have goal : t<(t+1)*(c.d*a.d) := by
    have d := scale ht (show 1≤c.d*a.d from mulPos c.pos a.pos)
    rw [timesComm _ 1,Int.one_mul] at d
    exact d
  obtain ⟨L,m,hL,hm,near⟩ := h _ ht
  refine ⟨L,2*m,hL,mulPos (positive 1) hm,?_⟩
  intro i k fi fk p q v w e f
  have cross : ∀ x l u, Nearby (graph H L) a c m x l → Raised (graph H L) a c m ht x u → le l u := by
    rintro x l u ⟨z,az,zc,g,e',f'⟩ ⟨r,⟨y,ay,yc,b,h',i'⟩,rfl⟩
    have tight : Near m z y := ⟨fun bad => (RelationalTail.split bad x).elim f' h',
      fun bad => (RelationalTail.split bad x).elim i' e'⟩
    exact error ht (near z y l r az zc ay yc g b tight).2
  have l := (MixedMesh.trace e hm fi ht).1
  obtain ⟨_,u,bound⟩ := (MixedMesh.trace f hm fk ht).2
  exact GaugeLedger.small hj ht goal (trans (IntrinsicCharts.compare cross l u) bound)



theorem weaken_layer (d : RealGrid.Partition (graph H j) a b k X Y S)
    (hm : 0<m) (s : m≤j) : RealGrid.Partition (graph H m) a b k X Y S := by
  induction d with
  | leaf o f t h =>
    refine .leaf o f t ?_
    intro p q l r i g u v
    obtain ⟨x,y,ax,xb,e,y'⟩ := h _ _ _ _ i g u v
    exact ⟨x,y,ax,xb,clip hm s e,y'⟩
  | join _ _ u v => exact .join u v

theorem cauchy (ab : le a b) (h : Fine H a b) : Cauchy (readings H a b (rat a) (rat b)) := by
  intro k hk
  have p := mulPos (positive 1) hk
  have q := mulPos (positive 1) p
  obtain ⟨L,M,hl,hm,f⟩ := control ab h q
  obtain ⟨i,a'⟩ := oneRep hl
  obtain ⟨j,b'⟩ := oneRep hm
  obtain ⟨o,t'⟩ := oneRep q
  let N := i+j+o
  have th {n : Nat} (e : N≤n) : L≤stage n ∧ M≤stage n ∧ 2*(2*k)≤stage n :=
    let d := Nat.le_trans (Nat.le_add_right _ _) e
    ⟨a'.symm ▸ stageLe (Nat.le_trans (Nat.le_add_right _ _) d),
     b'.symm ▸ stageLe (Nat.le_trans (Nat.le_add_left _ _) d),
     t'.symm ▸ stageLe (Nat.le_trans (Nat.le_add_left _ _) e)⟩
  refine ⟨N,?_⟩
  rintro v w ⟨r,e,_,X,i,x⟩ ⟨s,d,_,Y,j,y⟩ bad
  obtain ⟨l,m,n⟩ := th e
  obtain ⟨l',m',n'⟩ := th d
  obtain ⟨v',z,g,u⟩ := RealGrid.realize (weaken_layer X hl l) i
  obtain ⟨w',z',g',u'⟩ := RealGrid.realize (weaken_layer Y hl l') j
  have kl := rightScale p (show (1:Int)≤2 from by decide)
  rw [Int.one_mul] at kl
  have o := (RationalProgram.clip p (tri kl n') (y _ z')).1
  have t := (RationalProgram.clip q n (x _ z)).2
  exact f _ _ m m' g g' v' w' u u' ((RelationalTail.split
    ((RelationalTail.split bad w').resolve_left o) v').resolve_right t)

theorem whole (ab : lt a b) (d : DenseLayers H a b) (h : Fine H a b) :
    Ready (solid H a b (rat a) (rat b)) := by
  refine ⟨solid_supply ab d h ⟨fun _ z => z,CutHost.embed.mpr ab,fun _ z => z⟩,?_⟩
  intro k hk
  obtain ⟨n,f⟩ := cauchy (weak ab) h k hk
  exact ⟨n,fun _ _ u v => f _ _ (TubeFTC.subset u) (TubeFTC.subset v)⟩

theorem integrate (ab : lt a b) (d : Domain H a b) (h : Uniform H a b) :
    Ready (solid H a b (rat a) (rat b)) := whole ab (layers d h) (fine h)

#print axioms control
#print axioms weaken_layer
#print axioms cauchy
#print axioms whole
#print axioms integrate
end TubeUniform
