import ZeroCollapse
import SpikeBank
set_option autoImplicit false
namespace Spike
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


variable {i o : Int} {f g : Nat → Int}
variable {D : Plan} {c : Int}

variable {F J : Data}


open RationalProgram.Fixed (optimal interior index select selected)

variable {p' q' : Nat}

def flat : Data := fun _ Z => Z=rat (atom 0)

-- For unreduced denominators too. Neither rationality nor the lowest
-- denominator of an arbitrary represented tag is decided here.
def popcorn : Data := fun T Z =>
  CutHost.Same Z (rat (atom 0)) ∨
  ∃ p q : Nat, p≤q+1 ∧ CutHost.Same T (rat (loc p q)) ∧
    CutHost.Same Z (rat (unit (positive q)))

theorem pointread (e : CutHost.Same Z (rat x)) (n : Nat) : Late (guess Z) n x := by
  obtain ⟨i,l,p,q,h,g,s,a,b⟩ := RealGrid.fixed x n
  exact ⟨i,l,p,q,(e _).1.mpr h,(e _).2.mpr g,s,a,b⟩

private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]

private theorem monotone (x : Value) (h : le y z) : le (add x y) (add x z) := by
  dsimp only [le,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix x.v y.d,mix x.v z.d,timesComm z.d y.d,
    timesComm x.d z.d,timesComm x.d y.d,mix y.v x.d z.d,mix z.v x.d y.d]
  exact orderJoin (refl _) (rightScale (mulPos x.pos x.pos) h)


private theorem ze (x : Value) : add (atom 0) x=x := by
  have ex {r s : Value} (i : r.v=s.v) (j : r.d=s.d) : r=s := by
    cases r;cases s;dsimp only at i j;cases i;cases j;rfl
  apply ex <;> dsimp only [atom,add,AdjacentSplice.plus]
  · rw [zeroTimes,comm,Int.add_zero,timesComm _ 1,Int.one_mul]
  exact Int.one_mul _

private theorem up (h : 0≤x.v) : le (atom 0) x := by
  dsimp only [le,atom]
  rw [zeroTimes,timesComm x.v,Int.one_mul]
  exact h

private theorem more (h : le (atom 0) y) (x : Value) : le x (add x y) := by
  have t := monotone x h
  rw [sym x,ze] at t
  exact t

private theorem bound' (h : le (atom 0) x) (g : le x u) :
    Pad x (atom 0) u := by
  constructor
  · rw [ze]; exact g
  exact trans h (more (trans h g) _)

theorem route (n : Nat) : Receipt popcorn flat (bank n) (positive n) := by
  intro T Z z
  have a : le (atom 0) (unit (positive n)) := up (weak (positive 0))
  have b : le (unit (positive n)) (add (unit (positive n)) (amp (bank n) 0)) :=
    more (up (refl _)) _
  rcases z with z|⟨p,q,h,e,v⟩
  · exact ⟨_,0,rfl,.inl rfl,fun m => ⟨_,_,pointread z m,RealGrid.fixed _ m,
      bound' (refl _) (trans a b)⟩⟩
  have f : le (atom 0) (unit (positive q)) := up (weak (positive 0))
  rcases Nat.lt_or_ge q n with r|r
  · obtain ⟨i,s,t,g⟩ := listed r h
    refine ⟨_,_,rfl,.inr ⟨i,s,t.symm ▸ e,rfl⟩,?_⟩
    intro m
    refine ⟨_,_,pointread v m,RealGrid.fixed _ m,bound' f ?_⟩
    rw [sym (unit _)]
    apply trans _ (more a _)
    dsimp only [le,unit,amp]
    rw [Int.one_mul]
    change (bank n).d ≤ (bank n).amp i * stage q
    rw [g]
    exact refl _
  refine ⟨_,0,rfl,.inl rfl,fun m => ⟨_,_,pointread v m,RealGrid.fixed _ m,
      bound' f (trans ?_ b)⟩⟩
  dsimp only [le,unit]
  rw [Int.one_mul,Int.one_mul]
  exact stageLe r

theorem sparse (r : ∀ T Z, F T Z → popcorn T Z) : Sparse F flat := by
  intro j hj
  obtain ⟨n,e⟩ := oneRep hj
  subst j
  exact ⟨bank n,fun _ _ h => route n _ _ (r _ _ h)⟩


theorem flatZero (h : Mesh flat k X Y S) (n : Nat) : ∃ v, Late S n v ∧ v.v=0 := by
  induction h with
  | @leaf X Y T Z xy e t z =>
    change Z=rat (atom 0) at z
    subst Z
    obtain ⟨x,hx⟩ := RealGrid.supply X n
    obtain ⟨y,hy⟩ := RealGrid.supply Y n
    refine ⟨area x y (atom 0),⟨n,Nat.le_refl _,_,_,_,hx,hy,RealGrid.fixed _ n,rfl⟩,?_⟩
    dsimp only [area,atom]
    rw [timesComm _ 0,zeroTimes]
  | join _ _ l r =>
    obtain ⟨v,hv,z⟩ := l
    obtain ⟨w,hw,t⟩ := r
    refine ⟨_,assemble hv hw,?_⟩
    dsimp only [add,AdjacentSplice.plus]
    rw [z,t,zeroTimes,zeroTimes,Int.add_zero]

theorem flatClose (h : ordinary flat X Y n v) : Near (stage n) v (atom 0) := by
  obtain ⟨S,h,i,t⟩ := h
  obtain ⟨w,r,z⟩ := flatZero h i
  have e : Same w (atom 0) := by
    dsimp only [Same,atom]
    rw [z,zeroTimes,zeroTimes]
  have a := t w r
  exact ⟨fun bad => a.1 (carrySep rfl (show Same (atom 0) w from e.symm) bad),
    fun bad => a.2 (carrySep (show Same (atom 0) w from e.symm) rfl bad)⟩

theorem zeroLimit (X Y : Point) :
    Agree (ordinary flat X Y) (NamedGraph.constant (atom 0)) := by
  have t (k : Int) (hk : 0<k) : ∃ n, ∀ v, Late (ordinary flat X Y) n v → Near k v (atom 0) := by
    obtain ⟨n,e⟩ := oneRep hk
    exact ⟨n,fun _ ⟨_,h,g⟩ => RationalProgram.clip hk (e.symm ▸ stageLe h) (flatClose g)⟩
  constructor
  · intro k hk
    obtain ⟨n,h⟩ := t _ hk
    refine ⟨n,?_⟩
    rintro x y hx ⟨_,_,f⟩
    change y=atom 0 at f
    subst y
    exact (h _ hx).2
  intro k hk
  obtain ⟨n,h⟩ := t _ hk
  refine ⟨n,?_⟩
  rintro x y ⟨_,_,f⟩ hy
  change x=atom 0 at f
  subst x
  exact (h _ hy).1

theorem vanishes (r : ∀ T Z, F T Z → popcorn T Z) (s : Supply (ordinary F X Y)) :
    Ready (ordinary F X Y) ∧ At (ordinary F X Y) (atom 0) := by
  have z := zeroLimit X Y
  have c := WeakAnchored.through (show Supply (NamedGraph.constant (atom 0)) from
    fun n => ⟨_,n,Nat.le_refl _,rfl⟩) z.1 z.2
  obtain ⟨u,v,g,_⟩ := transfer (sparse r) s c
  exact ⟨u,ZeroCollapse.exact_zero s (NamedGraph.trans v.1 g z)⟩

theorem supplies (e : Span (atom 0) (atom 1) X Y)
    (r : ∀ x, le (atom 0) x → le x (atom 1) → ∃ Z, F (rat x) Z) :
    Supply (ordinary F X Y) := by
  intro n
  have d : Dense (fun _ _ => True) (atom 0) (atom 1) :=
    fun x _ _ p q l u => ⟨x,x,p,q,l,u,True.intro⟩
  obtain ⟨S,p⟩ := RealWindow.every d e n
  have g : ∃ U, Mesh F (stage n) X Y U := by
    induction p with
    | @leaf A B T V o h _ _ =>
      obtain ⟨x,l,q⟩ := o
      have ax : le (atom 0) x := order (fun z => A.core.apart _ (e.1 _ z) l)
      have xb : le x (atom 1) := order (fun z => B.core.apart _ q (e.2.2 _ z))
      obtain ⟨Z,u⟩ := r _ ax xb
      exact ⟨_,.leaf ⟨_,l,q⟩ h ⟨fun _ z => CutAudit.separated A.core z l,
        fun _ z => CutAudit.separated B.core q z⟩ u⟩
    | join l r f g =>
      obtain ⟨w,y⟩ := TubeDivision.within e (GridReadout.ordered l) (GridReadout.ordered r)
      obtain ⟨_,u⟩ := f w
      obtain ⟨_,v⟩ := g y
      exact ⟨_,.join u v⟩
  obtain ⟨_,u⟩ := g
  obtain ⟨v,o⟩ := TubeDivision.possible (ready u) (positive n)
  exact ⟨v,n,Nat.le_refl _,_,u,o⟩

theorem all_windows (e : Span (atom 0) (atom 1) X Y) :
    Ready (ordinary popcorn X Y) ∧ At (ordinary popcorn X Y) (atom 0) :=
  vanishes (fun _ _ h => h) (supplies e (fun _ _ _ =>
    ⟨rat (atom 0),.inl (fun _ => ⟨Iff.rfl,Iff.rfl⟩)⟩))

#print axioms flatZero
#print axioms flatClose
#print axioms zeroLimit
#print axioms vanishes
#print axioms supplies
#print axioms all_windows
#print axioms pointread
#print axioms route
#print axioms sparse
end Spike
