import MixedShift
set_option autoImplicit false
namespace PiecewiseMesh
open MixedMesh
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open WindowSlope (le area)
open CutAudit (lt Core)
open EndpointMotion (add)
open StepMesh (Step Grid Sample total budget ordered)
open RationalDensity (Graph Uniform Dense)
open RelationalTail (Family Late Supply Cauchy Lower Upper)
open GaugeLedger (unit linear telescope)
open MovingWindow (Near)
open RelationalTail (Sep)
open IntrinsicCharts (Trace compare)
open MovingSeam (Exact PlusCuts)
open GaugeBalls (low high)
variable {a b c d x y z p q r l u : Value} {i j k : Int}

-- Rational order arithmetic from IntrinsicGauge.
private theorem sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _

private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]


private theorem shiftSep (x y z : Value) (k : Int) :
    Sep k (add x z) (add y z) ↔ Sep k x y := by
  have e (a b c : Int) : a+c-(b+c)=a-b := by
    rw [Int.sub_eq_add_neg,flipSum,shuffle,inverse,Int.add_zero]; rfl
  dsimp only [RelationalTail.Sep,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix y.v,mix x.v,mix z.v y.d,mix z.v x.d,
    e,←subTimes,←slide k,mix x.d z.d,
    timesComm (x.d*y.d),timesComm (k*_)]
  have d := mulPos z.pos z.pos
  exact ⟨fun h => unscale d h,fun h => scale d h⟩


private theorem joinNear {v w : Value} (e : ¬Sep (2*k) x y) (f : ¬Sep (2*k) v w) :
    ¬Sep k (add x v) (add y w) := by
  intro h
  rcases RelationalTail.split h (add y v) with z|z
  · exact e ((shiftSep _ _ _ _).mp z)
  rw [sym y v,sym y w] at z
  exact f ((shiftSep _ _ _ _).mp z)



private theorem assoc (x y z : Value) : add (add x y) z=add x (add y z) := by
  dsimp only [add,AdjacentSplice.plus]
  congr 1
  · rw [distributeLeft,distributeLeft,slide,slide y.v,asc,switch z.v x.d,
      timesComm x.d z.d,←slide y.v,timesComm x.d (z.v*y.d)]
  · exact slide _ _ _

private theorem exchange (a b c d : Value) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [assoc,←assoc b,sym b c,assoc c,←assoc]


open RelationalTail (lower_cutoff)
open CutShape (IsCut)
open MixedShift (Tracks Tests)

-- One common minimum cutoff, arbitrarily different realized scales. The
-- independently chosen readings need not agree at the rational join.
def pair (L R : Family) : Family := fun n z =>
  ∃ x y, Late L n x ∧ Late R n y ∧ z=add x y

variable {L R W V : Family} {n : Nat}

private theorem decomp (h : Late (pair L R) n z) :
    ∃ x y, Late L n x ∧ Late R n y ∧ z=add x y := by
  obtain ⟨_,e,x,y,l,r,t⟩ := h
  exact ⟨x,y,lower_cutoff e l,lower_cutoff e r,t⟩

theorem assemble (x' : Late L n x) (y' : Late R n y) :
    Late (pair L R) n (add x y) := ⟨n,Nat.le_refl _,x,y,x',y',rfl⟩

theorem supply : Supply (pair L R) ↔ Supply L ∧ Supply R := by
  constructor
  · intro s
    constructor
    · intro m
      obtain ⟨_,i,hi,v,_,p,_⟩ := s m
      exact ⟨v,lower_cutoff hi p⟩
    intro m
    obtain ⟨_,i,hi,_,w,_,q,_⟩ := s m
    exact ⟨w,lower_cutoff hi q⟩
  rintro ⟨s,t⟩ n
  obtain ⟨x,l⟩ := s n
  obtain ⟨y,r⟩ := t n
  exact ⟨_,assemble l r⟩

theorem close (l : Cauchy L) (r : Cauchy R) : Cauchy (pair L R) := by
  intro k hk
  obtain ⟨m,u⟩ := l _ (mulPos (positive 1) hk)
  obtain ⟨n,v⟩ := r _ (mulPos (positive 1) hk)
  refine ⟨m+n,?_⟩
  intro a b e f
  obtain ⟨x,y,l',r',rfl⟩ := decomp e
  obtain ⟨p,q,l'',r'',rfl⟩ := decomp f
  exact joinNear (u x p (lower_cutoff (Nat.le_add_right _ _) l')
    (lower_cutoff (Nat.le_add_right _ _) l'')) (v y q (lower_cutoff (Nat.le_add_left _ _) r')
      (lower_cutoff (Nat.le_add_left _ _) r''))

-- Holding one arbitrary reading still prevents cancellation of even
-- equal-and-opposite oscillations on independently sampled windows.
theorem separate (s : Supply (pair L R)) (c : Cauchy (pair L R)) :
    Cauchy L ∧ Cauchy R := by
  obtain ⟨u,v⟩ := supply.mp s
  constructor
  · intro k hk
    obtain ⟨n,p⟩ := c k hk
    obtain ⟨y,q⟩ := v n
    exact ⟨n,fun x z e f bad => p _ _ (assemble e q) (assemble f q)
      ((shiftSep z x y k).mpr bad)⟩
  intro k hk
  obtain ⟨n,p⟩ := c k hk
  obtain ⟨x,q⟩ := u n
  refine ⟨n,?_⟩
  intro y z e f bad
  apply p _ _ (assemble q e) (assemble q f)
  rw [sym x z,sym x y]
  exact (shiftSep z y x k).mpr bad

theorem addition (s : Supply (pair L R)) (c : Cauchy (pair L R)) :
    PlusCuts L R (pair L R) := by
  obtain ⟨u,v⟩ := supply.mp s
  obtain ⟨l,r⟩ := separate s c
  suffices h : Exact L R (pair L R) from (PureSeam.exact_cuts h l r c).2.2.2
  intro n
  obtain ⟨x,e⟩ := u n
  obtain ⟨y,f⟩ := v n
  exact ⟨x,y,e,f,assemble e f⟩

#print axioms assemble
#print axioms supply
#print axioms close
#print axioms separate
#print axioms addition

theorem combine_tracks (u : Tracks L W p) (v : Tracks R V q) :
    Tracks (pair L R) (pair W V) (add p q) := by
  intro k hk m
  obtain ⟨n,l,l'⟩ := u _ (mulPos (positive 1) hk) m
  obtain ⟨i,r,r'⟩ := v _ (mulPos (positive 1) hk) m
  refine ⟨n+i,?_,?_⟩
  · intro x h
    obtain ⟨a,b,e,f,rfl⟩ := decomp h
    obtain ⟨z,g,t₁,t₂⟩ := l a (lower_cutoff (Nat.le_add_right _ _) e)
    obtain ⟨w,j,u₁,u₂⟩ := r b (lower_cutoff (Nat.le_add_left _ _) f)
    refine ⟨_,assemble g j,?_⟩
    rw [exchange a b p q]
    exact ⟨joinNear t₁ u₁,joinNear t₂ u₂⟩
  intro y h
  obtain ⟨a,b,e,f,rfl⟩ := decomp h
  obtain ⟨z,g,t₁,t₂⟩ := l' a (lower_cutoff (Nat.le_add_right _ _) e)
  obtain ⟨w,j,u₁,u₂⟩ := r' b (lower_cutoff (Nat.le_add_left _ _) f)
  refine ⟨_,assemble g j,?_⟩
  rw [exchange z w p q]
  exact ⟨joinNear t₁ u₁,joinNear t₂ u₂⟩

-- Finite rational windows. At a seam the left and right graph need not
-- have the same limit or even supply the seam point itself. Grids conform
-- to the seams: no single cell straddles two different windows.
inductive Plan : Value → Value → Type where
  | leaf {x y : Value} : Graph → Step x y → Plan x y
  | join {x y z : Value} : Plan x y → Plan y z → Plan x z

def raw : {x y : Value} → Plan x y → Family
  | x,y,.leaf G _ => base G x y
  | _,_,.join P Q => pair (raw P) (raw Q)

def readout : {x y : Value} → Plan x y → Family
  | _,_,.leaf G F => mixed G F
  | _,_,.join P Q => pair (readout P) (readout Q)

def offset : {x y : Value} → Plan x y → Value
  | _,_,.leaf _ F => total F
  | _,_,.join P Q => add (offset P) (offset Q)

def Each (A : Graph → Value → Value → Prop) : {x y : Value} → Plan x y → Prop
  | x,y,.leaf G _ => A G x y
  | _,_,.join P Q => Each A P ∧ Each A Q

def Supported := Each (fun G x y => le x y ∧ Dense G x y) (x:=a) (y:=c)
def Integrable := Each (fun G x y => Supply (base G x y) ∧ Cauchy (base G x y)) (x:=a) (y:=c)

theorem paired (P : Plan a c) : Tracks (raw P) (readout P) (offset P) := by
  induction P with
  | leaf G F => exact MixedShift.paired G F
  | join _ _ l r => exact combine_tracks l r

theorem strict (P : Plan a c) : Tests (raw P) (readout P) (offset P) :=
  MixedShift.translate (paired P)

theorem cut (P : Plan a c) : IsCut (readout P) ↔ IsCut (raw P) :=
  ⟨MixedShift.pullback (strict P),MixedShift.pullback (MixedShift.reflect (strict P))⟩

theorem support (P : Plan a c) : Supply (readout P) ↔ Supported P := by
  induction P with
  | leaf G F => exact MixedCriterion.supplied
  | join _ _ l r => exact supply.trans (and_congr l r)

theorem criterion (P : Plan a c) :
    (Supply (readout P) ∧ Cauchy (readout P)) ↔ Integrable P := by
  induction P with
  | leaf G F => exact MixedCriterion.criterion
  | join P Q l r =>
    constructor
    · rintro ⟨s,h⟩
      have u := supply.mp (show Supply (pair (readout P) (readout Q)) from s)
      have v := separate (show Supply (pair (readout P) (readout Q)) from s) h
      exact ⟨l.mp ⟨u.1,v.1⟩,r.mp ⟨u.2,v.2⟩⟩
    rintro ⟨p,q⟩
    obtain ⟨s,h⟩ := l.mpr p
    obtain ⟨t,g⟩ := r.mpr q
    exact ⟨supply.mpr ⟨s,t⟩,close h g⟩

theorem cuts (P : Plan a c) : (Supply (readout P) ∧ IsCut (readout P)) ↔ Integrable P := by
  constructor
  · rintro ⟨s,h⟩
    exact (criterion P).mp ⟨s,MixedCriterion.law h⟩
  intro d
  obtain ⟨s,h⟩ := (criterion P).mpr d
  exact ⟨s,CleanCut.cut s h⟩

theorem continuous (P : Plan a c) (h : Supported P) (u : Each Uniform P) : Integrable P := by
  induction P with
  | leaf G F =>
    obtain ⟨xy,d⟩ := h
    exact MixedCriterion.criterion.mp (And.intro
      (MixedCriterion.supplied.mpr ⟨xy,d⟩) (combine (cauchy xy u) F))
  | join _ _ l r => exact ⟨l h.1 u.1,r h.2 u.2⟩

theorem seam (P : Plan a b) (Q : Plan b c) (h : Integrable P) (g : Integrable Q) :
    PlusCuts (readout P) (readout Q) (readout (.join P Q)) := by
  obtain ⟨s,t⟩ := (criterion (.join P Q)).mpr ⟨h,g⟩
  exact addition s t

#print axioms combine_tracks
#print axioms paired
#print axioms strict
#print axioms cut
#print axioms support
#print axioms criterion
#print axioms cuts
#print axioms continuous
#print axioms seam
end PiecewiseMesh
