import MovingSeam
import OrientedCut
set_option autoImplicit false
namespace PrimitiveIncrement
open ModulusZone SignedOrderCore PairArithmetic RelationalTail
open EndpointMotion (add)
open OrientedCut (neg)
open NamedGraph (Agree)
open OrderedNames (Available)
open MovingWindow (Regular)
open SortedMovingCut (name)

-- All independent late readings of the two accumulated values.
def difference (W L : Family) : Family := fun n z => ∃ w l,
  Late W n w ∧ Late L n l ∧ z=add w (neg l)

variable {L R W U V : Family} {n : Nat} {z : Value}

theorem late : Late (difference W L) n z ↔ difference W L n z := by
  constructor
  · rintro ⟨j,h,w,l,a,b,rfl⟩
    exact ⟨w,l,lower_cutoff h a,lower_cutoff h b,rfl⟩
  · exact fun g => ⟨n,Nat.le_refl _,g⟩

theorem supply (sw : Supply W) (sl : Supply L) : Supply (difference W L) := by
  intro i
  obtain ⟨w,a⟩ := sw i
  obtain ⟨l,b⟩ := sl i
  exact ⟨_,late.mpr ⟨w,l,a,b,rfl⟩⟩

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

theorem below (a : Below W U) (b : Below V L) :
    Below (difference W L) (difference U V) := by
  intro k hk
  have p := mulPos (positive 1) hk
  obtain ⟨i,f⟩ := a _ p
  obtain ⟨j,g⟩ := b _ p
  refine ⟨i+j,?_⟩
  intro x y hx hy bad
  obtain ⟨w,l,hw,hl,rfl⟩ := late.mp hx
  obtain ⟨u,v,hu,hv,rfl⟩ := late.mp hy
  rcases RelationalTail.split bad (add w (neg v)) with h|h
  · exact f w u (lower_cutoff (Nat.le_add_right _ _) hw) (lower_cutoff (Nat.le_add_right _ _) hu)
      ((shiftSep _ _ _ _).mp h)
  · rw [sym w (neg v),sym w (neg l)] at h
    exact g v l (lower_cutoff (Nat.le_add_left _ _) hv) (lower_cutoff (Nat.le_add_left _ _) hl)
      (OrientedCut.reflected.mp ((shiftSep _ _ _ _).mp h))

theorem congr (a : Agree W U) (b : Agree L V) :
    Agree (difference W L) (difference U V) :=
  ⟨below a.1 b.2,below a.2 b.1⟩

private theorem cancel (x y : Value) :
    AdjacentSplice.Same (add (add x y) (neg x)) y := by
  have e (a b : Int) : a+b+ -a=b := by rw [comm a,asc,inverse,Int.add_zero]
  dsimp only [AdjacentSplice.Same,add,AdjacentSplice.plus,OrientedCut.neg]
  rw [distributeLeft _ _ x.d, slide x.v,timesComm y.d x.d,timesComm (-x.v),timesNeg,
    timesComm (x.d*y.d) x.v,e,slide y.v,slide y.v,slide x.d,slide x.d,timesComm y.d x.d]

theorem exact_increment (h : MovingSeam.Exact L R W)
    (cl : Cauchy L) (cr : Cauchy R) (cw : Cauchy W) :
    Supply (difference W L) ∧ Supply R ∧ Agree (difference W L) R := by
  have sl : Supply L := fun i => let ⟨x,_,a,_,_⟩ := h i; ⟨x,a⟩
  have sw : Supply W := fun i => let ⟨_,_,_,_,b⟩ := h i; ⟨_,b⟩
  have sr : Supply R := fun i => let ⟨_,y,_,c,_⟩ := h i; ⟨y,c⟩
  have sd := supply sw sl
  have cd : Cauchy (difference W L) := below cw cl
  refine ⟨sd,sr,(same_iff sd sr cd cr).mpr (JoinAudit.exact_enough sd sr cd cr ?_)⟩
  intro i
  obtain ⟨x,y,a,b,c⟩ := h i
  exact ⟨add (add x y) (neg x),y,late.mpr ⟨_,_,c,a,rfl⟩,b,cancel x y⟩

variable {D : Value → Prop} {G : Value → Value → Prop} {M : Int} {O A B : Family}

theorem increment (r : Regular D G M) (hm : 0<M)
    (so : Available D O) (sa : Available D A) (sb : Available D B)
    (co : Cauchy O) (ca : Cauchy A) (cb : Cauchy B) (oa : Below O A) (ab : Below A B) :
    Agree (difference (name D G O B) (name D G O A)) (name D G A B) := by
  obtain ⟨L,R,W,h,l,t,w,i,j,k⟩ := MovingSeam.transfer r hm so sa sb co ca cb oa ab
  obtain ⟨sd,sr,g⟩ := exact_increment h l t w
  exact NamedGraph.trans sr (NamedGraph.trans sd (congr k i) g) ⟨j.2,j.1⟩

theorem cuts (r : Regular D G M) (hm : 0<M)
    (so : Available D O) (sa : Available D A) (sb : Available D B)
    (co : Cauchy O) (ca : Cauchy A) (cb : Cauchy B) (oa : Below O A) (ab : Below A B)
    (p : Value) :
    (Lower (difference (name D G O B) (name D G O A)) p ↔ Lower (name D G A B) p) ∧
    (Upper (difference (name D G O B) (name D G O A)) p ↔ Upper (name D G A B) p) :=
  FixedSorted.both (supply (SortedMovingCut.supply r so sb) (SortedMovingCut.supply r so sa))
    (SortedMovingCut.supply r sa sb) (increment r hm so sa sb co ca cb oa ab) p

#print axioms cuts
#print axioms late
#print axioms supply
#print axioms below
#print axioms congr
#print axioms exact_increment
#print axioms increment
end PrimitiveIncrement
