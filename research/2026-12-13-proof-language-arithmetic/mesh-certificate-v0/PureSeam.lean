import MovingSeam
set_option autoImplicit false
namespace PureSeam
open ModulusZone RelationalTail WindowSlope SignedOrderCore PairArithmetic WindowAddition
open MovingSeam (Exact PlusCuts)
open EndpointMotion (add)
open NamedGraph (Agree)
open MovingWindow (Regular)
open OrderedNames (Available)
open SortedMovingCut (name)
variable {x y z p : Value} {k : Int}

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
  
private theorem monotone (x : Value) (h : le y z) : le (add x y) (add x z) := by
  dsimp only [le,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix x.v y.d,mix x.v z.d,timesComm z.d y.d,
    timesComm x.d z.d,timesComm x.d y.d,mix y.v x.d z.d,mix z.v x.d y.d]
  exact orderJoin (refl _) (rightScale (mulPos x.pos x.pos) h)

private theorem raise (hk : 0<k) (d : Sep k p x) (h : le x y) : Sep (2*k) p y :=
  (split d y).resolve_right (fun w => noLt h (RelationalTail.pos (mulPos (positive 1) hk) w))

private theorem reduce (hk : 0<k) (d : Sep k x p) (h : le y x) : Sep (2*k) y p :=
  (split d y).resolve_left (fun w => noLt h (RelationalTail.pos (mulPos (positive 1) hk) w))


private theorem cancel (a b : Int) : a+b-a=b := by
  rw [comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]

private theorem norm (x y : Value) :
    (add x y).v*x.d-x.v*(add x y).d=(x.d*x.d)*y.v := by
  dsimp only [add,AdjacentSplice.plus]
  rw [distributeLeft,slide,timesComm y.d x.d,cancel,slide,timesComm]


private theorem one (x : Int) : x*1=x := by
  have e := next 0 x
  change 1*x=0*x+x at e
  rw [zeroTimes,comm 0,Int.add_zero] at e
  rw [timesComm];exact e


private theorem double (hk : 0<k) : 0<2*k := mulPos (positive 1) hk
private theorem bigger (hk : 0<k) : k<2*k := by
  have e := ltScale hk (show (1:Int)<2 from refl _)
  rw [one,timesComm k 2] at e
  exact e

private theorem roomL (x : Value) (hk : 0<k) :
    ∃ q, Sep (2*k) q x ∧ ¬Sep k q x := by
  let u : Value := ⟨-1,2*k,double hk⟩
  refine ⟨add x u,?_⟩
  have e : x.v*(add x u).d-(add x u).v*x.d=x.d*x.d := by
    rw [←diff (x.v*(add x u).d),norm]
    change -((x.d*x.d)*(-1))=_
    rw [timesNeg,one,Int.neg_neg]
  unfold RelationalTail.Sep
  rw [e,timesComm (add x u).d x.d]
  change x.d*(x.d*(2*k))≤(2*k)*(x.d*x.d) ∧ ¬x.d*(x.d*(2*k))≤k*(x.d*x.d)
  rw [←slide,timesComm (2*k) (x.d*x.d),timesComm k (x.d*x.d)]
  exact ⟨refl _,fun h => noLt h (ltScale (mulPos x.pos x.pos) (bigger hk))⟩

private theorem roomU (x : Value) (hk : 0<k) :
    ∃ q, Sep (2*k) x q ∧ ¬Sep k x q := by
  let u : Value := ⟨1,2*k,double hk⟩
  refine ⟨add x u,?_⟩
  have e : (add x u).v*x.d-x.v*(add x u).d=x.d*x.d := by
    rw [norm]
    exact one _
  unfold RelationalTail.Sep
  rw [e]
  change x.d*(x.d*(2*k))≤(2*k)*(x.d*x.d) ∧ ¬x.d*(x.d*(2*k))≤k*(x.d*x.d)
  rw [←slide,timesComm (2*k) (x.d*x.d),timesComm k (x.d*x.d)]
  exact ⟨refl _,fun h => noLt h (ltScale (mulPos x.pos x.pos) (bigger hk))⟩

private theorem shiftOther (x y z : Value) (k : Int) :
    Sep k (add z x) (add z y) ↔ Sep k x y := by
  rw [sym z x,sym z y]
  exact shiftSep _ _ _ _

private theorem enlarge (hk : 0<k) (h : Sep k x y) : Sep (2*k) x y :=
  tri h (rightScale ((gap _ _).mp (RelationalTail.pos hk h)) (weak (bigger hk)))

#print axioms roomL
#print axioms roomU

variable {L R W : Family}

theorem left_cut (h : Exact L R W) (l : Cauchy L) (r : Cauchy R) (p : Value)
    (e : Lower W p) : ∃ q s, Lower L q ∧ Lower R s ∧ lt p (add q s) := by
  obtain ⟨k,hk,n,t⟩ := e
  have big := double (double (double (double hk)))
  obtain ⟨i,f⟩ := l _ big
  obtain ⟨j,g⟩ := r _ big
  obtain ⟨x,y,a,b,c⟩ := h (n+(i+j))
  have u := lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) a
  have v := lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)) b
  obtain ⟨q,eq,nq⟩ := roomL x (double (double hk))
  obtain ⟨s,es,ns⟩ := roomL y (double (double hk))
  refine ⟨q,s,⟨_,big,i,fun w z => (RelationalTail.split eq w).resolve_right (f _ _ u z)⟩,
    ⟨_,big,j,fun w z => (RelationalTail.split es w).resolve_right (g _ _ v z)⟩,?_⟩
  have d := t _ (lower_cutoff (Nat.le_add_right _ _) c)
  have m := (RelationalTail.split d (add q y)).resolve_right (fun bad =>
    nq (enlarge (double hk) ((shiftSep q x y _).mp bad)))
  exact RelationalTail.pos (double (double hk))
    ((RelationalTail.split m (add q s)).resolve_right (fun bad => ns ((shiftOther s y q _).mp bad)))

theorem right_cut (h : Exact L R W) (l : Cauchy L) (r : Cauchy R) (p : Value)
    (e : Upper W p) : ∃ q s, Upper L q ∧ Upper R s ∧ lt (add q s) p := by
  obtain ⟨k,hk,n,t⟩ := e
  have big := double (double (double (double hk)))
  obtain ⟨i,f⟩ := l _ big
  obtain ⟨j,g⟩ := r _ big
  obtain ⟨x,y,a,b,c⟩ := h (n+(i+j))
  have u := lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) a
  have v := lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)) b
  obtain ⟨q,eq,nq⟩ := roomU x (double (double hk))
  obtain ⟨s,es,ns⟩ := roomU y (double (double hk))
  refine ⟨q,s,⟨_,big,i,fun w z => (RelationalTail.split eq w).resolve_left (f _ _ z u)⟩,
    ⟨_,big,j,fun w z => (RelationalTail.split es w).resolve_left (g _ _ z v)⟩,?_⟩
  have d := t _ (lower_cutoff (Nat.le_add_right _ _) c)
  have m := (RelationalTail.split d (add q y)).resolve_left (fun bad =>
    nq (enlarge (double hk) ((shiftSep x q y _).mp bad)))
  exact RelationalTail.pos (double (double hk))
    ((RelationalTail.split m (add q s)).resolve_left (fun bad => ns ((shiftOther y s q _).mp bad)))

theorem exact_cuts (h : Exact L R W)
    (l : Cauchy L) (r : Cauchy R) (w : Cauchy W) :
    Supply L ∧ Supply R ∧ Supply W ∧ PlusCuts L R W := by
  have sl : Supply L := fun n => let ⟨x,_,u,_,_⟩ := h n; ⟨x,u⟩
  have sr : Supply R := fun n => let ⟨_,y,_,v,_⟩ := h n; ⟨y,v⟩
  have sw : Supply W := fun n => let ⟨_,_,_,_,t⟩ := h n; ⟨_,t⟩
  refine ⟨sl,sr,sw,fun p => ⟨⟨left_cut h l r p,?_⟩,⟨right_cut h l r p,?_⟩⟩⟩
  · rintro ⟨q,s,⟨k,hk,i,f⟩,⟨j,hj,m,g⟩,t⟩
    have big := double (double (double hk))
    obtain ⟨n,o⟩ := w _ big
    obtain ⟨x,y,a,b,c⟩ := h (n+(i+m))
    have u := lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) a
    have v := lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)) b
    have d := (shiftSep q x s k).mpr (f _ u)
    have e := monotone x (weak (RelationalTail.pos hj (g _ v)))
    have k' := reduce (double hk) (raise hk d e) (weak t)
    exact ⟨_,big,n,fun _ z => (RelationalTail.split k' _).resolve_right
      (o _ _ (lower_cutoff (Nat.le_add_right _ _) c) z)⟩
  · rintro ⟨q,s,⟨k,hk,i,f⟩,⟨j,hj,m,g⟩,t⟩
    have big := double (double (double hk))
    obtain ⟨n,o⟩ := w _ big
    obtain ⟨x,y,a,b,c⟩ := h (n+(i+m))
    have u := lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) a
    have v := lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)) b
    have d := (shiftSep x q s k).mpr (f _ u)
    have e := monotone x (weak (RelationalTail.pos hj (g _ v)))
    have k' := raise (double hk) (reduce hk d e) (weak t)
    exact ⟨_,big,n,fun _ z => (RelationalTail.split k' _).resolve_left
      (o _ _ z (lower_cutoff (Nat.le_add_right _ _) c))⟩

#print axioms exact_cuts

variable {D : Value → Prop} {G : Value → Value → Prop} {M : Int}
variable {A B C : Family}
theorem additive (r : Regular D G M) (hm : 0<M)
    (s : Available D A) (t : Available D B) (v : Available D C)
    (ca : Cauchy A) (cb : Cauchy B) (cc : Cauchy C) (ab : Below A B) (bc : Below B C) :
    PlusCuts (name D G A B) (name D G B C) (name D G A C) := by
  obtain ⟨L,R,W,h,l,a',w,i,j,k⟩ := MovingSeam.transfer r hm s t v ca cb cc ab bc
  obtain ⟨sl,sr,sw,z⟩ := exact_cuts h l a' w
  have u := FixedSorted.both (SortedMovingCut.supply r s t) sl i
  have m := FixedSorted.both (SortedMovingCut.supply r t v) sr j
  have f := FixedSorted.both (SortedMovingCut.supply r s v) sw k
  intro p
  constructor
  · apply ((f p).1.trans (z p).1).trans
    constructor
    · rintro ⟨q,b',y,d,g⟩
      exact ⟨q,b',(u q).1.mpr y,(m b').1.mpr d,g⟩
    · rintro ⟨q,b',y,d,g⟩
      exact ⟨q,b',(u q).1.mp y,(m b').1.mp d,g⟩
  · apply ((f p).2.trans (z p).2).trans
    constructor
    · rintro ⟨q,b',y,d,g⟩
      exact ⟨q,b',(u q).2.mpr y,(m b').2.mpr d,g⟩
    · rintro ⟨q,b',y,d,g⟩
      exact ⟨q,b',(u q).2.mp y,(m b').2.mp d,g⟩

#print axioms additive
end PureSeam
