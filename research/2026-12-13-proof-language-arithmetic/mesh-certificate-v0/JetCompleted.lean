import JetReverse
import RealWindow
import PrimitiveIncrement
import JoinAudit
set_option autoImplicit false
namespace JetFTC
open ReverseResidual1943
open ModulusZone (Value)
open RationalProgram (Form Safe eval verify sound Tree)
open PoleFixture (In)
open AdjacentSplice (Same delta)
open WindowSlope (le area)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open PrimitiveChord (Error merge)
open GaugeLedger (unit)
open RelationalTail (Late Sep Supply Cauchy)
open OrdinaryTag (Sum ordinary)
open MovingWindow (Near)
variable {a b x y z u v t : Value} {f : Form} {tree : Tree} {k j : Int}

open CutHost (Point)
open RealWindow (Span readings)
open RealGrid (guess)
open RelationalTail (Family lower_cutoff Lower Upper)
open MixedMesh (stage base)
open FreeSeam (Block)
open PrimitiveIncrement (difference)
open SignedOrderCore PairArithmetic
open CutShape (IsCut)
variable {X Y : Point} {n : Nat}

private theorem sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _

private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)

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


-- All independent late rational inputs inside the certified domain.
def extension (a b : Value) (f : Form) (X : Point) : Family :=
  fun n v => ∃ x, Late (guess X) n x ∧ In a b x ∧ v=eval f x

def changeAt (a b : Value) (f : Form) (X Y : Point) :=
  difference (extension a b f Y) (extension a b f X)

theorem continuous (h : Safe a b f) (X : Point) : Cauchy (extension a b f X) := by
  intro k hk
  obtain ⟨p,t⟩ := RationalProgram.modulus h hk
  obtain ⟨n,r⟩ := (RealGrid.ready X).2 _ p
  refine ⟨n,?_⟩
  rintro _ _ ⟨i,ni,x,hx,ax,rfl⟩ ⟨j,nj,y,hy,ay,rfl⟩
  have l := lower_cutoff ni hx
  have u := lower_cutoff nj hy
  exact (t _ _ ax ay ⟨r _ _ u l,r _ _ l u⟩).2

theorem at_edges (ax : le a x) (xy : lt x y) (yb : le y b)
    (l : Late (guess X) n x) (u : Late (guess Y) n y) (f : Form) :
    Late (changeAt a b f X Y) n (inc f x y) :=
  PrimitiveIncrement.late.mpr ⟨_,_,⟨n,Nat.le_refl _,y,u,⟨trans ax (weak xy),yb⟩,rfl⟩,
    ⟨n,Nat.le_refl _,x,l,⟨ax,trans (weak xy) yb⟩,rfl⟩,rfl⟩

theorem available (h : Safe a b f) (e : Span a b X Y) :
    Supply (changeAt a b f X Y) ∧ Cauchy (changeAt a b f X Y) := by
  refine ⟨?_,PrimitiveIncrement.below (continuous h Y) (continuous h X)⟩
  intro n
  obtain ⟨x,y,_,_,ax,xy,yb,l,u,_,_⟩ :=
    RealWindow.edges (dense h (refl _) (refl _)) e n
  exact ⟨_,at_edges ax xy yb l u f⟩

private theorem combine (h : Near (2*k) x y) (g : Near (2*k) y z) : Near k x z :=
  ⟨fun bad => (RelationalTail.split bad y).elim h.1 g.1,
   fun bad => (RelationalTail.split bad y).elim g.2 h.2⟩

theorem sample (cert : verify a b tree f=true) (ab : lt a b) (e : Span a b X Y) :
    JoinAudit.OftenClose (readings (derivative f) a b X Y) (changeAt a b f X Y) := by
  let G := derivative f
  have d := dense (sound cert) (x:=a) (y:=b) (refl _) (refl _)
  have c := cauchy cert ab (x:=a) (y:=b) (refl _) (refl _)
  have s := OrdinaryTag.supply.mpr ⟨ab,d⟩
  have c' := OrdinarySqueeze.near_cauchy s c
  intro n k hk
  have h : 0<2*k := mulPos (positive 1) hk
  have g : 0<2*(2*k) := mulPos (positive 1) h
  obtain ⟨m,o⟩ := c' _ g
  let j := n + m + (2*k).toNat + (cutoff a b f (2*(2*k))).toNat
  have nj : n ≤ j := by unfold j; omega
  have mj : m ≤ j := by unfold j; omega
  have kj : 2*k ≤ stage j := by change 2*k≤(j:Int)+1; unfold j; omega
  have cj : cutoff a b f (2*(2*k)) ≤ stage j := by change _≤(j:Int)+1; unfold j; omega
  obtain ⟨S,t⟩ := RealWindow.every d e j
  obtain ⟨w,p,u⟩ := GridReadout.possible t (positive j)
  obtain ⟨r,R⟩ := RealGrid.synchronize t (positive j) p
  obtain ⟨x,y,_,_,ax,xy,yb,l,r',_,_⟩ := RealWindow.edges d e (n+r)
  obtain ⟨v,hv,block⟩ := R x y (lower_cutoff (Nat.le_add_left _ _) l)
    (lower_cutoff (Nat.le_add_left _ _) r')
  have e1 := RationalProgram.clip h kj (u v hv)
  have d' := dense (sound cert) ax yb
  obtain ⟨z,sz⟩ := OrdinaryTag.make xy d' (stage j)
  have e3 := direct cert ab g cj ax yb sz
  have b' := OrdinaryTag.embed (positive j) sz ax yb
  obtain ⟨gl⟩ := StepMesh.supply ax (stage j)
  obtain ⟨gr⟩ := StepMesh.supply yb (stage j)
  obtain ⟨p',hp⟩ := MixedMesh.readable d (positive j) (refl _) (trans (weak xy) yb) gl
  obtain ⟨t',ht⟩ := MixedMesh.readable d (positive j) (trans ax (weak xy)) (refl _) gr
  have pad (v : Value) (h : Block G a b (stage j) x y v) :
      Late (base G a b) m (add (add v t') p') := by
    refine ⟨j,mj,?_⟩
    rw [sym _ p']
    exact FreeSeam.join ⟨gl,hp⟩ (FreeSeam.join h ⟨gr,ht⟩)
  have e2 : Near (2*(2*k)) v z :=
    ⟨fun bad => o _ _ (pad _ b') (pad _ block)
      ((shiftSep _ _ p' _).mpr ((shiftSep _ _ t' _).mpr bad)),
     fun bad => o _ _ (pad _ block) (pad _ b')
      ((shiftSep _ _ p' _).mpr ((shiftSep _ _ t' _).mpr bad))⟩
  exact ⟨w,inc f x y,⟨j,nj,S,t,p,u⟩,at_edges ax xy yb (lower_cutoff (Nat.le_add_right _ _) l)
    (lower_cutoff (Nat.le_add_right _ _) r') f,combine e1 (combine e2 e3)⟩

theorem completed (cert : verify a b tree f=true) (ab : lt a b) (e : Span a b X Y) :
    Supply (readings (derivative f) a b X Y) ∧ IsCut (readings (derivative f) a b X Y) ∧
    Supply (changeAt a b f X Y) ∧ IsCut (changeAt a b f X Y) ∧
    ∀ p, (Lower (readings (derivative f) a b X Y) p ↔ Lower (changeAt a b f X Y) p) ∧
         (Upper (readings (derivative f) a b X Y) p ↔ Upper (changeAt a b f X Y) p) := by
  obtain ⟨s,c,_⟩ := reverse cert ab (refl _) ab (refl _)
  obtain ⟨t,d⟩ := RealWindow.restriction s c e
  obtain ⟨u,g⟩ := available (sound cert) e
  have q := MixedCriterion.law d
  have h := (JoinAudit.close_iff t u q g).mp (sample cert ab e)
  exact ⟨t,d,u,CleanCut.cut u g,FixedSorted.both t u ((RelationalTail.same_iff t u q g).mpr h)⟩

#print axioms continuous
#print axioms at_edges
#print axioms available
#print axioms sample
#print axioms completed
end JetFTC
