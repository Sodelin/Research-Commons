import OrdinaryThinEdits
import FootprintIdeal
set_option autoImplicit false
namespace OrdinaryCleanReference
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open WindowSlope (le area)
open CutAudit (lt)
open AdjacentSplice (Same delta same_trans)
open EndpointMotion (add)
open MovingWindow (atom)
open OrdinaryTag (Sum)
open RelationalTail (Sep)
open OrdinaryFootprint (Foot Vanishes)
open SignedOrderCore PairArithmetic
open Spike.Stack (transV)
variable {E : Value → Prop} {G : Graph} {a b x y : Value}

def clean (G : Graph) (E : Value → Prop) : Graph := fun t v=>G t v ∧ ¬E t

private theorem skip_all {k : Int} {w : Value} (m : Sum G k x y w) :
    ∃ p,Foot E k x y p ∧ Same p (atom 0) := by
  induction m with
  | leaf p q r s _ =>
    refine ⟨_,.skip p q r s,?_⟩
    change delta _ _ * 0 * 1=0*_
    rw [Int.mul_zero,zeroTimes,zeroTimes]
  | join _ _ p q =>
    obtain ⟨u,x,h⟩ := p
    obtain ⟨v,y,g⟩ := q
    exact ⟨_,.join x y,same_trans (GaugeReplay.carryAdd h g) rfl⟩

private theorem scan {k : Int} {w : Value} (dec : ∀ t v,G t v → Decidable (E t)) (m : Sum G k x y w) :
    (∃ t v,le x t ∧ le t y ∧ clean G E t v) ∨
    (∃ p,Foot E k x y p ∧ Same p (area x y (atom 1))) := by
  induction m with
  | @leaf l r t v xy f lt' tr g =>
    cases dec t v g with
    | isFalse e => exact .inl ⟨t,v,lt',tr,g,e⟩
    | isTrue e => exact .inr ⟨_,.mark xy f lt' tr e,rfl⟩
  | join l r p q =>
    cases p with
    | inl h =>
      obtain ⟨t,v,a',b',g⟩ := h
      exact .inl ⟨t,v,a',transV b' (weak (OrdinaryTag.positive_span r)),g⟩
    | inr h =>
      cases q with
      | inl s =>
        obtain ⟨t,v,a',b',g⟩ := s
        exact .inl ⟨t,v,transV (weak (OrdinaryTag.positive_span l)) a',b',g⟩
      | inr s =>
        obtain ⟨u,i,e⟩ := h
        obtain ⟨v,j,f⟩ := s
        exact .inr ⟨_,.join i j,same_trans (GaugeReplay.carryAdd e f) (GaugeLedger.telescope _ _ _ _)⟩

private theorem clip {a b x y : Value} (d : Dense G a b) (l : le a x) (m : lt x y) (r : le y b) :
    Dense G x y :=
  FreeReflection.interior d l m r (fun _ _ _ _ h=>h)

theorem clean_cell (d : Dense G a b) (dec : ∀ t v,G t v → Decidable (E t))
    (small : Vanishes E a b) (ax : lt a x) (xy : lt x y) (yb : lt y b) :
    ∃ t v,le x t ∧ le t y ∧ clean G E t v := by
  let w := area x y (atom 1)
  have pw : 0<w.v := by
    change 0<delta y x*1
    rw [timesComm,Int.one_mul]
    exact (gap _ _).mp xy
  have sep : Sep w.d (atom 0) w := by
    change (1:Int)*w.d≤w.d*(w.v*1-0*w.d)
    rw [Int.one_mul,timesComm w.v 1,Int.one_mul,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero]
    have z := scale w.pos (show (1:Int)≤w.v from pw)
    rw [timesComm w.d 1,Int.one_mul] at z
    exact z
  obtain ⟨n,h⟩ := small w.d w.pos
  obtain ⟨_,left⟩ := OrdinaryTag.make ax (clip d (refl _) ax (transV (weak xy) (weak yb))) (MixedMesh.stage n)
  obtain ⟨_,middle⟩ := OrdinaryTag.make xy (clip d (weak ax) xy (weak yb)) (MixedMesh.stage n)
  obtain ⟨_,right⟩ := OrdinaryTag.make yb (clip d (transV (weak ax) (weak xy)) yb (refl _)) (MixedMesh.stage n)
  cases scan dec middle with
  | inl s => exact s
  | inr s =>
    obtain ⟨l,p,e⟩ := skip_all (E:=E) left
    obtain ⟨m,q,f⟩ := s
    obtain ⟨r,s,g⟩ := skip_all (E:=E) right
    have t := GaugeReplay.carryAdd (GaugeReplay.carryAdd e f) g
    have z : add (add (atom 0) w) (atom 0)=w := by
      rw [Spike.Stack.ze,Spike.Stack.symV w,Spike.Stack.ze]
    have z' : Same (add (add (atom 0) w) (atom 0)) w := by rw [z];rfl
    exact False.elim (h n (Nat.le_refl _) _ (.join (.join p q) s)
      (GaugeReplay.carrySep rfl (same_trans t z').symm sep))

private theorem tl {x y z : Value} (p : le x y) (q : lt y z) : lt x z := by
  have u := scale z.pos p
  have v := ltScale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at u v ⊢
  exact weakStrict u v

private theorem tt {x y z : Value} (p : lt x y) (q : le y z) : lt x z := by
  have u := ltScale z.pos p
  have v := scale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at u v ⊢
  exact tri u v

private theorem middle {x y : Value} (p : lt x y) : ∃ t,lt x t ∧ lt t y := by
  obtain ⟨t,l,r⟩ := CutHost.dense (CutHost.embed.mpr p)
  exact ⟨t,CutHost.embed.mp l,CutHost.embed.mp r⟩

theorem dense_clean (ab : lt a b) (d : Dense G a b) (dec : ∀ t v,G t v → Decidable (E t))
    (small : Vanishes E a b) : Dense (clean G E) a b := by
  intro t p q at' tb pt tq
  obtain ⟨u,au,pu,c⟩ : ∃ u,le a u ∧ le p u ∧ (u=a ∨ u=p) := by
    by_cases h : a.v*p.d<p.v*a.d
    · exact ⟨p,weak h,refl _, .inr rfl⟩
    exact ⟨a,refl _,order h,.inl rfl⟩
  obtain ⟨v,vb,vq,e⟩ := BoundedSeam.smaller b q
  have uv : lt u v := by
    rcases c with rfl|rfl <;> rcases e with rfl|rfl
    · exact ab
    · exact tl at' tq
    · exact tt pt tb
    exact tl (weak pt) tq
  obtain ⟨x,l,h⟩ := middle uv
  obtain ⟨y,m,r⟩ := middle h
  have ax := tl au l
  have yb := tt r vb
  obtain ⟨z,w,xz,zy,f⟩ := clean_cell d dec small ax m yb
  exact ⟨z,w,transV (weak ax) xz,transV zy (weak yb),
    tt (tl pu l) xz,tl zy (tt r vq),f⟩

#print axioms dense_clean
#print axioms clean_cell
end OrdinaryCleanReference

