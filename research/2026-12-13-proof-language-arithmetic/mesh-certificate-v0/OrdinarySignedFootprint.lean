import OrdinarySuperlevel
set_option autoImplicit false
namespace OrdinarySignedFootprint
open ModulusZone (Value)
open RationalDensity (Graph)
open CutAudit (lt)
open WindowSlope (le area)
open EndpointMotion (add)
open AdjacentSplice (Same delta same_trans)
open RelationalTail (Cauchy Late Sep)
open OrdinaryTag (Sum ordinary)
open MovingWindow (atom)
open OrientedCut (neg)
open SignedOrderCore PairArithmetic
variable {a b : Value} {G : Graph}

def reflected (G : Graph) : Graph := fun x v=>G x (neg v)
def low (G : Graph) (H : Value) (t : Value) := ∃ v,G t v ∧ le v (neg H)

private theorem negArea (x y v : Value) : neg (area x y v)=area x y (neg v) := by
  have ext {x y : Value} (v : x.v=y.v) (d : x.d=y.d) : x=y := by
    cases x;cases y;dsimp only at v d;cases v;cases d;rfl
  apply @ext (neg (area x y v)) (area x y (neg v)) _ rfl
  change -(delta y x*v.v)=delta y x*(-v.v)
  exact (timesNeg _ _).symm

private theorem negAdd (u v : Value) : neg (add u v)=add (neg u) (neg v) := by
  have ext {x y : Value} (v : x.v=y.v) (d : x.d=y.d) : x=y := by
    cases x;cases y;dsimp only at v d;cases v;cases d;rfl
  apply @ext (neg (add u v)) (add (neg u) (neg v)) _ rfl
  dsimp only [OrientedCut.neg,add,AdjacentSplice.plus]
  rw [flipSum,timesComm (-u.v),timesComm (-v.v),timesNeg,timesNeg,timesComm v.d u.v,timesComm u.d v.v]

theorem reflect_sum {k : Int} {x y v : Value} (h : Sum G k x y v) :
    Sum (reflected G) k x y (neg v) := by
  induction h with
  | leaf p q r s e =>
    rw [negArea]
    exact .leaf p q r s (by unfold reflected;rw [OrientedCut.involution];exact e)
  | join _ _ p q =>
    rw [negAdd]
    exact .join p q

theorem reflect_cauchy (c : Cauchy (ordinary G a b)) :
    Cauchy (ordinary (reflected G) a b) := by
  intro k hk
  obtain ⟨n,f⟩ := c k hk
  refine ⟨n,?_⟩
  rintro u v ⟨i,l,p⟩ ⟨j,m,q⟩ h
  have r {x y : Value} {k : Int} {v : Value} (s : Sum (reflected G) k x y v) :
      Sum G k x y (neg v) := by
    induction s with
    | leaf p q r s e => rw [negArea];exact .leaf p q r s e
    | join _ _ p q => rw [negAdd];exact .join p q
  exact f (neg v) (neg u) ⟨j,m,r q⟩ ⟨i,l,r p⟩ (OrientedCut.reflected.mpr h)

theorem low_high (H t : Value) :
    low G H t ↔ OrdinarySuperlevel.high (reflected G) H t := by
  constructor
  · rintro ⟨v,e,q⟩
    refine ⟨neg v,?_,?_⟩
    · unfold reflected
      rw [OrientedCut.involution]
      exact e
    have r := negOrder q
    change - ((neg H).v*v.d) ≤ -(v.v*(neg H).d) at r
    dsimp only [OrientedCut.neg] at r
    rw [timesComm (-H.v),timesNeg,Int.neg_neg,timesComm v.d H.v] at r
    change H.v*v.d≤(-v.v)*H.d
    rw [timesComm (-v.v),timesNeg,timesComm H.d v.v]
    exact r
  rintro ⟨v,e,q⟩
  refine ⟨neg v,e,?_⟩
  have r := negOrder q
  change -(v.v*H.d)≤ -(H.v*v.d) at r
  dsimp only [le,OrientedCut.neg]
  rw [timesComm (-v.v),timesNeg,timesComm H.d v.v,timesComm (-H.v),timesNeg,timesComm v.d H.v]
  exact r

theorem footprint_mono {E F : Value → Prop} (inc : ∀ t,E t → F t)
    (z : OrdinaryFootprint.Vanishes F a b) : OrdinaryFootprint.Vanishes E a b := by
  intro j hj
  obtain ⟨n,h⟩ := z j hj
  have f {k : Int} {x y v : Value} (p : OrdinaryFootprint.Foot E k x y v) :
      OrdinaryFootprint.Foot F k x y v := by
    induction p with
    | skip a b c d => exact .skip a b c d
    | mark a b c d e => exact .mark a b c d (inc _ e)
    | join _ _ a b => exact .join a b
  exact ⟨n,fun i l w p=>h i l w (f p)⟩

theorem low_vanishes (ab : lt a b) (z : ∀ x,G x (atom 0))
    (c : Cauchy (ordinary G a b)) (H : Value) (p : 0<H.v) :
    OrdinaryFootprint.Vanishes (low G H) a b := by
  apply footprint_mono (fun t=>(low_high H t).mp)
  exact OrdinarySuperlevel.superlevel_vanishes (G:=reflected G) ab (fun x=>z x) (reflect_cauchy c) H p

theorem both_tails (ab : lt a b) (z : ∀ x,G x (atom 0))
    (c : Cauchy (ordinary G a b)) (H : Value) (p : 0<H.v) :
    OrdinaryFootprint.Vanishes (OrdinarySuperlevel.high G H) a b ∧
      OrdinaryFootprint.Vanishes (low G H) a b :=
  ⟨OrdinarySuperlevel.superlevel_vanishes ab z c H p,low_vanishes ab z c H p⟩

#print axioms reflect_sum
#print axioms reflect_cauchy
#print axioms low_high
#print axioms footprint_mono
#print axioms low_vanishes
#print axioms both_tails
end OrdinarySignedFootprint

