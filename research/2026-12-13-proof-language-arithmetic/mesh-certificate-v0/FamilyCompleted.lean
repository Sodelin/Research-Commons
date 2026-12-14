import FamilyContinuous
set_option autoImplicit false
namespace FamilyFTC
open ModulusZone (Value)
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

open CutHost (Point)
open RealGrid (guess)
open GridReadout (Tube)
open RealWindow (Span readings)
open MetricChart (Close)
open MovingWindow (atom)
variable {X Y T V : Point} {l r p q : Value}

open FreeSeam (Block)
open MixedMesh (base)
private theorem stageLe {i j : Nat} (h : i≤j) : stage i ≤ stage j := by
  have r : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  have g : Int.ofNat i ≤ Int.ofNat j := by
    change Int.NonNeg (Int.ofNat j-Int.ofNat i)
    rw [←r,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
    exact Int.NonNeg.mk _
  exact orderJoin g (refl _)



def changeAt (a b : Value) (P : Value → Family) (X Y : Point) :=
  difference (extension a b P Y) (extension a b P X)

-- Simultaneous domain approximations do not require equal depths of
-- the two endpoint evaluations. Any requested later depth can be imposed.
theorem at_edges (ab : lt a b) (s : Total P a b) (d : Dense G a b) (c : Secants P G a b)
    (ax : le a x) (xy : lt x y) (yb : le y b)
    (l : Late (guess X) n x) (u : Late (guess Y) n y) (j : Nat) :
    ∃ v, Late (difference (P y) (P x)) j v ∧ Late (changeAt a b P X Y) n v := by
  have xb := trans (weak xy) yb
  have ay := trans ax (weak xy)
  obtain ⟨i,h⟩ := eligible ab s d c ax xb n
  obtain ⟨r,g⟩ := eligible ab s d c ay yb n
  obtain ⟨v,p⟩ := s _ ax xb (j+i)
  obtain ⟨w,q⟩ := s _ ay yb (j+r)
  exact ⟨_,PrimitiveIncrement.late.mpr ⟨w,v,lower_cutoff (Nat.le_add_right _ _) q,
    lower_cutoff (Nat.le_add_right _ _) p,rfl⟩,
    PrimitiveIncrement.late.mpr ⟨w,v,⟨n,Nat.le_refl _,y,u,ay,yb,g _ (lower_cutoff (Nat.le_add_left _ _) q)⟩,
      ⟨n,Nat.le_refl _,x,l,ax,xb,h _ (lower_cutoff (Nat.le_add_left _ _) p)⟩,rfl⟩⟩

theorem available (ab : lt a b) (s : Total P a b) (d : Dense G a b) (c : Secants P G a b)
    (e : Span a b X Y) : Supply (changeAt a b P X Y) ∧ Cauchy (changeAt a b P X Y) := by
  refine ⟨?_,PrimitiveIncrement.below (stable_extension ab s d c Y) (stable_extension ab s d c X)⟩
  intro n
  obtain ⟨x,y,_,_,ax,xy,yb,l,u,_,_⟩ := RealWindow.edges d e n
  obtain ⟨v,_,h⟩ := at_edges ab s d c ax xy yb l u n
  exact ⟨v,h⟩

private theorem combine (h : Near (2*k) x y) (g : Near (2*k) y z) : Near k x z :=
  ⟨fun bad => (RelationalTail.split bad y).elim h.1 g.1,
   fun bad => (RelationalTail.split bad y).elim g.2 h.2⟩


theorem sample (ab : lt a b) (s : Total P a b) (d : Dense G a b) (c : Secants P G a b)
    (e : Span a b X Y) : JoinAudit.OftenClose (readings G a b X Y) (changeAt a b P X Y) := by
  obtain ⟨sup,cut,_⟩ := recover ab s d c (refl _) ab (refl _)
  have c' := OrdinarySqueeze.near_cauchy sup (MixedCriterion.law cut)
  intro n k hk
  have h : 0<2*k := mulPos (positive 1) hk
  have g : 0<2*(2*k) := mulPos (positive 1) h
  obtain ⟨m,o⟩ := c' _ g
  obtain ⟨i,f⟩ := uniform ab s d c g
  obtain ⟨a',eq⟩ := oneRep h
  let j := (n+m)+(i+a')
  have nj : n ≤ j := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have mj : m ≤ j := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have ij : i ≤ j := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have aj : a' ≤ j := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)
  have kj : 2*k ≤ stage j := eq.symm ▸ stageLe aj
  obtain ⟨S,t⟩ := RealWindow.every d e j
  obtain ⟨w,p,u⟩ := GridReadout.possible t (positive j)
  obtain ⟨r,R⟩ := RealGrid.synchronize t (positive j) p
  obtain ⟨x,y,_,_,ax,xy,yb,l,r',_,_⟩ := RealWindow.edges d e (n+r)
  obtain ⟨v,hv,block⟩ := R x y (lower_cutoff (Nat.le_add_left _ _) l)
    (lower_cutoff (Nat.le_add_left _ _) r')
  have e1 := RationalProgram.clip h kj (u v hv)
  have d' := FreeReflection.interior (G:=G) d ax xy yb (fun _ _ _ _ t => t)
  obtain ⟨z,sz⟩ := OrdinaryTag.make xy d' (stage j)
  obtain ⟨r'',near⟩ := f _ _ _ ax yb ⟨j,ij,sz⟩
  obtain ⟨B,late,eB⟩ := at_edges ab s d c ax xy yb (lower_cutoff (Nat.le_add_right _ _) l)
    (lower_cutoff (Nat.le_add_right _ _) r') r''
  have e3 := near _ late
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
  exact ⟨w,B,⟨j,nj,S,t,p,u⟩,eB,combine e1 (combine e2 e3)⟩

theorem completed (ab : lt a b) (s : Total P a b) (d : Dense G a b) (c : Secants P G a b)
    (e : Span a b X Y) :
    Supply (readings G a b X Y) ∧ IsCut (readings G a b X Y) ∧
    Supply (changeAt a b P X Y) ∧ IsCut (changeAt a b P X Y) ∧
    ∀ p, (Lower (readings G a b X Y) p ↔ Lower (changeAt a b P X Y) p) ∧
         (Upper (readings G a b X Y) p ↔ Upper (changeAt a b P X Y) p) := by
  obtain ⟨sp,cu,_⟩ := recover ab s d c (refl _) ab (refl _)
  obtain ⟨t,v⟩ := RealWindow.restriction sp cu e
  obtain ⟨u,g⟩ := available ab s d c e
  have q := MixedCriterion.law v
  have h := (JoinAudit.close_iff t u q g).mp (sample ab s d c e)
  exact ⟨t,v,u,CleanCut.cut u g,FixedSorted.both t u ((RelationalTail.same_iff t u q g).mpr h)⟩

#print axioms at_edges
#print axioms available
#print axioms sample
#print axioms completed
end FamilyFTC
