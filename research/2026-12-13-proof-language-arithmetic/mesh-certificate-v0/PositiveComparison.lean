import PointBracket
import RateMotion
set_option autoImplicit false
namespace PositiveComparison
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Below Lower Upper Late lower_cutoff Sep)
open SignedOrderCore PairArithmetic
open AnchoredMean (Up)
open WindowSlope (area le)
open CutAudit (lt Core)
open NamedGraph (constant Agree)
open PrimitiveIncrement (difference)
open WidthCancel (scaled)
open EndpointMotion (add)
open OrientedCut (neg)
open AdjacentSplice (Same delta)
open MovingWindow (atom)
variable {X Y A B F G : Family} {l u x y z : Value}

theorem closed (a : Cauchy A) (b : Cauchy B) (h : ¬Up B A) : Below A B := by
  intro k hk
  have j := mulPos (positive 1) hk
  have q := mulPos (positive 1) j
  obtain ⟨i,s⟩ := a _ j
  obtain ⟨n,t⟩ := b _ q
  refine ⟨i+n,?_⟩
  intro x y hx hy e
  apply h
  refine ⟨_,q,i+n,?_⟩
  intro w z hw hz
  have m := (RelationalTail.split e z).resolve_right
    (s _ _ (lower_cutoff (Nat.le_add_right _ _) hx) (lower_cutoff (Nat.le_add_right _ _) hz))
  exact (RelationalTail.split m w).resolve_left
    (t _ _ (lower_cutoff (Nat.le_add_left _ _) hw) (lower_cutoff (Nat.le_add_left _ _) hy))

private theorem atomBound (z : Value) :
    ∃ M, (0:Int)<M ∧ le (atom (-M)) z ∧ le z (atom M) := by
  have h : ∃ M, (0:Int)<M ∧ -M≤z.v ∧ z.v≤M := by
    by_cases n : 0<z.v
    · have e := negOrder (weak n)
      rw [Int.neg_zero] at e
      exact ⟨_,n,tri e (weak n),refl _⟩
    by_cases d : 0< -z.v
    · exact ⟨_,d,by rw [Int.neg_neg];exact refl _,tri (order n) (weak d)⟩
    have u := negOrder (order d)
    rw [Int.neg_zero,Int.neg_neg] at u
    exact ⟨1,positive 0,tri (show (-1:Int)≤0 by decide) u,tri (order n) (weak (positive 0))⟩
  obtain ⟨M,p,s,t⟩ := h
  have e := scale p (show 1≤z.d from z.pos)
  rw [timesComm _ 1,Int.one_mul] at e
  have r := negOrder e
  rw [timesComm M z.d,←timesNeg,timesComm] at r
  refine ⟨M,p,?_⟩
  dsimp only [le,atom]
  rw [timesComm z.v 1,Int.one_mul]
  exact ⟨tri r s,tri t e⟩

theorem change (x : Agree X A) (y : Agree Y B) (z : Value) :
    Below (scaled X Y (constant z)) (scaled A B (constant z)) := by
  obtain ⟨M,h,l⟩ := atomBound z
  intro k hk
  have j := mulPos (positive 1) hk
  have q := mulPos j h
  obtain ⟨i,s⟩ := x.1 _ q
  obtain ⟨n,t⟩ := x.2 _ q
  obtain ⟨o,r⟩ := y.1 _ q
  obtain ⟨m,d⟩ := y.2 _ q
  refine ⟨i+n+(o+m),?_⟩
  rintro _ _ ⟨p,hp,a,b,v,ha,hb,⟨_,_,h1⟩,rfl⟩ ⟨w,hw,c,e,vv,zc,ze,⟨_,_,h2⟩,rfl⟩ bad
  change v=z at h1
  change vv=z at h2
  subst v vv
  have l₁ := Nat.le_trans (Nat.le_add_right i n) (Nat.le_add_right (i+n) (o+m))
  have l₂ := Nat.le_trans (Nat.le_add_left n i) (Nat.le_add_right (i+n) (o+m))
  have r₁ := Nat.le_trans (Nat.le_add_right o m) (Nat.le_add_left (o+m) (i+n))
  have r₂ := Nat.le_trans (Nat.le_add_left m o) (Nat.le_add_left (o+m) (i+n))
  rcases RelationalTail.split bad (area c b z) with f|f
  · rcases RateMotion.right j l f with g | g
    · exact r _ _ (lower_cutoff (Nat.le_trans r₁ hp) hb) (lower_cutoff (Nat.le_trans r₁ hw) ze) g
    exact d _ _ (lower_cutoff (Nat.le_trans r₂ hw) ze) (lower_cutoff (Nat.le_trans r₂ hp) hb) g
  rcases RateMotion.left j l f with g | g
  · exact t _ _ (lower_cutoff (Nat.le_trans l₂ hw) zc) (lower_cutoff (Nat.le_trans l₂ hp) ha) g
  exact s _ _ (lower_cutoff (Nat.le_trans l₁ hp) ha) (lower_cutoff (Nat.le_trans l₁ hw) zc) g

#print axioms closed
#print axioms atomBound
#print axioms change

/-- Arbitrarily late positive-width finite quotients. Neither width nor
    primitive increments share a required denominator or clock. -/
def Hits (X F Y G : Family) (l u : Value) := ∀ n,
  ∃ x f y g z, Late X n x ∧ Late F n f ∧ Late Y n y ∧ Late G n g ∧
    lt x y ∧ Same (area x y z) (add g (neg f)) ∧ le l z ∧ le z u

private theorem move (xy : lt x y) {a b : Value} (e : le a b) :
    le (area x y a) (area x y b) := by
  have t := scale (show 0<delta y x from (gap _ _).mp xy)
    (scale (mulPos y.pos x.pos) e)
  dsimp only [le,area]
  simp only [slide,timesComm,switch] at t ⊢
  exact t

private theorem ltLe (a : lt x y) (b : le y z) : lt x z := by
  have e := ltScale z.pos a
  have d := scale x.pos b
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at e d ⊢
  exact tri e d

private theorem coincide (sy : Supply Y) (sg : Supply G) (sx : Supply X) (sf : Supply F) (c : Cauchy X)
    (d : Cauchy F) (xy : Agree X Y) (fg : Agree F G) (l : Value) :
    ¬Up (difference G F) (scaled X Y (constant l)) ∧
    ¬Up (scaled X Y (constant l)) (difference G F) := by
  have q : Supply (scaled X Y (constant l)) := by
    exact fun n => let ⟨x,hx⟩ := sx n; let ⟨y,hy⟩ := sy n
                   ⟨area x y l,n,Nat.le_refl _,x,y,l,hx,hy,⟨n,Nat.le_refl _,rfl⟩,rfl⟩
  have r := PrimitiveIncrement.supply sg sf
  have h := change (show Agree X X from ⟨c,c⟩) xy l
  have j := change (show Agree X X from ⟨c,c⟩) (show Agree Y X from ⟨xy.2,xy.1⟩) l
  have a := PrimitiveIncrement.below fg.1 d
  have b := PrimitiveIncrement.below fg.2 d
  have absurd {A B C D : Family} (st : Up A B) (p : Supply A) (t : Supply B)
      (m : Below C A) (v : Below B D) :
      Up C D := by
    have weak' {R S : Family} (e : Up R S) : Below R S := by
      obtain ⟨k,kp,n,g⟩ := e
      intro i ip
      exact ⟨n,fun x y w z bad => noLt (weak (RelationalTail.pos kp (g x y w z)))
        (RelationalTail.pos ip bad)⟩
    have e := AnchoredMean.through p m (weak' st) (.inr st)
    exact AnchoredMean.through t (weak' e) v (.inl e)
  have nomove (n : Nat) : ∃ f t, Late (difference F F) n f ∧
      Late (scaled X X (constant l)) n t ∧ Same f t := by
    obtain ⟨x,hx⟩ := sx n
    obtain ⟨f,hf⟩ := sf n
    refine ⟨_,area x x l,PrimitiveIncrement.late.mpr ⟨f,f,hf,hf,rfl⟩,
      ⟨n,Nat.le_refl _,x,x,l,hx,hx,⟨n,Nat.le_refl _,rfl⟩,rfl⟩,?_⟩
    dsimp only [Same,add,AdjacentSplice.plus,OrientedCut.neg,area,delta]
    rw [diag,zeroTimes,zeroTimes,timesComm (-f.v),timesNeg,timesComm f.d f.v,inverse,zeroTimes]
  constructor
  · intro st
    obtain ⟨k,kp,n,g⟩ := absurd st r q a j
    obtain ⟨f,t,p,s,e⟩ := nomove n
    have z := RelationalTail.pos kp (g _ _ p s)
    unfold Same at e
    rw [e] at z
    exact noLt (refl _) z
  intro st
  obtain ⟨k,kp,n,g⟩ := absurd st q r h b
  obtain ⟨f,t,p,s,e⟩ := nomove n
  have z := RelationalTail.pos kp (g _ _ s p)
  unfold Same at e
  rw [e] at z
  exact noLt (refl _) z

theorem compare (sx : Supply X) (sy : Supply Y) (sf : Supply F) (sg : Supply G)
    (cx : Cauchy X) (cy : Cauchy Y) (cf : Cauchy F) (cg : Cauchy G)
    (xy : Below X Y) (eq : Agree X Y → Agree F G)
    (e : Up X Y → Hits X F Y G l u) :
    CenterTilt.Bracket False X F Y G l u := by
  have c (v : Value) : Cauchy (scaled X Y (constant v)) := change ⟨cx,cx⟩ ⟨cy,cy⟩ v
  have d : Cauchy (difference G F) := PrimitiveIncrement.below cg cf
  have witness (n : Nat) (s : Up X Y) : ∃ a b t,
      Late (scaled X Y (constant l)) n a ∧ Late (difference G F) n b ∧
      Late (scaled X Y (constant u)) n t ∧ le a b ∧ le b t := by
    obtain ⟨x,f,y,g,z,hx,hf,hy,hg,o,r,p,q⟩ := e s n
    have r1 : le (area x y z) (add g (neg f)) := by unfold le;rw [show _ = _ from r];exact refl _
    have r2 : le (add g (neg f)) (area x y z) := by unfold le;rw [show _ = _ from r];exact refl _
    refine ⟨area x y l,_,area x y u,
      ⟨n,Nat.le_refl _,x,y,l,hx,hy,⟨n,Nat.le_refl _,rfl⟩,rfl⟩,
      PrimitiveIncrement.late.mpr ⟨g,f,hg,hf,rfl⟩,
      ⟨n,Nat.le_refl _,x,y,u,hx,hy,⟨n,Nat.le_refl _,rfl⟩,rfl⟩,?_,?_⟩
    · exact order (fun bad => noLt r1 (ltLe bad (move o p)))
    exact order (fun bad => noLt (move o q) (ltLe bad r2))
  refine ⟨⟨closed (c l) d ?_,False.elim⟩,⟨closed d (c u) ?_,False.elim⟩⟩
  · intro st
    have a : Agree X Y := by
      refine ⟨xy,closed cy cx ?_⟩
      intro pos
      obtain ⟨k,hk,n,w⟩ := st
      obtain ⟨_,_,_,g,h,_,v,_⟩ := witness n pos
      exact noLt v (RelationalTail.pos hk (w _ _ h g))
    exact (coincide sy sg sx sf cx cf a (eq a) l).1 st
  intro st
  have a : Agree X Y := by
    refine ⟨xy,closed cy cx ?_⟩
    intro pos
    obtain ⟨k,hk,n,w⟩ := st
    obtain ⟨_,_,_,_,h,g,_,v⟩ := witness n pos
    exact noLt v (RelationalTail.pos hk (w _ _ g h))
  exact (coincide sy sg sx sf cx cf a (eq a) u).2 st

#print axioms coincide
#print axioms compare
end PositiveComparison
