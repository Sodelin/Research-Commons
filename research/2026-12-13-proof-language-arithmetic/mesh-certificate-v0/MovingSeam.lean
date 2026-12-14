import FixedSorted
set_option autoImplicit false
namespace MovingSeam
open ModulusZone RelationalTail WindowSlope SignedOrderCore PairArithmetic WindowAddition
open AdjacentSplice (Same Sat stable joined raw_join ends Adj)
open EndpointMotion (add)
open MovingWindow (Regular witness Near Good)
open OrderedNames (Available high low)

variable {D : Value → Prop} {G : Value → Value → Prop} {M : Int}
variable {A B C : Family} {n : Nat} {a b c : Value}

def anchored (D : Value → Prop) (G : Value → Value → Prop) (A B : Family) : Family :=
  MovingNames.pair (MovingNames.guard D (witness G)) A B

-- Recast WindowAddition.join_readings with the axiom-free addition constructor.
private theorem join {G : Value → Value → Prop} {a b c x y : Value} {n : Nat}
    (l : window G a b n x) (r : window G b c n y) :
    window G a c n (add x y) := by
  obtain ⟨p,pa,pb,P⟩ := l
  obtain ⟨q,qb,qc,Q⟩ := r
  have sym {u v : Value} (h : Same u v) : Same v u := h.symm
  have adj : Adj p q := AdjacentSplice.same_trans pb (sym qb)
  have e := ends adj
  have first : Same (left (joined adj)) (left p) := by
    change (joined adj).node 0 * p.stock = p.node 0 * (p.stock*q.stock)
    rw [e.1, SignedOrderCore.slide (p.node 0) q.stock p.stock, PairArithmetic.timesComm q.stock p.stock]
  have last : Same (right (joined adj)) (right q) := by
    change (joined adj).node (joined adj).last * q.stock =
      q.node q.last * (p.stock*q.stock)
    rw [e.2, ←SignedOrderCore.slide]
  exact ⟨joined adj, AdjacentSplice.same_trans first pa, AdjacentSplice.same_trans last qc,
    raw_join adj (fun _ _ h => AdjacentSplice.stable h) P Q⟩




private theorem step (h : le a b) (q : le b c) : le a c := by
  have v := scale c.pos h
  have s := scale a.pos q
  rw [switch c.d a.v,timesComm c.d b.d,switch a.v b.d,switch c.d b.v,timesComm c.d a.d,
    switch b.v a.d] at v
  rw [switch a.d c.v,timesComm a.d b.d,switch c.v b.d] at s
  exact unscale b.pos (tri v s)

-- One common late mesh cutoff for all three fixed rational windows.
theorem common (r : Regular D G M) (da : D a) (db : D b) (dc : D c)
    (ab : le a b) (bc : le b c) (n : Nat) :
    ∃ x y, witness G a b n x ∧ witness G b c n y ∧ witness G a c n (add x y) := by
  obtain ⟨sl,cl,_⟩ := r a b da db ab
  obtain ⟨sr,cr,_⟩ := r b c db dc bc
  obtain ⟨_,cw,_⟩ := r a c da dc (step ab bc)
  obtain ⟨i,l⟩ := cl _ (positive n)
  obtain ⟨j,q⟩ := cr _ (positive n)
  obtain ⟨k,w⟩ := cw _ (positive n)
  let m := (i+j)+k
  have im : i≤m := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have jm : j≤m := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have km : k≤m := Nat.le_add_left _ _
  obtain ⟨x,u⟩ := sl m
  obtain ⟨y,v⟩ := sr m
  have f := lower_cutoff im u
  have g := lower_cutoff jm v
  have t : Late (window G a c) k (add x y) :=
    ⟨m,km,join (at_cutoff u) (at_cutoff v)⟩
  exact ⟨x,y,⟨i,f,fun z h => ⟨l z x h f,l x z f h⟩⟩,
    ⟨j,g,fun z h => ⟨q z y h g,q y z g h⟩⟩,⟨k,t,fun z h => ⟨w z _ h t,w _ z t h⟩⟩⟩

private theorem down (da : D a) (db : D b) (s : Late A n a) (t : Late B n b) :
    ∃ x, D x ∧ le x b ∧ Late (low A B) n x := by
  by_cases h : a.v*b.d<b.v*a.d
  · exact ⟨a,da,weak h,n,Nat.le_refl _,b,weak h,.inl ⟨s,t⟩⟩
  exact ⟨b,db,refl _,n,Nat.le_refl _,a,order h,.inr ⟨s,t⟩⟩

private theorem up (db : D b) (dc : D c) (t : Late B n b) (v : Late C n c) :
    ∃ z, D z ∧ le b z ∧ Late (high B C) n z := by
  by_cases h : b.v*c.d<c.v*b.d
  · exact ⟨c,dc,weak h,n,Nat.le_refl _,b,weak h,.inl ⟨t,v⟩⟩
  exact ⟨b,db,refl _,n,Nat.le_refl _,c,order h,.inr ⟨t,v⟩⟩

private theorem admit {x : Value} (da : D a) (db : D b) (ab : le a b)
    (s : Late A n a) (t : Late B n b) (u : witness G a b n x) :
    Late (anchored D G A B) n x :=
  ⟨n,Nat.le_refl _,a,b,s,t,n,Nat.le_refl _,da,db,ab,u⟩

def Exact (L R W : Family) := ∀ n, ∃ x y,
  Late L n x ∧ Late R n y ∧ Late W n (add x y)

-- The seam is one actual B reading. Only outer endpoints are clipped.
theorem exact_join (r : Regular D G M)
    (s : Available D A) (t : Available D B) (v : Available D C) :
    Exact (anchored D G (low A B) B) (anchored D G B (high B C))
      (anchored D G (low A B) (high B C)) := by
  intro n
  obtain ⟨a,f,da⟩ := s n
  obtain ⟨b,g,db⟩ := t n
  obtain ⟨c,h,dc⟩ := v n
  obtain ⟨p,dp,pb,i⟩ := down da db f g
  obtain ⟨q,dq,bq,j⟩ := up db dc g h
  obtain ⟨x,y,l,a',w⟩ := common r dp db dq pb bq n
  exact ⟨x,y,admit dp db pb i g l,admit db dq bq g j a',
    admit dp dq (step pb bq) i j w⟩

#print axioms common
#print axioms exact_join

open NamedGraph (Agree)
open SortedMovingCut (name)

private theorem avail (s : Available D A) : Supply A := by
  intro n
  obtain ⟨x,t,_⟩ := s n
  exact ⟨x,t⟩

private theorem chain (s : Supply B) (p : Below A B) (q : Below B C) : Below A C := by
  intro k hk
  have h := mulPos (positive 1) hk
  obtain ⟨m,a'⟩ := p _ h
  obtain ⟨n,b'⟩ := q _ h
  obtain ⟨y,w⟩ := s (m+n)
  refine ⟨m+n,?_⟩
  intro x z hx hz bad
  exact (RelationalTail.split bad y).elim
    (b' y z (lower_cutoff (Nat.le_add_left _ _) w) (lower_cutoff (Nat.le_add_left _ _) hz))
    (a' x y (lower_cutoff (Nat.le_add_right _ _) hx) (lower_cutoff (Nat.le_add_right _ _) w))

private theorem sym (h : Agree A B) : Agree B A := ⟨h.2,h.1⟩

theorem transfer (r : Regular D G M) (hm : 0<M)
    (s : Available D A) (t : Available D B) (v : Available D C)
    (ca : Cauchy A) (cb : Cauchy B) (cc : Cauchy C) (ab : Below A B) (bc : Below B C) :
    ∃ L R W, Exact L R W ∧ Cauchy L ∧ Cauchy R ∧ Cauchy W ∧
       Agree (name D G A B) L ∧ Agree (name D G B C) R ∧ Agree (name D G A C) W := by
  have e := MovingWindow.envelope r hm
  have ac := chain (avail t) ab bc
  have la := OrderedNames.low_same ca ab
  have hc := OrderedNames.high_same cc bc
  have cl := NamedGraph.trans (avail s) la (sym la)
  have cr := NamedGraph.trans (avail v) hc (sym hc)
  have p := NamedGraph.trans (avail s) (OrderedNames.low_same ca ac) (sym la)
  have q := NamedGraph.trans (avail v) (OrderedNames.high_same cc ac) (sym hc)
  exact ⟨_,_,_,exact_join r s t v,
    MovingNames.guarded_cauchy e cl.1 cb,MovingNames.guarded_cauchy e cb cr.1,
    MovingNames.guarded_cauchy e cl.1 cr.1,
    MovingNames.guarded_congr e cl (OrderedNames.high_same cb ab),
    MovingNames.guarded_congr e (OrderedNames.low_same cb bc) cr,
    MovingNames.guarded_congr e p q⟩

#print axioms transfer

def PlusCuts (L R W : Family) :=
  ∀ p, (Lower W p ↔ ∃ q r, Lower L q ∧ Lower R r ∧ lt p (add q r)) ∧
       (Upper W p ↔ ∃ q r, Upper L q ∧ Upper R r ∧ lt (add q r) p)

private theorem exact_cuts {L R W : Family} (h : Exact L R W)
    (l : Cauchy L) (r : Cauchy R) (w : Cauchy W) :
    Supply L ∧ Supply R ∧ Supply W ∧ PlusCuts L R W := by
  have sl : Supply L := fun n => let ⟨x,_,u,_,_⟩ := h n; ⟨x,u⟩
  have sr : Supply R := fun n => let ⟨_,y,_,v,_⟩ := h n; ⟨y,v⟩
  have sw : Supply W := fun n => let ⟨_,_,_,_,t⟩ := h n; ⟨_,t⟩
  have ss := sum_supply sl sr
  have cs := sum_cauchy l r
  have g : Agree (sumName L R) W := by
    apply (same_iff ss sw cs w).mpr
    apply JoinAudit.exact_enough ss sw cs w
    intro n
    obtain ⟨x,y,u,v,t⟩ := h n
    exact ⟨plus x y,add x y,sum_late.mpr ⟨x,y,u,v,rfl⟩,t,rfl⟩
  have i := FixedSorted.both ss sw g
  exact ⟨sl,sr,sw,fun p => ⟨(i p).1.symm.trans (lower_sum sl l p),
    (i p).2.symm.trans (upper_sum sl l p)⟩⟩

theorem additive (r : Regular D G M) (hm : 0<M)
    (s : Available D A) (t : Available D B) (v : Available D C)
    (ca : Cauchy A) (cb : Cauchy B) (cc : Cauchy C) (ab : Below A B) (bc : Below B C) :
    PlusCuts (name D G A B) (name D G B C) (name D G A C) := by
  obtain ⟨L,R,W,h,l,a',w,i,j,k⟩ := transfer r hm s t v ca cb cc ab bc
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

#print axioms exact_cuts
#print axioms additive
end MovingSeam
