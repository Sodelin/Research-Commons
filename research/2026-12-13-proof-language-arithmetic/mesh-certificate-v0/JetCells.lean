import JetChord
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

private theorem side (hk : 0<k)
    (s : k * (z.v*u.d-u.v*z.d) * (y.d*x.d) ≤ delta y x*(u.d*z.d)) :
    le z (add u (area x y (unit hk))) := by
  rw [Int.mul_sub,Int.sub_mul] at s
  have t := Int.le_add_of_sub_left_le s
  dsimp only [le,add,AdjacentSplice.plus,area,unit]
  rw [Int.add_mul]
  simp only [Int.mul_one,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at t ⊢
  exact t

theorem weighted (hk : 0<k)
    (s : k * absI (z.v*(y.d*x.d)*v.d - v.v*(delta y x*z.d)) ≤ delta y x*z.d*v.d) :
    Error hk x y z (area x y v) := by
  let A := z.v*(area x y v).d
  let B := (area x y v).v*z.d
  have w : z.v*(y.d*x.d)*v.d - v.v*(delta y x*z.d) = A-B := by
    dsimp only [A,B,area]
    congr 1 <;> ac_rfl
  rw [w] at s
  have left : A-B ≤ absI (A-B) := Int.le_natAbs
  have right : B-A ≤ absI (A-B) := by unfold absI; omega
  have b := Int.le_of_lt hk
  have h := Int.le_of_lt (Int.mul_pos y.pos x.pos)
  constructor
  · apply side
    have e := Int.mul_le_mul_of_nonneg_right (Int.le_trans
      (Int.mul_le_mul_of_nonneg_left left b) s) h
    exact Int.le_trans e (by dsimp only [area]; simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]; exact Int.le_refl _)
  apply side
  have e := Int.mul_le_mul_of_nonneg_right (Int.le_trans
    (Int.mul_le_mul_of_nonneg_left right b) s) h
  exact Int.le_trans e (by dsimp only [area]; simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]; exact Int.le_refl _)

theorem endpoint (cert : verify a b tree f=true) (hk : 0<k) (hx : In a b x)
    (hy : In a b y) (xy : le x y) (near : Near (k*gain a b f) x y)
    (edge : t=x ∨ t=y) (tag : derivative f t v) :
    Error hk x y (inc f x y) (area x y v) := by
  have h := sound cert
  by_cases e : x.v*y.d=y.v*x.d
  · have g := safe_same h hx hy e
    have z : (inc f x y).v=0 := by
      dsimp only [inc,add,AdjacentSplice.plus,neg]
      rw [Int.neg_mul,←Int.sub_eq_add_neg,←g,Int.sub_self]
    apply weighted hk
    unfold delta
    rw [e,Int.sub_self,z]
    simp only [Int.zero_mul,Int.mul_zero,Int.sub_zero,show absI 0=0 by rfl,Int.le_refl]
  have d : 0<delta y x := by unfold delta;unfold le at xy;omega
  have p := Int.mul_pos d (inc f x y).pos
  have q := Int.mul_pos p v.pos
  have s : sharp k (slope f x y) (formal f t.d t.v) := by
    rcases edge with rfl|rfl
    · exact (analytic cert hx hy hk e near).2.2
    exact flip (analytic cert hy hx hk (fun w => e w.symm) ⟨near.2,near.1⟩).2.2
  have r := pass (D:=(v.v,v.d)) s (aligned h hx hy) tag
    (Int.ne_of_gt p) (Int.ne_of_gt v.pos)
  have z : absI (delta y x*(inc f x y).d*v.d) = delta y x*(inc f x y).d*v.d :=
    Int.natAbs_of_nonneg (Int.le_of_lt q)
  apply weighted hk
  rw [←z]
  exact Int.le_of_lt r

open SignedOrderCore PairArithmetic
private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)



open GaugeReplay (carryLe carryAdd)
theorem compose (hk : 0<k)
    (l : Error hk x t (inc f x t) u) (r : Error hk t y (inc f t y) v) :
    Error hk x y (inc f x y) (add u v) := by
  have h : Same (add (inc f x t) (inc f t y)) (inc f x y) :=
    CrossingChord.undo (m:=eval f t) (n:=eval f t) rfl (eval f x) (eval f y)
  have s := merge l r
  exact ⟨carryLe h rfl s.1,carryLe rfl (carryAdd h rfl) s.2⟩

theorem tagged (cert : verify a b tree f=true) (hk : 0<k) (ax : le a x)
    (yb : le y b) (xt : le x t) (ty : le t y)
    (small : ¬Sep (k*gain a b f) x y) (tag : derivative f t v) :
    Error hk x y (inc f x y) (area x y v) := by
  have p := Int.mul_pos hk (gain_pos (sound cert))
  have near₁ : Near (k*gain a b f) x t :=
    ⟨fun bad => small (CutMesh.right p ty bad),fun bad => SignedOrderCore.noLt xt (RelationalTail.pos p bad)⟩
  have near₂ : Near (k*gain a b f) t y :=
    ⟨fun bad => small (CutMesh.left p xt bad),fun bad => SignedOrderCore.noLt ty (RelationalTail.pos p bad)⟩
  have ht : In a b t := ⟨trans ax xt,trans ty yb⟩
  have l := endpoint cert hk ⟨ax,trans xt ht.2⟩ ht xt near₁ (.inr rfl) tag
  have r := endpoint cert hk ht ⟨trans ht.1 ty,yb⟩ ty near₂ (.inl rfl) tag
  have h := compose hk l r
  have q := GaugeLedger.telescope x t y v
  exact ⟨carryLe rfl (carryAdd q rfl) h.1,carryLe q rfl h.2⟩

theorem weighted_sum (cert : verify a b tree f=true) (hk : 0<k)
    (fine : k*gain a b f ≤ j)
    (ax : le a x) (yb : le y b) (s : Sum (derivative f) j x y v) :
    Error hk x y (inc f x y) v := by
  induction s with
  | leaf xy small xt ty g =>
    apply tagged cert hk ax yb xt ty _ g
    intro bad
    exact small (Int.le_trans bad (Int.mul_le_mul_of_nonneg_right fine
      (by unfold lt at xy; omega)))
  | join l r i j =>
    exact compose hk (i ax (trans (Int.le_of_lt (OrdinaryTag.positive_span r)) yb))
      (j (trans ax (Int.le_of_lt (OrdinaryTag.positive_span l))) yb)

#print axioms compose
#print axioms tagged
#print axioms weighted_sum
#print axioms weighted
#print axioms endpoint
end JetFTC
