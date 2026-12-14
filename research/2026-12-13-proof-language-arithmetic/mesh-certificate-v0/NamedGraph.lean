import SatLip
set_option autoImplicit false
namespace NamedGraph
open ModulusZone SignedOrderCore PairArithmetic AdjacentSplice RelationalTail
open ArbitraryTag (Lip)

-- All available graph readings at a stage: no selector or total graph.
def image (G : Value → Value → Prop) (X : Family) : Family :=
  fun n u => ∃ x, X n x ∧ G x u

-- A weaker asynchronous requirement. A sufficiently late output only
-- needs some witness at a sufficiently late input, not the same index.
def Tracks (G : Value → Value → Prop) (X U : Family) : Prop :=
  ∀ n, ∃ m, ∀ u, Late U m u → ∃ x, Late X n x ∧ G x u

def Agree (X Y : Family) := Below X Y ∧ Below Y X

variable {G : Value → Value → Prop} {L k : Int}
variable {X Y U V : Family} {x y u v : Value}

theorem tracks_image (G : Value → Value → Prop) (X : Family) : Tracks G X (image G X) := by
  intro n
  refine ⟨n,?_⟩
  rintro u ⟨i,h,x,hx,g⟩
  exact ⟨x,⟨i,h,hx⟩,g⟩

theorem supply_iff :
    Supply (image G X) ↔ (∀ n, ∃ x, Late X n x ∧ ∃ u, G x u) := by
  constructor
  · intro h n
    obtain ⟨u,i,t,x,hx,g⟩ := h n
    exact ⟨x,⟨i,t,hx⟩,u,g⟩
  · intro h n
    obtain ⟨x,⟨i,t,hx⟩,u,g⟩ := h n
    exact ⟨u,i,t,x,hx,g⟩

-- Sharp pullback when k*L is positive; use one otherwise to avoid
-- a spurious sign hypothesis or a choice of a graph inhabitant.
def request (k L : Int) := if 0<k*L then k*L else 1

theorem request_pos (k L : Int) : 0<request k L := by
  unfold request
  split
  · assumption
  · exact positive 0

private theorem request_ge (k L : Int) : k*L≤request k L := by
  unfold request
  split
  · exact refl _
  · next h => exact tri (order h) (weak (positive 0))

private theorem clear {P Q H Z : Int} (p : 0<P) (q : 0<Q) (hk : 0<k)
    (h : 0≤H) (w : P*Z≤Q*(L*H)) (sep : Q≤k*Z) :
    P≤request k L*H := by
  have a := scale p sep
  have b := scale hk w
  rw [switch k P,switch k Q,←slide k L] at b
  rw [timesComm P Q] at a
  have c := unscale q (tri a b)
  by_cases hp : 0<H
  · exact tri c (rightScale hp (request_ge k L))
  have e := anti (order hp) h
  rw [e,Int.mul_zero] at c
  exact False.elim (noLt c p)

-- A macroscopic output discrepancy forces a macroscopic input
-- discrepancy, even though an arbitrary Lipschitz graph need not be monotone.
theorem reflect (lip : Lip G L) (hk : 0<k) (a : G x u) (b : G y v)
    (sep : Sep k v u) : Sep (request k L) y x ∨ Sep (request k L) x y := by
  have p := mulPos x.pos y.pos
  have q := mulPos u.pos v.pos
  have d : u.d*v.d≤k*delta u v := by rw [timesComm];exact sep
  by_cases h : delta x y<0
  · have t := weak h
    have hn := negOrder t
    rw [Int.neg_zero] at hn
    have left : -(-delta x y)≤delta x y := by rw [Int.neg_neg];exact refl _
    have w := lip _ _ _ _ a b _ left (tri t hn)
    have z := clear p q hk hn w d
    rw [delta,diff] at z
    exact .inr z
  · have t := order h
    have hn := negOrder t
    rw [Int.neg_zero] at hn
    have w := lip _ _ _ _ a b _ (tri hn t) (refl _)
    have z := clear p q hk t w d
    rw [timesComm x.d y.d] at z
    exact .inl z

theorem below (lip : Lip G L) (e : Agree X Y) (s : Tracks G X U) (t : Tracks G Y V) :
    Below U V := by
  intro k hk
  obtain ⟨i,l⟩ := e.1 _ (request_pos k L)
  obtain ⟨j,r⟩ := e.2 _ (request_pos k L)
  obtain ⟨m,g⟩ := s (i+j)
  obtain ⟨n,h⟩ := t (i+j)
  refine ⟨m+n,?_⟩
  intro u v hu hv bad
  obtain ⟨x,ax,a⟩ := g _ (lower_cutoff (Nat.le_add_right _ _) hu)
  obtain ⟨y,ay,b⟩ := h _ (lower_cutoff (Nat.le_add_left _ _) hv)
  cases reflect lip hk a b bad with
  | inl z => exact l _ _ (lower_cutoff (Nat.le_add_right _ _) ax) (lower_cutoff (Nat.le_add_right _ _) ay) z
  | inr z => exact r _ _ (lower_cutoff (Nat.le_add_left _ _) ay) (lower_cutoff (Nat.le_add_left _ _) ax) z

theorem congr (lip : Lip G L) (e : Agree X Y) (s : Tracks G X U) (t : Tracks G Y V) :
    Agree U V :=
  ⟨below lip e s t,below lip ⟨e.2,e.1⟩ t s⟩

theorem cauchy (lip : Lip G L) (c : Cauchy X) (s : Tracks G X U) : Cauchy U :=
  below lip ⟨c,c⟩ s s

theorem image_cauchy (lip : Lip G L) (c : Cauchy X) : Cauchy (image G X) :=
  cauchy lip c (tracks_image G X)


private theorem chain {P Q R : Family} (s : Supply Q) (p : Below P Q) (q : Below Q R) :
    Below P R := by
  intro k hk
  have h := mulPos (positive 1) hk
  obtain ⟨m,a⟩ := p _ h
  obtain ⟨n,b⟩ := q _ h
  obtain ⟨y,w⟩ := s (m+n)
  refine ⟨m+n,?_⟩
  intro x z hx hz bad
  exact (RelationalTail.split bad y).elim
    (b y z (lower_cutoff (Nat.le_add_left _ _) w) (lower_cutoff (Nat.le_add_left _ _) hz))
    (a x y (lower_cutoff (Nat.le_add_right _ _) hx) (lower_cutoff (Nat.le_add_right _ _) w))

theorem trans {P Q R : Family} (s : Supply Q) (p : Agree P Q) (q : Agree Q R) :
    Agree P R := ⟨chain s p.1 q.1,chain s q.2 p.2⟩

private theorem upper_move {p : Value} (s : Supply X) (h : Below Y X) (a : Upper X p) :
    Upper Y p := by
  obtain ⟨k,t,n,f⟩ := a
  obtain ⟨m,g⟩ := h (2*k) (mulPos (positive 1) t)
  obtain ⟨x,w⟩ := s (n+m)
  exact ⟨2*k,mulPos (positive 1) t,m,fun y z =>
    (RelationalTail.split (f x (lower_cutoff (Nat.le_add_right _ _) w)) y).resolve_left
      (g y x z (lower_cutoff (Nat.le_add_left _ _) w))⟩

-- Representatives on both sides may change independently; the graph itself
-- need only be defined at the witnesses, not globally on all rationals.
def Lift (G : Value → Value → Prop) (X U : Family) :=
  Supply X ∧ Cauchy X ∧ Supply U ∧ ∃ Y V, Agree X Y ∧ Supply V ∧ Tracks G Y V ∧ Agree V U

theorem lift_image (c : Cauchy X) (s : Supply X) (lip : Lip G L) (w : Supply (image G X)) :
    Lift G X (image G X) :=
  ⟨s,c,w,X,image G X,⟨c,c⟩,w,tracks_image G X,⟨image_cauchy lip c,image_cauchy lip c⟩⟩

theorem unique (lip : Lip G L) (e : Agree X Y) (u : Lift G X U) (v : Lift G Y V) :
    Agree U V := by
  obtain ⟨sx,_,_,A,B,ax,sb,g,bu⟩ := u
  obtain ⟨sy,_,_,C,D,cy,sd,h,dv⟩ := v
  have ac := trans sy (trans sx (show Agree A X from ⟨ax.2,ax.1⟩) e) cy
  exact trans sd (trans sb (show Agree U B from ⟨bu.2,bu.1⟩) (congr lip ac g h)) dv

theorem lifted_cauchy (lip : Lip G L) (u : Lift G X U) : Cauchy U :=
  (unique lip ⟨u.2.1,u.2.1⟩ u u).1

theorem unique_cuts (lip : Lip G L) (e : Agree X Y) (u : Lift G X U) (v : Lift G Y V)
    (p : Value) :
    (Lower U p ↔ Lower V p) ∧ (Upper U p ↔ Upper V p) := by
  have h := unique lip e u v
  exact ⟨⟨lower_transfer u.2.2.1 h.1,lower_transfer v.2.2.1 h.2⟩,
    ⟨upper_move u.2.2.1 h.2,upper_move v.2.2.1 h.1⟩⟩


-- Totality is a sufficient condition. The previous supply_iff states
-- the strictly local condition used by the canonical construction.
theorem exists_of_total (lip : Lip G L) (total : ∀ x, ∃ u, G x u) (c : Cauchy X) (s : Supply X) :
    Lift G X (image G X) := by
  apply lift_image c s lip
  apply supply_iff.mpr
  intro n
  obtain ⟨x,w⟩ := s n
  exact ⟨x,w,total x⟩

def constant (x : Value) : Family := fun _ y => y=x

private theorem const_supply (x : Value) : Supply (constant x) :=
  fun n => ⟨x,n,Nat.le_refl n,rfl⟩

private theorem const_cauchy (x : Value) : Cauchy (constant x) := by
  intro k _
  refine ⟨0,?_⟩
  rintro r s ⟨_,_,h⟩ ⟨_,_,i⟩ bad
  change r=x at h
  change s=x at i
  subst r s
  unfold RelationalTail.Sep at bad
  rw [diag,Int.mul_zero] at bad
  exact noLt bad (mulPos x.pos x.pos)

-- A single exact point extends as itself, without assuming Lipschitz.
theorem on_rationals (h : G x u) : Lift G (constant x) (constant u) := by
  refine ⟨const_supply _,const_cauchy _,const_supply _,constant x,constant u,
    ⟨const_cauchy _,const_cauchy _⟩,const_supply _,?_,⟨const_cauchy _,const_cauchy _⟩⟩
  intro n
  refine ⟨n,?_⟩
  rintro _ ⟨_,_,rfl⟩
  exact ⟨x,⟨n,Nat.le_refl n,rfl⟩,h⟩

#print axioms tracks_image
#print axioms supply_iff
#print axioms request_pos
#print axioms reflect
#print axioms below
#print axioms congr
#print axioms cauchy
#print axioms image_cauchy
#print axioms trans
#print axioms lift_image
#print axioms unique
#print axioms lifted_cauchy
#print axioms unique_cuts
#print axioms exists_of_total
#print axioms on_rationals
end NamedGraph
