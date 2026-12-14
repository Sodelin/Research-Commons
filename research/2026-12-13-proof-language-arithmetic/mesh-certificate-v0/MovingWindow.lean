import EndpointMotion
import MovingNames
set_option autoImplicit false
namespace MovingWindow
open ModulusZone RelationalTail WindowSlope SignedOrderCore PairArithmetic
open WindowAddition EndpointMotion
open AdjacentSplice (delta)

def Near (k : Int) (x y : Value) := ¬Sep k x y ∧ ¬Sep k y x
def Good (F : Family) (k : Int) (x : Value) :=
  ∃ n, Late F n x ∧ ∀ y, Late F n y → Near k x y

def witness (G : Value → Value → Prop) (a b : Value) : Family :=
  fun n x => Good (window G a b) (Int.ofNat n+1) x

def atom (m : Int) : Value := ⟨m,1,positive 0⟩
def Regular (D : Value → Prop) (G : Value → Value → Prop) (M : Int) :=
  ∀ a b, D a → D b → le a b →
    Supply (window G a b) ∧ Cauchy (window G a b) ∧ Band G a b (atom (-M)) (atom M)

variable {F H : Family} {a b c d x y z : Value} {k M : Int}
variable {G : Value → Value → Prop} {D : Value → Prop}

theorem good (s : Supply F) (c : Cauchy F) (hk : 0<k) : ∃ x, Good F k x := by
  obtain ⟨n,t⟩ := c k hk
  obtain ⟨u,h⟩ := s n
  exact ⟨u,n,h,fun y g => ⟨t _ _ g h,t _ _ h g⟩⟩

theorem supply (s : Supply (window G a b)) (c : Cauchy (window G a b)) (n : Nat) :
    ∃ x, witness G a b n x := good s c (positive n)

private theorem monotone {i : Int} (h : 0<k) (e : k≤i) (s : Sep k x y) : Sep i x y :=
  tri s (rightScale ((gap _ _).mp (RelationalTail.pos h s)) e)

private theorem weaken {i : Int} (h : 0<k) (e : k≤i) (s : Near i x y) : Near k x y :=
  ⟨fun f => s.1 (monotone h e f),fun f => s.2 (monotone h e f)⟩

private theorem both (r : Near (2*k) x y) (s : Near (2*k) y z) : Near k x z :=
  ⟨fun h => s.1 ((split h y).resolve_left r.1),fun h => r.2 ((split h y).resolve_left s.2)⟩

private theorem sym (h : Near k x y) : Near k y x := ⟨h.2,h.1⟩

private theorem cancel (a b : Int) : a+b-a=b := by
  rw [comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]

private theorem norm (x y : Value) :
    (add x y).v*x.d-x.v*(add x y).d=(x.d*x.d)*y.v := by
  dsimp only [add,AdjacentSplice.plus]
  rw [distributeLeft,slide,timesComm y.d x.d,cancel,slide,timesComm]

private theorem shift (h : k*y.v<y.d) (g : k*(-y.v)<y.d) (x : Value) :
    Near k x (add x y) := by
  have d := mulPos x.pos x.pos
  constructor
  · intro f
    unfold RelationalTail.Sep at f
    rw [norm,switch k] at f
    have v := ltScale d h
    rw [slide x.d x.d y.d] at v
    exact noLt f v
  · intro f
    unfold RelationalTail.Sep at f
    rw [←diff (x.v*(add x y).d) ((add x y).v*x.d),norm,←timesNeg,switch k,
        timesComm (add x y).d x.d] at f
    have v := ltScale d g
    rw [slide x.d x.d y.d] at v
    exact noLt f v

private theorem one (x : Int) : x*1=x := by
  have e := next 0 x
  change 1*x=0*x+x at e
  rw [zeroTimes,comm 0,Int.add_zero] at e
  rw [timesComm];exact e

private theorem normBound (hk : 0<k) (h : ¬Sep (k*M) a b)
    (g : le (area a b (atom (-M))) y) (f : le y (area a b (atom M))) :
    k*y.v<y.d ∧ k*(-y.v)<y.d := by
  have p := mulPos b.pos a.pos
  have n : k*M*delta b a<b.d*a.d := by
    rw [timesComm b.d]
    by_cases e : k*M*delta b a<a.d*b.d
    · exact e
    exact False.elim (h (order e))
  have z := ltScale y.pos n
  rw [slide k M,switch y.d k,timesComm M (delta b a),timesComm y.d (delta b a*M)] at z
  dsimp only [le,area,atom] at g f
  rw [one] at g f
  have t := negOrder g
  rw [timesNeg, timesComm (-_),timesNeg, Int.neg_neg,timesComm y.d (delta b a*M),
      timesComm y.v,←timesNeg] at t
  rw [timesComm y.v] at f
  rw [timesComm y.d (b.d*a.d)] at z
  have v := scale hk f
  have w := scale hk t
  rw [switch k (b.d*a.d)] at v w
  exact ⟨ltUnscale p (weakStrict v z),ltUnscale p (weakStrict w z)⟩

private theorem twice (h : 0<k) : 0<2*k := mulPos (positive 1) h
def room (k : Int) := 2*(2*k)
private theorem room_pos (h : 0<k) : 0<room k := twice (twice h)
private theorem widen (h : 0<k) : 2*k≤room k := by
  have q := rightScale (twice h) (show (1:Int)≤2 from positive 1)
  rw [timesComm 1,one] at q
  exact q

private theorem couple (hk : 0<k)
    (e : Couple F H (area a b (atom (-M))) (area a b (atom M)))
    (h : ¬Sep (room k*M) a b) (s : Supply F)
    (u : Good F (room k) x) (v : Good H (room k) y) : Near k x y := by
  obtain ⟨m,_,f⟩ := u
  obtain ⟨n,_,g⟩ := v
  obtain ⟨z,hz⟩ := s (m+n)
  obtain ⟨w,i,j,t⟩ := e _ z hz
  obtain ⟨a',b'⟩ := normBound (room_pos hk) h i j
  have q := f _ (lower_cutoff (Nat.le_add_right _ _) hz)
  have r := g _ (lower_cutoff (Nat.le_add_left _ _) t)
  exact both (both q (shift a' b' z)) (weaken (twice hk) (widen hk) (sym r))

private theorem tr (h : le a b) (q : le b c) : le a c := by
  have v := scale c.pos h
  have s := scale a.pos q
  rw [switch c.d a.v,timesComm c.d b.d,switch a.v b.d,switch c.d b.v,timesComm c.d a.d,
    switch b.v a.d] at v
  rw [switch a.d c.v,timesComm a.d b.d,switch c.v b.d] at s
  exact unscale b.pos (tri v s)

private theorem total (a b : Value) : le a b ∨ le b a := by
  by_cases h : a.v*b.d<b.v*a.d
  · exact .inl (weak h)
  · exact .inr (order h)

private theorem ordered (reg : Regular D G M) (hk : 0<k)
    (ha : D a) (hb : D b) (hc : D c) (hd : D d)
    (ab : le a b) (cd : le c d) (ac : le a c)
    (f : Near (room (2*k)*M) a c) (g : Near (room (2*k)*M) b d)
    (u : Good (window G a b) (room (2*k)) x)
    (v : Good (window G c d) (room (2*k)) y) : Near k x y := by
  obtain ⟨s,t,_⟩ := reg a d ha hd (tr ac cd)
  obtain ⟨z,w⟩ := good s t (room_pos (twice hk))
  have h : Near (2*k) x z := by
    cases total b d with
    | inl bd =>
      obtain ⟨q,_,r⟩ := reg b d hb hd bd
      exact couple (twice hk) (right q r) g.1 (reg a b ha hb ab).1 u w
    | inr db =>
      obtain ⟨q,_,r⟩ := reg d b hd hb db
      exact sym (couple (twice hk) (right q r) g.2 s w u)
  obtain ⟨q,_,r⟩ := reg a c ha hc ac
  exact both h (sym (couple (twice hk) (leftward q r) f.1 (reg c d hc hd cd).1 v w))

theorem comparison (reg : Regular D G M) (hk : 0<k)
    (ha : D a) (hb : D b) (hc : D c) (hd : D d)
    (ab : le a b) (cd : le c d)
    (f : Near (room (2*k)*M) a c) (g : Near (room (2*k)*M) b d)
    (u : Good (window G a b) (room (2*k)) x)
    (v : Good (window G c d) (room (2*k)) y) : Near k x y := by
  cases total a c with
  | inl ac => exact ordered reg hk ha hb hc hd ab cd ac f g u v
  | inr ca => exact sym (ordered reg hk hc hd ha hb cd ab ca (sym f) (sym g) v u)

private theorem cast_le {i j : Nat} (h : i≤j) : Int.ofNat i ≤ Int.ofNat j := by
  have p : Int.ofNat i + Int.ofNat (j-i) = Int.ofNat j := congrArg Int.ofNat (cut h)
  change Int.NonNeg (Int.ofNat j - Int.ofNat i)
  rw [←p,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _

private theorem late {n : Nat} (e : k=Int.ofNat (n+1)) (hk : 0<k)
    (s : Late (witness G a b) n x) : Good (window G a b) k x := by
  obtain ⟨i,ni,m,t,h⟩ := s
  have l := cast_le (Nat.succ_le_succ ni)
  rw [←e] at l
  exact ⟨m,t,fun y hy => weaken hk l (h y hy)⟩

theorem envelope (reg : Regular D G M) (hm : 0<M) :
    MovingNames.OrderedEnvelope D (witness G) := by
  intro k hk
  have t := room_pos (twice hk)
  obtain ⟨n,e⟩ := oneRep t
  have r := mulPos t hm
  refine ⟨_,r,n,?_⟩
  intro a b c d x y ha hb hc hd ab cd u v bad
  let m := room (2*k)*M
  by_cases ac : c.d*a.d≤m*delta a c
  · exact .inl ac
  by_cases ca : a.d*c.d≤m*delta c a
  · exact .inr (.inl ca)
  by_cases db : d.d*b.d≤m*delta b d
  · exact .inr (.inr (.inl db))
  by_cases bd : b.d*d.d≤m*delta d b
  · exact .inr (.inr (.inr bd))
  exact False.elim ((comparison reg hk ha hb hc hd ab cd ⟨ca,ac⟩ ⟨bd,db⟩
    (late e t u) (late e t v)).2 bad)

#print axioms good
#print axioms supply
#print axioms comparison
#print axioms envelope
end MovingWindow
