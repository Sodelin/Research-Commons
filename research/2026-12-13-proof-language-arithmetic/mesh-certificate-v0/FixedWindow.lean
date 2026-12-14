import CompletedMovingWindow
set_option autoImplicit false
namespace FixedWindow
open ModulusZone RelationalTail WindowSlope SignedOrderCore PairArithmetic
open WindowAddition MovingWindow NamedGraph CompletedMovingWindow

variable {G : Value → Value → Prop} {D : Value → Prop} {a b : Value}
variable {F H : Family} {n : Nat} {x : Value}

private theorem cast_le {i j : Nat} (h : i≤j) : Int.ofNat i ≤ Int.ofNat j := by
  have p : Int.ofNat i + Int.ofNat (j-i) = Int.ofNat j := congrArg Int.ofNat (cut h)
  change Int.NonNeg (Int.ofNat j - Int.ofNat i)
  rw [←p,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _

private theorem tighten {k : Int} (hk : 0<k) (e : k=Int.ofNat (n+1))
    (s : Late (name D G (constant a) (constant b)) n x) : Good (window G a b) k x := by
  obtain ⟨i,ni,r,t,⟨_,_,hr⟩,⟨_,_,ht⟩,j,ij,_,_,_,m,hx,q⟩ := s
  change r=a at hr
  change t=b at ht
  subst r t
  have le := cast_le (Nat.succ_le_succ (Nat.le_trans ni ij))
  rw [←e] at le
  have up {u v : Value} (f : Sep k u v) : Sep (Int.ofNat j+1) u v :=
    tri f (rightScale ((gap _ _).mp (RelationalTail.pos hk f)) le)
  exact ⟨m,hx,fun y h => ⟨fun d => (q y h).1 (up d),fun d => (q y h).2 (up d)⟩⟩

theorem inhabited (da : D a) (db : D b) (ab : le a b)
    (s : Supply (window G a b)) (c : Cauchy (window G a b)) :
    Supply (name D G (constant a) (constant b)) := by
  intro i
  obtain ⟨u,t⟩ := MovingWindow.supply s c i
  exact ⟨u,i,Nat.le_refl _,a,b,⟨i,Nat.le_refl _,rfl⟩,⟨i,Nat.le_refl _,rfl⟩,
    i,Nat.le_refl _,da,db,ab,t⟩

theorem mixed (s : Supply (window G a b)) (c : Cauchy (window G a b)) (k : Int) (hk : 0<k) :
    ∃ n, ∀ x y, Late (name D G (constant a) (constant b)) n x →
      Late (window G a b) n y → Near k x y := by
  have h := mulPos (positive 1) hk
  obtain ⟨n,e⟩ := oneRep h
  obtain ⟨m,q⟩ := c _ h
  refine ⟨n+m,?_⟩
  intro x y u v
  obtain ⟨i,_,g⟩ := tighten h e (lower_cutoff (Nat.le_add_right _ _) u)
  obtain ⟨z,hz⟩ := s (m+i)
  have xz := g z (lower_cutoff (Nat.le_add_left _ _) hz)
  have yy := lower_cutoff (Nat.le_add_left _ _) v
  have zz := lower_cutoff (Nat.le_add_right _ _) hz
  exact ⟨fun w => q _ _ yy zz ((RelationalTail.split w z).resolve_left xz.1),
    fun w => q _ _ zz yy ((RelationalTail.split w z).resolve_right xz.2)⟩

theorem agreement (s : Supply (window G a b)) (c : Cauchy (window G a b)) :
    Agree (name D G (constant a) (constant b)) (window G a b) := by
  constructor <;> intro k hk
  · obtain ⟨n,t⟩ := mixed (D:=D) s c k hk
    exact ⟨n,fun x y u v => (t x y u v).2⟩
  · obtain ⟨n,t⟩ := mixed (D:=D) s c k hk
    exact ⟨n,fun x y u v => (t y x v u).1⟩

private theorem upper_move {p : Value} (s : Supply F) (h : Below H F) (a : Upper F p) :
    Upper H p := by
  obtain ⟨k,t,n,f⟩ := a
  obtain ⟨m,g⟩ := h (2*k) (mulPos (positive 1) t)
  obtain ⟨x,w⟩ := s (n+m)
  exact ⟨2*k,mulPos (positive 1) t,m,fun y z =>
    (RelationalTail.split (f x (lower_cutoff (Nat.le_add_right _ _) w)) y).resolve_left
      (g y x z (lower_cutoff (Nat.le_add_left _ _) w))⟩

theorem cuts (da : D a) (db : D b) (ab : le a b)
    (s : Supply (window G a b)) (c : Cauchy (window G a b)) (p : Value) :
    (Lower (name D G (constant a) (constant b)) p ↔ Lower (window G a b) p) ∧
    (Upper (name D G (constant a) (constant b)) p ↔ Upper (window G a b) p) := by
  have t := inhabited da db ab s c
  have h := agreement (D:=D) s c
  exact ⟨⟨lower_transfer t h.1,lower_transfer s h.2⟩,
    ⟨upper_move t h.2,upper_move s h.1⟩⟩

#print axioms inhabited
#print axioms agreement
#print axioms cuts
end FixedWindow
