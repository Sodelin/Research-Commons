import Init
import Init.Omega
set_option autoImplicit false

namespace SecantPairs

def dx (x : Nat → Int) (a b : Nat) : Int := x b-x a

def Gap (k e : Int) (x y : Nat → Int) (a b c d : Nat) : Prop :=
  -(e*(dx x a b*dx x c d)) ≤ k*(dx y a b*dx x c d-dx y c d*dx x a b) ∧
    k*(dx y a b*dx x c d-dx y c d*dx x a b) ≤ e*(dx x a b*dx x c d)

theorem dx_split (f : Nat → Int) (a b c : Nat) :
    dx f a c=dx f a b+dx f b c := by unfold dx; omega

theorem merge_left {k e : Int} {x y : Nat → Int} {a b c d v : Nat}
    (p : Gap k e x y a b d v) (q : Gap k e x y b c d v) :
    Gap k e x y a c d v := by
  unfold Gap at *
  rw [dx_split x a b c,dx_split y a b c]
  simp only [Int.add_mul,Int.mul_add,Int.mul_sub] at *
  omega

theorem exchange {k e : Int} {x y : Nat → Int} {a b c d : Nat}
    (p : Gap k e x y a b c d) : Gap k e x y c d a b := by
  unfold Gap at *
  rw [Int.mul_comm (dx x c d) (dx x a b)]
  simp only [Int.mul_sub] at *
  omega

theorem scan_left (k e : Int) (x y : Nat → Int) (a n c d : Nat)
    (edges : ∀ i, a≤i → i<a+n → Gap k e x y i (i+1) c d) :
    Gap k e x y a (a+n) c d := by
  induction n with
  | zero => simp [Gap,dx]
  | succ n ih =>
    exact merge_left (ih (fun i l r => edges i l (by omega)))
      (edges (a+n) (by omega) (by omega))

theorem scan_two (k e : Int) (x y : Nat → Int) (a n c m : Nat)
    (edges : ∀ i j, a≤i → i<a+n → c≤j → j<c+m →
      Gap k e x y i (i+1) j (j+1)) :
    Gap k e x y a (a+n) c (c+m) := by
  apply scan_left
  intro i li ri
  apply exchange
  apply scan_left
  intro j lj rj
  exact exchange (edges i j li ri lj rj)

theorem exact_window_reduction (k e : Int) (x y : Nat → Int) (L R : Nat) :
    (∀ i j, L≤i → i<R → L≤j → j<R → Gap k e x y i (i+1) j (j+1)) ↔
    (∀ a b c d, L≤a → a≤b → b≤R → L≤c → c≤d → d≤R →
      Gap k e x y a b c d) := by
  constructor
  · intro edges a b c d ha hab hb hc hcd hd
    have ab : a+(b-a)=b := by omega
    have cd : c+(d-c)=d := by omega
    have h := scan_two k e x y a (b-a) c (d-c) (fun i j li ri lj rj =>
      edges i j (by omega) (by omega) (by omega) (by omega))
    rwa [ab,cd] at h
  · intro all i j li ri lj rj
    exact all i (i+1) j (j+1) li (by omega) (by omega) lj (by omega) (by omega)

#print axioms exact_window_reduction
end SecantPairs
