import MetricProbe
import WindowSupply
set_option autoImplicit false
namespace ReadingLevels
open ModulusZone (Value)
open RelationalTail (Family Late lower_cutoff Supply Cauchy Sep)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same Sat)
open WindowOscillation (InWindow)
open MetricChart (Close)
open MovingWindow (Near)
open ReverseLocal (atPoint)
variable {a b x y t u v : Value} {F : Value → Family} {n : Nat} {k : Int}

-- A rational tag has a whole name for its ordinate. A table stores
-- any rational close enough to that name, never an exact equality.
def graph (F : Value → Family) (n : Nat) (x u : Value) :=
  ∃ i, ∀ z, Late (atPoint F x) i z → Near (Int.ofNat n+1) u z

def Valid (F : Value → Family) (a b : Value) :=
  ∀ x, InWindow x a b → Supply (atPoint F x) ∧ Cauchy (atPoint F x)

def rows (F : Value → Family) (a b : Value) : Family :=
  fun n => WindowAddition.window (graph F n) a b n

theorem every (d : Valid F a b) (ab : le a b) (m : Nat) : ∃ z, rows F a b m z := by
  apply WindowSupply.raw ab
  intro p l r
  obtain ⟨s,c⟩ := d p ⟨weak l,weak r⟩
  obtain ⟨z,i,_,g⟩ := MovingWindow.good s c (positive m)
  exact ⟨z,i,g⟩

theorem supply (d : Valid F a b) (ab : le a b) : Supply (rows F a b) := by
  intro m
  obtain ⟨z,h⟩ := every d ab m
  exact ⟨z,m,Nat.le_refl _,h⟩

theorem stable (h : Sat (graph F n) x u) : graph F n x u := by
  obtain ⟨p,q,⟨i,g⟩,px,qu⟩ := h
  have l : le q u := by unfold le;rw [show q.v*u.d=u.v*q.d from qu];exact refl _
  have r : le u q := by unfold le;rw [show q.v*u.d=u.v*q.d from qu];exact refl _
  refine ⟨i,?_⟩
  rintro z ⟨j,ij,w,e,f⟩
  have t := g z ⟨j,ij,w,AdjacentSplice.same_trans e px.symm,f⟩
  exact ⟨fun b => t.1 (CutMesh.left (positive n) l b),fun b => t.2 (CutMesh.right (positive n) r b)⟩

private theorem near {z : Value} (l : Near (2*k) x y) (r : Near (2*k) y z) : Near k x z :=
  ⟨fun h => r.1 ((RelationalTail.split h y).resolve_left l.1),
    fun h => l.2 ((RelationalTail.split h y).resolve_left r.2)⟩

private theorem castLe {i j : Nat} (h : i≤j) : Int.ofNat i≤Int.ofNat j := by
  have p : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  change Int.NonNeg (Int.ofNat j-Int.ofNat i)
  rw [←p,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _

private theorem relax (p : 0<k) (e : k≤Int.ofNat n+1)
    (h : Near (Int.ofNat n+1) x y) : Near k x y :=
  ⟨fun b => h.1 (tri b (rightScale ((gap _ _).mp (RelationalTail.pos p b)) e)),
   fun b => h.2 (tri b (rightScale ((gap _ _).mp (RelationalTail.pos p b)) e))⟩

-- The same pair estimate works even for different output-precision
-- indices. There is no common cutoff for individual ordinate names.
theorem pair {m : Nat} (sx : Supply (atPoint F x)) (sy : Supply (atPoint F y))
    (hk : 0<k) (pn : 2*(2*k)≤Int.ofNat n+1) (pm : 2*k≤Int.ofNat m+1)
    (h : Sat (graph F n) x u) (g : Sat (graph F m) y v)
    (d : Close (2*(2*k)) (atPoint F x) (atPoint F y)) : Near k u v := by
  obtain ⟨i,f⟩ := stable h
  obtain ⟨j,w⟩ := stable g
  obtain ⟨r,c⟩ := d
  obtain ⟨p,l⟩ := sx (i+r)
  obtain ⟨q,t⟩ := sy (j+r)
  have b := mulPos (positive 1) hk
  have l' := relax (mulPos (positive 1) b) pn (f p (lower_cutoff (Nat.le_add_right _ _) l))
  have t' := relax b pm (w q (lower_cutoff (Nat.le_add_right _ _) t))
  have pq := c _ _ (lower_cutoff (Nat.le_add_left _ _) l) (lower_cutoff (Nat.le_add_left _ _) t)
  exact near (near l' pq) ⟨t'.2,t'.1⟩

def Local (F : Value → Family) (a b : Value) :=
  ∀ k : Int, 0<k → LebesgueMargin.Local a b
    (fun x y => Close k (atPoint F x) (atPoint F y))

def Uniform (G : Nat → Value → Value → Prop) (a b : Value) :=
  ∀ j : Int, 0<j → ∃ N m : Nat, ∀ n r, N≤n → N≤r → ∀ x y u v : Value,
    InWindow x a b → InWindow y a b → Sat (G n) x u → Sat (G r) y v →
    ¬ Sep (Int.ofNat m+1) x y → ¬ Sep (Int.ofNat m+1) y x →
    j*(u.v*v.d-v.v*u.d) ≤ u.d*v.d

theorem uniform (ab : le a b) (bar : GaugeBar.Bar a b) (d : Valid F a b)
    (c : Local F a b) : Uniform (graph F) a b := by
  intro j hj
  have t := mulPos (positive 1) hj
  have w : 0<2*(2*j) := mulPos (positive 1) t
  obtain ⟨N,e⟩ := oneRep w
  obtain ⟨k,p,h⟩ := LebesgueMargin.number ab bar (c _ w)
  obtain ⟨m,f⟩ := oneRep p
  rw [f] at h
  refine ⟨N,m,?_⟩
  intro n r zn zr x y u v ix iy hx hy l q
  have pn : 2*(2*j)≤Int.ofNat n+1 := by rw [e];exact castLe (Nat.succ_le_succ zn)
  have pr : 2*(2*j)≤Int.ofNat r+1 := by rw [e];exact castLe (Nat.succ_le_succ zr)
  have pp : 2*j≤2*(2*j) := by
    have z := rightScale t (show (1:Int)≤2 from positive 1)
    rw [Int.one_mul] at z
    exact z
  have near' := pair (d x ix).1 (d y iy).1 hj pn (tri pp pr) hx hy (h x y ix iy l q)
  rw [timesComm u.d v.d]
  exact order (fun bad => near'.2 (weak bad))

#print axioms every
#print axioms supply
#print axioms stable
#print axioms pair
#print axioms uniform
end ReadingLevels
