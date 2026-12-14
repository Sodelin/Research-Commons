import CircleReadout
set_option autoImplicit false
namespace CircleSigned
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep Late Cauchy Supply Family)
open CutHost (Point rat)
open WindowSlope (le area)
open MovingWindow (atom)
open CircleChart (X Y sq point nonneg scale0 trans inversePoint stock_pos)
open CircleCompletion (Weak Up Down)
open SimplePole (mag)
variable {A B T U : Point} {x y t r s u v : Value} {a b d k n : Int}


def SignedSnap (k : Int) (X : Point) (x : Value) :=
  le (atom (-1)) x ∧ le x (atom 1) ∧ Up k X x ∧ Down k X x

abbrev Snap := SignedSnap

def Domain (X : Point) := Weak (rat (atom (-1))) X ∧ Weak X (rat (atom 1))
def Valid (x : Value) := le (atom (-1)) x ∧ le x (atom 1)

theorem valid_iff : Valid t ↔ -t.d≤t.v ∧ t.v≤t.d := by
  dsimp only [Valid,le,atom]
  rw [timesComm (-1),timesNeg,timesComm t.d 1,Int.one_mul,timesComm t.v,Int.one_mul]

theorem trim (g : 0<k) (w : k≤n) (h : Snap n A x) : Snap k A x := by
  have m {a b : Value} (e : Sep k a b) : Sep n a b :=
    tri e (rightScale ((gap _ _).mp (RelationalTail.pos g e)) w)
  obtain ⟨l,u,⟨v,b,d⟩,t,c,p⟩ := h
  exact ⟨l,u,⟨v,b,mt m d⟩,t,c,mt m p⟩

def Norm (A B : Point) := ∀ k : Int, 0<k → ∃ n : Int, 0<n ∧
  ∀ x y, Snap n A x → Snap n B y →
    MovingWindow.Near k (CircleCartesian.norm x y) (atom 1)

theorem nearer (hk : 0<k) (a : Snap (2*k) A x) (b : Snap (2*k) A y) :
    ¬Sep k x y := by
  obtain ⟨u,s,d⟩ := a.2.2.1
  obtain ⟨l,r,f⟩ := b.2.2.2
  exact fun h => f (CutMesh.left (mulPos (positive 1) hk) (weak (CutAudit.separated A.core r s))
    ((RelationalTail.split h u).resolve_left d))


theorem fix (hk : 0<k) (l : le (atom (-1)) x) (u : le x (atom 1)) : Snap k (rat x) x := by
  obtain ⟨a,b,t,v,h,f,g⟩ := ClosureTag.estimate_rat x hk
  exact ⟨l,u,⟨b,v,fun s => h (CutMesh.left hk f s)⟩,
    a,t,fun s => h (CutMesh.right hk g s)⟩


open CircleCompletion (clamp down up)
theorem sample (d : Domain A) (hk : 0<k) : ∃ x, Snap k A x := by
  have w : le (atom (-1)) (atom 1) := show (-1:Int)≤1 by decide
  obtain ⟨x,a,b,v⟩ := clamp hk w (down d.1 (fix hk (refl _) w).2.2.2)
    (up d.2 (fix hk w (refl _)).2.2.1)
  exact ⟨x,a,b,v⟩


theorem nonnegative (h : CircleCompletion.Snap k A x) : Snap k A x :=
  ⟨trans (show le (atom (-1)) (atom 0) from (show (-1:Int)≤0 by decide)) h.1,h.2⟩

#print axioms valid_iff
#print axioms trim
#print axioms nearer
#print axioms fix
#print axioms sample
#print axioms nonnegative
end CircleSigned
