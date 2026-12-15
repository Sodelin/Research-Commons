import SpikePost
import CircleCover
set_option autoImplicit false
namespace Spike.Stack.Twin
open ModulusZone (Value)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Supply Family)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open RateGate (Ready)
open CutHost (Point less)
open RealGrid (Tagged)
open MovingWindow (atom)
open WindowSlope (le area)
variable {a b x y d : Value} {k i j : Int} {n m : Nat}
variable {X Y A B T M : Point} {F J : Data} {P Q : Value → Prop} {S : Family}

open RelationalTail (Sep Upper Lower lower_cutoff)
open GaugeLedger (unit)
open MovingSeam (PlusCuts)
open RealGrid (score Fine)
open PrimitiveIncrement (difference)
open PiecewiseMesh (pair)
variable {C D : Point} {L R U V W : Family}

namespace Secant
open RealGrid (guess)
open SignedQuotient (rate)
open NamedGraph (Agree)
open MetricChart (Close)
open MovingWindow (Near)
open AdjacentSplice (delta)
variable {H : Point → Family}

namespace Strip
open AdjacentSplice (Same)
open GaugeReplay (carryLe carryAdd)
variable {u v w z : Value}

variable {s : List Band} {b₀ : Band}

open CutHost (rat)
open FamilyFTC (shiftSep)
open GaugeReplay (carrySep)

variable {K : Data} {t : List Band}

namespace Survey
variable {Z : Point}

namespace Scatter
variable {hi : 0<i} {hk : 0<k} {p q : Value}


namespace Transform
open OrientedCut (neg involution)
variable {m : Int} {R₀ : Data}


namespace Lattice
open CircleCover (reflect)
variable {f g : Point → Point}

-- We compare only rational bounds, never the two represented points.
def sup (A B : Point) : Point where
  L x := A.L x ∨ B.L x
  U x := A.U x ∧ B.U x
  core := by
    constructor
    · rintro p (l|l) r
      · exact A.core.apart p l r.1
      exact B.core.apart p l r.2
    · intro p q t
      rcases A.core.locate p q t with a|a
      · exact .inl (.inl a)
      rcases B.core.locate p q t with b|b
      · exact .inl (.inr b)
      exact .inr ⟨a,b⟩
    · rintro p (h|h)
      · obtain ⟨q,t,v⟩ := A.core.left p h
        exact ⟨q,t,.inl v⟩
      obtain ⟨q,t,v⟩ := B.core.left p h
      exact ⟨q,t,.inr v⟩
    rintro q ⟨a,b⟩
    obtain ⟨u,l,p⟩ := A.core.right q a
    obtain ⟨v,r,t⟩ := B.core.right q b
    by_cases h : u.v*v.d<v.v*u.d
    · exact ⟨v,r,CutAudit.up A.core (weak h) p,t⟩
    exact ⟨u,l,p,CutAudit.up B.core (order h) t⟩
  left := by
    obtain ⟨p,t⟩ := A.left
    exact ⟨p,.inl t⟩
  right := by
    obtain ⟨u,p⟩ := A.right
    obtain ⟨v,t⟩ := B.right
    by_cases h : u.v*v.d<v.v*u.d
    · exact ⟨v,CutAudit.up A.core (weak h) p,t⟩
    exact ⟨u,p,CutAudit.up B.core (order h) t⟩

def inf (A B : Point) := reflect (sup (reflect A) (reflect B))
def absolute (A : Point) := sup A (reflect A)
def clip (P Q A : Point) := sup P (inf Q A)
def relates (f : Point → Point) : Data := fun A C => CutHost.Same C (f A)
def image (f : Point → Point) (F : Data) : Data :=
  fun T C => ∃ A, F T A ∧ relates f A C

theorem unit_gain (x : Value) : le x (pump 1 x) := by
  dsimp only [le,pump]
  rw [Int.one_mul]
  exact refl _

theorem unchanged : Lip (relates id) 1 := by
  intro A B C D c d x y h k _
  exact ⟨x,y,.inl ⟨(c _).2.mp h,(d _).1.mp k⟩,unit_gain _⟩

theorem constant (Z : Point) : Lip (relates (fun _ => Z)) m := by
  intro A B C D c d x y h k o
  exact False.elim (noLt (weak (CutAudit.separated Z.core ((d _).1.mp k) ((c _).2.mp h))) o)

theorem reversed (u : Lip (relates f) m) : Lip (relates (fun A => reflect (f A))) m := by
  intro A B C D c d x y h k o
  obtain ⟨a,b,v,p⟩ := u B A (f B) (f A) (identity _) (identity _)
    (neg y) (neg x) ((d _).1.mp k) ((c _).2.mp h) (Directed.reverse_order o)
  have eq : width (neg y) (neg x)=width x y := by
    unfold width
    rw [involution,symV]
  rw [eq] at p
  exact ⟨a,b,v.symm,p⟩

theorem maximum (u : Lip (relates f) m) (v : Lip (relates g) m) :
    Lip (relates (fun A => sup (f A) (g A))) m := by
  intro A B C D c d x y h k o
  have t : (f A).U x ∧ (g A).U x := (c _).2.mp h
  have s : (f B).L y ∨ (g B).L y := (d _).1.mp k
  rcases s with a|a
  · exact u A B (f A) (f B) (identity _) (identity _) x y t.1 a o
  exact v A B (g A) (g B) (identity _) (identity _) x y t.2 a o

theorem minimum (u : Lip (relates f) m) (v : Lip (relates g) m) :
    Lip (relates (fun A => inf (f A) (g A))) m :=
  reversed (maximum (reversed u) (reversed v))

theorem absolute_lip : Lip (relates absolute) 1 :=
  maximum unchanged (reversed unchanged)

theorem clip_lip (P Q : Point) : Lip (relates (clip P Q)) 1 :=
  maximum (constant _) (minimum (constant _) unchanged)

theorem nonnegative (A : Point) : ¬(absolute A).U (atom 0) := by
  rintro ⟨u,l⟩
  exact A.core.apart (atom 0) l u

theorem positive_side (h : ¬A.U (atom 0)) : CutHost.Same (absolute A) A := by
  apply CutHost.tight
  · rintro ⟨p,⟨x,_⟩,y⟩
    exact A.core.apart p y x
  rintro ⟨p,x,y|y⟩
  · exact A.core.apart p y x
  apply h
  by_cases e : (atom 0).v*p.d<p.v*(atom 0).d
  · exact CutAudit.up A.core (Directed.flip (x:=atom 0) (y:=p) (weak e)) y
  exact CutAudit.up A.core (order e) x

theorem negative_side (h : ¬A.L (atom 0)) : CutHost.Same (absolute A) (reflect A) := by
  apply CutHost.tight
  · rintro ⟨p,⟨_,x⟩,y⟩
    exact (reflect A).core.apart p y x
  rintro ⟨p,x,y|y⟩
  · apply h
    by_cases e : (atom 0).v*p.d<p.v*(atom 0).d
    · exact CutAudit.down A.core (weak e) y
    exact CutAudit.down A.core (Directed.flip (x:=p) (y:=atom 0) (order e)) x
  exact (reflect A).core.apart p y x


theorem congruent (hm : 0<m) (h : Lip (relates f) m) (e : CutHost.Same A B) :
    CutHost.Same (f A) (f B) := by
  have once {A B : Point} (g : CutHost.Same A B) : ¬less (f A) (f B) := by
    rintro ⟨q,u,v⟩
    obtain ⟨p,t,r⟩ := (f A).core.right q u
    obtain ⟨x,y,c,j⟩ := h A B (f A) (f B) (identity _) (identity _) p q r v t
    have yx : lt y x := by
      rcases c with ⟨s,l⟩|⟨s,l⟩
      · exact CutAudit.separated A.core ((g _).1.mpr l) s
      exact CutAudit.separated B.core ((g _).1.mp l) s
    have s : Sep (p.d*q.d) p q := by
      have w := scale (mulPos p.pos q.pos) (show 1≤delta q p from (gap _ _).mp t)
      rw [timesComm _ 1,Int.one_mul] at w
      exact w
    exact noLt (weak yx) (RelationalTail.pos (mulPos (mulPos p.pos q.pos) hm)
      (pull (mulPos p.pos q.pos) s j))
  exact CutHost.tight (once e) (once (fun t => ⟨(e t).1.symm,(e t).2.symm⟩))

theorem lifts (F : Data) (f : Point → Point) (X Y : Point) :
    Lifts F (image f F) (relates f) X Y := fun _ _ _ h => h

theorem sends (F : Data) (f : Point → Point) (X Y : Point) :
    Sends F (image f F) (relates f) X Y :=
  fun _ A _ h => ⟨f A,⟨A,h,identity _⟩,identity _⟩

theorem map_ready (hm : 0<m) (h : Lip (relates f) m) (r : Ready (ordinary F X Y)) :
    Ready (ordinary (image f F) X Y) :=
  post hm h (lifts _ _ _ _) (sends _ _ _ _) r

theorem abs_ready (r : Ready (ordinary F X Y)) :
    Ready (ordinary (image absolute F) X Y) := map_ready (positive 0) absolute_lip r

theorem clip_ready (P Q : Point) (r : Ready (ordinary F X Y)) :
    Ready (ordinary (image (clip P Q) F) X Y) := map_ready (positive 0) (clip_lip _ _) r

#print axioms congruent
#print axioms lifts
#print axioms sends
#print axioms map_ready
#print axioms abs_ready
#print axioms clip_ready
#print axioms sup
#print axioms unit_gain
#print axioms unchanged
#print axioms constant
#print axioms reversed
#print axioms maximum
#print axioms minimum
#print axioms absolute_lip
#print axioms clip_lip
#print axioms nonnegative
#print axioms positive_side
#print axioms negative_side
end Lattice
end Transform
end Scatter
end Survey
end Strip
end Secant
end Spike.Stack.Twin
