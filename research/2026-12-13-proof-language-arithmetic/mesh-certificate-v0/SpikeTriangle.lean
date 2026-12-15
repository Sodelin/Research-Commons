import SpikeLattice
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


/-- Every admitted ordinate has some legal upper control at that site.
No control is required on other ordinates of J. -/
def Envelopes (F J : Data) (A B : Point) :=
  ∀ T Z, Tagged A T B → F T Z → ∃ C, J T C ∧ ¬less C (absolute Z)

def Paired (S W : Family) :=
  ∀ n, ∃ x y, Late S n x ∧ Late W n y ∧ le x y ∧ le (neg x) y

theorem Paired.cell (o : less A B) (e : ¬less C (absolute Z)) :
    Paired (score A B Z) (score A B C) := by
  intro n
  obtain ⟨x,y,_,_,xy,x₁,y₁⟩ := outside (CutHost.asymm o) n
  obtain ⟨_,b,_,u,_,_,v⟩ := outside (A:=C) (B:=C) (fun h => CutHost.asymm h h) n
  obtain ⟨a,t,h⟩ := C.core.right b u
  have r : Z.U b ∧ Z.L (neg b) :=
    ((absolute Z).core.locate a b t).resolve_left (fun s => e ⟨a,h,s⟩)
  obtain ⟨z,_,w,_,l,d,f⟩ := interior_pair (A:=Z) (B:=Z)
    (fun s => CutHost.asymm s s) r.2 r.1 n
  have p := Directed.flip l
  rw [involution] at p
  refine ⟨area x y z,area x y b,⟨n,Nat.le_refl _,x,y,z,x₁,y₁,w,rfl⟩,
    ⟨n,Nat.le_refl _,x,y,b,x₁,y₁,v,rfl⟩,increase xy (transV (weak d) f),?_⟩
  rw [Directed.Sign.weight (f:=neg) (.inr rfl)]
  exact increase xy p

theorem Paired.sum (s : Paired S W) (t : Paired U V) :
    Paired (pair S U) (pair W V) := by
  intro n
  obtain ⟨x,y,a,b,e,f⟩ := s n
  obtain ⟨u,v,c,d,g,h⟩ := t n
  exact ⟨_,_,PiecewiseMesh.assemble a c,PiecewiseMesh.assemble b d,both e g,
    by rw [negative]; exact both f h⟩

theorem Envelopes.mesh (e : Envelopes F J A B) (h : Mesh F k A B S) :
    ∃ W, Mesh J k A B W ∧ Paired S W := by
  induction h with
  | @leaf A B T Z o t w r =>
    obtain ⟨C,f,g⟩ := e T Z w r
    exact ⟨_,.leaf o t w f,Paired.cell o g⟩
  | join l r a b =>
    obtain ⟨_,x,y⟩ := a (fun T Z t z => e T Z (grow_left t (ordered r)) z)
    obtain ⟨_,u,v⟩ := b (fun T Z t z => e T Z (grow_right (ordered l) t) z)
    exact ⟨_,.join x u,y.sum v⟩

-- Re-enter each fixed mesh score arbitrarily late to avoid spending
-- any extra tolerance on the two ordinary-stage tubes.
theorem Envelopes.test (e : Envelopes F J A B) (s : Supply (ordinary F A B))
    (h : Upper (ordinary J A B) q) :
    ¬(Lower (ordinary F A B) q ∨ Upper (ordinary F A B) (neg q)) := by
  obtain ⟨i,hi,n,g⟩ := h
  intro t
  have inner : ∃ m, ∀ k, m≤k → ∀ S, Mesh F (stage k) A B S →
      ∃ l, ∀ u, Late S l u → le q u ∨ le q (neg u) := by
    rcases t with ⟨j,hj,m,f⟩|⟨j,hj,m,f⟩
    · refine ⟨m,?_⟩
      intro k mk S a
      obtain ⟨x,_,⟨_,hx,l,u⟩,_,v,_⟩ := straddle (ready a) (positive k)
      have qx := RelationalTail.pos hj (f x ⟨k,mk,S,a,v⟩)
      exact ⟨l,fun _ z => .inl (transV (weak qx) (weak (RelationalTail.pos hx (u _ z))))⟩
    refine ⟨m,?_⟩
    intro k mk S a
    obtain ⟨_,x,_,⟨_,hx,l,u⟩,_,v⟩ := straddle (ready a) (positive k)
    have qx := Directed.reverse_order (RelationalTail.pos hj (f x ⟨k,mk,S,a,v⟩))
    rw [involution] at qx
    exact ⟨l,fun _ z => .inr (transV (weak qx) (Directed.flip
      (weak (RelationalTail.pos hx (u _ z)))))⟩
  obtain ⟨m,f⟩ := inner
  obtain ⟨_,r⟩ := s (m+n)
  obtain ⟨S,a,_⟩ := at_stage r
  obtain ⟨W,b,p⟩ := e.mesh a
  obtain ⟨l,u⟩ := f _ (Nat.le_add_right _ _) S a
  obtain ⟨_,y,_,⟨_,hy,d,w⟩,_,z⟩ := straddle (ready b) (positive (m+n))
  have yq := RelationalTail.pos hi (g y ⟨m+n,Nat.le_add_left _ _,W,b,z⟩)
  obtain ⟨u₀,v₀,tu,tv,uv,nv⟩ := p (l+d)
  have qu := u _ (lower_cutoff (Nat.le_add_right _ _) tu)
  have vy := RelationalTail.pos hy (w _ (lower_cutoff (Nat.le_add_left _ _) tv))
  exact noLt (transV (qu.elim (fun l => transV l uv) (fun l => transV l nv)) (weak vy)) yq

def integral (r : Ready (ordinary F A B)) : Point := CutHost.value (CleanCut.cut r.1 r.2)

theorem Envelopes.compare (e : Envelopes F J A B)
    (r : Ready (ordinary F A B)) (s : Ready (ordinary J A B)) :
    ¬less (integral s) (absolute (integral r)) := by
  rintro ⟨q,h,t⟩
  exact e.test r.1 h t

theorem triangle (r : Ready (ordinary F A B)) :
    ¬less (integral (abs_ready r)) (absolute (integral r)) := by
  apply Envelopes.compare
  exact fun _ Z _ z => ⟨absolute Z,⟨Z,z,identity _⟩,fun e => CutHost.asymm e e⟩

theorem subwindow (w : Ready (ordinary F X Y))
    (a : ¬less A X) (b : ¬less Y B) (o : less A B) :
    ∃ r : Ready (ordinary F A B), ∃ s : Ready (ordinary (image absolute F) A B),
      ¬less (integral s) (absolute (integral r)) := by
  obtain ⟨_,d,t⟩ := finite_test.mp w
  have r : Ready (ordinary F A B) := by
    refine finite_test.mpr ⟨o,d.inside a b,?_⟩
    intro k hk
    obtain ⟨n,z⟩ := t k hk
    exact ⟨n,z.restrict d a b (fun _ _ e => e) (Nat.le_refl _)⟩
  exact ⟨r,abs_ready r,triangle r⟩

#print axioms Paired.cell
#print axioms Paired.sum
#print axioms Envelopes.mesh
#print axioms Envelopes.test
#print axioms integral
#print axioms Envelopes.compare
#print axioms triangle
#print axioms subwindow
end Lattice
end Transform
end Scatter
end Survey
end Strip
end Secant
end Spike.Stack.Twin

