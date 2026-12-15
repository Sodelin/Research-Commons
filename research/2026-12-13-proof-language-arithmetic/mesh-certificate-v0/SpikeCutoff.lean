import SpikeMargin
set_option autoImplicit false
namespace Spike.Stack.Twin
open ModulusZone (Value)
open AdjacentSplice (Same)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Sep Supply Cauchy Family lower_cutoff Lower Upper)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open RateGate (Ready)
open FamilyFTC (shiftSep)
open CutHost (Point)
open WindowSlope (le)
open GridReadout (Tube)
variable {x y p q u v z a b : Value} {k i j m : Int} {n : Nat}
variable {X Y : Point} {F J : Data} {L R S U V W : Family}

-- Only a single directed comparison between two specified mesh levels.
-- The same levels work for the marginal; no minimum fineness is imposed.
theorem project {a b : Nat} (hk : 0<k) (e : k<j) (s : Rich J X Y)
    (d : ∀ z w, read F J X Y a z → read F J X Y b w → ¬Sep j z w)
    (l : ordinary F X Y a x) (u : ordinary F X Y b y) :
    ¬Sep k x y := by
  obtain ⟨L,g,t⟩ := l
  obtain ⟨U,h,v⟩ := u
  have hj := tri hk (weak e)
  intro bad
  apply cross_menu (menu g) (menu h) s
  rintro ⟨R,V,⟨S,p⟩,⟨W,q⟩,r⟩
  obtain ⟨x',y',a',b',gap⟩ := r.close_test (mulPos hk hj)
  obtain ⟨_,_,sr,st⟩ := unzip p
  obtain ⟨_,_,wr,wt⟩ := unzip q
  obtain ⟨z,zt,zx⟩ := raise (positive a) sr st t a'
  obtain ⟨w,wu,yw⟩ := lower (positive b) wr wt v b'
  have small : ¬Sep j (add x x') (add y y') := fun g =>
    d z w ⟨_,_,_,p,zt⟩ ⟨_,_,_,q,wu⟩ (CutMesh.left hj zx (CutMesh.right hj yw g))
  have f := residual hk e ((shiftSep _ _ x' _).mpr bad) small
  rw [symV y y',symV y x'] at f
  exact gap ((shiftSep _ _ _ _).mp f)

def Diameter (L : Family) (k : Int) (n : Nat) :=
  ∀ x y, Late L n x → Late L n y → ¬Sep k y x

theorem marginal (hk : 0<k) (e : k<j) (s : Rich J X Y)
    (h : Diameter (read F J X Y) j n) : Diameter (ordinary F X Y) k n := by
  rintro x y ⟨b,l,x'⟩ ⟨a,r,y'⟩
  exact project hk e s (fun _ _ u v => h _ _ ⟨b,l,v⟩ ⟨a,r,u⟩) y' x'

theorem twin_rate (s : Supply (read F J X Y)) (hk : 0<k) (e : k<j)
    (h : Diameter (read F J X Y) j n) :
    Diameter (ordinary F X Y) k n ∧ Diameter (ordinary J X Y) k n := by
  obtain ⟨f,g⟩ := supplied.mp s
  refine ⟨marginal hk e (fun _ _ l p u => Path.interior_tag g l p u) h,
    marginal hk e (fun _ _ l p u => Path.interior_tag f l p u) ?_⟩
  rintro x y ⟨a,t,v⟩ ⟨b,u,w⟩
  exact h _ _ ⟨a,t,commutes _ _ _ _ _ _ v⟩ ⟨b,u,commutes _ _ _ _ _ _ w⟩

-- A supplied modulus transports literally by precomposing k ↦ k+1.
theorem inherit_rate (s : Supply (read F J X Y)) (cut : Int → Nat)
    (h : ∀ j, 0<j → Diameter (read F J X Y) j (cut j)) (hk : 0<k) :
    Diameter (ordinary F X Y) k (cut (k+1)) ∧
    Diameter (ordinary J X Y) k (cut (k+1)) :=
  twin_rate s hk (show k<k+1 from refl _) (h _ (tri hk (weak (show k<k+1 from refl _))))

#print axioms project
#print axioms marginal
#print axioms twin_rate
#print axioms inherit_rate
end Spike.Stack.Twin
