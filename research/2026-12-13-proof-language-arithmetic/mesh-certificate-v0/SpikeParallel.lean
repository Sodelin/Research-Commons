import SpikeCompose
set_option autoImplicit false
namespace Spike.Stack
open ModulusZone (Value)
open AdjacentSplice (Same)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Sep Supply Cauchy Family lower_cutoff Lower Upper)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open GaugeReplay (carryAdd)
open NamedGraph (Agree)
open RateGate (Ready)
open FamilyFTC (shiftSep)
open CutHost (Point rat less)
open RealGrid (guess)
open ClosureTag (Inside)
open MovingWindow (atom)
open WindowSlope (le)
open GaugeLedger (unit)
variable {a b x y z u v t w d e : Value} {k i j m : Int} {n : Nat}
variable {A B X Y Z T : Point} {l r p q : Value} {F J K : Data}
variable {I O : Type} {c : I → Value} {f : O → Value}

open PiecewiseMesh (pair assemble)
variable {U V W : Point} {D : Data}

-- Sum on a common tag: all recodings of the completed sum are allowed.
def Adds (X Y Z : Point) := ∀ p,
  (Lower (pair (guess X) (guess Y)) p ↔ Z.L p) ∧
  (Upper (pair (guess X) (guess Y)) p ↔ Z.U p)

theorem adds (X Y : Point) : ∃ Z, Adds X Y Z := by
  have s := PiecewiseMesh.supply.mpr (And.intro (RealGrid.supply X) (RealGrid.supply Y))
  have c := PiecewiseMesh.close (RealGrid.ready X).2 (RealGrid.ready Y).2
  exact ⟨CutHost.value (CleanCut.cut s c),fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩

theorem sum_corner (f : Adds X Y Z) (g : Adds U V W)
    (r : Radius X U d) (s : Radius Y V e) (l : Z.L p) (h : W.U q) :
    le p (add q (add d e)) := by
  obtain ⟨i,hi,n,c⟩ := (f p).1.mpr l
  obtain ⟨j,hj,m,k⟩ := (g q).2.mpr h
  obtain ⟨x,u,a,b,z⟩ := r (n+m)
  obtain ⟨y,v,a',b',t⟩ := s (n+m)
  have f' := weak (RelationalTail.pos hi (c _ (lower_cutoff (Nat.le_add_right _ _) (assemble a a'))))
  have g' := weak (RelationalTail.pos hj (k _ (lower_cutoff (Nat.le_add_left _ _) (assemble b b'))))
  exact transV f' (transV (combine z t).1 (both g' (refl _)))

theorem sum_radius (f : Adds X Y Z) (g : Adds U V W)
    (r : Radius X U d) (s : Radius Y V e) : Radius Z W (add d e) := by
  have h := both (radius_nn r) (radius_nn s)
  rw [ze] at h
  exact from_corners h (fun _ _ => sum_corner f g r s)
    (fun _ _ => sum_corner g f (reverse_radius r) (reverse_radius s))

def superpose (F J : Data) : Data :=
  fun T Z => ∃ X Y, F T X ∧ J T Y ∧ Adds X Y Z

theorem parallel_level {hi : 0<i} {hj : 0<j} {hk : 0<k}
    (slack : le (add (unit hi) (unit hj)) (unit hk))
    (p : Level F J d hi) (q : Level K D e hj) :
    Level (superpose F K) (superpose J D) (add d e) hk := by
  obtain ⟨I,a,c,G,f,u,g,l⟩ := p
  obtain ⟨O,b,m,H,r,v,h,t⟩ := q
  refine ⟨I ⊕ O,union a b,union c m,
    fun T Z W => ∃ X Y U V, G T X U ∧ H T Y V ∧ Adds X Y Z ∧ Adds U V W,
    ?_,?_,union_bound g h,?_⟩
  · rintro T Z ⟨X,Y,x,y,z⟩
    obtain ⟨U,j,a⟩ := f _ _ x
    obtain ⟨V,d,b⟩ := r _ _ y
    obtain ⟨W,w⟩ := adds U V
    exact ⟨W,⟨U,V,j,d,w⟩,X,Y,U,V,a,b,z,w⟩
  · intro i
    cases i with
    | inl i => exact u i
    | inr i => exact v i
  rintro T Z W ⟨X,Y,U,V,j,i,z,w⟩
  obtain ⟨_,x,p,g,s⟩ := l _ _ _ j
  obtain ⟨_,y,q,h,a⟩ := t _ _ _ i
  obtain ⟨_,c,o⟩ := merge_packets p q g h
  refine ⟨_,_,c,o,relax (sum_radius z w s a) ?_⟩
  rw [exchange]
  exact both slack (refl _)

theorem Levels.parallel (f : Levels F J) (g : Levels K D) :
    Levels (superpose F K) (superpose J D) := by
  intro j hj
  obtain ⟨_,p⟩ := f _ (mulPos (positive 1) hj)
  obtain ⟨_,q⟩ := g _ (mulPos (positive 1) hj)
  exact ⟨_,parallel_level (asle (half_allowance hj)) p q⟩

#print axioms adds
#print axioms sum_corner
#print axioms sum_radius
#print axioms parallel_level
#print axioms Levels.parallel
end Spike.Stack
