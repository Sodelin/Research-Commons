import SpikeRadius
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

theorem relax (h : Radius X Y d) (s : le d e) : Radius X Y e := by
  intro n
  obtain ⟨v,w,l,r,t⟩ := h n
  exact ⟨v,w,l,r,inflate t s⟩

theorem stationary (X : Point) : Radius X X (atom 0) := by
  intro n
  obtain ⟨v,h⟩ := RealGrid.supply X n
  exact ⟨v,v,h,h,rightward _ (refl _),rightward _ (refl _)⟩

theorem no_sources (h : ∀ T Z, F T Z → J T Z) (hk : 0<k) :
    Level F J (atom 0) hk := by
  refine ⟨Empty,(fun i => nomatch i),(fun i => nomatch i),fun _ Z W => Z=W,
    fun T Z z => ⟨Z,h T Z z,rfl⟩,(fun i => nomatch i),?_,?_⟩
  · intro P x p
    induction p with
    | empty => exact refl _
    | sing i => cases i
    | pair _ _ _ l r =>
      have g := both l r
      rw [ze] at g
      exact g
  rintro _ Z _ rfl
  refine ⟨_,_,.empty,fun _ h => False.elim h,relax (stationary Z) ?_⟩
  rw [symV,ze]
  dsimp only [le,atom,unit]
  rw [zeroTimes,Int.one_mul]
  exact weak (positive 0)

theorem compose_level {hi : 0<i} {hj : 0<j} {hk : 0<k}
    (slack : le (add (unit hi) (unit hj)) (unit hk))
    (p : Level F J d hi) (q : Level J K e hj) : Level F K (add d e) hk := by
  obtain ⟨I,a,c,G,f,u,g,l⟩ := p
  obtain ⟨O,b,m,H,r,v,h,t⟩ := q
  refine ⟨I ⊕ O,union a b,union c m,
    fun T X Z => ∃ Y, G T X Y ∧ H T Y Z,?_,?_,union_bound g h,?_⟩
  · intro T X z
    obtain ⟨Y,y,j⟩ := f _ _ z
    obtain ⟨Z,w,i⟩ := r _ _ y
    exact ⟨Z,w,Y,j,i⟩
  · intro i
    cases i with
    | inl i => exact u i
    | inr i => exact v i
  rintro T X Z ⟨Y,j,i⟩
  obtain ⟨_,x,p,g,s⟩ := l _ _ _ j
  obtain ⟨_,y,q,h,w⟩ := t _ _ _ i
  obtain ⟨_,z,o⟩ := merge_packets p q g h
  refine ⟨_,_,z,o,relax (triangle s w) ?_⟩
  rw [exchange]
  exact both slack (refl _)

theorem half_allowance (hj : 0<j) :
    Same (add (unit (mulPos (positive 1) hj)) (unit (mulPos (positive 1) hj))) (unit hj) := by
  have t (x : Int) : x+x=2*x := by
    change x+x=(1+1)*x
    rw [distributeLeft,Int.one_mul]
  dsimp only [Same,add,AdjacentSplice.plus,unit]
  rw [Int.one_mul,Int.one_mul,t,timesComm 2 (_*j),slide]
  rfl

theorem doubled (hj : 0<j) (p : Level F J d (mulPos (positive 1) hj))
    (q : Level J K e (mulPos (positive 1) hj)) : Level F K (add d e) hj :=
  compose_level (asle (half_allowance hj)) p q

theorem Levels.refl (F : Data) : Levels F F :=
  fun _ hk => ⟨_,no_sources (fun _ _ x => x) hk⟩

theorem Levels.trans (f : Levels F J) (g : Levels J K) : Levels F K := by
  intro j hj
  obtain ⟨_,p⟩ := f _ (mulPos (positive 1) hj)
  obtain ⟨_,q⟩ := g _ (mulPos (positive 1) hj)
  exact ⟨_,doubled hj p q⟩

#print axioms relax
#print axioms stationary
#print axioms no_sources
#print axioms compose_level
#print axioms half_allowance
#print axioms doubled
#print axioms Levels.refl
#print axioms Levels.trans
end Spike.Stack
