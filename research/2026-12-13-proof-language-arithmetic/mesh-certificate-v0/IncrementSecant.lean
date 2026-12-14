import IncrementCut
set_option autoImplicit false
namespace IncrementFTC
open ModulusZone (Value)
open AdjacentSplice (Same delta)
open WindowSlope (le area)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open PrimitiveChord (Error merge)
open GaugeLedger (unit)
open RelationalTail (Late Sep Supply Cauchy)
open OrdinaryTag (Sum ordinary)
open MovingWindow (Near)
open RationalAnchor (At)
open RationalDensity (Dense Graph)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open CutShape (IsCut)
open GaugeReplay (carryLe carryAdd)
variable {a b x y z u v t w : Value} {k j m : Int} {G : Graph} {D : Changes}

open RawRatio (rising)
private theorem scaleLe {l : Value} (xy : le x y) (lu : le l u) : le (area x y l) (area x y u) := by
  have h : 0≤delta y x := by
    have c := orderJoin xy (refl (-(x.v*y.d)))
    rw [inverse] at c
    exact c
  have f : delta y x * (l.v*u.d) ≤ delta y x * (u.v*l.d) := by
    by_cases p : 0<delta y x
    · exact scale p lu
    rw [anti (order p) h,zeroTimes,zeroTimes]
    exact refl _
  have q := scale (mulPos y.pos x.pos) f
  dsimp only [le,area]
  simp only [slide,timesComm,switch] at q ⊢
  exact q


private theorem error {l : Value} (p : 0<j) (g : ¬Sep j l u) : le u (add l (unit p)) := by
  have h := order (fun e => g (weak e))
  unfold le
  dsimp only [add,AdjacentSplice.plus,unit]
  rw [timesSub] at h
  have e := orderJoin h (refl (j*(l.v*u.d)))
  rw [Int.sub_eq_add_neg,asc,comm (-_),inverse,Int.add_zero] at e
  rw [distributeLeft,Int.one_mul]
  simp only [slide,timesComm,switch] at e ⊢
  rw [comm]
  exact e


theorem weight {hk : 0<k} (xy : le x y) (eq : Same (area x y z) w)
    (h : Near k z v) : Error hk x y w (area x y v) := by
  have a := scaleLe xy (error hk h.2)
  have b := scaleLe xy (error hk h.1)
  exact ⟨carryLe eq (GaugeLedger.linear _ _ _ _) a,
    carryLe rfl (AdjacentSplice.same_trans (GaugeLedger.linear _ _ _ _) (carryAdd eq rfl)) b⟩

-- All distinct endpoints are tested using the *actual* secant. No division
-- is performed on coincident coordinates.
def Secants (D : Changes) (G : Graph) (a b : Value) :=
  ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧
    ∀ x y t w v, le a x → ∀ xy : lt x y, le y b → ¬Sep m x y →
      (t=x ∨ t=y) → D x y w → G t v → Near k (rising x y w xy) v

def Flat (D : Changes) (a b : Value) :=
  ∀ x y w, le a x → Same x y → le y b → D x y w → w.v=0

theorem modulus (h : Secants D G a b) (f : Flat D a b) : Modulus D G a b := by
  intro k hk
  obtain ⟨m,hm,p⟩ := h k hk
  refine ⟨m,hm,?_⟩
  intro x y t w v ax xy yb small edge d g
  by_cases c : x.v*y.d < y.v*x.d
  · exact weight xy ((RawRatio.rising_iff c).mp rfl) (p _ _ _ _ _ ax c yb small edge d g)
  have z := anti xy (order c)
  have e : Same (area x y v) w := by
    dsimp only [Same,area,delta]
    rw [z,Int.sub_eq_add_neg,inverse,zeroTimes,zeroTimes,f _ _ _ ax z yb d,zeroTimes]
  have i : ¬Sep k v v := fun bad => noLt (refl _) (RelationalTail.pos hk bad)
  exact weight xy e ⟨i,i⟩

-- No global choice of endpoint value. All readouts for both endpoints
-- may be chosen independently and only one seam readout is needed per split.
def changes (P : Graph) : Changes := fun x y w =>
  ∃ p q, P x p ∧ P y q ∧ w=add q (neg p)

def Total (P : Graph) (a b : Value) :=
  ∀ x, le a x → le x b → ∃ p, P x p

variable {P : Graph}

theorem refine_graph (s : Total P a b) : Refinable (changes P) a b := by
  rintro x y t _ ax _ yb xt ty ⟨p,q,h,f,rfl⟩
  have l : le a t := by
    apply unscale x.pos
    have m := scale t.pos ax
    have n := scale a.pos xt
    simp only [slide,timesComm,switch] at m n ⊢
    exact tri m n
  have r : le t b := by
    apply unscale y.pos
    have m := scale b.pos ty
    have n := scale t.pos yb
    simp only [slide,timesComm,switch] at m n ⊢
    exact tri m n
  obtain ⟨u,g⟩ := s _ l r
  exact ⟨_,_,⟨p,u,h,g,rfl⟩,⟨u,q,g,f,rfl⟩,CrossingChord.undo rfl _ _⟩

theorem graph (ab : lt a b) (s : Total P a b) (f : Flat (changes P) a b)
    (h : Secants (changes P) G a b) (g : Dense G a b)
    (ax : le a x) (xy : lt x y) (yb : le y b) (p : P x u) (q : P y v) :
    Supply (ordinary G x y) ∧ IsCut (ordinary G x y) ∧
      At (ordinary G x y) (add v (neg u)) := by
  obtain ⟨l,i⟩ := s _ (refl _) (weak ab)
  obtain ⟨r,j⟩ := s _ (weak ab) (refl _)
  obtain ⟨_,c,d,e⟩ := reverse ab (refine_graph s) (modulus h f) ⟨l,r,i,j,rfl⟩ g ax xy yb
  exact ⟨c,d,e _ ⟨u,v,p,q,rfl⟩⟩

#print axioms weight
#print axioms modulus
#print axioms refine_graph
#print axioms graph
end IncrementFTC
