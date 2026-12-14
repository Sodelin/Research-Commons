import JetCells
import LeastCount
set_option autoImplicit false
namespace JetFTC
open ReverseResidual1943
open ModulusZone (Value)
open RationalProgram (Form Safe eval verify sound Tree)
open PoleFixture (In)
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
variable {a b x y z u v t : Value} {f : Form} {tree : Tree} {k j : Int}

open RationalProgram.Fixed (index optimal interior)
open RationalAnchor (At)
open RationalDensity (Dense Graph)
open MixedMesh (stage)
open SignedOrderCore (positive refl weak)
open CutShape (IsCut)

def cutoff (a b : Value) (f : Form) (k : Int) := stage (index a b k) * gain a b f
theorem cutoff_pos (h : Safe a b f) (k : Int) : 0<cutoff a b f k :=
  Int.mul_pos (positive _) (gain_pos h)

-- One uniform mesh test over all rational subwindows. The endpoint codes
-- need not be normalized or on a common stock.
theorem direct (cert : verify a b tree f=true) (ab : lt a b) (hk : 0<k)
    (fine : cutoff a b f k ≤ j)
    (ax : le a x) (yb : le y b) (s : Sum (derivative f) j x y v) :
    Near k v (inc f x y) := by
  have p : 0<stage (index a b k) := positive _
  have e := weighted_sum cert p fine ax yb s
  have t := interior hk ax yb (optimal ab hk).1.2
  rw [Int.mul_comm x.d y.d] at t
  exact ⟨GaugeLedger.small hk p t e.1,GaugeLedger.small hk p t e.2⟩

theorem late (cert : verify a b tree f=true) (ab : lt a b) (hk : 0<k)
    (ax : le a x) (yb : le y b)
    (s : Late (ordinary (derivative f) x y) (cutoff a b f k).toNat v) :
    Near k v (inc f x y) := by
  obtain ⟨i,q,g⟩ := s
  have r : cutoff a b f k ≤ stage i := by
    change cutoff a b f k ≤ (i:Int)+1
    omega
  exact direct cert ab hk r ax yb g

theorem dense (h : Safe a b f) (ax : le a x) (yb : le y b) :
    Dense (derivative f) x y := by
  intro t p q xt ty i j
  have at' : le a t := by
    apply SignedOrderCore.unscale x.pos
    have m := SignedOrderCore.scale t.pos ax
    have n := SignedOrderCore.scale a.pos xt
    simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at m n ⊢
    exact Int.le_trans m n
  have tb : le t b := by
    apply SignedOrderCore.unscale y.pos
    have m := SignedOrderCore.scale b.pos ty
    have n := SignedOrderCore.scale t.pos yb
    simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at m n ⊢
    exact Int.le_trans m n
  obtain ⟨v,e⟩ := graph h (x:=t) ⟨at',tb⟩
  exact ⟨t,v,xt,ty,i,j,e⟩

theorem cauchy (cert : verify a b tree f=true) (ab : lt a b) (ax : le a x) (yb : le y b) :
    Cauchy (ordinary (derivative f) x y) := by
  intro k hk
  have u : 0<2*k := Int.mul_pos (positive 1) hk
  refine ⟨(cutoff a b f (2*k)).toNat,?_⟩
  intro p q r s bad
  exact (RelationalTail.split bad (inc f x y)).elim
    (late cert ab u ax yb s).1 (late cert ab u ax yb r).2

theorem reverse (cert : verify a b tree f=true) (ab : lt a b)
    (ax : le a x) (xy : lt x y) (yb : le y b) :
    Supply (ordinary (derivative f) x y) ∧ IsCut (ordinary (derivative f) x y) ∧
      At (ordinary (derivative f) x y) (inc f x y) := by
  have s := OrdinaryTag.supply.mpr ⟨xy,dense (sound cert) ax yb⟩
  have c := cauchy cert ab ax yb
  refine ⟨s,CleanCut.cut s c,PrimitiveChord.anchor c ?_⟩
  intro n k hk
  obtain ⟨v,r⟩ := s (n+(cutoff a b f k).toNat)
  exact ⟨v,RelationalTail.lower_cutoff (Nat.le_add_right _ _) r,late cert ab hk ax yb
    (RelationalTail.lower_cutoff (Nat.le_add_left _ _) r)⟩

theorem whole (cert : verify a b tree f=true) (ab : lt a b) :
    At (ordinary (derivative f) a b) (inc f a b) :=
  (reverse cert ab (refl _) ab (refl _)).2.2

#print axioms cutoff_pos
#print axioms direct
#print axioms late
#print axioms dense
#print axioms cauchy
#print axioms reverse
#print axioms whole
end JetFTC
