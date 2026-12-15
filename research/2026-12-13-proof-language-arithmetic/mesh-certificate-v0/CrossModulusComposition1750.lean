import UniformTagReplacement1745
import GaugeBalls
set_option autoImplicit false
namespace CrossModulusComposition
open ModulusZone (Value)
open WindowSlope (le)
open RationalDensity (Graph Dense)
open MovingWindow (Near)
open UniformTagReplacement (In CrossMod)
open GaugeBalls (low high)
open SignedOrderCore PairArithmetic
variable {a b : Value} {A B C : Graph}

theorem dense_near (D : Dense B a b) {x : Value} (ix : In a b x)
    {j : Int} (hj : 0<j) : ∃ z v,In a b z ∧ B z v ∧ Near j x z := by
  have T : Near j x x := by
    have e := fun s : RelationalTail.Sep j x x=>noLt (refl _) (RelationalTail.pos hj s)
    exact ⟨e,e⟩
  have K := (GaugeBalls.interval (t:=x) hj).mpr T
  obtain ⟨z,v,L,R,P,Q,H⟩ := D x (low x j hj) (high x j hj) ix.1 ix.2 K.1 K.2
  have F := (GaugeBalls.interval (t:=x) hj).mp ⟨P,Q⟩
  exact ⟨z,v,⟨L,R⟩,H,F.2,F.1⟩

private theorem twice (j : Int) : 2*j=j+j := by
  rw [show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]

/-- Compose pairwise moduli without a single global ambient graph, a
    shared target tag, or a selector. Density supplies one intermediate
    witness only within the requested local rational neighborhood. -/
theorem compose (D : Dense B a b) (L : CrossMod A B a b) (R : CrossMod B C a b) :
    CrossMod A C a b := by
  intro j hj
  have J := mulPos (positive 1) hj
  obtain ⟨p,hp,F⟩ := L (2*j) J
  obtain ⟨q,hq,G⟩ := R (2*j) J
  let k := p+2*q
  have h2 := mulPos (positive 1) hq
  have W := FiniteModulusSum.int_sum p (2*q) hp h2
  have hk : 0<k := tri hp W.1
  refine ⟨k,hk,?_⟩
  intro x y u v ix iy P Q N
  obtain ⟨z,w,iz,Z,T⟩ := dense_near D ix hk
  have A' := F x z u w ix iz P Z (FiniteModulusSum.monotone hp W.1 T)
  have B' := TubeAtlas.near_join
    (FiniteModulusSum.monotone h2 W.2 (show Near k z x from ⟨T.2,T.1⟩))
    (FiniteModulusSum.monotone h2 W.2 N)
  exact TubeAtlas.near_join A' (G z y w v iz iy Z Q B')

open CutAudit (lt)
open OrdinaryFreeSeam (Integrates)
open OrdinaryTag (ordinary)
open NamedGraph (Agree)

/-- No intermediate integral or separately given chart is needed. -/
theorem exact (ab : lt a b) (DA : Dense A a b) (DB : Dense B a b)
    (L : CrossMod A B a b) (R : CrossMod B C a b) (T : Integrates C a b) :
    Integrates A a b ∧ Agree (ordinary A a b) (ordinary C a b) :=
  UniformTagReplacement.exact ab (compose DB L R) DA T

/-- The common uniformly continuous envelope is derived from density
    and the cross-modulus. It is not an independently given function. -/
def joint (A B : Graph) : Graph := fun x v=>A x v ∨ B x v

theorem common_envelope (DA : Dense A a b) (DB : Dense B a b)
    (M : CrossMod A B a b) :
    CrossMod (joint A B) (joint A B) a b := by
  have R := UniformTagReplacement.reverse M
  have X := compose DB M R
  have Y := compose DA R M
  intro j hj
  obtain ⟨p,hp,F⟩ := X j hj
  obtain ⟨q,hq,G⟩ := M j hj
  obtain ⟨r,hr,H⟩ := R j hj
  obtain ⟨s,hs,I⟩ := Y j hj
  let k := (p+q)+(r+s)
  have P := FiniteModulusSum.int_sum p q hp hq
  have Q := FiniteModulusSum.int_sum r s hr hs
  have W := FiniteModulusSum.int_sum (p+q) (r+s) (tri hp P.1) (tri hr Q.1)
  refine ⟨k,tri hp (tri P.1 W.1),?_⟩
  intro x y u v ix iy A' B' N
  rcases A' with A'|A' <;> rcases B' with B'|B'
  · exact F x y u v ix iy A' B' (FiniteModulusSum.monotone hp (tri P.1 W.1) N)
  · exact G x y u v ix iy A' B' (FiniteModulusSum.monotone hq (tri P.2 W.1) N)
  · exact H x y u v ix iy A' B' (FiniteModulusSum.monotone hr (tri Q.1 W.2) N)
  · exact I x y u v ix iy A' B' (FiniteModulusSum.monotone hs (tri Q.2 W.2) N)

open AdjacentSplice (Same)

/-- The envelope cannot assign two distinct ordinates at the same rational
    point; agreement is derived from the modulus, not a functional premise. -/
theorem unicity {E : Graph} (M : CrossMod E E a b) {x u v : Value}
    (ix : In a b x) (U : E x u) (V : E x v) : Same u v := by
  let j := u.d*v.d
  have hj : 0<j := mulPos u.pos v.pos
  obtain ⟨k,hk,F⟩ := M j hj
  have p := fun Q : RelationalTail.Sep k x x=>noLt (refl _) (RelationalTail.pos hk Q)
  obtain ⟨l,r⟩ := F x x u v ix ix U V ⟨p,p⟩
  unfold Same
  apply anti
  · apply order
    intro h
    apply r
    have P := scale hj (show 1≤u.v*v.d-v.v*u.d from (gap _ _).mp h)
    change v.d*u.d≤j*(u.v*v.d-v.v*u.d)
    rw [timesComm j 1,Int.one_mul] at P
    rwa [timesComm v.d u.d]
  · apply order
    intro h
    apply l
    have P := scale hj (show 1≤v.v*u.d-u.v*v.d from (gap _ _).mp h)
    change u.d*v.d≤j*(v.v*u.d-u.v*v.d)
    rwa [timesComm j 1,Int.one_mul] at P

#print axioms dense_near
#print axioms compose
#print axioms exact
#print axioms common_envelope
#print axioms unicity
end CrossModulusComposition
