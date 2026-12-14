import RootOscillation
import CleanOscillation
set_option autoImplicit false
namespace LipOscillation
open ModulusZone (Value)
open RelationalTail SignedOrderCore PairArithmetic WindowAddition
open AdjacentSplice (Sat Same)
open GaugeOrdinary (clip)
open ArbitraryTag (Lip)
open WindowOscillation (InWindow Uniform)
open WindowSlope (le)

variable {G : Value → Value → Prop} {a b x y z u v : Value} {j L : Int}

private theorem trans (h : le x y) (g : le y z) : le x z := by
  have f := scale z.pos h
  have q := scale x.pos g
  apply unscale y.pos
  simp only [slide,switch,timesComm] at f q ⊢
  exact tri f q

private theorem eqle (h : Same x y) : le x y := by
  unfold Same at h
  unfold le
  rw [h];exact refl _

theorem localize (g : Sat G x u) (h : InWindow x a b) : Sat (clip G a b) x u := by
  obtain ⟨w,t,e,p,q⟩ := g
  exact ⟨w,t,⟨e,trans h.1 (eqle (show Same x w from p.symm)),trans (eqle p) h.2⟩,p,q⟩

private theorem bound {M : Int} (e : L≤M)
    (lip : Lip (Sat (clip G a b)) L)
    (r : Sat (clip G a b) x u) (t : Sat (clip G a b) y v)
    (hj : 0<j) (l : ¬Sep (j*M) x y) (s : ¬Sep (j*M) y x) :
    j*(u.v*v.d-v.v*u.d) ≤ u.d*v.d := by
  have aux (H : Int) (lo : -H≤x.v*y.d-y.v*x.d) (hi : x.v*y.d-y.v*x.d≤H)
      (pos : 0≤H) (tight : j*M*H≤x.d*y.d) : j*(u.v*v.d-v.v*u.d) ≤ u.d*v.d := by
    have c := scale hj (lip _ _ _ _ r t H lo hi)
    have f : L*H≤M*H := by
      by_cases a : 0<H
      · exact rightScale a e
      rw [anti (order a) pos,Int.mul_zero,Int.mul_zero]
      exact refl _
    have q := scale (mulPos u.pos v.pos) (tri (scale hj f) (show j*(M*H)≤_ by rw [←slide]; exact tight))
    rw [switch j (x.d*y.d),switch j (u.d*v.d)] at c
    rw [timesComm (u.d*v.d) (x.d*y.d)] at q
    exact unscale (mulPos x.pos y.pos) (tri c q)
  by_cases h : x.v*y.d<y.v*x.d
  · have o := weak ((gap _ _).mp h)
    have z := negOrder o
    rw [diff,Int.neg_zero] at z
    apply aux _ (by rw [diff]; exact refl _) (tri z o) o
    exact order (fun w => l (weak w))
  · have o := order h
    have q := orderJoin o (refl (-(y.v*x.d)))
    rw [inverse] at q
    have z := negOrder q
    rw [Int.neg_zero] at z
    apply aux _ (tri z q) (refl _) q
    rw [timesComm x.d y.d]
    exact order (fun w => s (weak w))

theorem uniform (lip : Lip (clip G a b) L) : Uniform G a b := by
  intro j hj
  have up : ∃ M : Int, 0<M ∧ L≤M := by
    by_cases t : 0<L
    · exact ⟨L,t,refl _⟩
    · exact ⟨1,positive 0,tri (order t) (weak (positive 0))⟩
  obtain ⟨M,p,e⟩ := up
  obtain ⟨m,q⟩ := oneRep (mulPos hj p)
  refine ⟨m,?_⟩
  intro x y u v i k r t l s
  apply bound e (AdjacentSplice.lip_sat lip) (localize r i) (localize t k) hj
  · rw [q];exact l
  · rw [q];exact s

open RootOscillation (zero one)
theorem strict :
    Uniform RootOscillation.G zero one ∧
    Supply (window RootOscillation.G zero one) ∧
    CutShape.IsCut (window RootOscillation.G zero one) ∧
    ¬∃ L, Lip (clip RootOscillation.G zero one) L := by
  have u := RootOscillation.uniform zero one
  have s := WindowAddition.supplied RootOscillation.every
  exact ⟨u,s,CleanCut.cut s (CleanOscillation.cauchy (weak (positive 0)) u),
    fun ⟨L,g⟩ => RootOscillation.not_lip L g⟩

#print axioms strict
#print axioms localize
#print axioms uniform
end LipOscillation
