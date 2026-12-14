import GaugeBalls
set_option autoImplicit false
namespace GaugeLast
open ModulusZone (Value)
open RelationalTail SignedOrderCore PairArithmetic GaugeConnectivity GaugeFront GaugeChain
open WindowSlope (le)
open AdjacentSplice (Same Sat)
variable {a b u v : Value} {R : Value → Nat → Prop} {n m : Nat}

private theorem sr {i : Int} (hi : 0<i) (bv : le b v) (s : Sep i u b) : Sep i u v := by
  have p := scale v.pos s
  have q := scale (mulPos hi u.pos) bv
  unfold RelationalTail.Sep
  apply unscale b.pos
  simp only [timesSub,slide,timesComm,switch] at p q ⊢
  exact tri p (orderJoin q (refl _))

-- If the reachable frontier meets the right endpoint, change the last
-- representation rather than append a new cell tagged at b. Only the
-- degenerate interval needs a center witness, which any actual cover supplies.
theorem finish (ab : le a b) (p : Past a b R n b)
    (hit : ∃ t m, le a t ∧ le t b ∧ R t m)
    (stable : ∀ x y m, R x m → Same x y → R y m) : Chain a b R n := by
  obtain ⟨v,e,bv⟩ := p
  apply realizable (b:=b)
  cases e with
  | start =>
    obtain ⟨t,m,s,h,z⟩ := hit
    have bt : le b t := by
      have l := scale t.pos bv
      have r := scale b.pos s
      apply unscale a.pos
      simp only [slide,timesComm,switch] at l r ⊢
      exact tri l r
    have close : closeAt n m a b :=
      ⟨fun q => noLt bv (RelationalTail.pos (positive n) q),
       fun q => noLt bv (RelationalTail.pos (positive m) q)⟩
    exact .grow .start ab (refl _) close (.inr (stable _ _ _ z (anti h bt)))
  | @grow u v m k uv vb d s =>
    have ub : le u b := by
      have l := scale b.pos uv
      have r := scale u.pos vb
      apply unscale v.pos
      simp only [slide,timesComm,switch] at l r ⊢
      exact tri l r
    have close : closeAt n m u b :=
      ⟨fun q => d.1 (sr (positive n) bv q),
       fun q => d.2 (sr (positive m) bv q)⟩
    exact .grow k ub (refl _) close (s.imp_right (fun h => stable v b m h (anti vb bv)))

theorem atlas {G : Value → Value → Prop} (ab : le a b) (f : ∀ n, GaugeAtlas.Atlas a b R n)
    (stable : ∀ x y m, R x m → Same x y → R y m)
    (s : ∀ x m, R x m → ∃ y, Sat G x y) :
    GaugeWindow.Cover G a b R := by
  apply GaugeChain.cover _ stable s
  intro n
  apply finish ab (fill (GaugeAtlas.connected (f n))) _ stable
  obtain ⟨_,_,_,_,_,_,_,c⟩ := f n
  obtain ⟨_,_,t,m,_,x,y,z,_⟩ := c a (refl _) ab
  exact ⟨t,m,x,y,z⟩

theorem balls {G : Value → Value → Prop} (ab : le a b) (f : ∀ n, GaugeBalls.Finite a b R n)
    (stable : ∀ x y m, R x m → Same x y → R y m)
    (s : ∀ x m, R x m → ∃ y, Sat G x y) :
    GaugeWindow.Cover G a b R :=
  atlas ab (fun n => GaugeFiniteAtlas.compile ab (GaugeBalls.intervals (f n))) stable s

#print axioms finish
#print axioms atlas
#print axioms balls
end GaugeLast
