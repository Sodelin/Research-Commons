import GaugeAtlasFTC
import WindowCauchy
set_option autoImplicit false
namespace GaugeOrdinary
open ModulusZone (Value)
open RelationalTail SignedOrderCore PairArithmetic WindowAddition
open AdjacentSplice (Sat Same)
open WindowSlope (le)
open GaugeWindow (gauge increment)
open ReverseLocal (atPoint)
variable {P : Value → Family} {G : Value → Value → Prop} {a b x y z : Value} {L : Int}

def clip (G : Value → Value → Prop) (a b : Value) (x u : Value) :=
  G x u ∧ le a x ∧ le x b

private theorem node (p : CoordinateStocks.Native) {i j : Nat} (a : i≤j) (b : j≤p.last) :
    p.node i≤p.node j := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero a]; exact refl _
  | succ j ih =>
    cases Nat.eq_or_lt_of_le a with
    | inl e => rw [e]; exact refl _
    | inr d => exact tri (ih (Nat.le_of_lt_succ d) (Nat.le_of_lt b)) (p.ordered _ b)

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

theorem restrict {n : Nat} (h : window G a b n x) : window (clip G a b) a b n x := by
  obtain ⟨p,pa,pb,A,fine,rfl⟩ := h
  have ok (i : Nat) (hi : i<p.last) :
      Sat (clip G a b) ⟨A.tag i,p.stock,p.stockPos⟩ ⟨A.val i,A.S,A.pos⟩ := by
    obtain ⟨u,v,t,e,f⟩ := A.valid i hi
    refine ⟨u,v,⟨t,trans (y:=⟨A.tag i,p.stock,p.stockPos⟩) ?_ (eqle e.symm),
      trans (eqle e) ?_⟩,e,f⟩
    · change a.v*p.stock≤A.tag i*a.d
      change p.node 0*a.d=a.v*p.stock at pa
      rw [←pa]
      exact rightScale a.pos (tri (node p (Nat.zero_le i) (Nat.le_of_lt hi)) (A.inside i hi).1)
    · change A.tag i*b.d≤b.v*p.stock
      change p.node p.last*b.d=b.v*p.stock at pb
      rw [←pb]
      exact rightScale b.pos (tri (A.inside i hi).2 (node p hi (Nat.le_refl _)))
  exact ⟨p,pa,pb,⟨A.S,A.pos,A.h,A.tag,A.val,A.inside,A.mesh,ok⟩,fine,rfl⟩

theorem lift (c : Cauchy (window (clip G a b) a b)) : Cauchy (window G a b) := by
  intro k hk
  obtain ⟨n,h⟩ := c k hk
  refine ⟨n,?_⟩
  rintro u v ⟨i,p,g⟩ ⟨j,q,f⟩
  exact h u v ⟨i,p,restrict g⟩ ⟨j,q,restrict f⟩

theorem cauchy (h : ArbitraryTag.Lip (clip G a b) L) : Cauchy (window G a b) :=
  lift (WindowCauchy.cauchy h a b)

def Conclusion (P : Value → Family) (G : Value → Value → Prop) (a b : Value) :=
  Cauchy (window G a b) ∧ CutShape.IsCut (window G a b) ∧
    ∀ p, (Lower (window G a b) p ↔ Lower (increment P a b) p) ∧
      (Upper (window G a b) p ↔ Upper (increment P a b) p)

theorem of_hit (ab : le a b)
    (l : Supply (atPoint P a)) (r : Supply (atPoint P b))
    (cl : Cauchy (atPoint P a)) (cr : Cauchy (atPoint P b))
    (hit : Supply (gauge P G a b)) (c : Cauchy (window G a b)) : Conclusion P G a b := by
  have sw : Supply (window G a b) := fun i => let ⟨x,h⟩ := hit i; ⟨x,GaugeWindow.inclusion h⟩
  exact ⟨c,CleanCut.cut sw c,GaugeWindow.ordinary ab l r cl cr hit c⟩

theorem adapted (ab : le a b) (h : GaugeWindow.Adapted P G a b)
    (sp : EndpointTest.Supplied P a b) (cl : Cauchy (atPoint P a)) (cr : Cauchy (atPoint P b))
    (lip : ArbitraryTag.Lip (clip G a b) L) : Conclusion P G a b :=
  of_hit ab (sp _ (refl _) ab) (sp _ ab (refl _)) cl cr (GaugeWindow.supplied ab h sp) (cauchy lip)

theorem atlas (ab : le a b) (h : GaugeAtlasFTC.AtlasDerivative P G a b)
    (sp : EndpointTest.Supplied P a b) (cl : Cauchy (atPoint P a)) (cr : Cauchy (atPoint P b))
    (lip : ArbitraryTag.Lip (clip G a b) L) : Conclusion P G a b :=
  adapted ab (GaugeAtlasFTC.adapted ab h) sp cl cr lip

#print axioms restrict
#print axioms lift
#print axioms cauchy
#print axioms of_hit
#print axioms adapted
#print axioms atlas
end GaugeOrdinary
