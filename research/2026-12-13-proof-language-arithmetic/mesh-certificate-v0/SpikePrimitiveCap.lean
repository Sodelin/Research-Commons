import SpikeTwoCells
import SpikeSeamChain
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open RateGate (Ready)
open CircleCover (reflect)
open OrientedCut (neg involution)

local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same
variable {A B C T : Point}

def wavePrefix {n : Nat} (a : less origin T) (b : ¬less (site n) T) :
    Ready (ordinary wave origin T) :=
  slice whole (fun z=>CutHost.asymm z z)
    (fun g => (CutHost.cotrans g (site n)).elim (anti (Nat.zero_le n)) b) a

private theorem rising (e : B ≡ₚ (A ⊞ C)) (g : less A B) : ¬¬less origin C :=
  fun h => grow_sum (fun z=>CutHost.asymm z z) h ((replace_order (back (plus_zero A)) e).mp g)

private theorem falling (e : B ≡ₚ (A ⊞ C)) (g : less B A) : ¬¬less C origin :=
  fun h => grow_sum (fun z=>CutHost.asymm z z) h ((replace_order e (back (plus_zero A))).mp g)

private theorem positive_dominates (h : ¬less C (absolute A)) : ¬less C A :=
  fun ⟨p,u,l⟩ => h ⟨p,u,Or.inl l⟩

private theorem reverse_dominates (h : ¬less C (absolute A)) : ¬less C (reflect A) :=
  fun ⟨p,u,l⟩ => h ⟨p,u,Or.inr l⟩

theorem shell_primitive_bound {n : Nat} (w : Ready (ordinary wave origin T))
    (l : less (site (n+1)) T) (r : less T (site n))
    (x : ¬less C (absolute (integral (prefixReady (n+1)))))
    (y : ¬less C (absolute (integral (prefixReady n)))) :
    ¬less C (absolute (integral w)) := by
  let a := slice (one_shell n) (fun z=>CutHost.asymm z z) (CutHost.asymm r) l
  let b := slice (one_shell n) (CutHost.asymm l) (fun z=>CutHost.asymm z z) r
  have e := integral_sum w (prefixReady (n+1)) a
  have f := integral_sum (prefixReady n) w b
  have pureShell := shell_pure n
  have posA : less origin (integral a) → Piece wave (site (n+1)) (site n) (less origin) :=
    fun z=>⟨_,_,fun j=>CutHost.asymm j j,CutHost.asymm r,a,z⟩
  have negA : less (integral a) origin → Piece wave (site (n+1)) (site n) (fun Z=>less Z origin) :=
    fun z=>⟨_,_,fun j=>CutHost.asymm j j,CutHost.asymm r,a,z⟩
  have posB : less origin (integral b) → Piece wave (site (n+1)) (site n) (less origin) :=
    fun z=>⟨_,_,CutHost.asymm l,fun j=>CutHost.asymm j j,b,z⟩
  have negB : less (integral b) origin → Piece wave (site (n+1)) (site n) (fun Z=>less Z origin) :=
    fun z=>⟨_,_,CutHost.asymm l,fun j=>CutHost.asymm j j,b,z⟩
  rintro ⟨p,u,s|s⟩
  · have j := (CutHost.cotrans (show less C (integral w) from ⟨p,u,s⟩)
      (integral (prefixReady (n+1)))).resolve_left (positive_dominates x)
    have k := (CutHost.cotrans (show less C (integral w) from ⟨p,u,s⟩)
      (integral (prefixReady n))).resolve_left (positive_dominates y)
    exact rising e j (fun pa => falling f k (fun nb =>
      pureShell (changes_mixed (one_shell n) ⟨posA pa,negB nb⟩)))
  · have j := (CutHost.cotrans (show less C (reflect (integral w)) from ⟨p,u,s⟩)
      (reflect (integral (prefixReady (n+1))))).resolve_left (reverse_dominates x)
    have k := (CutHost.cotrans (show less C (reflect (integral w)) from ⟨p,u,s⟩)
      (reflect (integral (prefixReady n)))).resolve_left (reverse_dominates y)
    obtain ⟨j,ju,jl⟩ := j
    obtain ⟨k,ku,kl⟩ := k
    exact falling e ⟨neg j,jl,ju⟩ (fun na => rising f ⟨neg k,kl,ku⟩ (fun pb =>
      pureShell (changes_mixed (one_shell n) ⟨posB pb,negA na⟩)))

theorem primitive_prefix (n : Nat) {T : Point} (a : less origin T) (b : ¬less (site n) T) :
    ¬less (rat (geometricNorm n)) (absolute (integral (wavePrefix a b))) := by
  let C := rat (geometricNorm n)
  have seam (i : Nat) (ord : n≤i) :
      ¬less C (absolute (integral (prefixReady i))) :=
    fun e => seam_norm_antitone ord ((replace_order (identity _) (prefix_norm i)).mp e)
  intro win
  obtain ⟨i,h⟩ := dyadic_cofinal T a
  induction i with
  | zero =>
    exact b ((CutHost.cotrans h (site n)).resolve_left (anti (Nat.zero_le n)))
  | succ i ih =>
    have ord : n ≤ i := Nat.le_of_not_lt (fun j=>b ((CutHost.cotrans h (site n)).resolve_left (anti j)))
    have s : ¬less T (site i) := fun q => shell_primitive_bound (wavePrefix a b) h q
      (seam _ (Nat.le_trans ord (Nat.le_succ _))) (seam _ ord) win
    have f := CutHost.tight s ih
    exact seam _ ord ((replace_order (identity _) (window_same (wavePrefix a b)
      (prefixReady i) (identity _) f)).mp win)

#print axioms shell_primitive_bound
#print axioms primitive_prefix
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
