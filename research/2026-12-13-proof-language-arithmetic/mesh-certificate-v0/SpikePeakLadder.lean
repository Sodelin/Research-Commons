import SpikeFullUnique
import SpikeMixedSigns
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open RateGate (Ready)
open CircleCover (reflect)
open OrientedCut (neg involution)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same

/-- Realized prefix magnitudes, cofinal seams and signed nondegenerate subwindows.
    No geometric ratio, rational endpoint, pointwise slope, or modulus. -/
structure PeakLadder where
  wave : Data
  site : Nat → Point
  pos : ∀ n, less origin (site n)
  down : ∀ n, less (site (n+1)) (site n)
  cofinal : ∀ T, less origin T → ∃ n, less (site n) T
  prefixReady : ∀ n, Ready (ordinary wave origin (site n))
  one_shell : ∀ n, Ready (ordinary wave (site (n+1)) (site n))
  reading : Nat → Point
  prefix_norm : ∀ n, absolute (integral (prefixReady n)) ≡ₚ reading n
  smaller : ∀ n, less (reading (n+1)) (reading n)
  shell_norm_sum : ∀ n, absolute (integral (one_shell n)) ≡ₚ (reading (n+1) ⊞ reading n)
  polarity : Nat → Bool
  full_shell_sign : ∀ n {A B} (w : Ready (ordinary wave A B)),
    ¬less A (site (n+1)) → ¬less (site n) B →
    (polarity n = true → less origin (integral w)) ∧
    (polarity n = false → less (integral w) origin)

namespace PeakLadder
variable (L : PeakLadder) {A B C T M : Point}

theorem anti {n m : Nat} (h : n ≤ m) : ¬less (L.site n) (L.site m) := by
  induction h with
  | refl => exact fun e => CutHost.asymm e e
  | @step m _ ih =>
    exact fun e => (CutHost.cotrans e (L.site m)).elim ih (CutHost.asymm (L.down m))

theorem seam_norm_antitone {n m : Nat} (h : n ≤ m) : ¬less (L.reading n) (L.reading m) := by
  induction h with
  | refl => exact fun e => CutHost.asymm e e
  | @step m _ ih =>
    exact fun e => (CutHost.cotrans e (L.reading m)).elim ih (CutHost.asymm (L.smaller m))

def wavePrefix {n : Nat} (a : less origin T) (b : ¬less (L.site n) T) :
    Ready (ordinary L.wave origin T) :=
  slice (L.prefixReady n) (fun z=>CutHost.asymm z z) b a

def alignedFrom (n : Nat) : Nat → Division origin (L.site n)
  | 0 => .leaf (L.pos n)
  | k+1 => .join (alignedFrom (n+1) k) (.leaf (L.down n))

theorem shell_pure (n : Nat) : ¬ Mixed (L.one_shell n) := by
  intro e
  obtain ⟨⟨_,_,a,b,u,p⟩,⟨_,_,c,d,v,q⟩⟩ := mixed_changes _ e
  cases h : L.polarity n with
  | false => exact CutHost.asymm p ((L.full_shell_sign n u a b).2 h)
  | true => exact CutHost.asymm q ((L.full_shell_sign n v c d).1 h)

theorem shell_nonzero (n : Nat) (t : less (L.site (n+1)) T) (h : ¬less (L.site n) T)
    (r : Ready (ordinary L.wave (L.site (n+1)) T)) :
    less origin (integral r) ∨ less (integral r) origin := by
  have e := L.full_shell_sign n r (fun z=>CutHost.asymm z z) h
  cases p : L.polarity n with
  | false => exact .inr (e.2 p)
  | true => exact .inl (e.1 p)

theorem positive_reading (n : Nat) : less origin (L.reading n) := by
  have h := (replace_order (back (L.prefix_norm (n+1))) (identity _)).mp (L.smaller n)
  exact (CutHost.cotrans h _).resolve_left (fun e => nonnegative _ (CutHost.right.mp e))

theorem aligned_more (n k : Nat) :
    less (variation (L.alignedFrom n k) (L.prefixReady n))
      (variation (L.alignedFrom n (k+1)) (L.prefixReady n)) := by
  induction k generalizing n with
  | zero =>
    have a := (replace_order (zero_plus _) (back (L.shell_norm_sum n))).mp
      (raise_left (L.positive_reading (n+1)) (fun z=>CutHost.asymm z z))
    have b := (replace_order (identity _) (back (L.prefix_norm (n+1)))).mp (L.positive_reading (n+1))
    exact (replace_order (back (L.prefix_norm n)) (identity _)).mp
      ((replace_order (zero_plus _) (identity _)).mp (raise_left b (CutHost.asymm a)))
  | succ k ih => exact raise_left (ih (n+1)) (fun z=>CutHost.asymm z z)

private theorem rising (e : B ≡ₚ (A ⊞ C)) (g : less A B) : ¬¬less origin C :=
  fun h => grow_sum (fun z=>CutHost.asymm z z) h ((replace_order (back (plus_zero A)) e).mp g)

private theorem falling (e : B ≡ₚ (A ⊞ C)) (g : less B A) : ¬¬less C origin :=
  fun h => grow_sum (fun z=>CutHost.asymm z z) h ((replace_order e (back (plus_zero A))).mp g)

private theorem positive_dominates (h : ¬less C (absolute A)) : ¬less C A :=
  fun ⟨p,u,l⟩ => h ⟨p,u,Or.inl l⟩

private theorem reverse_dominates (h : ¬less C (absolute A)) : ¬less C (reflect A) :=
  fun ⟨p,u,l⟩ => h ⟨p,u,Or.inr l⟩

theorem shell_primitive_bound {n : Nat} (w : Ready (ordinary L.wave origin T))
    (l : less (L.site (n+1)) T) (r : less T (L.site n))
    (x : ¬less C (absolute (integral (L.prefixReady (n+1)))))
    (y : ¬less C (absolute (integral (L.prefixReady n)))) :
    ¬less C (absolute (integral w)) := by
  let a := slice (L.one_shell n) (fun z=>CutHost.asymm z z) (CutHost.asymm r) l
  let b := slice (L.one_shell n) (CutHost.asymm l) (fun z=>CutHost.asymm z z) r
  have e := integral_sum w (L.prefixReady (n+1)) a
  have f := integral_sum (L.prefixReady n) w b
  have pureShell := L.shell_pure n
  have posA : less origin (integral a) → Piece L.wave (L.site (n+1)) (L.site n) (less origin) :=
    fun z=>⟨_,_,fun j=>CutHost.asymm j j,CutHost.asymm r,a,z⟩
  have negA : less (integral a) origin → Piece L.wave (L.site (n+1)) (L.site n) (fun Z=>less Z origin) :=
    fun z=>⟨_,_,fun j=>CutHost.asymm j j,CutHost.asymm r,a,z⟩
  have posB : less origin (integral b) → Piece L.wave (L.site (n+1)) (L.site n) (less origin) :=
    fun z=>⟨_,_,CutHost.asymm l,fun j=>CutHost.asymm j j,b,z⟩
  have negB : less (integral b) origin → Piece L.wave (L.site (n+1)) (L.site n) (fun Z=>less Z origin) :=
    fun z=>⟨_,_,CutHost.asymm l,fun j=>CutHost.asymm j j,b,z⟩
  rintro ⟨p,u,s|s⟩
  · have j := (CutHost.cotrans (show less C (integral w) from ⟨p,u,s⟩)
      (integral (L.prefixReady (n+1)))).resolve_left (positive_dominates x)
    have k := (CutHost.cotrans (show less C (integral w) from ⟨p,u,s⟩)
      (integral (L.prefixReady n))).resolve_left (positive_dominates y)
    exact rising e j (fun pa => falling f k (fun nb =>
      pureShell (changes_mixed (L.one_shell n) ⟨posA pa,negB nb⟩)))
  · have j := (CutHost.cotrans (show less C (reflect (integral w)) from ⟨p,u,s⟩)
      (reflect (integral (L.prefixReady (n+1))))).resolve_left (reverse_dominates x)
    have k := (CutHost.cotrans (show less C (reflect (integral w)) from ⟨p,u,s⟩)
      (reflect (integral (L.prefixReady n)))).resolve_left (reverse_dominates y)
    obtain ⟨j,ju,jl⟩ := j
    obtain ⟨k,ku,kl⟩ := k
    exact falling e ⟨neg j,jl,ju⟩ (fun na => rising f ⟨neg k,kl,ku⟩ (fun pb =>
      pureShell (changes_mixed (L.one_shell n) ⟨posB pb,negA na⟩)))

theorem primitive_prefix (n : Nat) {T : Point} (a : less origin T) (b : ¬less (L.site n) T) :
    ¬less (L.reading n) (absolute (integral (L.wavePrefix a b))) := by
  let C := L.reading n
  have seam (i : Nat) (ord : n≤i) :
      ¬less C (absolute (integral (L.prefixReady i))) :=
    fun e => L.seam_norm_antitone ord ((replace_order (identity _) (L.prefix_norm i)).mp e)
  intro win
  obtain ⟨i,h⟩ := L.cofinal T a
  induction i with
  | zero =>
    exact b ((CutHost.cotrans h (L.site n)).resolve_left (L.anti (Nat.zero_le n)))
  | succ i ih =>
    have ord : n ≤ i := Nat.le_of_not_lt (fun j=>b ((CutHost.cotrans h (L.site n)).resolve_left (L.anti j)))
    have s : ¬less T (L.site i) := fun q => L.shell_primitive_bound (L.wavePrefix a b) h q
      (seam _ (Nat.le_trans ord (Nat.le_succ _))) (seam _ ord) win
    have f := CutHost.tight s ih
    exact seam _ ord ((replace_order (identity _) (window_same (L.wavePrefix a b)
      (L.prefixReady i) (identity _) f)).mp win)

theorem arbitrary_chain (k n : Nat) {j : Nat} (d : CutChain origin T j)
    (b : ¬less (L.site n) T) (w : Ready (ordinary L.wave origin T)) (m : j≤k) :
    ¬less (variation (L.alignedFrom n k) (L.prefixReady n)) (variation d.tree w) := by
  induction k generalizing n T j with
  | zero =>
    cases d with
    | leaf a => exact fun z => L.primitive_prefix n a b ((replace_order (L.prefix_norm n) (identity _)).mp z)
    | push d q => exact False.elim (Nat.not_succ_le_zero _ m)
  | succ k ih =>
    let P := variation (L.alignedFrom n (k+1)) (L.prefixReady n)
    cases d with
    | leaf a =>
      have t := variation_lower (L.alignedFrom n (k+1)) (L.prefixReady n)
      have u : ¬less (absolute (integral (L.prefixReady n))) (absolute (integral w)) :=
        fun z => L.primitive_prefix n a b ((replace_order (L.prefix_norm n) (identity _)).mp z)
      exact fun z => (CutHost.cotrans z _).elim t u
    | @push _ M j d q =>
      have bound : ∀ {Y : Point} {i : Nat}, (e : CutChain origin Y i) → (x : less Y T) → i≤k →
          ¬less (L.site (n+1)) Y → ¬less P (variation (.join e.tree (.leaf x)) w) := by
        intro Y i e x ik l
        let u := first_part w e.tree (.leaf x)
        let v := last_part w e.tree (.leaf x)
        have s := grow_sum (L.primitive_prefix (n+1) e.tree.ordered l)
          (L.primitive_prefix n (CutHost.trans e.tree.ordered x) b)
        have t := edge_norm (integral_sum w u v)
        have g : ¬less (absolute (integral (L.one_shell n))) (absolute (integral v)) :=
          fun z => (CutHost.cotrans ((replace_order (L.shell_norm_sum n) (identity _)).mp z) _).elim s t
        exact grow_sum (ih (n+1) e l u ik) g
      intro win
      apply bound d q (Nat.le_of_succ_le_succ m) _ win
      intro bad
      have h := CutHost.trans bad q
      have s := slice (L.one_shell n) (fun z => CutHost.asymm z z) b h
      have t := pure_sub (L.one_shell n) s (fun z => CutHost.asymm z z) b (L.shell_pure n)
      exact cap_outer w (L.pos _) h s t k bound d q (Nat.le_of_succ_le_succ m) win

theorem all_chain_optimum (n k : Nat) (d : CutChain origin (L.site n) k) :
    ¬less (variation (L.alignedFrom n k) (L.prefixReady n)) (variation d.tree (L.prefixReady n)) :=
  L.arbitrary_chain k n d (fun z => CutHost.asymm z z) _ (Nat.le_refl k)

theorem arbitrary_division {T : Point} (n k : Nat) (d : Division origin T)
    (b : ¬less (L.site n) T) (w : Ready (ordinary L.wave origin T)) (m : cutCount d≤k) :
    ¬less (variation (L.alignedFrom n k) (L.prefixReady n)) (variation d w) :=
  fun z => L.arbitrary_chain k n (flatten d) b w m
    ((replace_order (identity _) (back (flatten_sound d w))).mp z)

theorem division_optimum (n k : Nat) (d : Division origin (L.site n)) (m : cutCount d≤k) :
    ¬less (variation (L.alignedFrom n k) (L.prefixReady n)) (variation d (L.prefixReady n)) :=
  L.arbitrary_division n k d (fun z=>CutHost.asymm z z) (L.prefixReady n) m

theorem strict_boundary (n : Nat) (w : Ready (ordinary L.wave A T))
    (a : less A (L.site (n+1))) (x : less (L.site (n+1)) M) (y : less M T) (b : ¬less (L.site n) T)
    (win : less (absolute (integral w)) (variation (cutAt (CutHost.trans a x) y) w)) :
    ¬¬less (variation (cutAt (CutHost.trans a x) y) w)
      (variation (cutAt a (CutHost.trans x y)) w) := by
  let u := first_part w (.leaf (CutHost.trans a x)) (.leaf y)
  let v := last_part w (.leaf (CutHost.trans a x)) (.leaf y)
  let c := first_part w (.leaf a) (.leaf (CutHost.trans x y))
  let d := last_part w (.leaf a) (.leaf (CutHost.trans x y))
  let i := first_part d (.leaf x) (.leaf y)
  have h : ¬less (L.site n) M := fun z => b (CutHost.trans z y)
  have pi (test : Point → Prop) (p : test (integral i)) : Piece L.wave (L.site (n+1)) (L.site n) test :=
    ⟨_,_,fun z=>CutHost.asymm z z,h,i,p⟩
  have pv (test : Point → Prop) (p : test (integral v)) : Piece L.wave (L.site (n+1)) (L.site n) test :=
    ⟨_,_,CutHost.asymm x,b,v,p⟩
  apply slide_strict_core (integral_sum w u v) (integral_sum u c i) (integral_sum d i v)
    (L.shell_nonzero n x h i) _ _ win
  · exact fun p q => L.shell_pure n (changes_mixed (L.one_shell n)
      ⟨pi (less origin) p,pv (fun Z => less Z origin) q⟩)
  exact fun p q => L.shell_pure n (changes_mixed (L.one_shell n)
    ⟨pv (less origin) q,pi (fun Z => less Z origin) p⟩)

theorem late_loss (n : Nat) {k : Nat} (d : CutChain origin M k)
    (q : less M T) (b : ¬less (L.site n) T) (w : Ready (ordinary L.wave origin T))
    (bad : ¬less (variation (.join d.tree (.leaf q)) w)
      (variation (L.alignedFrom n (k+1)) (L.prefixReady n))) :
    ¬less (L.site (n+1)) M := by
  intro x
  cases d with
  | leaf a =>
    have z := (CutHost.cotrans (L.aligned_more n 0) (absolute (integral w))).resolve_left
      (L.arbitrary_chain 0 n (.leaf (CutHost.trans a q)) b w (Nat.le_refl _))
    have win := (CutHost.cotrans z (variation (cutAt a q) w)).resolve_right bad
    apply L.strict_boundary n w (L.pos _) x q b win
    intro h
    have r := (CutHost.cotrans h _).resolve_left bad
    exact L.arbitrary_chain 1 n (.push (.leaf (L.pos _)) (CutHost.trans x q))
      b w (Nat.le_refl _) r
  | @push _ Z j e u =>
    let r := last_part w e.tree (cutAt u q)
    let t := first_part w e.tree (cutAt u q)
    have old := L.arbitrary_chain (j+1) n (.push e (CutHost.trans u q)) b w (Nat.le_refl _)
    have g := (CutHost.cotrans (L.aligned_more n (j+1)) _).resolve_left old
    have a := (CutHost.cotrans g _).resolve_right bad
    have z := (replace_order (identity _) (cluster_assoc w e.tree u q)).mp a
    have win : ¬¬less (absolute (integral r)) (variation (cutAt u q) r) :=
      fun h => grow_sum (fun p=>CutHost.asymm p p) h z
    apply win
    intro strictWin
    have last : less Z (L.site (n+1)) → False := by
      intro l
      apply L.strict_boundary n r l x q b strictWin
      intro v
      have f := strict_pair_right (A:=variation e.tree t) (C:=variation e.tree t)
        (fun p => CutHost.asymm p p) v
      have improve := (replace_order (back (cluster_assoc w e.tree u q))
        (back (cluster_assoc w e.tree l (CutHost.trans x q)))).mp f
      exact L.arbitrary_chain (j+1+1) n (.push (.push e l) (CutHost.trans x q))
        b w (Nat.le_refl _) ((CutHost.cotrans improve _).resolve_left bad)
    have pureR := pure_sub (L.one_shell n) r last b (L.shell_pure n)
    have eq := collapse_pure r pureR (cutAt u q)
    have z₀ := (replace_order (identity _) eq).mp strictWin
    exact CutHost.asymm z₀ z₀
def Positioned (n : Nat) {T : Point} {k : Nat} : CutChain origin T k → Prop
  | .leaf _ => True
  | @CutChain.push _ _ M _ d _ => CutHost.Same M (L.site (n+1)) ∧ Positioned (n+1) d

def StrictCap := ∀ (n : Nat) {T : Point} (a : less origin T) (b : less T (L.site n)),
  ¬¬less (absolute (integral (L.wavePrefix a (CutHost.asymm b)))) (L.reading n)

theorem positions_forced (cap : L.StrictCap) (n : Nat) {k : Nat} (d : CutChain origin T k)
    (b : ¬less (L.site n) T) (w : Ready (ordinary L.wave origin T))
    (best : ¬less (variation d.tree w) (variation (L.alignedFrom n k) (L.prefixReady n))) :
    L.Positioned n d := by
  induction d generalizing n with
  | leaf h => exact True.intro
  | @push T M k e q ih =>
    have lo := L.late_loss n e q b w best
    let u := first_part w e.tree (.leaf q)
    let v := last_part w e.tree (.leaf q)
    have x := L.primitive_prefix n (CutHost.trans e.tree.ordered q) b
    have t := edge_norm (integral_sum w u v)
    have l := L.arbitrary_chain k (n+1) e lo u (Nat.le_refl _)
    have y : ¬less (absolute (integral v)) (absolute (integral (L.one_shell n))) :=
      fun h => best (strict_pair_right l h)
    have z := L.shell_norm_sum n
    have hi : ¬less M (L.site (n+1)) := by
      intro early
      apply cap (n+1) e.tree.ordered early
      intro p
      have g := (replace_order (identity _) (back z)).mp (raise_left p x)
      exact y ((CutHost.cotrans g _).resolve_left t)
    have s := grow_sum (L.primitive_prefix (n+1) e.tree.ordered lo) x
    have bound : ¬less (absolute (integral (L.one_shell n))) (absolute (integral v)) :=
      fun a => (CutHost.cotrans ((replace_order z (identity _)).mp a) _).elim s t
    exact ⟨CutHost.tight hi lo, ih (n+1) lo u (fun a => best (raise_left a bound))⟩

theorem division_forced (cap : L.StrictCap) (n : Nat) (d : Division origin (L.site n))
    (best : ¬less (variation d (L.prefixReady n))
      (variation (L.alignedFrom n (cutCount d)) (L.prefixReady n))) :
    L.Positioned n (flatten d) :=
  L.positions_forced cap n (flatten d) (fun z => CutHost.asymm z z) (L.prefixReady n)
    (fun z => best ((replace_order (flatten_sound _ _) (identity _)).mp z))

theorem positions_suffice (n : Nat) {k : Nat} (d : CutChain origin T k)
    (b : CutHost.Same T (L.site n)) (w : Ready (ordinary L.wave origin T))
    (p : L.Positioned n d) :
    CutHost.Same (variation d.tree w) (variation (L.alignedFrom n k) (L.prefixReady n)) := by
  induction d generalizing n with
  | leaf a => exact window_same w (L.prefixReady n) (identity _) b
  | @push T M k e q ih =>
    let u := first_part w e.tree (.leaf q)
    let v := last_part w e.tree (.leaf q)
    exact plus_congr (ih (n+1) p.1 u p.2) (window_same v (L.one_shell n) p.1 b)

theorem position_criterion (cap : L.StrictCap) (n : Nat) (d : Division origin (L.site n)) :
    CutHost.Same (variation d (L.prefixReady n))
      (variation (L.alignedFrom n (cutCount d)) (L.prefixReady n)) ↔ L.Positioned n (flatten d) := by
  constructor
  · intro e
    apply L.division_forced cap n d
    intro h
    have z := (replace_order e (identity _)).mp h
    exact CutHost.asymm z z
  intro p
  exact via (back (flatten_sound d (L.prefixReady n)))
    (L.positions_suffice n (flatten d) (identity _) _ p)

theorem strict_complete : L.StrictCap := by
  intro n T a b no
  let w := L.wavePrefix a (CutHost.asymm b)
  let C := L.reading n
  have g := L.smaller n
  have z := (replace_order (back (L.prefix_norm (n+1))) (identity _)).mp g
  have l : less (L.site (n+1)) T → False := by
    intro t
    let u := slice (L.one_shell n) (fun e=>CutHost.asymm e e) (CutHost.asymm b) t
    let v := slice (L.one_shell n) (CutHost.asymm t) (fun e=>CutHost.asymm e e) b
    have i := integral_sum w (L.prefixReady (n+1)) u
    have j := integral_sum (L.prefixReady n) w v
    have k := L.full_shell_sign n u (fun e=>CutHost.asymm e e) (CutHost.asymm b)
    have m := L.full_shell_sign n v (CutHost.asymm t) (fun e=>CutHost.asymm e e)
    have p : ¬less C (integral (L.prefixReady n)) :=
      abs_major (fun e=>CutHost.asymm e e) ∘ (replace_order (back (L.prefix_norm n)) (identity _)).mp
    have q : ¬less C (reflect (integral (L.prefixReady n))) :=
      abs_minor (fun e=>CutHost.asymm e e) ∘ (replace_order (back (L.prefix_norm n)) (identity _)).mp
    apply no
    apply absolute_gap.mpr
    cases e : L.polarity n
    · have d := (replace_order (back i) (plus_zero _)).mp
        (strict_pair_right (fun c=>CutHost.asymm c c) (k.2 e))
      have f := (replace_order (back j) (plus_zero _)).mp
        (strict_pair_right (fun c=>CutHost.asymm c c) (m.2 e))
      exact ⟨positive_gap.mpr (CutHost.trans d ((CutHost.cotrans z _).resolve_left (above _ _))),
        positive_sum.mpr ((CutHost.cotrans (flip_less f) _).resolve_right q)⟩
    have d := (replace_order (plus_zero _) (back i)).mp
      (strict_pair_right (fun c=>CutHost.asymm c c) (k.1 e))
    have f := (replace_order (plus_zero _) (back j)).mp
      (strict_pair_right (fun c=>CutHost.asymm c c) (m.1 e))
    exact ⟨positive_gap.mpr ((CutHost.cotrans f _).resolve_right p),
      positive_sum.mpr (CutHost.trans (flip_less d) ((CutHost.cotrans z _).resolve_left
        (abs_minor (fun c=>CutHost.asymm c c))))⟩
  exact no ((CutHost.cotrans g _).resolve_left (L.primitive_prefix (n+1) a l))

theorem global_unique (n : Nat) (d : Division origin (L.site n)) :
    CutHost.Same (variation d (L.prefixReady n))
      (variation (L.alignedFrom n (cutCount d)) (L.prefixReady n)) ↔ L.Positioned n (flatten d) :=
  L.position_criterion L.strict_complete n d


#print axioms division_optimum
#print axioms global_unique
#print axioms aligned_more
end PeakLadder
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
