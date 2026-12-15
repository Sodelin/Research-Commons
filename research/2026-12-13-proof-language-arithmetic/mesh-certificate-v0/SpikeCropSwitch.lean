import SpikeSignedCrop
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.ClippedWave
open CutHost (Point rat less)
open RateGate (Ready)
open ModulusZone (Value)
open CircleCover (reflect)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same

structure Low where
  tip : Point
  inner : less (site 1) tip
  upper : ¬less (rat crossover) tip

namespace Low
variable (c : Low)
def switchPoint : Value := ⟨21,40,by decide⟩
theorem bound : ¬less (site 0) c.tip :=
  fun z=>c.upper (CutHost.trans (show less (rat crossover) (site 0) from CutHost.embed.mpr (show 3*1 < (1:Int)*5 by decide)) z)
def full := waveLadder.shorter c.inner c.bound
def m := mass c.inner c.bound
def z := absolute (integral c.full)
def first := cutAt (dyadic_positive 1) c.inner
theorem across : less (site 2) c.tip := CutHost.trans (dyadic_decrease 1) c.inner
def second := cutAt (dyadic_positive 2) c.across
def A := rat (geometricNorm 1)
def B := rat (geometricNorm 2)

theorem net : c.m ≡ₚ (A ⊞ integral c.full) :=
  via (mass_raw c.inner c.bound)
    (via (back (rev_add (integral_sum c.full (prefixReady 1) (waveLadder.retained c.inner c.bound))))
      (plus_congr Crop.inward_norm (identity _)))

theorem signed : ¬less origin (integral c.full) := by
  intro e
  have h := (replace_order (plus_zero _) (back c.net)).mp (strict_right A e)
  exact c.upper ((replace_order Crop.at_cross (tip_all c.inner c.bound)).mp (tip_order.mpr h))

theorem balance : (c.z ⊞ c.m) ≡ₚ A :=
  via (plus_congr (split_negative c.signed).2.2 (identity _))
    (rev_add (via c.net (commute _ _)))

theorem first_price : variation c.first c.full ≡ₚ ((c.m ⊞ c.m) ⊞ c.z) :=
  via (plus_congr (via (prefix_norm 1) (back c.balance)) (identity c.m))
    (via (plus_assoc _ _ _) (commute _ _))

theorem second_edge (v : Ready (ordinary wave (site 2) c.tip)) :
    absolute (integral v) ≡ₚ (B ⊞ c.z) := by
  let U := integral (prefixReady 2)
  have u : less origin U :=
    (replace_order (identity origin) (back (signed_remainder 1))).mp
      (CutHost.embed.mpr (show 0*80 < (1:Int)*1 by decide))
  have e := integral_sum c.full (prefixReady 2) v
  have t : ¬less origin (integral v) := by
    intro g
    exact c.signed ((replace_order (zero_plus _) (back e)).mp (raise_left u (CutHost.asymm g)))
  have f := via (reflected (via (back (rev_add e)) (commute _ _))) (swap_gap (integral c.full) U)
  exact via (split_negative t).2.2 (via f
    (plus_congr (via (back (split_positive (CutHost.asymm u)).2.2) (prefix_norm 2))
      (back (split_negative c.signed).2.2)))

theorem second_price : variation c.second c.full ≡ₚ ((B ⊞ B) ⊞ c.z) :=
  via (plus_congr (prefix_norm 2) (c.second_edge (last_part c.full (.leaf (dyadic_positive 2)) (.leaf c.across))))
    (back (plus_assoc _ _ _))

theorem switch_tip : recoverTip B ≡ₚ rat switchPoint :=
  via (plus_congr (ratPlus (geometricNorm 2) (geometricNorm 2)) (identity (site 1)))
    (via (ratPlus _ (val 1)) (stock_rat rfl))

private theorem exchange {X Y W : Point} :
    less ((X ⊞ X) ⊞ W) ((Y ⊞ Y) ⊞ W) ↔ less (recoverTip X) (recoverTip Y) :=
  ⟨fun h=>raise_left (cancel_strict_right h) (fun e=>CutHost.asymm e e),
   fun h=>raise_left (cancel_strict_right h) (fun e=>CutHost.asymm e e)⟩

theorem earlier : less (variation c.first c.full) (variation c.second c.full) ↔
    less c.tip (rat switchPoint) :=
  (replace_order c.first_price c.second_price).trans
    (exchange.trans (replace_order (tip_all c.inner c.bound) switch_tip))

theorem later : less (variation c.second c.full) (variation c.first c.full) ↔
    less (rat switchPoint) c.tip :=
  (replace_order c.second_price c.first_price).trans
    (exchange.trans (replace_order switch_tip (tip_all c.inner c.bound)))


theorem one_bound {P M : Point} (f : ¬less P (variation c.first c.full))
    (s : ¬less P (variation c.second c.full))
    (a : less origin M) (b : less M c.tip) :
    ¬less P (variation (cutAt a b) c.full) := by
  intro win
  have u := (CutHost.cotrans win _).resolve_left f
  have v := (CutHost.cotrans win _).resolve_left s
  have h : ¬less (site 1) M := fun t =>
    peak_right_end c.full (waveLadder.retained c.inner c.bound) (dyadic_positive 1) t b u
      (pure_sub (one_shell 0) _ (fun e=>CutHost.asymm e e) c.bound (shell_pure 0))
  have l : ¬less (site 2) M := by
    intro t
    have g : ¬less M (site 1) := fun q =>
      peak_mixed c.full (one_shell 1) (dyadic_positive 2) t q c.inner v u (shell_pure 1)
    exact f ((replace_order (identity _) (cut_same c.full a b (dyadic_positive 1)
      c.inner (CutHost.tight g h))).mp win)
  let x := first_part c.full (.leaf a) (.leaf b)
  let y := last_part c.full (.leaf a) (.leaf b)
  have e := edge_norm (integral_sum c.full x y)
  have j := primitive_prefix 2 a l
  have z := grow_sum j (show ¬less c.z c.z from fun g=>CutHost.asymm g g)
  have t : ¬less (B ⊞ c.z) (absolute (integral y)) :=
    fun g=>(CutHost.cotrans g _).elim z e
  exact grow_sum j t ((replace_order (via c.second_price (plus_assoc _ _ _)) (identity _)).mp v)

theorem global_bound {P : Point} (f : ¬less P (variation c.first c.full))
    (s : ¬less P (variation c.second c.full))
    (d : Division origin c.tip) (k : cutCount d ≤ 1) :
    ¬less P (variation d c.full) := by
  have all {j : Nat} (e : CutChain origin c.tip j) (m : j ≤ 1) :
      ¬less P (variation e.tree c.full) := by
    cases e with
    | leaf a => exact fun g => (CutHost.cotrans g _).elim f (variation_lower c.first c.full)
    | push e b =>
      cases e with
      | leaf a => exact c.one_bound f s a b
      | push e q => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ m))
  exact fun z=>all (flatten d) k ((replace_order (identity _) (back (flatten_sound d c.full))).mp z)

theorem small (a : ¬less (rat switchPoint) c.tip) (d : Division origin c.tip) (k : cutCount d ≤ 1) :
    ¬less (variation c.second c.full) (variation d c.full) :=
  c.global_bound (fun z=>a (c.later.mp z)) (fun z=>CutHost.asymm z z) d k

theorem large (a : ¬less c.tip (rat switchPoint)) (d : Division origin c.tip) (k : cutCount d ≤ 1) :
    ¬less (variation c.first c.full) (variation d c.full) :=
  c.global_bound (fun z=>CutHost.asymm z z) (fun z=>a (c.earlier.mp z)) d k

theorem tied : variation c.first c.full ≡ₚ variation c.second c.full ↔ c.tip ≡ₚ rat switchPoint := by
  constructor
  · intro h
    exact CutHost.tight (fun z=>c.large (fun p=>CutHost.asymm (c.earlier.mpr z)
      ((replace_order h (back h)).mp (c.earlier.mpr p))) c.second (Nat.le_refl _) (c.earlier.mpr z))
      (fun z=>CutHost.asymm (c.later.mpr z) ((replace_order (back h) h).mp (c.later.mpr z)))
  intro h
  exact CutHost.tight (fun z=>CutHost.asymm (c.earlier.mp z) ((replace_order h (back h)).mp (c.earlier.mp z)))
    (fun z=>CutHost.asymm (c.later.mp z) ((replace_order (back h) h).mp (c.later.mp z)))

#print axioms global_bound
#print axioms small
#print axioms large
#print axioms tied
#print axioms first_price
#print axioms second_price
#print axioms earlier
#print axioms later
end Low
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.ClippedWave
