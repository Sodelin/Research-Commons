import StrictGauge
set_option autoImplicit false
namespace SecantBand
open ModulusZone (Value)
open RelationalTail SignedOrderCore PairArithmetic
open WindowSlope (le)
open AdjacentSplice (Sat)
open ReverseLocal (atPoint)
variable {P : Value → Family} {G : Value → Value → Prop} {a b x y t : Value}
variable {D S j v w : Int}

def scaled (d : 0<D) (w : Int) (x : Value) : Value :=
  ⟨w*x.v,D*x.d,mulPos d x.pos⟩

-- Each completed point admits a single narrow band for the graph and
-- independently positioned positive rational secants.  Neither has to be
-- supplied by a single evaluation function.
def Common (P : Value → Family) (G : Value → Value → Prop) (a b : Value) :=
  ∀ j : Int, 0<j → ∀ L U, CutAudit.Core L U →
    (∀ x, CutAudit.lt x a → L x) → (∀ y, CutAudit.lt b y → U y) →
    ∃ p q l u, L p ∧ U q ∧ ¬Sep j l u ∧
      (∀ x y, le a x → le x b → CutAudit.lt p x → CutAudit.lt x q →
        Sat G x y → le l y ∧ le y u) ∧
      ∀ D : Int, ∀ d : 0<D, ∀ h k : Int,
        a.v*D≤h*a.d → k*b.d≤b.v*D → h<k →
        CutAudit.lt p ⟨h,D,d⟩ → CutAudit.lt ⟨k,D,d⟩ q →
        let W := PrimitiveIncrement.difference (atPoint P ⟨k,D,d⟩) (atPoint P ⟨h,D,d⟩)
        Lower W (scaled d (k-h) l) ∧ Upper W (scaled d (k-h) u)

private theorem mono (d : 0<D) (h : 0<w) (e : le x y) :
    le (scaled d w x) (scaled d w y) := by
  have g := scale d (scale h e)
  dsimp only [le,scaled]
  simp only [slide,switch,timesComm] at g ⊢
  exact g

private theorem ext {x y : Value} (a : x.v=y.v) (b : x.d=y.d) : x=y := by
  cases x; cases y; dsimp only at a b; cases a; cases b;rfl

private theorem low (d : 0<D) (s : 0<S) (h : 0<j) :
    scaled d w (GaugeBalls.low ⟨v,S,s⟩ j h) = EndpointTest.low d s h w v := by
  apply ext <;> dsimp only [scaled,GaugeBalls.low,EndpointTest.low]
  rw [timesSub,switch w j]
  exact switch D j S
private theorem high (d : 0<D) (s : 0<S) (h : 0<j) :
    scaled d w (GaugeBalls.high ⟨v,S,s⟩ j h) = EndpointTest.high d s h w v := by
  apply ext <;> dsimp only [scaled,GaugeBalls.high,EndpointTest.high]
  rw [distribute,switch w j]
  exact switch D j S

theorem strict (c : Common P G a b) : StrictGauge.Strict P G a b := by
  intro j hj L U core lo hi
  obtain ⟨p,q,l,u,lp,uq,narrow,graph,sec⟩ := c j hj L U core lo hi
  refine ⟨p,q,lp,uq,?_⟩
  intro D S d s r k t v ar kb rk at' tb pr kq pt tq g
  obtain ⟨ly,yu⟩ := graph ⟨t,D,d⟩ ⟨v,S,s⟩ at' tb pt tq g
  obtain ⟨wl,wu⟩ := sec D d r k ar kb rk pr kq
  have f : GaugeFiniteAtlas.Inside (GaugeBalls.low ⟨v,S,s⟩ j hj)
      (GaugeBalls.high ⟨v,S,s⟩ j hj) l :=
    (GaugeBalls.interval hj).mpr
      ⟨fun z => narrow (CutMesh.right hj yu z),fun z => noLt ly (RelationalTail.pos hj z)⟩
  have h : GaugeFiniteAtlas.Inside (GaugeBalls.low ⟨v,S,s⟩ j hj)
      (GaugeBalls.high ⟨v,S,s⟩ j hj) u :=
    (GaugeBalls.interval hj).mpr
      ⟨fun z => noLt yu (RelationalTail.pos hj z),fun z => narrow (CutMesh.left hj ly z)⟩
  have a' := mono d ((gap _ _).mp rk) (x:=GaugeBalls.low ⟨v,S,s⟩ j hj) (y:=l) (weak f.1)
  have b' := mono d ((gap _ _).mp rk) (x:=u) (y:=GaugeBalls.high ⟨v,S,s⟩ j hj) (weak h.2)
  rw [low] at a'
  rw [high] at b'
  exact ⟨CleanCut.lower_closed a' wl,CleanCut.upper_closed b' wu⟩

#print axioms strict
end SecantBand
