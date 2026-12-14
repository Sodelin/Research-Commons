import PrimitiveChord
import OrdinaryTag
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

-- D x y w means w is admitted as an increment from x to y.
abbrev Changes := Value → Value → Value → Prop

-- Only split an existing receipt. No chosen primitive, no assumption that
-- independent receipts are compatible, no additivity across arbitrary codes.
def Refinable (D : Changes) (a b : Value) :=
  ∀ x y t w, le a x → lt x y → le y b → le x t → le t y → D x y w →
    ∃ l r, D x t l ∧ D t y r ∧ Same (add l r) w

-- A first-order bound only at either endpoint. Subslices at the tag
-- may have zero width, even when neither endpoint is the same raw code.
def Endpoints (D : Changes) (G : Graph) (a b : Value) {k : Int} (hk : 0<k) (m : Int) :=
  ∀ x y t w v, le a x → le x y → le y b → ¬Sep m x y → (t=x ∨ t=y) →
    D x y w → G t v → Error hk x y w (area x y v)

def Modulus (D : Changes) (G : Graph) (a b : Value) :=
  ∀ k : Int, ∀ hk : 0<k, ∃ m, 0<m ∧ Endpoints D G a b hk m

variable {a b x y z u v t w : Value} {k j m : Int} {G : Graph} {D : Changes}

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)


private theorem tt (p : lt x y) (q : le y z) : lt x z := by
  have f := ltScale z.pos p
  have g := scale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact tri f g






theorem restrict (ab : lt a b) (r : Refinable D a b) (root : D a b w)
    (ax : le a x) (xy : lt x y) (yb : le y b) : ∃ v, D x y v := by
  obtain ⟨l,h,_,g,_⟩ := r _ _ x _ (refl _) ab (refl _) ax (trans (weak xy) yb) root
  obtain ⟨v,_,q,_,_⟩ := r _ _ y _ ax (tt xy yb) (refl _) (weak xy) yb g
  exact ⟨v,q⟩

theorem compose {hk : 0<k} {l r : Value} (e : Same (add l r) w)
    (p : Error hk x t l u) (q : Error hk t y r v) : Error hk x y w (add u v) :=
  let h := merge p q
  ⟨carryLe e rfl h.1,carryLe rfl (carryAdd e rfl) h.2⟩

theorem cell {hk : 0<k} (r : Refinable D a b) (hm : 0<m)
    (e : Endpoints D G a b hk m) (ax : le a x) (xy : lt x y) (yb : le y b)
    (xt : le x t) (ty : le t y) (small : ¬Sep m x y) (d : D x y w) (g : G t v) :
    Error hk x y w (area x y v) := by
  obtain ⟨l,h,p,q,j⟩ := r _ _ _ _ ax xy yb xt ty d
  have L := e _ _ _ _ _ ax xt (trans ty yb) (fun z => small (CutMesh.right hm ty z)) (.inr rfl) p g
  have R := e _ _ _ _ _ (trans ax xt) ty yb (fun z => small (CutMesh.left hm xt z)) (.inl rfl) q g
  have u := compose j L R
  have z := GaugeLedger.telescope x t y v
  exact ⟨carryLe rfl (carryAdd z rfl) u.1,carryLe z rfl u.2⟩

theorem all_sums {hk : 0<k} (r : Refinable D a b) (hm : 0<m)
    (e : Endpoints D G a b hk m) (fine : m≤j)
    (ax : le a x) (yb : le y b) (d : D x y w) (s : Sum G j x y v) :
    Error hk x y w v := by
  induction s generalizing w with
  | leaf xy small xt ty g =>
    exact cell r hm e ax xy yb xt ty
      (fun z => small (tri z (rightScale ((gap _ _).mp xy) fine))) d g
  | join p q l h =>
    have u := OrdinaryTag.positive_span p
    have t := OrdinaryTag.positive_span q
    obtain ⟨_,_,i,o,z⟩ := r _ _ _ _ ax (tt u (weak t)) yb (weak u) (weak t) d
    exact compose z (l ax (trans (weak t) yb) i) (h (trans ax (weak u)) yb o)

#print axioms restrict
#print axioms compose
#print axioms cell
#print axioms all_sums
end IncrementFTC
