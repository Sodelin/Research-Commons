import AffineMidpoint
import WindowCauchy
set_option autoImplicit false
namespace RationalAnchor
open ModulusZone RelationalTail AdjacentSplice SignedOrderCore PairArithmetic
open AffineMidpoint WindowAddition AffineGraph

variable {F : Family} {q : Value}

def ExactOften (F : Family) (q : Value) :=
  ∀ n, ∃ z, Late F n z ∧ Same z q

def At (F : Family) (q : Value) :=
  ∀ p : Value, (Lower F p ↔ lt p q) ∧ (Upper F p ↔ lt q p)

theorem boundary (e : ExactOften F q) : ¬Lower F q ∧ ¬Upper F q := by
  constructor
  · rintro ⟨k,hk,n,t⟩
    obtain ⟨z,hz,h⟩ := e n
    have l := RelationalTail.pos hk (t z hz)
    rw [show z.v*q.d=q.v*z.d from h] at l
    exact noLt (refl _) l
  · rintro ⟨k,hk,n,t⟩
    obtain ⟨z,hz,h⟩ := e n
    have l := RelationalTail.pos hk (t z hz)
    rw [show z.v*q.d=q.v*z.d from h] at l
    exact noLt (refl _) l

private theorem raise {p x : Value} (h : lt p x) (e : Same x q) : lt p q := by
  have w := ltScale q.pos h
  unfold Same at e
  rw [switch q.d p.v,timesComm q.d x.d,switch p.v x.d,
    timesComm q.d (x.v*p.d),slide x.v, timesComm p.d q.d,←slide x.v,e,slide q.v,switch q.v x.d] at w
  exact ltUnscale x.pos w

private theorem lower {p x : Value} (h : lt x p) (e : Same x q) : lt q p := by
  have w := ltScale q.pos h
  unfold Same at e
  rw [switch q.d p.v,timesComm q.d x.d,switch p.v x.d,
    timesComm q.d (x.v*p.d),slide x.v, timesComm p.d q.d,←slide x.v,e,slide q.v,switch q.v x.d] at w
  exact ltUnscale x.pos w

theorem strict (e : ExactOften F q) (c : Cauchy F) : At F q := by
  have supply : Supply F := by
    intro n
    obtain ⟨z,hz,_⟩ := e n
    exact ⟨z,hz⟩
  intro p
  refine ⟨⟨?_,fun h => (located supply c h).resolve_right (boundary e).2⟩,
    ⟨?_,fun h => (located supply c h).resolve_left (boundary e).1⟩⟩
  · rintro ⟨k,hk,n,t⟩
    obtain ⟨z,hz,h⟩ := e n
    exact raise (RelationalTail.pos hk (t z hz)) h
  · rintro ⟨k,hk,n,t⟩
    obtain ⟨z,hz,h⟩ := e n
    exact lower (RelationalTail.pos hk (t z hz)) h

theorem affine_strict (s t : Int) {a b : Value} (ab : a.v*b.d≤b.v*a.d) (p : Value) :
    (Lower (window (graph s t) a b) p ↔ lt p (target s t a b)) ∧
    (Upper (window (graph s t) a b) p ↔ lt (target s t a b) p) := by
  refine strict ?_ (WindowCauchy.cauchy (lip s t) a b) p
  intro n
  obtain ⟨z,hz,h⟩ := exact_every s t ab n
  exact ⟨z,⟨n,Nat.le_refl n,hz⟩,h⟩

#print axioms strict
#print axioms affine_strict
end RationalAnchor
