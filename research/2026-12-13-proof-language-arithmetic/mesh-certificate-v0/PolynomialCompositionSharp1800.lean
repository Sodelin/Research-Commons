import SecantInverseSharp1800
import SecantForwardSharp1800
set_option autoImplicit false
namespace PolynomialCompositionSharp
open ModulusZone (Value)
open WindowSlope (le)
open CutAudit (lt)
open RealLinear (mul)
open NonnegativePolynomialChart (Nonnegative Active z)
open SignedOrderCore PairArithmetic
open Spike.Stack (transV)
open CofinalChart (Chart)
open PositivePolynomialInterval (positive_left)

structure Poly where
  c : Value
  a : Value
  terms : List PolynomialWidth.Term
def Poly.eval (p : Poly) := PolynomialWidth.eval p.c p.a p.terms
def Poly.sec (p : Poly) := PolynomialWidth.sec p.a p.terms
def Poly.deriv (p : Poly) := PolynomialWidth.deriv p.a p.terms
def Poly.Positive (p : Poly) := 0≤p.a.v ∧ Nonnegative p.terms ∧ Active p.a p.terms
def composite (f g : Poly) (x : Value) := g.eval (f.eval x)
def scomp (f g : Poly) (x y : Value) := mul (f.sec x y) (g.sec (f.eval x) (f.eval y))
def dcomp (f g : Poly) (x : Value) := mul (f.deriv x) (g.deriv (f.eval x))

private theorem rational_pos {p q : Value} (h : 0<p.v) (m : le p q) : 0<q.v := by
  change p.v*q.d≤q.v*p.d at m
  rw [timesComm q.v p.d] at m
  exact reflectPos p.pos (tri (mulPos h q.pos) m)

private theorem mm {x y c : Value} (p : 0<c.v) (h : le x y) :
    le (mul x c) (mul y c) := by
  have T := scale (mulPos p c.pos) h
  dsimp only [le,mul] at T ⊢
  simp only [slide,timesComm,switch] at T ⊢
  exact T

private theorem mc (x y : Value) : mul x y=mul y x := by
  dsimp only [mul];congr 1 <;> exact timesComm _ _

private def chart (f : Poly) (h : f.Positive) {a b : Value} (a0 : 0<a.v) (ab : lt a b) :
    Chart f.eval a b := by
  let u := f.deriv a
  have up := PositivePolynomialSecant.deriv_positive f.a f.terms h.1 h.2.1 h.2.2 a0
  have r : u.d≤u.d*u.v := by
    have e := scale u.pos (show 1≤u.v from up)
    rwa [timesComm u.d 1,Int.one_mul] at e
  exact BoundedPolynomialChart.chart_with_factor f.c f.a f.terms h.1 h.2.1 h.2.2 a0 ab u.pos r

theorem exact (f g : Poly) (hf : f.Positive) (hg : g.Positive) {a b : Value}
    (a0 : 0<a.v) (ab : lt a b) (fa0 : 0<(f.eval a).v) {F I : Int} (F0 : 0<F) (I0 : 0<I) :
    (SecantForwardSharp.Uniform (composite f g) a b F ↔ (dcomp f g b).v≤F*(dcomp f g b).d) ∧
    (SecantInverseSharp.Uniform (composite f g) a b I ↔ (dcomp f g a).d≤I*(dcomp f g a).v) := by
  let c := chart f hf a0 ab
  let p := SecantProduct.polynomial f.c f.a f.terms (b:=b) hf.1 hf.2.1 hf.2.2 a0
  let q := SecantProduct.polynomial g.c g.a g.terms (b:=f.eval b) hg.1 hg.2.1 hg.2.2 fa0
  let T := SecantProduct.compose c p q
  have lower : ∀ x y,le a x → le y b → lt x y → le (dcomp f g a) (scomp f g x y) := by
    intro x y ax yb xy
    have U : le (f.deriv a) (f.sec x y) := PositivePolynomialSecant.floor f.a f.terms hf.2.1 a0 ax (weak xy)
    have v := c.weak_order a x (refl _) ax (transV (weak xy) yb)
    have w := c.weak_order x y ax (weak xy) yb
    have W : le (g.deriv (f.eval a)) (g.sec (f.eval x) (f.eval y)) :=
      PositivePolynomialSecant.floor g.a g.terms hg.2.1 fa0 v w
    have gp := PositivePolynomialSecant.deriv_positive g.a g.terms hg.1 hg.2.1 hg.2.2 fa0
    have fp := rational_pos (PositivePolynomialSecant.deriv_positive f.a f.terms hf.1 hf.2.1 hf.2.2 a0) U
    exact transV (mm gp U) (by unfold scomp; rw [mc (f.sec x y) (g.deriv (f.eval a)),mc (f.sec x y) (g.sec (f.eval x) (f.eval y))];exact mm fp W)
  have upper : ∀ x y,le a x → le y b → lt x y → le (scomp f g x y) (dcomp f g b) := by
    intro x y ax yb xy
    have U : le (f.sec x y) (f.deriv b) := BoundedPolynomialChart.cap f.a f.terms hf.2.1
      (transV (positive_left a0) ax) (weak xy) yb
    have v := c.weak_order a x (refl _) ax (transV (weak xy) yb)
    have w := c.weak_order x y ax (weak xy) yb
    have w' := c.weak_order y b (transV ax (weak xy)) yb (refl _)
    have W : le (g.sec (f.eval x) (f.eval y)) (g.deriv (f.eval b)) :=
      BoundedPolynomialChart.cap g.a g.terms hg.2.1 (transV (positive_left fa0) v) w w'
    have gp := rational_pos (PositivePolynomialSecant.deriv_positive g.a g.terms hg.1 hg.2.1 hg.2.2 fa0)
      (PositivePolynomialSecant.floor g.a g.terms hg.2.1 fa0 v w)
    have fp := rational_pos (PositivePolynomialSecant.deriv_positive f.a f.terms hf.1 hf.2.1 hf.2.2 a0)
      (transV (PositivePolynomialSecant.floor f.a f.terms hf.2.1 a0 ax (weak xy)) U)
    exact transV (mm gp U) (by unfold dcomp; rw [mc (f.deriv b) (g.sec (f.eval x) (f.eval y)),mc (f.deriv b) (g.deriv (f.eval b))];exact mm fp W)
  exact ⟨SecantForwardSharp.exact T upper ab F0,SecantInverseSharp.exact T lower ab I0⟩

theorem rounded_product_strict : PolynomialTangentRank.ceiling (3*3) (2*2) <
    (PolynomialTangentRank.ceiling 3 2)*(PolynomialTangentRank.ceiling 3 2) := by decide

#print axioms exact
#print axioms rounded_product_strict
end PolynomialCompositionSharp

