import EllipseChord
set_option autoImplicit false
namespace RootTick

def search (N D l u : Int) (hn : 0 ≤ l) (h : l < u)
    (a : D*(l*l) ≤ N) (b : N < D*(u*u)) :
    {k : Int // 0 ≤ k ∧ D*(k*k) ≤ N ∧ N < D*((k+1)*(k+1))} :=
  if f : u ≤ l+1 then
    ⟨l,hn,a,by rwa [show l+1=u by omega]⟩
  else
    let m := (l+u)/2
    if p : D*(m*m) ≤ N then
      search N D m u (by unfold m; omega) (by unfold m; omega) p b
    else
      search N D l m hn (by unfold m; omega) a (by omega)
termination_by (u-l).toNat
decreasing_by all_goals omega

def Band (N D q k : Int) : Prop :=
  0 ≤ k ∧ D*(k*k) ≤ N*(q*q) ∧ N*(q*q) < D*((k+1)*(k+1))

def supply (N D q : Int) (hn : 0 ≤ N) (hd : 0 < D) (hq : 0 < q) :
    {k : Int // Band N D q k} := by
  let T := N*(q*q)
  have ht : 0 ≤ T := Int.mul_nonneg hn (Int.le_of_lt (Int.mul_pos hq hq))
  have hu : 1 ≤ T+1 := by omega
  have hu' : 1 ≤ (T+1)*(T+1) := by
    have w := Int.mul_self_le_mul_self (by decide : (0:Int)≤1) hu
    omega
  have p := Int.mul_le_mul_of_nonneg_right hu (show 0≤T+1 by omega)
  have r := Int.mul_le_mul_of_nonneg_right (show 1≤D by omega) (Int.le_of_lt hu')
  rw [Int.one_mul] at p r
  exact search T D 0 (T+1) (by decide) (by omega) (by simpa using ht) (by omega)

theorem cross {N D M E q r k j : Int} (hd : 0<D) (he : 0<E)
    (hq : 0<q) (hr : 0<r) (ord : N*E ≤ M*D) (x : Band N D q k) (y : Band M E r j) :
    k*r < (j+1)*q := by
  have p := Int.mul_le_mul_of_nonneg_right x.2.1
    (Int.le_of_lt (Int.mul_pos he (Int.mul_pos hr hr)))
  have o := Int.mul_le_mul_of_nonneg_right ord
    (Int.le_of_lt (Int.mul_pos (Int.mul_pos hq hq) (Int.mul_pos hr hr)))
  have s := Int.mul_lt_mul_of_pos_right y.2.2 (Int.mul_pos hd (Int.mul_pos hq hq))
  apply Int.lt_of_not_ge
  intro g
  have z := Int.mul_self_le_mul_self (Int.mul_nonneg (by have := y.1; omega) (Int.le_of_lt hq)) g
  have w := Int.mul_le_mul_of_nonneg_right z (Int.le_of_lt (Int.mul_pos hd he))
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at p o s w
  omega

theorem overlap {N D M E q r k j : Int} (hd : 0<D) (he : 0<E)
    (hq : 0<q) (hr : 0<r) (eq : N*E=M*D) (x : Band N D q k) (y : Band M E r j) :
    k*r < (j+1)*q ∧ j*q < (k+1)*r :=
  ⟨cross hd he hq hr (by omega) x y,
   cross he hd hr hq (by omega) y x⟩

theorem nonneg (a : Int) : 0 ≤ a*a := by
  by_cases p : 0 ≤ a
  · exact Int.mul_nonneg p p
  · have z := Int.mul_nonneg (show 0 ≤ -a by omega) (show 0 ≤ -a by omega)
    simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using z

def chordSupply (a b d t e u q : Int)
    (hd : 0 < EllipseChord.Z d t) (he : 0 < EllipseChord.Z e u) (hq : 0 < q) :
    let N := (4*EllipseChord.sq (EllipseChord.gap d t e u))*
      (EllipseChord.sq b*(EllipseChord.Z d t*EllipseChord.Z e u)+
        (EllipseChord.sq a-EllipseChord.sq b)*EllipseChord.sq (EllipseChord.skew d t e u))
    let D := EllipseChord.sq (EllipseChord.Z d t*EllipseChord.Z e u)
    {k : Int // Band N D q k} := by
  apply supply _ _ _ _ (Int.mul_pos (Int.mul_pos hd he) (Int.mul_pos hd he)) hq
  rw [← EllipseChord.chord]
  exact Int.add_nonneg (nonneg _) (nonneg _)

#print axioms supply
#print axioms cross
#print axioms overlap
#print axioms chordSupply
end RootTick
