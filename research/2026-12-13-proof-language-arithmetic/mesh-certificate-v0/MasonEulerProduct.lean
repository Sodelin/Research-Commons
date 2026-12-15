import CoefficientPole
set_option autoImplicit false
namespace CoefficientPole.EulerProduct

variable {C : Type} (A : Rules C)

structure Laws where
  prodRight : ∀ {x y z}, A.eq x y → A.eq (A.prod z x) (A.prod z y)
  addRight : ∀ {x y z}, A.eq x y → A.eq (A.add z x) (A.add z y)
  linear : ∀ i x y, A.eq (A.wt i (A.add x y)) (A.add (A.wt i x) (A.wt i y))
  index : ∀ i j x, A.eq (A.wt (i+j) x) (A.add (A.wt i x) (A.wt j x))
  exchange : ∀ a b c d, A.eq (A.add (A.add a b) (A.add c d))
    (A.add (A.add a c) (A.add b d))

variable {A}

private theorem map_add (L : Laws A) {a b c d : C} (l : A.eq a b) (r : A.eq c d) :
    A.eq (A.add a c) (A.add b d) :=
  A.chain (A.addEq l) (L.addRight r)

def leftCost (A : Rules C) (i : Nat) (p q : Series C) : Nat→C
  | 0 => A.prod (A.wt i (p 0)) (q 0)
  | n+1 => A.add (A.prod (A.wt i (p 0)) (q (n+1))) (leftCost A (i+1) (tail p) q n)

def rightCost (A : Rules C) (j : Nat) (p q : Series C) : Nat→C
  | 0 => A.prod (p 0) (A.wt j (q 0))
  | n+1 => A.add (A.prod (p 0) (A.wt (j+(n+1)) (q (n+1)))) (rightCost A j (tail p) q n)

private theorem split_weight (L : Laws A) (i j : Nat) (x y : C) :
    A.eq (A.wt (i+j) (A.prod x y))
      (A.add (A.prod (A.wt i x) y) (A.prod x (A.wt j y))) :=
  A.chain (L.index i j _) (map_add L (A.sym (A.eLeft i x y)) (A.sym (A.eRight j x y)))

theorem shifted_product (L : Laws A) (i j : Nat) (p q : Series C) (n : Nat) :
    A.eq (A.wt ((i+j)+n) (mul A p q n)) (A.add (leftCost A i p q n) (rightCost A j p q n)) := by
  induction n generalizing p i j with
  | zero => exact split_weight L i j (p 0) (q 0)
  | succ n ih =>
    have e : (i+j)+(n+1)=i+(j+(n+1)) := Nat.add_assoc _ _ _
    have v : (i+j)+(n+1)=((i+1)+j)+n := by
      exact (Nat.add_succ (i+j) n).trans ((Nat.add_right_comm (i+j) n 1).trans
        (congrArg (fun z=>z+n) (Nat.add_right_comm i j 1)))
    let h := Nat.succ n
    have x := split_weight L i (j+(n+1)) (p 0) (q (n+1))
    have y := ih (i+1) j (tail p)
    rw [←e] at x
    rw [←v] at y
    exact A.chain (L.linear ((i+j)+h) _ _)
      (A.chain (map_add L x y) (L.exchange _ _ _ _))

def shifted (A : Rules C) (i : Nat) (p : Series C) : Series C := fun k=>A.wt (i+k) (p k)

private theorem mul_left_congr (L : Laws A) (p q r : Series C) (f : ∀ k,A.eq (p k) (q k)) (n : Nat) :
    A.eq (mul A p r n) (mul A q r n) := by
  induction n generalizing p q with
  | zero => exact A.prodEq (f 0)
  | succ n ih =>
    exact map_add L (A.prodEq (f 0)) (ih (tail p) (tail q) (fun j=>f (j+1)))

private theorem left_formula (L : Laws A) (i : Nat) (p q : Series C) (n : Nat) :
    A.eq (leftCost A i p q n) (mul A (shifted A i p) q n) := by
  induction n generalizing i p with
  | zero => exact A.refl _
  | succ n ih =>
    have eq (k : Nat) : A.eq (shifted A (i+1) (tail p) k) (tail (shifted A i p) k) := by
      unfold shifted tail
      rw [Nat.add_right_comm i 1 k]
      exact A.refl _
    exact map_add L (A.refl _)
      (A.chain (ih (i+1) (tail p)) (mul_left_congr L _ _ _ eq n))

private theorem right_formula (L : Laws A) (j : Nat) (p q : Series C) (n : Nat) :
    A.eq (rightCost A j p q n) (mul A p (shifted A j q) n) := by
  induction n generalizing p with
  | zero => exact A.refl _
  | succ n ih => exact map_add L (A.refl _) (ih (tail p))

private theorem mul_right_congr (L : Laws A) (p q r : Series C) (f : ∀ k,A.eq (q k) (r k)) (n : Nat) :
    A.eq (mul A p q n) (mul A p r n) := by
  induction n generalizing p with
  | zero => exact L.prodRight (f 0)
  | succ n ih => exact map_add L (L.prodRight (f (n+1))) (ih (tail p))

theorem leibniz (L : Laws A) (p q : Series C) (n : Nat) :
    A.eq (euler A (mul A p q) n)
      (A.add (mul A (euler A p) q n) (mul A p (euler A q) n)) := by
  have h := shifted_product L 0 0 p q n
  have l := left_formula L 0 p q n
  have r := right_formula L 0 p q n
  have eq (p : Series C) (k : Nat) : A.eq (shifted A 0 p k) (euler A p k) := by
    unfold shifted euler
    rw [Nat.zero_add]
    exact A.refl _
  have x := mul_left_congr L (shifted A 0 p) (euler A p) q (eq p) n
  have y := mul_right_congr L p (shifted A 0 q) (euler A q) (eq q) n
  have ez : 0+0+n=n := Nat.zero_add n
  rw [ez] at h
  exact A.chain h (map_add L (A.chain l x) (A.chain r y))

#print axioms shifted_product
#print axioms leibniz
end CoefficientPole.EulerProduct

