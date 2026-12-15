import RationalSquareObstruction1555
set_option autoImplicit false
namespace RationalSquareDescent

private theorem zero_or_one (n : Nat) : n%2=0 ∨ n%2=1 := by
  have h := Nat.mod_lt n (show 0<2 from by decide)
  cases e : n%2 with
  | zero => exact Or.inl rfl
  | succ k =>
    cases k with
    | zero => exact Or.inr rfl
    | succ k =>
      rw [e] at h
      exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) h)

private theorem even_numerator (u v a b : Nat) (hb : b%2=1)
    (h : (u*u)*b=(2*a)*(v*v)) : u%2=0 := by
  have e := congrArg (fun x : Nat=>x%2) h
  dsimp only at e
  rw [Nat.mul_mod (u*u) b 2, Nat.mul_mod u u 2, hb,
    Nat.mul_mod (2*a) (v*v) 2, Nat.mul_mod 2 a 2] at e
  simp only [Nat.reduceMod,Nat.zero_mul] at e
  have p := zero_or_one u
  rcases p with p|p
  · exact p
  · rw [p] at e
    contradiction

private theorem odd_denominator_obstruction (u v a b : Nat) (ha : a%2=1)
    (hu : u%2=0) (h : (u*u)*b=(2*a)*(v*v)) : v%2=0 := by
  have q := zero_or_one v
  rcases q with q|q
  · exact q
  have Ua := Nat.mod_add_div u 2
  rw [hu,Nat.zero_add] at Ua
  have Va := Nat.mod_add_div v 2
  rw [q] at Va
  have Aa := Nat.mod_add_div a 2
  rw [ha] at Aa
  have L : 4*((u/2)*(u/2)*b)=(2*a)*(v*v) := by
    calc
      _ = ((2*(u/2))*(2*(u/2)))*b := by rw [show (4:Nat)=2*2 from rfl]; simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
      _ = _ := by rw [Ua,h]
  have D : a*(v*v)=2*((u/2)*(u/2)*b) := by
    apply Nat.mul_left_cancel (n:=2) (by decide)
    rw [←Nat.mul_assoc 2 a,←L,Nat.mul_assoc 2 2]
  have e := congrArg (fun x : Nat=>x%2) D
  dsimp only at e
  rw [Nat.mul_mod a (v*v) 2, Nat.mul_mod v v 2,ha,q,
    Nat.mul_mod 2 ((u/2)*(u/2)*b) 2] at e
  simp only [Nat.reduceMod,Nat.zero_mul] at e
  contradiction

/-- A rational square cannot have one factor of 2 in a quotient of odd
    numerator and odd denominator. No coprime-input hypothesis is assumed. -/
theorem not_square (u v a b : Nat) (hv : 0<v) (ha : a%2=1) (hb : b%2=1) :
    (u*u)*b≠(2*a)*(v*v) := by
  induction v using Nat.strongRecOn generalizing u with
  | ind v ih =>
    intro h
    have ue := even_numerator u v a b hb h
    have ve := odd_denominator_obstruction u v a b ha ue h
    have U := Nat.mod_add_div u 2
    have V := Nat.mod_add_div v 2
    rw [ue,Nat.zero_add] at U
    rw [ve,Nat.zero_add] at V
    have vv : 0<v/2 := Nat.pos_of_ne_zero (fun e=>Nat.ne_of_gt hv (by rw [e, Nat.mul_zero] at V; exact V.symm))
    apply ih (v/2) (Nat.div_lt_self hv (by decide)) (u/2) vv
    apply Nat.mul_left_cancel (n:=4) (by decide)
    calc
      4*((u/2)*(u/2)*b) = ((2*(u/2))*(2*(u/2)))*b := by rw [show (4:Nat)=2*2 from rfl]; simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
      _ = (u*u)*b := by rw [U]
      _ = (2*a)*(v*v) := h
      _ = (2*a)*((2*(v/2))*(2*(v/2))) := by rw [V]
      _ = 4*((2*a)*((v/2)*(v/2))) := by rw [show (4:Nat)=2*2 from rfl]; simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open RealLinear (mul)

open RationalSquareObstruction (OddTag twiceOddStock squarePulled)

theorem no_square_tag (x t : Value) (h : OddTag x) :
    ¬Same (mul t t) x := by
  rintro p
  obtain ⟨a,b,hb,ha,odd,e⟩ := h
  have q := same_trans p e
  change (t.v*t.v)*Int.ofNat b = Int.ofNat (2*a)*(t.d*t.d) at q
  have z := congrArg Int.natAbs q
  simp only [Int.natAbs_mul,Int.natAbs_ofNat] at z
  exact not_square t.v.natAbs t.d.natAbs a b (Int.natAbs_pos.mpr (Int.ne_of_gt t.pos)) ha odd z

theorem no_mesh {G : RationalDensity.Graph} (h : ∀ x v,G x v→OddTag x)
    {k : Int} {a b v : Value} (p : OrdinaryTag.Sum (squarePulled G) k a b v) : False := by
  induction p with
  | leaf _ _ _ _ e =>
    obtain ⟨z,v,g,e,_⟩ := e
    exact no_square_tag z _ (h z v g) e
  | join _ _ e _ => exact e

theorem no_readout {G : RationalDensity.Graph} (h : ∀ x v,G x v→OddTag x)
    (a b : Value) : ¬RelationalTail.Supply (OrdinaryTag.ordinary (squarePulled G) a b) := by
  intro H
  obtain ⟨_,_,_,p⟩ := H 0
  exact no_mesh h p

#print axioms no_square_tag
#print axioms no_mesh
#print axioms no_readout
#print axioms not_square
end RationalSquareDescent
