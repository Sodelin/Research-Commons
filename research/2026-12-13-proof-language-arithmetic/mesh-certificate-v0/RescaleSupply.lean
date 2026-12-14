import TableSupply
set_option autoImplicit false
namespace RescaleSupply
open ModulusZone CoordinateStocks PairArithmetic SignedOrderCore TableSupply

private theorem chooseFinite {A : Type} (defaultValue : A) (ok : Nat → A → Prop) (n : Nat)
    (h : ∀ i, i<n → ∃ v, ok i v) :
    ∃ ys : Nat → A, ∀ i, i<n → ok i (ys i) := by
  induction n with
  | zero => exact ⟨fun _ => defaultValue, fun _ k => False.elim (Nat.not_lt_zero _ k)⟩
  | succ n ih =>
    obtain ⟨ys,ys_ok⟩ := ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self _)))
    obtain ⟨v,hv⟩ := h n (Nat.lt_succ_self _)
    refine ⟨fun i => if i=n then v else ys i,?_⟩
    intro i hi
    change ok i (if i=n then v else ys i)
    by_cases e : i=n
    · subst i
      rw [if_pos rfl]
      exact hv
    · rw [if_neg e]
      exact ys_ok i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) e)


-- Requiring all equivalent fractions to be admitted is unnecessary.
-- At each actual tag, one reading stable under upward scaling suffices.
def multiple (x : Value) (k : Int) (h : 0<k) : Value :=
  ⟨x.v*k,x.d*k,mulPos x.pos h⟩

def Supports (G : Value → Value → Prop) (x : Value) : Prop :=
  ∃ y : Value, ∀ (k : Int) (h : 0<k), G x (multiple y k h)

theorem from_respect {G : Value → Value → Prop} {x : Value}
    (supply : ∃ y, G x y)
    (respect : ∀ a b c, G a b → b.v*c.d=c.v*b.d → G a c) : Supports G x := by
  obtain ⟨y,h⟩ := supply
  refine ⟨y,fun k hk => respect x y (multiple y k hk) h ?_⟩
  change y.v*(y.d*k) = y.v*k*y.d
  rw [slide, timesComm k]

private theorem complement_pos (d : Nat → Int) (i n : Nat) (pos : ∀ i, 0<d i) :
    0<complement d i n := by
  induction n with
  | zero => exact positive 0
  | succ n ih =>
    rw [complement]
    split
    · exact ih
    · exact mulPos ih (pos n)

theorem exists_fixed {G : Value → Value → Prop}
    (p : Native) (tag : Nat → Int) (h : Int)
    (inside : ∀ i, i<p.last → p.node i≤tag i ∧ tag i≤p.node (i+1))
    (mesh : ∀ i, i<p.last → p.node (i+1)-p.node i≤h)
    (supply : ∀ i, i<p.last → Supports G (tagPoint p tag i)) :
    ∃ t : ArbitraryTag.Table G p, t.h=h ∧ t.tag=tag := by
  obtain ⟨ys, good⟩ := chooseFinite (A:=Value) ⟨0,1,positive 0⟩
    (fun i y => ∀ (k : Int) (hk : 0<k), G (tagPoint p tag i) (multiple y k hk)) p.last supply
  let d := fun i => (ys i).d
  let z := product d p.last
  have pos : 0<z := product_pos d p.last (fun i => (ys i).pos)
  refine ⟨⟨z, pos, h, tag, fun i => (ys i).v*complement d i p.last, inside, mesh, ?_⟩,rfl,rfl⟩
  intro i hi
  have u := good i hi (complement d i p.last) (complement_pos d i p.last (fun j => (ys j).pos))
  have v : multiple (ys i) (complement d i p.last) (complement_pos d i p.last
      (fun j => (ys j).pos)) = ⟨(ys i).v*complement d i p.last,z,pos⟩ := by
    have e := factor d i p.last hi
    have c : (⟨d i*complement d i p.last, mulPos (ys i).pos (complement_pos d i p.last
        (fun j => (ys j).pos))⟩ : {k : Int // 0<k}) = ⟨z,pos⟩ := Subtype.eq e
    exact congrArg (fun a : {k : Int // 0<k} => Value.mk ((ys i).v*complement d i p.last) a.val a.property)
      c
  rw [v] at u
  exact u

-- Allow only denominators expressible as twice a positive integer.
-- The downward rewrite 0/2 to 0/1 is unavailable.
def evenZero (_ y : Value) : Prop := y.v=0 ∧ ∃ k : Int, 0<k ∧ y.d=2*k

theorem strict :
    (∀ x, Supports evenZero x) ∧
    ¬ (∀ a b c, evenZero a b → b.v*c.d=c.v*b.d → evenZero a c) := by
  let a : Value := ⟨0,1,positive 0⟩
  let b : Value := ⟨0,2,positive 1⟩
  constructor
  · exact fun x => ⟨b,fun k hk => ⟨zeroTimes k,k,hk,rfl⟩⟩
  · intro r
    have h := r a b a ⟨rfl,1,positive 0,rfl⟩ rfl
    obtain ⟨k,p,e⟩ := h.2
    have q := scale (positive 1) (show (1:Int) ≤ k from p)
    change (2:Int)*1 ≤ 2*k at q
    rw [←e] at q
    exact noLt q (show (1:Int) < 2*1 from refl 2)

#print axioms from_respect
#print axioms exists_fixed
#print axioms strict
end RescaleSupply
