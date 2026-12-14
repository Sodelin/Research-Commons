import WindowAddition
import CutCancellation
set_option autoImplicit false
namespace WindowAddition
open ModulusZone RelationalTail SignedOrderCore PairArithmetic
variable {G : Value → Value → Prop} {a b c x : Value} {n : Nat}

theorem supplied {F : Family} (s : ∀ i, ∃ y, F i y) : Supply F := by
  intro i
  obtain ⟨y,h⟩ := s i
  exact ⟨y,i,Nat.le_refl _,h⟩

private theorem castLe {i j : Nat} (h : i≤j) : Int.ofNat i ≤ Int.ofNat j := by
  have p : Int.ofNat i + Int.ofNat (j-i) = Int.ofNat j := congrArg Int.ofNat (cut h)
  change Int.NonNeg (Int.ofNat j - Int.ofNat i)
  rw [←p,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _

-- The empty-grid case permits h≤0, where monotonicity in precision reverses.
theorem at_cutoff (s : Late (window G a b) n x) : window G a b n x := by
  obtain ⟨i,hi,p,l,r,T,h,e⟩ := s
  refine ⟨p,l,r,T,?_,e⟩
  by_cases pos : 0<T.h
  · exact weakStrict (rightScale pos (orderJoin (castLe hi) (refl 1))) h
  · have u := scale (positive n) (order pos)
    rw [Int.mul_zero] at u
    exact weakStrict u p.stockPos

theorem all_pairs {y : Value} (l : Late (window G a b) n x)
    (r : Late (window G b c) n y) :
    Late (window G a c) n (plus x y) :=
  ⟨n,Nat.le_refl n,join_readings (at_cutoff l) (at_cutoff r)⟩

theorem joined_subset (b : Value) (h : Late (sumName (window G a b) (window G b c)) n x) :
    Late (window G a c) n x := by
  obtain ⟨u,v,l,r,rfl⟩ := sum_late.mp h
  exact all_pairs l r

theorem parts_cauchy (sl : Supply (window G a b)) (sr : Supply (window G b c))
    (cw : Cauchy (window G a c)) :
    Cauchy (window G a b) ∧ Cauchy (window G b c) := by
  apply (cauchy_iff_sum sl sr).mp
  intro k hk
  obtain ⟨m,h⟩ := cw k hk
  exact ⟨m,fun x y l r => h x y (joined_subset b l) (joined_subset b r)⟩

theorem add_upper (sl : Supply (window G a b)) (sr : Supply (window G b c))
    (cw : Cauchy (window G a c)) (p : Value) :
    Upper (window G a c) p ↔ ∃ q r, Upper (window G a b) q ∧
      Upper (window G b c) r ∧ RelationalTail.lt (plus q r) p := by
  have i := upper_sum (G:=window G b c) sl (parts_cauchy sl sr cw).1 p
  constructor
  · rintro ⟨k,hk,m,t⟩
    exact i.mp ⟨k,hk,m,fun x h => t x (joined_subset b h)⟩
  · intro h
    obtain ⟨k,hk,m,t⟩ := i.mpr h
    have pos := mulPos (positive 1) hk
    obtain ⟨j,u⟩ := cw _ pos
    obtain ⟨x,hx⟩ := sum_supply sl sr (m+j)
    refine ⟨_,pos,j,?_⟩
    intro z hz
    exact (split (t x (lower_cutoff (Nat.le_add_right _ _) hx)) z).resolve_left
      (u z x hz (joined_subset b (lower_cutoff (Nat.le_add_left _ _) hx)))

theorem add_lower_min (sl : Supply (window G a b)) (sr : Supply (window G b c))
    (cw : Cauchy (window G a c)) (p : Value) :
    Lower (window G a c) p ↔ ∃ q r, Lower (window G a b) q ∧
      Lower (window G b c) r ∧ RelationalTail.lt p (plus q r) := by
  obtain ⟨cl,cr⟩ := parts_cauchy sl sr cw
  apply JoinAudit.exact_add cl cr cw _ p
  intro m
  obtain ⟨x,l⟩ := sl m
  obtain ⟨y,r⟩ := sr m
  exact ⟨x,y,l,r,all_pairs l r⟩

#print axioms supplied
#print axioms at_cutoff
#print axioms all_pairs
#print axioms joined_subset
#print axioms parts_cauchy
#print axioms add_upper
#print axioms add_lower_min
end WindowAddition
