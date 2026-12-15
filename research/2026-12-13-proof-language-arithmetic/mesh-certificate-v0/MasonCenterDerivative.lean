import MasonIntegerCenter
set_option autoImplicit false
namespace CoefficientPole.IntegerCenterDiff
open IntegerSynthetic (rebuild rebuild_slots)
open IntegerCenter (recenter transport_rebuild tail_rebuild rebuild_as_mul linear)
open ListDegree (coefficients diffList diff_coeff scaleRows)
open IntegerHost (rules laws)
open OrdinaryProduct (derivative product_rule)
open PairArithmetic (asc comm zeroTimes distribute subJoin)

def addRow : List Int→List Int→List Int
  | [], q => q
  | p, [] => p
  | a::p,b::q => (a+b)::addRow p q

private theorem zeroAdd (x : Int) : 0+x=x := (comm _ _).trans (Int.add_zero _)

theorem coeff_add (p q : List Int) (n : Nat) :
    coefficients (addRow p q) n=coefficients p n+coefficients q n := by
  induction p generalizing q n with
  | nil => cases q <;> exact (zeroAdd _).symm
  | cons a p ih =>
    cases q with
    | nil => exact (Int.add_zero _).symm
    | cons b q => cases n with
      | zero => rfl
      | succ n => exact ih q n

private theorem add_length (p q : List Int) (h : p.length=q.length) :
    (addRow p q).length=p.length := by
  induction p generalizing q with
  | nil => cases q <;> exact h.symm
  | cons a p ih =>
    cases q with
    | nil => exact False.elim (Nat.noConfusion h)
    | cons b q => exact congrArg Nat.succ (ih q (Nat.succ.inj h))

private theorem list_ext (p q : List Int) (h : p.length=q.length)
    (agree : ∀ n,coefficients p n=coefficients q n) : p=q := by
  induction p generalizing q with
  | nil => cases q with
    | nil => rfl
    | cons a p => exact False.elim (Nat.noConfusion h)
  | cons a p ih =>
    cases q with
    | nil => exact False.elim (Nat.noConfusion h)
    | cons b q =>
      exact (congrArg (fun z=>z::p) (agree 0)).trans
        (congrArg (List.cons b) (ih q (Nat.succ.inj h) (fun n=>agree (n+1))))

private theorem rebuild_add (r b c : Int) (p q : List Int) (h : p.length=q.length) :
    rebuild r (b+c) (addRow p q)=addRow (rebuild r b p) (rebuild r c q) := by
  induction p generalizing q b c with
  | nil => cases q with
    | nil => rfl
    | cons a p => exact False.elim (Nat.noConfusion h)
  | cons x p ih =>
    cases q with
    | nil => exact False.elim (Nat.noConfusion h)
    | cons y q =>
      change ((b+c)-r*(x+y))::rebuild r (x+y) (addRow p q)=
        ((b-r*x)+(c-r*y))::addRow (rebuild r x p) (rebuild r y q)
      rw [distribute,←subJoin,ih x y q (Nat.succ.inj h)]

private theorem center_length (r : Int) (p : List Int) :
    (recenter r p).length=p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => exact (rebuild_slots _ _ _).trans (congrArg Nat.succ ih)

theorem center_add (r : Int) (p q : List Int) (h : p.length=q.length) :
    recenter r (addRow p q)=addRow (recenter r p) (recenter r q) := by
  induction p generalizing q with
  | nil => cases q with
    | nil => rfl
    | cons a p => exact False.elim (Nat.noConfusion h)
  | cons x p ih =>
    cases q with
    | nil => exact False.elim (Nat.noConfusion h)
    | cons y q =>
      have h' := Nat.succ.inj h
      have len := (center_length r p).trans (h'.trans (center_length r q).symm)
      change rebuild (-r) (x+y) (recenter r (addRow p q))=
        addRow (rebuild (-r) x (recenter r p)) (rebuild (-r) y (recenter r q))
      rw [ih q h',rebuild_add _ _ _ _ _ len]

private theorem scale_len (i : Nat) (p : List Int) : (scaleRows i p).length=p.length := by
  induction p generalizing i with
  | nil => rfl
  | cons x p ih => exact congrArg Nat.succ (ih (i+1))

private theorem diff_len (x : Int) (p : List Int) : (diffList (x::p)).length=p.length :=
  scale_len 1 p

theorem diff_rebuild_coeff (r b : Int) (q : List Int) (n : Nat) :
    coefficients (diffList (rebuild r b q)) n=
      coefficients (addRow q (rebuild r 0 (diffList q))) n := by
  let p := coefficients q
  have bzero : derivative rules (coefficients (rebuild r b q)) n=
      derivative rules (coefficients (rebuild r 0 q)) n := by
    change Int.ofNat (n+1)*coefficients (rebuild r b q) (n+1)=
      Int.ofNat (n+1)*coefficients (rebuild r 0 q) (n+1)
    rw [tail_rebuild,tail_rebuild]
  have h : derivative rules (coefficients (rebuild r 0 q)) n=
      derivative rules (mul rules (linear r) p) n := by
    exact congrArg (fun z=>Int.ofNat (n+1)*z) (rebuild_as_mul r q (n+1))
  have unitD (i : Nat) : derivative rules (linear r) i=IntegerConvolution.one i := by
    cases i <;> rfl
  have L : mul rules (derivative rules (linear r)) p n=p n :=
    (IntegerConvolution.congruence _ _ _ _ unitD (fun _=>rfl) n).trans (IntegerConvolution.unit p n)
  have R : mul rules (linear r) (derivative rules p) n=coefficients (rebuild r 0 (diffList q)) n :=
    (IntegerConvolution.congruence _ _ _ _ (fun _=>rfl) (fun k=>(diff_coeff q k).symm) n).trans
      (rebuild_as_mul r (diffList q) n).symm
  exact (diff_coeff _ n).trans (bzero.trans (h.trans
    ((product_rule laws (linear r) p n).trans
      ((congrArg (fun z=>z+mul rules (linear r) (derivative rules p) n) L).trans
        ((congrArg (fun z=>p n+z) R).trans (coeff_add _ _ n).symm)))))

theorem diff_rebuild (r b x : Int) (q : List Int) :
    diffList (rebuild r b (x::q))=addRow (x::q) (rebuild r 0 (diffList (x::q))) := by
  apply list_ext
  · have l : (diffList (rebuild r b (x::q))).length=(x::q).length :=
      (diff_len (b-r*x) (rebuild r x q)).trans (rebuild_slots r x q)
    have er : (rebuild r 0 (diffList (x::q))).length=(x::q).length :=
      (rebuild_slots _ _ _).trans (congrArg Nat.succ (diff_len x q))
    exact l.trans (add_length _ _ er.symm).symm
  · exact diff_rebuild_coeff r b (x::q)

private theorem rebuild_zero (b : Int) (p : List Int) : rebuild 0 b p=b::p := by
  induction p generalizing b with
  | nil => rfl
  | cons x p ih =>
    change (b-0*x)::rebuild 0 x p=b::x::p
    rw [zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,ih]

theorem commute (s : Int) (p : List Int) :
    recenter s (diffList p)=diffList (recenter s p) := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    cases p with
    | nil => rfl
    | cons x q =>
      have width : (x::q : List Int).length=(rebuild 0 0 (diffList (x::q))).length :=
        ((rebuild_slots _ _ _).trans (congrArg Nat.succ (diff_len x q))).symm
      have h := diff_rebuild 0 b x q
      rw [rebuild_zero] at h
      rw [h,center_add _ _ _ width,transport_rebuild,ih]
      change addRow (recenter s (x::q)) (rebuild (0-s) 0 (diffList (recenter s (x::q))))=
        diffList (rebuild (-s) b (recenter s (x::q)))
      rw [Int.sub_eq_add_neg,zeroAdd]
      change addRow (rebuild (-s) x (recenter s q)) (rebuild (-s) 0
        (diffList (rebuild (-s) x (recenter s q))))=
        diffList (rebuild (-s) b (rebuild (-s) x (recenter s q)))
      cases z : recenter s q <;> exact (diff_rebuild _ _ _ _).symm

#print axioms center_add
#print axioms diff_rebuild_coeff
#print axioms commute
end CoefficientPole.IntegerCenterDiff

