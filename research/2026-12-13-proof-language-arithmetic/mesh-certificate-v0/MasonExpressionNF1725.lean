import MasonChoiceCertificate1720
set_option autoImplicit false
namespace CoefficientPole.MasonExpressionNF
open MasonFiniteLattice (Row EqCoeff)
open MasonFiniteDistributivity (gcdf lcmf gcd_recode)
open MasonLiveDistributivity (gcd lcm)
open MasonIntegralGcdTotal (associate alias trans)
open MasonTotalLcmAlgebra (Normalized equivalent)
open ListDegree (coefficients)

inductive Expr where
  | atom (p : Row)
  | bottom
  | top
  | meet (A B : Expr)
  | join (A B : Expr)

/-- Atom normalization keeps every coefficient up to a single global sign
    or the harmless spelling of zero; 1 and 0 are divisibility bottom/top. -/
def eval : Expr → Row
  | .atom p => (associate p).row
  | .bottom => [1]
  | .top => []
  | .meet A B => gcd (eval A) (eval B)
  | .join A B => lcm (eval A) (eval B)

abbrev Clauses := List (List Row)

def merge (A B : Clauses) : Clauses :=
  (A.map (fun a=>B.map (a++·))).flatten

def dnf : Expr → Clauses
  | .atom p => [[p]]
  | .bottom => []
  | .top => [[]]
  | .meet A B => merge (dnf A) (dnf B)
  | .join A B => dnf A++dnf B

def cnf : Expr → Clauses
  | .atom p => [[p]]
  | .bottom => [[]]
  | .top => []
  | .meet A B => cnf A++cnf B
  | .join A B => merge (cnf A) (cnf B)

abbrev evalD (A : Clauses) : Row := lcmf (A.map gcdf)
abbrev evalC (A : Clauses) : Row := gcdf (A.map lcmf)

private theorem map_fuse {a b c : Type} (X : List a) (f : a→b) (g : b→c) :
    (X.map f).map g=X.map (fun x=>g (f x)) := by
  induction X with
  | nil => rfl
  | cons x X ih => exact congrArg (List.cons (g (f x))) ih

private theorem map_flat {a b : Type} (X : List (List a)) (f : a→b) :
    X.flatten.map f=(X.map (List.map f)).flatten := by
  induction X with
  | nil => rfl
  | cons xs X ih =>
    change (xs++X.flatten).map f=xs.map f++(X.map (List.map f)).flatten
    rw [List.map_append,ih]

private theorem lmap {a : Type} (X : List a) (f g : a→Row) (E : ∀ x,EqCoeff (f x) (g x)) :
    EqCoeff (lcmf (X.map f)) (lcmf (X.map g)) := by
  induction X with
  | nil => exact fun _=>rfl
  | cons x X ih => exact MasonTotalLcmAlgebra.recode (E x) ih

private theorem gmap {a : Type} (X : List a) (f g : a→Row) (E : ∀ x,EqCoeff (f x) (g x)) :
    EqCoeff (gcdf (X.map f)) (gcdf (X.map g)) := by
  induction X with
  | nil => exact fun _=>rfl
  | cons x X ih => exact gcd_recode (E x) ih

private theorem dblock (a : List Row) (B : Clauses) :
    EqCoeff (lcmf (B.map (fun b=>gcdf (a++b)))) (gcd (gcdf a) (evalD B)) := by
  intro k
  have D := MasonFiniteDistributivity.meet (gcdf a) (B.map gcdf) k
  rw [map_fuse] at D
  exact (lmap B _ _ (fun b=>MasonFiniteRectangle.gcd_append a b) k).trans D.symm

private theorem cblock (a : List Row) (B : Clauses) :
    EqCoeff (gcdf (B.map (fun b=>lcmf (a++b)))) (lcm (lcmf a) (evalC B)) := by
  intro k
  have D := MasonFiniteDistributivity.join (lcmf a) (B.map lcmf) k
  rw [map_fuse] at D
  exact (gmap B _ _ (fun b=>MasonFiniteRectangle.lcm_append a b) k).trans D.symm

theorem dmerge (A B : Clauses) : EqCoeff (evalD (merge A B)) (gcd (evalD A) (evalD B)) := by
  intro k
  have X := MasonFiniteRectangle.lcm_flatten
    ((A.map (fun a=>B.map (a++·))).map (List.map gcdf)) k
  rw [map_fuse,map_fuse] at X
  have Y := MasonFiniteDistributivity.meet_right (A.map gcdf) (evalD B) k
  rw [map_fuse] at Y
  change coefficients (lcmf ((A.map (fun a=>B.map (a++·))).flatten.map gcdf)) k=_
  rw [map_flat,map_fuse]
  have P (a : List Row) : EqCoeff (lcmf ((B.map (a++·)).map gcdf)) (gcd (gcdf a) (evalD B)) := by
    rw [map_fuse]
    exact dblock a B
  exact X.trans ((lmap A _ _ P k).trans Y.symm)

theorem cmerge (A B : Clauses) : EqCoeff (evalC (merge A B)) (lcm (evalC A) (evalC B)) := by
  intro k
  have X := MasonFiniteRectangle.gcd_flatten
    ((A.map (fun a=>B.map (a++·))).map (List.map lcmf)) k
  rw [map_fuse,map_fuse] at X
  have Y := MasonFiniteDistributivity.join_right (A.map lcmf) (evalC B) k
  rw [map_fuse] at Y
  change coefficients (gcdf ((A.map (fun a=>B.map (a++·))).flatten.map lcmf)) k=_
  rw [map_flat,map_fuse]
  have P (a : List Row) : EqCoeff (gcdf ((B.map (a++·)).map lcmf)) (lcm (lcmf a) (evalC B)) := by
    rw [map_fuse]
    exact cblock a B
  exact X.trans ((gmap A _ _ P k).trans Y.symm)

theorem dappend (A B : Clauses) : EqCoeff (evalD (A++B)) (lcm (evalD A) (evalD B)) := by
  intro k
  unfold evalD
  rw [List.map_append]
  exact MasonFiniteRectangle.lcm_append _ _ k

theorem cappend (A B : Clauses) : EqCoeff (evalC (A++B)) (gcd (evalC A) (evalC B)) := by
  intro k
  unfold evalC
  rw [List.map_append]
  exact MasonFiniteRectangle.gcd_append _ _ k

private def gsingle (p : Row) : MasonTotalDistributivity.Same (gcdf [p]) p :=
  MasonTotalDistributivity.gcd_zero_right p (q:=[]) (fun _=>rfl)

private def lsingle (p : Row) : MasonTotalDistributivity.Same (lcmf [p]) p :=
  let L := MasonIntegralLcmTotal.compute p [1]
  ⟨L.least (alias (fun _=>rfl)) (MasonFiniteLattice.unitDivides p),L.left⟩

theorem dAtom (p : Row) : EqCoeff (evalD [[p]]) (associate p).row :=
  let P := associate p
  let E := (lsingle (gcdf [p])).chain (gsingle p)
  equivalent (MasonFiniteLattice.lcm_normalized [gcdf [p]])
    (MasonTotalGcdAlgebra.associate_normalized p) (trans E.forward P.forward) (trans P.backward E.backward)

theorem cAtom (p : Row) : EqCoeff (evalC [[p]]) (associate p).row :=
  let P := associate p
  let E := (gsingle (lcmf [p])).chain (lsingle p)
  equivalent (MasonFiniteLattice.gcd_normalized [lcmf [p]])
    (MasonTotalGcdAlgebra.associate_normalized p) (trans E.forward P.forward) (trans P.backward E.backward)

/-- Every actual finite arithmetic tree has exact coefficient DNF. -/
theorem exact_dnf (E : Expr) : EqCoeff (evalD (dnf E)) (eval E) := by
  induction E with
  | atom p => exact dAtom p
  | bottom => exact fun _=>rfl
  | top => exact fun _=>rfl
  | meet A B a b => exact fun k=>(dmerge (dnf A) (dnf B) k).trans (gcd_recode a b k)
  | join A B a b => exact fun k=>(dappend (dnf A) (dnf B) k).trans (MasonTotalLcmAlgebra.recode a b k)

/-- Dual conjunctive normal form, with the same signed-atom semantics. -/
theorem exact_cnf (E : Expr) : EqCoeff (evalC (cnf E)) (eval E) := by
  induction E with
  | atom p => exact cAtom p
  | bottom => exact fun _=>rfl
  | top => exact fun _=>rfl
  | meet A B a b => exact fun k=>(cappend (cnf A) (cnf B) k).trans (gcd_recode a b k)
  | join A B a b => exact fun k=>(cmerge (cnf A) (cnf B) k).trans (MasonTotalLcmAlgebra.recode a b k)

#print axioms dmerge
#print axioms cmerge
#print axioms dAtom
#print axioms cAtom
#print axioms exact_dnf
#print axioms exact_cnf
end CoefficientPole.MasonExpressionNF
