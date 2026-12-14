import Init
namespace TermDivisorTransport

def Witness (e n : Nat) := {w : Nat // n=e*w}

theorem cutFactorRight (a e k w : Nat) (h : a+e*k=e*w) :
    a=e*(w-k) :=
  (Nat.add_sub_cancel a (e*k)).symm.trans
    ((congrArg (fun t => t-e*k) h).trans (Nat.mul_sub e w k).symm)

theorem moveAddendLeft (x y z : Nat) : x+y+z=z+x+y :=
  (Nat.add_comm (x+y) z).trans (Nat.add_assoc z x y).symm

theorem twoCongr (f : Nat → Nat → Nat) {a b c d : Nat}
    (ha : a=b) (hc : c=d) : f a c=f b d :=
  match ha,hc with | rfl,rfl => rfl

theorem expandCredit (e c v k : Nat) (hc : 4*c=1+e*k) :
    c*(4*v+1) = c+v+e*(k*v) :=
  (Nat.mul_add c (4*v) 1).trans
  ((twoCongr Nat.add (Nat.mul_assoc c 4 v).symm (Nat.mul_one c)).trans
  ((congrArg (fun t => t*v+c) ((Nat.mul_comm c 4).trans hc)).trans
  ((congrArg (fun t => t+c) (Nat.add_mul 1 (e*k) v)).trans
  ((congrArg (fun t => t+(e*k)*v+c) (Nat.one_mul v)).trans
  ((moveAddendLeft v ((e*k)*v) c).trans
   (congrArg (fun t => c+v+t) (Nat.mul_assoc e k v)))))))

theorem expandDebit (e c v k : Nat) (hc : 4*c=1+e*k) :
    4*(c+v) = 4*v+1+e*k :=
  (Nat.mul_add 4 c v).trans
    ((congrArg (fun t => t+4*v) hc).trans (moveAddendLeft 1 (e*k) (4*v)))

def creditToDebit {e c v k : Nat} (hc : 4*c=1+e*k)
    (W : Witness e (4*v+1)) : Witness e (c+v) :=
  ⟨c*W.val-k*v, cutFactorRight (c+v) e (k*v) (c*W.val)
     ((expandCredit e c v k hc).symm.trans
       ((congrArg (fun t => c*t) W.property).trans (Nat.mul_left_comm c e W.val)))⟩

def debitToCredit {e c v k : Nat} (hc : 4*c=1+e*k)
    (W : Witness e (c+v)) : Witness e (4*v+1) :=
  ⟨4*W.val-k, cutFactorRight (4*v+1) e k (4*W.val)
     ((expandDebit e c v k hc).symm.trans
       ((congrArg (fun t => 4*t) W.property).trans (Nat.mul_left_comm 4 e W.val)))⟩

theorem credit_roundtrip {e c v k : Nat} (hc : 4*c=1+e*k) (he : 0<e)
    (W : Witness e (4*v+1)) : debitToCredit hc (creditToDebit hc W)=W :=
  Subtype.ext (Nat.eq_of_mul_eq_mul_left he
    ((debitToCredit hc (creditToDebit hc W)).property.symm.trans W.property))

theorem debit_roundtrip {e c v k : Nat} (hc : 4*c=1+e*k) (he : 0<e)
    (W : Witness e (c+v)) : creditToDebit hc (debitToCredit hc W)=W :=
  Subtype.ext (Nat.eq_of_mul_eq_mul_left he
    ((creditToDebit hc (debitToCredit hc W)).property.symm.trans W.property))

theorem credit_debit_dvd_iff {e c v k : Nat} (hc : 4*c=1+e*k) :
    (e ∣ 4*v+1) ↔ e ∣ c+v :=
  ⟨fun ⟨w,h⟩ => let r := creditToDebit hc ⟨w,h⟩; ⟨r.val,r.property⟩,
   fun ⟨w,h⟩ => let r := debitToCredit hc ⟨w,h⟩; ⟨r.val,r.property⟩⟩

theorem normalized_trade {e c ell v k : Nat}
    (hc : 4*c=1+e*k) (hg : e.gcd ell=1) :
    (e ∣ 4*v+1) ↔ e ∣ c*ell+ell*v :=
  let hC : e.gcd ell * (c+v)=c+v :=
    (congrArg (fun t => t*(c+v)) hg).trans (Nat.one_mul (c+v))
  let hS : ell*(c+v)=c*ell+ell*v :=
    (Nat.mul_add ell c v).trans (congrArg (fun t => t+ell*v) (Nat.mul_comm ell c))
  (credit_debit_dvd_iff hc).trans
    ((Iff.of_eq (congrArg (fun t => e ∣ t) hC.symm)).trans
     ((Nat.dvd_gcd_mul_iff_dvd_mul (k:=e) (n:=ell) (m:=c+v)).trans
       (Iff.of_eq (congrArg (fun t => e ∣ t) hS))))

def sampleCredit : Witness 23 (4*27732+1) := ⟨4823, rfl⟩
def sampleDebit : Witness 23 (6+27732) :=
  creditToDebit (e:=23) (c:=6) (v:=27732) (k:=1) rfl sampleCredit
theorem sampleDebit_value : sampleDebit.val=1206 := rfl
theorem sampleCredit_recovery :
    (debitToCredit (e:=23) (c:=6) (v:=27732) (k:=1) rfl sampleDebit).val=4823 := rfl

end TermDivisorTransport
#print axioms TermDivisorTransport.cutFactorRight
#print axioms TermDivisorTransport.creditToDebit
#print axioms TermDivisorTransport.debitToCredit
#print axioms TermDivisorTransport.credit_roundtrip
#print axioms TermDivisorTransport.debit_roundtrip
#print axioms TermDivisorTransport.normalized_trade
#print axioms TermDivisorTransport.sampleCredit_recovery
