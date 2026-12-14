import Lean
namespace TacticDependencyControl

theorem default_simp (a : Int) (n : Nat) : a.toNat≤n ↔ a≤(n:Int) := by simp

theorem default_omega (a : Int) (n : Nat) : a.toNat≤n ↔ a≤(n:Int) := by omega

def intUpper (n : Nat) (z : Int) : Prop := z≤(n:Int)

-- Same type, no proof tactic, and no use of the stock Int.toNat_le.
theorem explicit_transport (a : Int) (n : Nat) :
    a.toNat≤n ↔ a≤(n:Int) :=
  let transport := congrArg (intUpper n) (Int.ofNat_toNat a)
  Iff.intro
    (fun h =>
      Int.le_trans (Int.le_max_left a 0)
        (Eq.mp transport (Int.ofNat_le.mpr h)))
    (fun h =>
      Int.ofNat_le.mp
        (Eq.mpr transport (Int.max_le.mpr ⟨h,Int.ofNat_nonneg n⟩)))

-- Same simplification tactic, now restricted to the audited route.
theorem restricted_simp (a : Int) (n : Nat) : a.toNat≤n ↔ a≤(n:Int) := by
  simp only [explicit_transport]

-- Independent control: using a tactic is not itself a classical axiom.
theorem arithmetic_control (k : Nat) (hk : 0<k) (z : Int) :
    ¬ z+(k:Int)=z := by omega

#print axioms Int.toNat_le
#print axioms Int.ofNat_toNat
#print axioms Int.max_le
#print axioms Int.ofNat_le
#print axioms default_simp
#print axioms default_omega
#print axioms explicit_transport
#print axioms restricted_simp
#print axioms arithmetic_control
set_option pp.proofs true in
#print default_simp
set_option pp.proofs true in
#print explicit_transport
set_option pp.proofs true in
#print restricted_simp
set_option pp.proofs true in
#print restricted_simp._proof_1
end TacticDependencyControl
