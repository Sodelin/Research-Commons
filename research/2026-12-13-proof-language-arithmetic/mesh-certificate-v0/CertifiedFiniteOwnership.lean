import CertifiedTripleOwnership
set_option autoImplicit false
namespace FreeProofAction.CertifiedCRT.FiniteOwner
open Triple (MulWitness Own Read swapUnit multiplyRight multiplyLeft disjoint_pair)

def Located (d : Int) {m : Int} (s : Inventory m) : Type :=
  match s with
  | .empty => Empty
  | @Inventory.extend p m old _ _ => Located d old ⊕ MulWitness d m

def WitnessReads (d : Int) {m : Int} (s : Inventory m) : Type :=
  match s with
  | .empty => PUnit
  | @Inventory.extend p m old _ _ => WitnessReads d old × Read d m

def rowCount {m : Int} (s : Inventory m) : Nat :=
  match s with
  | .empty => 0
  | .extend old _ _ => rowCount old+1

def address (d : Int) {m : Int} (s : Inventory m) (h : Located d s) : Nat :=
  match s with
  | .empty => Empty.elim h
  | .extend old _ _ =>
    match h with
    | .inl p => address d old p+1
    | .inr _ => 0

def liftOwner (d : Int) {m : Int} (s : Inventory m) (h : Located d s) : MulWitness d m :=
  match s with
  | .empty => Empty.elim h
  | @Inventory.extend p m old _ _ =>
    match h with
    | .inl q => multiplyRight (liftOwner d old q) m
    | .inr q => multiplyLeft q p

def inspectOwner (d : Int) {m : Int} (s : Inventory m) (h : Located d s) :
    Sigma (fun x : Int=>MulWitness d x) :=
  match s with
  | .empty => Empty.elim h
  | @Inventory.extend p m old _ _ =>
    match h with
    | .inl q => inspectOwner d old q
    | .inr q => ⟨m,q⟩

def scan (d : Int) {m : Int} (s : Inventory m) (rows : WitnessReads d s) :
    Located d s ⊕ JoinUnit d m :=
  match s with
  | .empty =>
    .inr ⟨0,1, ((congrArg (fun q=>q+1*1) (Int.mul_zero d)).trans
      ((PairArithmetic.comm _ _).trans (Int.add_zero 1)))⟩
  | .extend old _ _ =>
    match scan d old rows.1 with
    | .inl own => .inl (.inl own)
    | .inr prefixUnit =>
      match rows.2 with
      | .hit h => .inl (.inr h)
      | .invert u => .inr (swapUnit (joinProduct (swapUnit prefixUnit) (swapUnit u)))

theorem address_in_range (d : Int) {m : Int} (s : Inventory m) (h : Located d s) :
    address d s h<rowCount s := by
  induction s with
  | empty => exact Empty.elim h
  | @extend p m old target c ih =>
    change Located d old ⊕ MulWitness d m at h
    cases h with
    | inl z => exact Nat.succ_lt_succ (ih z)
    | inr z => exact Nat.zero_lt_succ _

theorem same_address (d : Int) {m : Int} (s : Inventory m) (noUnit : ¬Own d 1)
    (h k : Located d s) : address d s h=address d s k := by
  induction s with
  | empty => exact Empty.elim h
  | @extend p m old target c ih =>
    change Located d old ⊕ MulWitness d m at h k
    cases h with
    | inl a =>
      cases k with
      | inl b => exact congrArg (fun x=>x+1) (ih a b)
      | inr b => exact False.elim (disjoint_pair noUnit c ⟨liftOwner d old a⟩ ⟨b⟩)
    | inr a =>
      cases k with
      | inl b => exact False.elim (disjoint_pair noUnit c ⟨liftOwner d old b⟩ ⟨a⟩)
      | inr b => rfl

theorem excludes (d m : Int) (noUnit : ¬Own d 1) (inv : JoinUnit d m) :
    ¬Own d m :=
  disjoint_pair noUnit inv ⟨⟨1,((PairArithmetic.timesComm d 1).trans (Int.one_mul d)).symm⟩⟩

def findOwner (d : Int) {m : Int} (s : Inventory m) (noUnit : ¬Own d 1)
    (rows : WitnessReads d s) (hit : MulWitness d m) : Located d s :=
  match scan d s rows with
  | .inl owner => owner
  | .inr inv => False.elim (excludes d m noUnit inv ⟨hit⟩)

theorem full_coverage (d : Int) {m : Int} (s : Inventory m) (noUnit : ¬Own d 1)
    (rows : WitnessReads d s) : Own d m ↔ Nonempty (Located d s) :=
  ⟨fun ⟨hit⟩=>⟨findOwner d s noUnit rows hit⟩,fun ⟨loc⟩=>⟨liftOwner d s loc⟩⟩

theorem exactly_one_address (d : Int) {m : Int} (s : Inventory m) (noUnit : ¬Own d 1)
    (rows : WitnessReads d s) :
    Own d m ↔ ∃ i, (∃ owner : Located d s, address d s owner=i) ∧
      (∀ other : Located d s, address d s other=i) := by
  constructor
  · intro ⟨hit⟩
    let owner := findOwner d s noUnit rows hit
    exact ⟨address d s owner,⟨owner,rfl⟩,fun other=>same_address d s noUnit other owner⟩
  · intro ⟨_,⟨owner,_⟩,_⟩
    exact ⟨liftOwner d s owner⟩

#print axioms scan
#print axioms address_in_range
#print axioms same_address
#print axioms findOwner
#print axioms full_coverage
#print axioms exactly_one_address
end FreeProofAction.CertifiedCRT.FiniteOwner

