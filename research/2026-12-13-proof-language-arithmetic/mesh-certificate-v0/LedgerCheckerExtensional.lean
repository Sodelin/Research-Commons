import LedgerTreeChecker
set_option autoImplicit false
namespace LedgerCheckerExtensional
open ModulusZone (Value)
open CoordinateStocks (Native SameInterval)
open AdjacentSplice (Same same_trans Sat read)
open LedgerNormalizedTree (Tree realized)
open LedgerTreeChecker (Claim check check_facts physical_iff)
open LedgerNormalizeNative (Normalized)
open LedgerPartitionSupport (vertex)
open ArbitraryTag (Table)
open LedgerOverlayImbalance (imbalance zero_iff)

variable {G H : Value → Value → Prop} {p q : Native}

def Observable (t : Tree G p) (u : Tree H q) :=
  SameInterval p q ∧ Same (read (realized t)) (read (realized u))

def self (t : Tree G p) : Claim :=
  ⟨vertex p 0,vertex p p.last,read (realized t)⟩

theorem self_passes (t : Tree G p) : check t (self t)=true :=
  (check_facts t (self t)).mpr ⟨rfl,rfl,rfl⟩

theorem shared_implies (t : Tree G p) (u : Tree H q) (c : Claim)
    (a : check t c=true) (b : check u c=true) : Observable t u := by
  obtain ⟨ls,le,lv⟩ := (check_facts t c).mp a
  obtain ⟨rs,re,rv⟩ := (check_facts u c).mp b
  exact ⟨⟨same_trans ls.symm rs,same_trans le.symm re⟩,same_trans lv.symm rv⟩

private theorem Bool_ext {a b : Bool} (e : a=true ↔ b=true) : a=b := by
  cases a <;> cases b
  · rfl
  · exact False.elim (Bool.noConfusion (e.mpr rfl))
  · exact False.elim (Bool.noConfusion (e.mp rfl))
  rfl

theorem checker_ext (t : Tree G p) (u : Tree H q) :
    (∀ c,check t c=check u c) ↔ Observable t u := by
  constructor
  · intro e
    have z := self_passes t
    exact shared_implies t u (self t) z ((e (self t)) ▸ z)
  rintro ⟨s,e⟩ c
  apply Bool_ext
  refine (check_facts t c).trans ((Iff.intro ?_ ?_).trans (check_facts u c).symm)
  · rintro ⟨a,b,g⟩
    exact ⟨same_trans a s.1,same_trans b s.2,same_trans g e⟩
  rintro ⟨a,b,g⟩
  exact ⟨same_trans a s.1.symm,same_trans b s.2.symm,same_trans g e.symm⟩

theorem shared_iff (t : Tree G p) (u : Tree H q) :
    (∃ c, check t c=true ∧ check u c=true) ↔ ∀ c, check t c=check u c :=
  ⟨fun ⟨c,h,k⟩=>(checker_ext t u).mpr (shared_implies t u c h k),
    fun h=>⟨self t,self_passes t,(h (self t)) ▸ self_passes t⟩⟩

/-- Physical output of two independent programs, with no same-leaf
    premise: the genuinely normalized tables share an actual zero
    native overlap bill, and keep their own original surviving tags. -/
theorem independent_zero {t : Tree G p} {u : Tree H q} {c : Claim}
    (h : check t c=true) (k : check u c=true) :
    ∃ (r : Normalized p) (s : Normalized q) (A : Table (Sat G) r.grid)
      (B : Table (Sat H) s.grid) (geom : SameInterval r.grid s.grid),
      read A=read (realized t) ∧ read B=read (realized u) ∧ imbalance geom A B=0 := by
  obtain ⟨r,A,_,ra,rs,re,rv⟩ := (physical_iff t c).mp h
  obtain ⟨s,B,_,sa,ss,se,sv⟩ := (physical_iff u c).mp k
  have geom : SameInterval r.grid s.grid := ⟨same_trans rs.symm ss,same_trans re.symm se⟩
  exact ⟨r,s,A,B,geom,ra,sa,(zero_iff geom A B).mpr (same_trans rv.symm sv)⟩

theorem signed_tests {t : Tree G p} {u : Tree H q} (e : Observable t u)
    (k : Int) (x : Value) :
    (RelationalTail.Sep k x (read (realized t)) ↔ RelationalTail.Sep k x (read (realized u))) ∧
    (RelationalTail.Sep k (read (realized t)) x ↔ RelationalTail.Sep k (read (realized u)) x) :=
  ⟨⟨GaugeReplay.carrySep rfl e.2,GaugeReplay.carrySep rfl e.2.symm⟩,
   ⟨GaugeReplay.carrySep e.2 rfl,GaugeReplay.carrySep e.2.symm rfl⟩⟩

#print axioms shared_implies
#print axioms checker_ext
#print axioms shared_iff
#print axioms independent_zero
#print axioms signed_tests
end LedgerCheckerExtensional
