import FinitePanelReadout1040
import SpikeDirected
set_option autoImplicit false
namespace LampMassEscape1045
open ModulusZone (Value)
open MovingWindow (Near atom)
open RelationalTail (Family Sep Late)
open NamedGraph (Agree constant)
open AdjacentSplice (Same)
open SignedOrderCore PairArithmetic
open FinitePanelReadout1040 (Bank Global dark)

/-- More lamps with less light each, all read at a common positive stock. -/
def amount (n i : Nat) : Int := if i<n+1 then 1 else 0
def reading (n i : Nat) : Value := ⟨amount n i,Int.ofNat (n+1),positive n⟩
def dimBank : Bank Nat := fun n x=>x=reading n
def accumulate (n : Nat) : Nat → Int
  | 0=>0
  | m+1=>accumulate n m+amount n m

def readTotal (n : Nat) : Value :=
  ⟨accumulate n (n+1),Int.ofNat (n+1),positive n⟩

private theorem tally (n m : Nat) (h : m≤n+1) :
    accumulate n m=Int.ofNat m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change accumulate n m+amount n m=Int.ofNat (m+1)
    rw [ih (Nat.le_of_succ_le h),show amount n m=1 from if_pos h]
    rfl

theorem total_exact (n : Nat) : Same (readTotal n) (atom 1) := by
  change accumulate n (n+1)*1=1*Int.ofNat (n+1)
  rw [tally n _ (Nat.le_refl _),Int.one_mul,timesComm _ 1,Int.one_mul]

private theorem unit_small (n i : Nat) {k : Int} (hk : 0<k) (h : k<Int.ofNat (n+1)) :
    Near k (reading n i) (atom 0) := by
  have e0 : 0≤amount n i := by
    unfold amount
    split
    · exact weak (positive 0)
    · exact refl _
  have e1 : amount n i≤1 := by
    unfold amount
    split
    · exact refl _
    · exact weak (positive 0)
  have d := positive n
  constructor
  · intro bad
    have t := RelationalTail.pos hk bad
    exact noLt e0 (show amount n i<0 from by
      change amount n i*1<0*Int.ofNat (n+1) at t
      rw [timesComm _ 1,Int.one_mul,zeroTimes] at t
      exact t)
  · intro bad
    change 1*Int.ofNat (n+1)≤k*(amount n i*1-0*Int.ofNat (n+1)) at bad
    rw [Int.one_mul,timesComm (amount n i) 1,Int.one_mul,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero] at bad
    have q := scale hk e1
    rw [timesComm k 1,Int.one_mul] at q
    exact noLt (tri bad q) h

private theorem casts_lt {a b : Nat} (h : a≤b) : Int.ofNat a < Int.ofNat (b+1) := by
  induction h with
  | refl => exact refl _
  | @step b _ ih =>
    exact weakStrict (weak ih) (show Int.ofNat (b+1)<Int.ofNat (b+1+1) from refl _)

/-- Even uniform agreement of the entire bank does not control the
    unweighted sum when the number of contributing lamps can grow. -/
theorem uniformly_dark : Global dimBank dark := by
  intro k hk
  obtain ⟨r,hr⟩ := oneRep hk
  refine ⟨r+1,?_⟩
  rintro _ _ ⟨n,nr,rfl⟩ ⟨m,_,rfl⟩ i
  have h : Int.ofNat (r+1) < Int.ofNat (n+1) :=
    casts_lt nr
  exact unit_small n i hk (hr.symm ▸ h)

def totals : Family := fun n r=>r=readTotal n

theorem total_one : Agree totals (constant (atom 1)) := by
  constructor <;> intro k hk <;> refine ⟨0,?_⟩
  · rintro _ _ ⟨n,_,rfl⟩ ⟨_,_,rfl⟩ b
    exact noLt (refl _) (RelationalTail.pos hk (GaugeReplay.carrySep rfl (total_exact n) b))
  · rintro _ _ ⟨_,_,rfl⟩ ⟨n,_,rfl⟩ b
    exact noLt (refl _) (RelationalTail.pos hk (GaugeReplay.carrySep (total_exact n) rfl b))

theorem not_total_zero : ¬Agree totals (constant (atom 0)) := by
  intro h
  obtain ⟨n,r⟩ := h.1 1 (positive 0)
  have b : Sep 1 (atom 0) (atom 1) := by change (1:Int)≤1; exact refl _
  exact r _ _ ⟨n,Nat.le_refl _,rfl⟩ ⟨n,Nat.le_refl _,rfl⟩
    (GaugeReplay.carrySep rfl (total_exact n).symm b)

open EndpointMotion (add)
open OrientedCut (neg)

/-- Keep a finite-panel readout and its entire-bank readout on the same
    observation. A signed remainder is their difference, not a sum of bounds. -/
def Frame := Nat → Value → Value → Prop
def LateFrame (F : Frame) (n : Nat) (p t : Value) := ∃ m,n≤m ∧ F m p t

def Vanishes (F : Frame) (r : Value → Value → Value) :=
  ∀ k : Int, 0<k → ∃ n,∀ p t,LateFrame F n p t → Near k (r p t) (atom 0)

private theorem frame_drop {F : Frame} {n m : Nat} {p t : Value}
    (h : n≤m) (e : LateFrame F m p t) : LateFrame F n p t := by
  obtain ⟨j,mj,e⟩ := e
  exact ⟨j,Nat.le_trans h mj,e⟩

private theorem recode_near {x u y v : Value} {k : Int} (a : Same x u) (b : Same y v)
    (h : Near k x y) : Near k u v :=
  ⟨fun e=>h.1 (GaugeReplay.carrySep a.symm b.symm e),
    fun e=>h.2 (GaugeReplay.carrySep b.symm a.symm e)⟩

private theorem add_sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _

private theorem push_add {x u y v : Value} {k : Int}
    (a : Near (2*k) x u) (b : Near (2*k) y v) : Near k (add x y) (add u v) := by
  have e : Near (2*k) (add x y) (add u y) :=
    ⟨fun g=>a.1 ((FamilyFTC.shiftSep _ _ _ _).mp g),fun g=>a.2 ((FamilyFTC.shiftSep _ _ _ _).mp g)⟩
  have f : Near (2*k) (add u y) (add u v) := by
    rw [add_sym u y,add_sym u v]
    exact ⟨fun g=>b.1 ((FamilyFTC.shiftSep _ _ _ _).mp g),fun g=>b.2 ((FamilyFTC.shiftSep _ _ _ _).mp g)⟩
  exact TubeAtlas.near_join e f

private theorem flip_sign {x y : Value} {k : Int} (h : Near k x y) : Near k (neg x) (neg y) :=
  ⟨fun e=>h.2 (OrientedCut.reflected.mp e),fun e=>h.1 (OrientedCut.reflected.mp e)⟩

private theorem zero_diff : Same (add (atom 0) (neg (atom 0))) (atom 0) := rfl
private theorem zero_plus : Same (add (atom 0) (atom 0)) (atom 0) := rfl

/-- Once the panel difference vanishes, aggregate agreement is equivalent
    to vanishing of its SIGNED tail, even with cancellation in the tail. -/
theorem signed_tail_iff (F : Frame) (f : Vanishes F (fun p _=>p)) :
    Vanishes F (fun _ t=>t) ↔ Vanishes F (fun p t=>add t (neg p)) := by
  constructor <;> intro h k hk
  · have h2 := mulPos (positive 1) hk
    obtain ⟨n,a⟩ := h _ h2
    obtain ⟨m,b⟩ := f _ h2
    refine ⟨n+m,fun p t e=>?_⟩
    have e1 := a p t (frame_drop (Nat.le_add_right n m) e)
    have e2 := flip_sign (b p t (frame_drop (Nat.le_add_left m n) e))
    exact recode_near rfl zero_diff (push_add e1 e2)
  · have h2 := mulPos (positive 1) hk
    obtain ⟨n,a⟩ := h _ h2
    obtain ⟨m,b⟩ := f _ h2
    refine ⟨n+m,fun p t e=>?_⟩
    have e1 := a p t (frame_drop (Nat.le_add_right n m) e)
    have e2 := b p t (frame_drop (Nat.le_add_left m n) e)
    have c : Same (add (add t (neg p)) p) t := by
      rw [add_sym t (neg p)]
      have u := Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel (neg p) t
      rwa [OrientedCut.involution] at u
    exact recode_near c zero_plus (push_add e1 e2)

#print axioms signed_tail_iff
#print axioms total_exact
#print axioms uniformly_dark
#print axioms total_one
#print axioms not_total_zero
end LampMassEscape1045
