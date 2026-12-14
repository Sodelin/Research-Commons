import Diamond
import Extract
set_option autoImplicit false
namespace Matched
open Strict Diamond Polygon Slit QuarterArcBridge
def piece : Family := fun k v R => ∃ (D : Int) (n : Nat), 0<D ∧ 0<R ∧ 0<n ∧ 2*k<(n:Int) ∧ Realized D R n E N ∧ v=q D R n true E N
def whole (im : Bool) : Family := fun k v R => ∃ (D : Int) (n : Nat), 0<D ∧ 0<R ∧ 0<n ∧ 8*k<(n:Int) ∧ Realized D R n E N ∧ v=period (q D R n im)
theorem available : ∃ D : Int, 0<D ∧ ∀ n : Nat, 0<n → ∃ R : Int, 0<R ∧ Realized D R n E N := by
  obtain ⟨D,_,hD,_,h⟩ := Polygon.polygon (x:=fun _ => E) (m:=0) rfl (by intro i hi;omega)
  refine ⟨D,hD,?_⟩
  intro n hn
  obtain ⟨R,hr,_,s,_⟩ := h n hn
  exact ⟨R,hr,s (E,N,N) (by simp [borders])⟩
theorem sup : Supply piece := by
  intro k hk
  obtain ⟨D,hd,h⟩ := available
  let n := (2*k).toNat+1
  have hn : 0<n := by dsimp [n];omega
  obtain ⟨R,hr,t⟩ := h n hn
  exact ⟨_,R,D,n,hd,hr,hn,by dsimp [n];omega,t,rfl⟩
theorem tally (f : Nat → Int) (n : Nat) : IntervalOverlap.tally f n=QuarterArcBridge.total f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [IntervalOverlap.tally,QuarterArcBridge.total,ih]
theorem sound : Sound piece := by
  rintro k _ R hk ⟨D,n,hd,hr,hn,hk',h,rfl⟩
  obtain ⟨Q,hQ,s,c,l,u,w⟩ := read_band hd hr hn h
  let z : Band := ⟨node n,s,count n,n,Q,by omega,hQ,⟨rfl,by unfold node count;split <;> omega⟩,
    fun i _ => Int.le_trans (cells n i).2.1 (cells n i).2.2.1,c⟩
  let f := fun i => node n (i+1)-node n i
  have L : z.L=lower f s (count n) := by
    unfold Band.L lowArc IntervalOverlap.envelopeTotal QuarterArcBridge.lower
    rw [tally];apply congrArg (fun g => QuarterArcBridge.total g (count n));funext i;exact Int.mul_comm _ _
  have U : z.U=upper f s (count n) := by
    unfold Band.U highArc IntervalOverlap.envelopeTotal QuarterArcBridge.upper
    rw [tally];apply congrArg (fun g => QuarterArcBridge.total g (count n));funext i;exact Int.mul_comm _ _
  refine ⟨hr,z,by rw [L];exact l,by rw [U];exact u,?_⟩
  rw [U,L]
  have t := Int.mul_le_mul_of_nonneg_left w (Int.le_of_lt hk)
  have j := Int.mul_lt_mul_of_pos_right hk' hQ
  rw [Int.mul_comm 2 k,Int.mul_assoc] at j
  exact Int.lt_of_le_of_lt t j
theorem thresholds (p : RatProbe) :
    (Lower (whole true) p.a p.b ↔ BandNames.Lower scalar ⟨p.a,4*p.b,Int.mul_pos (by decide) p.pos⟩) ∧
    (Upper (whole true) p.a p.b ↔ BandNames.Upper scalar ⟨p.a,4*p.b,Int.mul_pos (by decide) p.pos⟩) := by
  have e (m : Int) : 2*(m*(4*p.b))=8*(m*p.b) := by
    rw [Int.mul_left_comm m 4,←Int.mul_assoc];rfl
  have map (m : Int) (x R : Int) : whole true (m*p.b) x R ↔
      ∃ y, piece (m*(4*p.b)) y R ∧ x=4*y := by
    constructor
    · rintro ⟨D,n,hd,hr,hn,hk,h,rfl⟩
      exact ⟨_,⟨D,n,hd,hr,hn,by rwa [e],h,rfl⟩,period_four ..⟩
    · rintro ⟨_,⟨D,n,hd,hr,hn,hk,h,rfl⟩,rfl⟩
      exact ⟨D,n,hd,hr,hn,by rwa [←e],h,(period_four ..).symm⟩
  have l : Lower (whole true) p.a p.b ↔ Lower piece p.a (4*p.b) := by
    unfold Lower
    simp only [map,forall_exists_index,and_imp]
    constructor
    · rintro ⟨m,hm,h⟩; exact ⟨m,hm,fun y R t => by simpa only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using h (4*y) R y t rfl⟩
    · rintro ⟨m,hm,h⟩; refine ⟨m,hm,?_⟩;rintro _ R y t rfl;simpa only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using h y R t
  have u : Upper (whole true) p.a p.b ↔ Upper piece p.a (4*p.b) := by
    unfold Upper
    simp only [map,forall_exists_index,and_imp]
    constructor
    · rintro ⟨m,hm,h⟩; exact ⟨m,hm,fun y R t => by simpa only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using h (4*y) R y t rfl⟩
    · rintro ⟨m,hm,h⟩; refine ⟨m,hm,?_⟩;rintro _ R y t rfl;simpa only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using h y R t
  have t := transfer sup sound p.a (4*p.b) (Int.mul_pos (by decide) p.pos)
  constructor
  · rw [l,t.1];change (∃ z : Band, _ < (4*p.b)*z.L) ↔ (∃ z : Band, _ < z.L*(4*p.b))
    simp only [scalar,Int.mul_comm (4*p.b)]
  · rw [u,t.2];change (∃ z : Band, (4*p.b)*z.U < _) ↔ (∃ z : Band, z.U*(4*p.b) < _)
    simp only [scalar,Int.mul_comm (4*p.b)]
theorem realNames (p : RatProbe) : (Lower (whole false) p.a p.b ↔ p.a<0) ∧ (Upper (whole false) p.a p.b ↔ 0<p.a) := by
  apply ComplexNames.zero_names _ _ _ p.pos
  constructor
  · rintro k hk _ R ⟨D,n,hd,hr,hn,hk',h,rfl⟩
    rw [real_zero hd h,Int.mul_zero];omega
  · intro k hk
    obtain ⟨D,hd,h⟩ := available
    let n := (8*k).toNat+1
    have hn : 0<n := by unfold n;omega
    obtain ⟨R,hr,t⟩ := h n hn
    exact ⟨0,R,⟨D,n,hd,hr,hn,by unfold n;omega,t,(real_zero hd t).symm⟩,by rw [Int.mul_zero];omega,by rw [Int.mul_zero];omega⟩
#print axioms thresholds
#print axioms realNames
theorem referenceDiamondNames (p : RatProbe) :
    ((Lower (whole false) p.a p.b ↔ p.a<0) ∧ (Upper (whole false) p.a p.b ↔ 0<p.a)) ∧
    ((Lower (whole true) p.a p.b ↔ BandNames.Lower scalar ⟨p.a,4*p.b,Int.mul_pos (by decide) p.pos⟩) ∧
     (Upper (whole true) p.a p.b ↔ BandNames.Upper scalar ⟨p.a,4*p.b,Int.mul_pos (by decide) p.pos⟩)) :=
  ⟨realNames p, thresholds p⟩
#print axioms referenceDiamondNames
end Matched
