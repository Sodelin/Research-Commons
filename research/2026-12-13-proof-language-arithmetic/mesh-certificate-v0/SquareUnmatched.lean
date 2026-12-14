import SquareZeroSplit
import ComplexNames
set_option autoImplicit false

/-!
Full right edge, arbitrary ordered rational mesh with arbitrary tags, including
cells straddling zero. We overlay with the reflected mesh solely to certify
the signs of the endpoint envelopes. No pairing of actual tags, no division,
no mesh subdivision at zero, and no zero-crossing defect charge are needed.
-/
namespace SquareUnmatched
open SquareZeroSplit (tag den positive)
open IntervalOverlap
open QuarterArcBridge (total total_le total_scale finite_stock)

def mass (x : Nat → Int) (i j : Nat) :=
  overlap (-(x (i+1))) (-(x i)) (x j) (x (j+1))

theorem symm (x : Nat → Int) (i j : Nat) : mass x i j=mass x j i := by
  unfold mass overlap
  have h (a b c e : Int) : lo (-a) e-hi (-b) c=lo (-c) b-hi (-e) a := by
    unfold lo hi
    split <;> split <;> split <;> split <;> omega
  rw [h]

theorem lower_sign (x f : Nat → Int) (n : Nat)
    (ends : x 0= -x n) (mono : ∀ i, i<n → x i≤x (i+1))
    (ord : ∀ i, i<n → ∀ j, j<n → 0<mass x i j → f i≤ -f j) :
    envelopeTotal x n f≤0 := by
  have row (i : Nat) (hi : i<n) : tally (mass x i) n=x (i+1)-x i := by
    have h := mono i hi
    have a := ordered_span x n mono i (by omega)
    have b := ordered_span x n mono (i+1) (by omega)
    rw [show x (i+1)-x i= -x i- -x (i+1) by omega]
    exact overlap_cover _ _ x n (by omega) (by omega) (by omega) mono
  have bound (i j : Nat) (hi : i<n) (hj : j<n) :
      f i*mass x i j≤(-f j)*mass x i j := by
    have m : 0≤mass x i j := overlap_nonneg _ _ _ _
    by_cases h : 0<mass x i j
    · exact Int.mul_le_mul_of_nonneg_right (ord i hi j hj h) m
    · rw [show mass x i j=0 by omega,Int.mul_zero,Int.mul_zero]
      exact Int.le_refl _
  have col (j : Nat) (hj : j<n) : tally (fun i => mass x i j) n=x (j+1)-x j := by
    rw [tally_congr _ (mass x j) n (fun i _ => symm x i j),row j hj]
  have h : envelopeTotal x n f ≤ envelopeTotal x n (fun j => -f j) := by
    rw [←use_row x n n (mass x) row f,
      ←use_row x n n (fun j i => mass x i j) col (fun j => -f j),interchange]
    exact tally_le _ _ n (fun j hj => tally_le _ _ n (fun i hi => bound i j hi hj))
  have e : envelopeTotal x n (fun j => -f j)= -envelopeTotal x n f := by
    unfold envelopeTotal
    simpa only [Int.neg_mul,Int.one_mul] using
      tally_scale_left (-1) (fun i => f i*(x (i+1)-x i)) n
  omega

def point (d Q x v : Int) := den d x*v=x*Q

theorem flip {d Q x v : Int} (p : point d Q x v) : point d Q (-x) (-v) := by
  unfold point den at *
  simp only [Int.neg_mul,Int.mul_neg,Int.neg_neg,p]

theorem inc {d Q a b u v : Int} (hd : 0<d) (hq : 0≤Q)
    (ha : -d≤a) (ab : a≤b) (hb : b≤d)
    (p : point d Q a u) (q : point d Q b v) : u≤v := by
  have sq : a*b≤d*d := by
    by_cases z : 0≤a
    · exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hb z)
        (Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hd))
    · have m := Int.mul_le_mul_of_nonneg_left (show -b≤d by omega) (show 0≤-a by omega)
      rw [Int.neg_mul,Int.mul_neg,Int.neg_neg] at m
      exact Int.le_trans m (Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hd))
  have cmp : a*den d b≤b*den d a := by
    have s := Int.mul_nonneg (Int.sub_nonneg_of_le ab) (Int.sub_nonneg_of_le sq)
    unfold den
    simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.mul_assoc,
      Int.mul_comm,Int.mul_left_comm] at s ⊢
    omega
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos (positive d a hd) (positive d b hd))
  unfold point at p q
  rw [Int.mul_comm (den d a),Int.mul_assoc,p,Int.mul_comm (den d b) (den d a),
    Int.mul_assoc,q,←Int.mul_assoc,←Int.mul_assoc,Int.mul_comm (den d b),Int.mul_comm (den d a)]
  exact Int.mul_le_mul_of_nonneg_right cmp hq

theorem band (x V : Nat → Int) (n : Nat) (d Q H : Int) (hd : 0<d) (hq : 0<Q)
    (ends : x 0= -d ∧ x n=d) (mono : ∀ i, i<n → x i≤x (i+1))
    (mesh : ∀ i, i<n → x (i+1)-x i≤H)
    (recpt : ∀ i, i≤n → point d Q (x i) (V i)) :
    let L := envelopeTotal x n V
    let U := envelopeTotal x n (fun i => V (i+1))
    L≤0 ∧ 0≤U ∧ U-L≤H*(V n - V 0) := by
  dsimp only
  have span (i : Nat) (hi : i≤n) : -d≤x i ∧ x i≤d := by
    simpa only [ends.1,ends.2] using ordered_span x n mono i hi
  have e : x 0= -x n := by rw [ends.1,ends.2]
  refine ⟨lower_sign x V n e mono ?_,?_,?_⟩
  · intro i h j k m
    obtain ⟨_,a,b,_⟩ := corner_tag _ _ _ _ m
    exact inc hd (Int.le_of_lt hq) (span i (by omega)).1 (by omega)
      (by have := span j (by omega);omega) (recpt i (by omega)) (flip (recpt j (by omega)))
  · have U := lower_sign x (fun i => -V (i+1)) n e mono (by
      intro i h j k m
      obtain ⟨a,_,_,b⟩ := corner_tag _ _ _ _ m
      simp only [Int.neg_neg]
      exact inc hd (Int.le_of_lt hq) (by have := span (i+1) (by omega);omega) (by omega)
        (span (j+1) k).2 (flip (recpt (i+1) h)) (recpt (j+1) k))
    have t : envelopeTotal x n (fun i => -V (i+1))= -envelopeTotal x n (fun i => V (i+1)) := by
      unfold envelopeTotal
      simpa only [Int.neg_mul,Int.one_mul] using
        tally_scale_left (-1) (fun i => V (i+1)*(x (i+1)-x i)) n
    omega
  · unfold envelopeTotal
    rw [SquareFold.tally_total,SquareFold.tally_total,QuarterArcBridge.total_sub]
    calc
      _ ≤ total (fun i => H*(V (i+1)-V i)) n := by
        apply total_le
        intro i hi
        have v := inc hd (Int.le_of_lt hq) (span i (by omega)).1 (mono i hi)
          (span (i+1) hi).2 (recpt i (by omega)) (recpt (i+1) hi)
        rw [←Int.sub_mul,Int.mul_comm]
        exact Int.mul_le_mul_of_nonneg_right (mesh i hi) (Int.sub_nonneg_of_le v)
      _ = _ := by rw [total_scale,ContourReal.total_forward]

theorem cell_band {d Q a t b r u v w : Int} (hd : 0<d) (hq : 0<Q) (hr : 0<r)
    (ha : -d≤a) (hat : a≤t) (htb : t≤b) (hb : b≤d)
    (p : point d Q a v) (q : point d Q b w)
    (c : (tag d a t b).2*u=(tag d a t b).1.1*r) :
    r*(v*(b-a))≤Q*u ∧ Q*u≤r*(w*(b-a)) := by
  have K : 0≤Q*((b-a)*r) := Int.mul_nonneg (Int.le_of_lt hq)
    (Int.mul_nonneg (by omega) (Int.le_of_lt hr))
  have move (s y : Int) (h : point d Q s y) : point d (Q*((b-a)*r)) s (r*(y*(b-a))) := by
    unfold point at *
    calc
      _ = (den d s*y)*(r*(b-a)) := by simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
      _ = _ := by rw [h]; simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  have ct : point d (Q*((b-a)*r)) t (Q*u) := by
    change den d t*u=(b-a)*t*r at c
    unfold point
    rw [Int.mul_left_comm,c]
    simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  exact ⟨inc hd K ha hat (by omega) (move _ _ p) ct, inc hd K (by omega) htb hb ct (move _ _ q)⟩

theorem bound (x t u : Nat → Int) (n : Nat) (d H r : Int)
    (hd : 0<d) (hr : 0<r) (ends : x 0= -d ∧ x n=d)
    (steps : ∀ i, i<n → x i≤t i ∧ t i≤x (i+1) ∧ x (i+1)-x i≤H)
    (c : ∀ i, i<n → let p := tag d (x i) (t i) (x (i+1)); p.2*u i=p.1.1*r) :
    -(H*r)≤d*total u n ∧ d*total u n≤H*r := by
  have mono (i : Nat) (hi : i<n) := Int.le_trans (steps i hi).1 (steps i hi).2.1
  obtain ⟨Q,hq,F,hF⟩ := finite_stock (fun i => den d (x i)) (n+1) 1 (by decide)
    (fun i _ => positive d (x i) hd)
  let V := fun i => x i*F i
  have recpt (i : Nat) (hi : i≤n) : point d Q (x i) (V i) := by
    unfold point V
    rw [Int.mul_left_comm,(hF i (by omega)).2,Int.one_mul]
  have gap : d*(V n - V 0)=Q := by
    have l := recpt 0 (by omega)
    have h := recpt n (by omega)
    unfold point den at l h
    rw [ends.1,Int.neg_mul,Int.mul_neg,Int.neg_neg,Int.neg_mul] at l
    rw [ends.2] at h
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (show 0<d+d by omega))
    simp only [Int.add_mul,Int.mul_sub,Int.mul_assoc] at l h ⊢
    omega
  have span (i : Nat) (hi : i≤n) : -d≤x i ∧ x i≤d := by
    simpa only [ends.1,ends.2] using ordered_span x n mono i hi
  obtain ⟨l,h,g⟩ := band x V n d Q H hd hq ends mono (fun i hi => (steps i hi).2.2) recpt
  have each (i : Nat) (hi : i<n) := cell_band hd hq hr (span i (by omega)).1
    (steps i hi).1 (steps i hi).2.1 (span (i+1) hi).2 (recpt i (by omega))
    (recpt (i+1) hi) (c i hi)
  have L := tally_le _ _ n (fun i hi => (each i hi).1)
  have U := tally_le _ _ n (fun i hi => (each i hi).2)
  rw [tally_scale_left,tally_scale_left,SquareFold.tally_total u n] at L U
  change r*envelopeTotal x n V≤Q*total u n at L
  change Q*total u n≤r*envelopeTotal x n (fun i => V (i+1)) at U
  have A := Int.mul_le_mul_of_nonneg_left (show -(H*(V n-V 0))≤envelopeTotal x n V by omega) (Int.le_of_lt hr)
  have B := Int.mul_le_mul_of_nonneg_left (show envelopeTotal x n (fun i => V (i+1))≤H*(V n-V 0) by omega) (Int.le_of_lt hr)
  have lo := Int.mul_le_mul_of_nonneg_left (Int.le_trans A L) (Int.le_of_lt hd)
  have hi := Int.mul_le_mul_of_nonneg_left (Int.le_trans U B) (Int.le_of_lt hd)
  have e : d*(r*(H*(V n-V 0)))=Q*(H*r) := by
    calc
      _ = (d*(V n-V 0))*(H*r) := by simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
      _ = _ := by rw [gap]
  rw [Int.mul_neg,Int.mul_neg,e,Int.mul_left_comm d Q,←Int.mul_neg] at lo
  rw [e,Int.mul_left_comm d Q] at hi
  exact ⟨Int.le_of_mul_le_mul_left lo hq,Int.le_of_mul_le_mul_left hi hq⟩

-- Same positive stock for both coordinates; grid-specific stock is supplied below.
def reading (d a t b r u v : Int) : Prop :=
  let p := tag d a t b
  p.2*u=p.1.1*r ∧ p.2*v=p.1.2*r

def side : ComplexNames.Joint := fun k X Y r =>
  0<r ∧ ∃ (x t u v : Nat → Int) (n : Nat) (d H : Int),
    0<d ∧ k*H<d ∧ (x 0= -d ∧ x n=d) ∧
    (∀ i, i<n → x i≤t i ∧ t i≤x (i+1) ∧ x (i+1)-x i≤H) ∧
    (∀ i, i<n → reading d (x i) (t i) (x (i+1)) r (u i) (v i)) ∧
    X=total u n ∧ Y=total v n

theorem build (x t : Nat → Int) (n : Nat) (d : Int) (hd : 0<d) :
    ∃ r : Int, 0<r ∧ ∃ u v : Nat → Int,
      ∀ i, i<n → reading d (x i) (t i) (x (i+1)) r (u i) (v i) := by
  let P := fun i => tag d (x i) (t i) (x (i+1))
  obtain ⟨r,hr,F,hF⟩ := finite_stock (fun i => (P i).2) n 1 (by decide)
    (fun i _ => positive d (t i) hd)
  have pay (i : Nat) (hi : i<n) (a : Int) : (P i).2*(a*F i)=a*r := by
    rw [Int.mul_left_comm,(hF i hi).2,Int.one_mul]
  exact ⟨r,hr,fun i => (P i).1.1*F i,fun i => (P i).1.2*F i,
    fun i hi => ⟨pay i hi _,pay i hi _⟩⟩

theorem supply (k : Int) (hk : 0<k) : ∃ X Y r, side k X Y r := by
  let d := k+1
  let x := fun i : Nat => (i:Int)-d
  let n := (d+d).toNat
  have hd : 0<d := by unfold d;omega
  obtain ⟨r,hr,u,v,c⟩ := build x x n d hd
  refine ⟨_,_,r,hr,x,x,u,v,n,d,1,hd,?_,⟨?_,?_⟩,?_,c,rfl,rfl⟩
  · rw [Int.mul_one];unfold d;omega
  · simp only [x,Int.natCast_zero,Int.zero_sub]
  · unfold x n;rw [Int.toNat_of_nonneg (by omega)];omega
  · intro i _
    simp only [x,Int.natCast_add,Int.natCast_one]
    exact ⟨Int.le_refl _,by omega,by omega⟩

theorem fine {k X Y r : Int} (hk : 0<k) (p : side k X Y r) :
    -r<k*X ∧ k*X<r := by
  obtain ⟨hr,x,t,u,v,n,d,H,hd,f,e,s,c,rfl,_⟩ := p
  obtain ⟨l,h⟩ := bound x t u n d H r hd hr e s (fun i hi => (c i hi).1)
  have a := Int.mul_le_mul_of_nonneg_left l (Int.le_of_lt hk)
  have b := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hk)
  have w := Int.mul_lt_mul_of_pos_right f hr
  rw [Int.mul_assoc] at w
  rw [Int.mul_neg,Int.mul_left_comm k d] at a
  rw [Int.mul_left_comm k d] at b
  constructor <;> apply Int.lt_of_not_ge <;> intro neg <;>
    have h := Int.mul_le_mul_of_nonneg_left neg (Int.le_of_lt hd) <;>
      simp only [Int.mul_neg] at h <;> omega

theorem vanish : ComplexNames.Vanish (ComplexNames.re side) := by
  constructor
  · rintro k hk X r ⟨_,p⟩
    obtain ⟨a,b⟩ := fine hk p
    have hr := p.1
    exact ⟨hr,by omega,by omega⟩
  · intro k hk
    obtain ⟨X,Y,r,p⟩ := supply k hk
    exact ⟨X,r,⟨Y,p⟩,fine hk p⟩

theorem real_name (a b : Int) (hb : 0<b) :
    (Strict.Lower (ComplexNames.re side) a b ↔ a<0) ∧
    (Strict.Upper (ComplexNames.re side) a b ↔ 0<a) :=
  ComplexNames.zero_names vanish a b hb

#print axioms bound
#print axioms build
#print axioms supply
#print axioms fine
#print axioms real_name
end SquareUnmatched
