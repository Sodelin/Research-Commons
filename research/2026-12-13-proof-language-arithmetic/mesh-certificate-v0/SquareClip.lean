import SquareUnmatched
set_option autoImplicit false
namespace SquareClip
open Strict QuarterArcBridge IntervalOverlap

def pos (x : Int) := if 0≤x then x else 0

theorem p0 (x : Int) : 0≤pos x := by unfold pos;split <;> omega
theorem pm {x y : Int} (h : x≤y) : pos x≤pos y := by unfold pos; split <;> split <;> omega
theorem diff (x : Int) : pos x-pos (-x)=x := by unfold pos;split <;> split <;> omega

def cut (x v Q : Int) := if 0≤x then v else 2*Q

theorem rc {d Q x v : Int} (hq : 0<Q) (s : SpeedReceipt d Q x v) :
    SpeedReceipt d Q (pos x) (cut x v Q) := by
  unfold pos cut
  split
  · exact s
  · refine ⟨by omega,?_⟩
    simp only [den,Int.mul_zero,Int.add_zero,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

theorem neg {d Q x v : Int} (s : SpeedReceipt d Q x v) : SpeedReceipt d Q (-x) v := by
  simpa only [SpeedReceipt,den,Int.mul_neg,Int.neg_mul,Int.neg_neg] using s

theorem fold {d Q t v : Int} (hd : 0<d) (s : SpeedReceipt d Q t v) :
    cut t v Q + cut (-t) v Q = v+2*Q := by
  by_cases e : t=0
  · subst t
    rw [speed_start d Q v hd s]
    unfold cut;split <;> split <;> omega
  unfold cut;split <;> split <;> omega

theorem cell {d Q a t b sa st sb H : Int} (hd : 0<d) (hq : 0<Q)
    (l : a≤t) (u : t≤b) (m : b-a≤H)
    (p : SpeedReceipt d Q a sa) (q : SpeedReceipt d Q t st) (r : SpeedReceipt d Q b sb) :
    let A := cut a sa Q
    let B := cut b sb Q
    let C := cut (-a) sa Q
    let D := cut (-b) sb Q
    let P := pos b-pos a
    let N := pos (-a)-pos (-b)
    let E := H*((A-B)+(D-C))
    A*P+D*N-E≤st*(b-a) ∧ st*(b-a)≤B*P+C*N+E := by
  dsimp only
  have f := fold hd q
  have top : SpeedReceipt d Q 0 (2*Q) := by
    refine ⟨by omega,?_⟩
    simp only [den,Int.mul_zero,Int.add_zero,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  have ma := speed_antitone d Q _ _ _ _ hd (p0 a) (pm l) (rc hq p) (rc hq q)
  have mb := speed_antitone d Q _ _ _ _ hd (p0 t) (pm u) (rc hq q) (rc hq r)
  have mc := speed_antitone d Q _ _ _ _ hd (p0 (-t)) (pm (by omega : -t≤-a)) (rc hq (neg q)) (rc hq (neg p))
  have md := speed_antitone d Q _ _ _ _ hd (p0 (-b)) (pm (by omega : -b≤-t)) (rc hq (neg r)) (rc hq (neg q))
  have a2 := speed_antitone d Q _ _ _ _ hd (Int.le_refl _) (p0 a) top (rc hq p)
  have d2 := speed_antitone d Q _ _ _ _ hd (Int.le_refl _) (p0 (-b)) top (rc hq (neg r))
  have wp := pm (show a≤b by omega)
  have wn := pm (show -b≤-a by omega)
  have eq : b-a=(pos b-pos a)+(pos (-a)-pos (-b)) := by have := diff a; have := diff b;omega
  let V := cut a sa Q-cut b sb Q+(cut (-b) sb Q-cut (-a) sa Q)
  have e := Int.mul_le_mul_of_nonneg_right m (show 0≤V by unfold V;omega)
  have x : (cut a sa Q-st)*(pos b-pos a)≤V*(pos b-pos a) := by
    by_cases hb : 0≤b
    · have z : cut (-b) sb Q=2*Q := speed_start d Q _ hd (by
        have h := rc hq (neg r)
        rwa [show pos (-b)=0 by unfold pos;split <;> omega] at h)
      exact Int.mul_le_mul_of_nonneg_right (by unfold V;omega) (Int.sub_nonneg_of_le wp)
    · rw [show pos b-pos a=0 by unfold pos;split <;> split <;> omega,Int.mul_zero,Int.mul_zero];omega
  have y : (cut (-b) sb Q-st)*(pos (-a)-pos (-b))≤V*(pos (-a)-pos (-b)) := by
    by_cases ha : a≤0
    · have z : cut a sa Q=2*Q := speed_start d Q _ hd (by
        have h := rc hq p
        rwa [show pos a=0 by unfold pos;split <;> omega] at h)
      exact Int.mul_le_mul_of_nonneg_right (by unfold V;omega) (Int.sub_nonneg_of_le wn)
    · rw [show pos (-a)-pos (-b)=0 by unfold pos;split <;> split <;> omega,Int.mul_zero,Int.mul_zero];omega
  have j := Int.mul_le_mul_of_nonneg_right (show st-cut b sb Q≤V by unfold V;omega)
    (Int.sub_nonneg_of_le wp)
  have k := Int.mul_le_mul_of_nonneg_right (show st-cut (-a) sa Q≤V by unfold V;omega)
    (Int.sub_nonneg_of_le wn)
  rw [Int.mul_comm (b-a),eq,Int.mul_add] at e
  rw [eq,Int.mul_add st]
  simp only [Int.sub_mul] at x y j k
  change _-H*V≤_ ∧ _≤_+H*V
  constructor <;> omega

theorem rev (f : Nat → Int) (n : Nat) :
    tally (fun i => f (n-1-i)) n=tally f n := by
  have shift (g : Nat → Int) (m : Nat) : tally g (m+1)=g 0+tally (fun i => g (i+1)) m := by
    induction m with
    | zero => simp [tally]
    | succ m ih => change tally g (m+1)+g (m+1)=g 0+(tally (fun i => g (i+1)) m+g (m+1));rw [ih,Int.add_assoc]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [shift,show tally f (n+1)=tally f n+f n by rfl]
    simp only [Nat.add_sub_cancel,Nat.sub_zero]
    rw [tally_congr _ (fun i => f (n-1-i)) n (fun i _ => by dsimp only;rw [show n-(i+1)=n-1-i by omega]),ih,Int.add_comm]

theorem backward (x s : Nat → Int) (n : Nat) :
    lowArc (fun i => x (n-i)) (fun i => s (n-i)) n =
        tally (fun i => s i*(x i-x (i+1))) n ∧
    highArc (fun i => x (n-i)) (fun i => s (n-i)) n =
        tally (fun i => s (i+1)*(x i-x (i+1))) n := by
  unfold lowArc highArc envelopeTotal
  constructor <;> rw [←rev _ n] <;> apply tally_congr <;> intro i h <;> dsimp only <;>
    rw [show n-(n-1-i)=i+1 by omega,show n-(n-1-i+1)=i by omega]

theorem dropSum (f g : Nat → Int) (n : Nat) :
    tally (fun i => f i-f (i+1)+(g (i+1)-g i)) n=f 0-f n+(g n-g 0) := by
  rw [tally_add,SquareFold.tally_total,SquareFold.tally_total, total_adjacent,ContourReal.total_forward]

theorem subSum (f g : Nat → Int) (n : Nat) :
    tally (fun i => f i-g i) n=tally f n-tally g n := by
  simp only [SquareFold.tally_total,total_sub]

theorem compare (x t s w : Nat → Int) (n : Nat) (d Q H : Int) (hd : 0<d) (hq : 0<Q)
    (e : x 0= -d ∧ x n=d)
    (steps : ∀ i, i<n → x i≤t i ∧ t i≤x (i+1) ∧ x (i+1)-x i≤H)
    (rs : ∀ i, i≤n → SpeedReceipt d Q (x i) (s i))
    (rw' : ∀ i, i<n → SpeedReceipt d Q (t i) (w i)) (z : Band) :
    let T := envelopeTotal x n w
    (d*Q)*z.L+(d*Q)*z.L ≤ z.D*(T+H*(Q+Q)) ∧
      z.D*(T-H*(Q+Q)) ≤ (d*Q)*z.U+(d*Q)*z.U := by
  let P := fun i => pos (x i)
  let N := fun i => pos (-x i)
  let A := fun i => cut (x i) (s i) Q
  let B := fun i => cut (-x i) (s i) Q
  have m (i : Nat) (hi : i<n) := Int.le_trans (steps i hi).1 (steps i hi).2.1
  have p0 : P 0=0 := by unfold P pos;rw [e.1];split <;> omega
  have pn : P n=d := by unfold P pos;rw [e.2];split <;> omega
  have n0 : N 0=d := by unfold N pos;rw [e.1];split <;> omega
  have nn : N n=0 := by unfold N pos;rw [e.2];split <;> omega
  have ra (i : Nat) (hi : i≤n) : SpeedReceipt d Q (P i) (A i) := rc hq (rs i hi)
  have rb (i : Nat) (hi : i≤n) : SpeedReceipt d Q (N i) (B i) := rc hq (neg (rs i hi))
  let p : Band := ⟨P,A,n,d,Q,hd,hq,⟨p0,pn⟩,fun i hi => pm (m i hi),ra⟩
  let b : Band := ⟨fun i => N (n-i),fun i => B (n-i),n,d,Q,hd,hq,⟨nn,by dsimp only;rw [Nat.sub_self];exact n0⟩,
    fun i hi => pm (by have := m (n-(i+1)) (by omega);rw [show n-(i+1)+1=n-i by omega] at this;omega),
    fun i _ => rb _ (by omega)⟩
  have endpt : A 0-A n+(B n-B 0)=Q+Q := by
    have a := ra 0 (by omega); rw [p0] at a
    have f := ra n (by omega); rw [pn] at f
    have g := rb 0 (by omega); rw [n0] at g
    have h := rb n (by omega); rw [nn] at h
    rw [speed_start _ _ _ hd a,speed_end _ _ _ hd f,speed_end _ _ _ hd g,speed_start _ _ _ hd h]
    omega
  have each (i : Nat) (hi : i<n) := cell hd hq (steps i hi).1 (steps i hi).2.1 (steps i hi).2.2
    (rs i (by omega)) (rw' i hi) (rs (i+1) hi)
  have l := tally_le _ _ n (fun i hi => (each i hi).1)
  have u := tally_le _ _ n (fun i hi => (each i hi).2)
  rw [subSum,tally_add,tally_scale_left,dropSum A B,endpt] at l
  rw [tally_add,tally_add,tally_scale_left,dropSum A B,endpt] at u
  have j : p.U+b.U≤envelopeTotal x n w+H*(Q+Q) := by
    change highArc P A n+highArc (fun i => N (n-i)) (fun i => B (n-i)) n≤_
    rw [(backward N B n).2]
    change highArc P A n+tally (fun i => B (i+1)*(N i-N (i+1))) n-H*(Q+Q)≤envelopeTotal x n w at l
    omega
  have h : envelopeTotal x n w-H*(Q+Q)≤p.L+b.L := by
    change _≤lowArc P A n+lowArc (fun i => N (n-i)) (fun i => B (n-i)) n
    rw [(backward N B n).1]
    change envelopeTotal x n w≤ lowArc P A n+tally (fun i => B i*(N i-N (i+1))) n+H*(Q+Q) at u
    omega
  constructor
  · apply Int.le_trans (Int.add_le_add (cross z p) (cross z b))
    rw [←Int.mul_add]
    exact Int.mul_le_mul_of_nonneg_left j (Int.le_of_lt z.pos)
  · apply Int.le_trans _ (Int.add_le_add (cross p z) (cross b z))
    rw [←Int.mul_add]
    exact Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt z.pos)

theorem numeric {k H d Q Y r T : Int} (hk : 0<k) (hr : 0<r) (hd : 0<d) (hq : 0<Q)
    (fine : k*H<d) (z : Band) (link : (d*Q+d*Q)*Y=r*T)
    (lo : (d*Q)*z.L+(d*Q)*z.L ≤ z.D*(T+H*(Q+Q)))
    (hi : z.D*(T-H*(Q+Q)) ≤ (d*Q)*z.U+(d*Q)*z.U) :
    k*(z.L*r-z.D*Y)<r*z.D ∧ k*(z.D*Y-z.U*r)<r*z.D := by
  have p := Int.mul_pos (Int.mul_pos hr z.pos) hq
  have h := Int.mul_lt_mul_of_pos_left fine p
  have e := congrArg (fun a => (k*z.D)*a) link
  have a := Int.mul_le_mul_of_nonneg_left lo (Int.le_of_lt (Int.mul_pos hk hr))
  have b := Int.mul_le_mul_of_nonneg_left hi (Int.le_of_lt (Int.mul_pos hk hr))
  dsimp only at e
  constructor <;> apply Int.lt_of_not_ge <;> intro n <;>
    have g := Int.mul_le_mul_of_nonneg_left n (Int.le_of_lt (Int.mul_pos hd hq)) <;>
    simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,Int.mul_assoc,
      Int.mul_left_comm,Int.mul_comm] at g a b e h <;> omega

theorem guard {k X Y r : Int} (hk : 0<k) (p : SquareUnmatched.side k X Y r) (z : Band) :
    k*(z.L*r-z.D*Y)<r*z.D ∧ k*(z.D*Y-z.U*r)<r*z.D := by
  obtain ⟨hr,x,t,u,v,n,d,H,hd,f,e,s,c,_,rfl⟩ := p
  obtain ⟨Q,hq,F,hF⟩ := speed_receipts_exist (ArcTaggedGrid.insert x t) (2*n) d hd
  let S := fun i => F (2*i)
  let w := fun i => F (2*i+1)
  have rs (i : Nat) (hi : i≤n) : SpeedReceipt d Q (x i) (S i) := by
    have y := hF (2*i) (by omega)
    rwa [ArcTaggedGrid.at_even] at y
  have rt (i : Nat) (hi : i<n) : SpeedReceipt d Q (t i) (w i) := by
    have y := hF (2*i+1) (by omega)
    rwa [ArcTaggedGrid.at_odd] at y
  obtain ⟨l,h⟩ := compare x t S w n d Q H hd hq e s rs rt z
  refine numeric hk hr hd hq f z ?_ l h
  unfold envelopeTotal
  rw [SquareFold.tally_total,←total_scale,←total_scale]
  apply ArcTaggedGrid.total_congr
  intro i hi
  have cv : den d (t i)*v i=(x (i+1)-x i)*d*r := (c i hi).2
  have cw := (rt i hi).2
  have dp : 0<den d (t i) := SquareZeroSplit.positive d (t i) hd
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt dp)
  rw [Int.mul_left_comm _ _ (v i),cv,Int.mul_left_comm _ r,←Int.mul_assoc (den d (t i)),cw]
  simp only [show (2:Int)=1+1 by rfl,Int.add_mul,Int.mul_add,Int.mul_one,Int.one_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

#print axioms cell
#print axioms compare
#print axioms guard
end SquareClip
