import WindowAddition
set_option autoImplicit false
namespace WindowSlope
open ModulusZone RelationalTail AdjacentSplice SignedOrderCore PairArithmetic
open WindowAddition CoordinateStocks OverlayGeometry ArbitraryTag

def le (x y : Value) := x.v*y.d ≤ y.v*x.d
def area (a b z : Value) : Value :=
  ⟨delta b a*z.v,(b.d*a.d)*z.d,mulPos (mulPos b.pos a.pos) z.pos⟩

def Band (G : Value → Value → Prop) (a b l u : Value) :=
  ∀ x y, G x y → le a x → le x b → le l y ∧ le y u

variable {G : Value → Value → Prop} {a b l u x y : Value} {p : Native}

private theorem trans {z : Value} (h : le x y) (q : le y z) : le x z := by
  have r := scale z.pos h
  have s := scale x.pos q
  rw [switch z.d x.v,timesComm z.d y.d,switch x.v y.d,switch z.d y.v,timesComm z.d x.d,
    switch y.v x.d] at r
  rw [switch x.d z.v,timesComm x.d y.d,switch z.v y.d] at s
  exact unscale y.pos (tri r s)

private theorem weakSame (e : Same x y) : le x y := by
  unfold Same at e
  unfold le
  rw [e]
  exact refl _

theorem saturated (h : Band G a b l u) : Band (Sat G) a b l u := by
  rintro x y ⟨r,s,g,ex,ey⟩ ax xb
  obtain ⟨m,n⟩ := h r s g (trans ax (weakSame (show Same x r from ex.symm)))
    (trans (weakSame ex) xb)
  exact ⟨trans m (weakSame ey),trans (weakSame (show Same y s from ey.symm)) n⟩

private theorem node (p : Native) {i j : Nat} (a : i≤j) (b : j≤p.last) :
    p.node i≤p.node j := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero a]; exact refl _
  | succ j ih =>
    cases Nat.eq_or_lt_of_le a with
    | inl e => rw [e]; exact refl _
    | inr d => exact tri (ih (Nat.le_of_lt_succ d) (Nat.le_of_lt b)) (p.ordered _ b)

private theorem width (pa : Same (left p) a) (pb : Same (right p) b) :
    (b.d*a.d)*(p.node p.last-p.node 0)=p.stock*delta b a := by
  change p.node 0*a.d=a.v*p.stock at pa
  change p.node p.last*b.d=b.v*p.stock at pb
  have e {x y d : Int} (h : x*d=y*p.stock) (t : Int) : d*t*x=p.stock*(y*t) := by
    rw [timesComm _ x,←slide,h,timesComm y,slide]
  rw [delta,timesSub,timesSub,e pb,timesComm b.d a.d,e pa]

private theorem bounds (h : Band G a b l u)
    (pa : Same (left p) a) (pb : Same (right p) b) (A : Table G p)
    (i : Nat) (hi : i<p.last) :
    l.v*A.S ≤ A.val i*l.d ∧ A.val i*u.d ≤ u.v*A.S := by
  apply h _ _ (A.valid i hi)
  · change a.v*p.stock≤A.tag i*a.d
    change p.node 0*a.d=a.v*p.stock at pa
    rw [←pa]
    exact rightScale a.pos (tri (node p (Nat.zero_le i) (Nat.le_of_lt hi)) (A.inside i hi).1)
  · change A.tag i*b.d≤b.v*p.stock
    change p.node p.last*b.d=b.v*p.stock at pb
    rw [←pb]
    exact rightScale b.pos (tri (A.inside i hi).2 (node p hi (Nat.le_refl _)))

private theorem scaled {r s : Int} {i : Nat} (hi : i<p.last) (h : r≤s) :
    (p.node (i+1)-p.node i)*r≤(p.node (i+1)-p.node i)*s := by
  by_cases d : p.node i<p.node (i+1)
  · exact scale ((gap _ _).mp d) h
  rw [anti (p.ordered _ hi) (order d),diag,zeroTimes,zeroTimes]
  exact refl _

theorem table_band (h : Band G a b l u)
    (pa : Same (left p) a) (pb : Same (right p) b) (A : Table G p) :
    le (area a b l) (read A) ∧ le (read A) (area a b u) := by
  let W := fun i => p.node (i+1)-p.node i
  let f := fun i => W i*A.val i
  have low := WindowGeometry.le (fun i => W i*(l.v*A.S)) (fun i => f i*l.d) p.last
    (fun i hi => by
      dsimp only [f]
      rw [slide]
      exact scaled hi (bounds h pa pb A i hi).1)
  have high := WindowGeometry.le (fun i => f i*u.d) (fun i => W i*(u.v*A.S)) p.last
    (fun i hi => by
      dsimp only [f]
      rw [slide]
      exact scaled hi (bounds h pa pb A i hi).2)
  have e (z : Value) :
      (b.d*a.d)*(roll W p.last*(z.v*A.S))=(area a b z).v*(read A).d := by
    dsimp only [W,area,AdjacentSplice.read]
    rw [telescope,←slide,width pa pb,slide,←slide (delta b a),switch p.stock]
  have g (z : Value) :
      (b.d*a.d)*(roll f p.last*z.d)=(read A).v*(area a b z).d := by
    rw [switch]; rfl
  rw [WindowGeometry.mul,WindowGeometry.mul] at low high
  have r := scale (mulPos b.pos a.pos) low
  have s := scale (mulPos b.pos a.pos) high
  rw [e l,g l] at r
  rw [e u,g u] at s
  exact ⟨r,s⟩

theorem band (h : Band G a b l u) {n : Nat} (w : window G a b n x) :
    le (area a b l) x ∧ le x (area a b u) := by
  obtain ⟨p,pa,pb,T,_,rfl⟩ := w
  exact table_band (saturated h) pa pb T

#print axioms band

private theorem one (x : Int) : x*1=x := by
  have e := next 0 x
  change 1*x=0*x+x at e
  rw [zeroTimes,comm 0,Int.add_zero] at e
  rw [timesComm]
  exact e

private theorem gapSep {p q : Value} (h : lt p q) : Sep (p.d*q.d) p q := by
  have d := scale (mulPos p.pos q.pos)
    (show 1≤q.v*p.d-p.v*q.d from (gap _ _).mp h)
  rw [one] at d
  exact d

theorem outer (h : Band G a b l u) (q : Value) :
    (lt q (area a b l) → Lower (window G a b) q) ∧
    (lt (area a b u) q → Upper (window G a b) q) := by
  constructor
  · intro t
    have k := mulPos (positive 1) (mulPos q.pos (area a b l).pos)
    refine ⟨_,k,0,?_⟩
    rintro x ⟨n,_,w⟩
    exact (split (gapSep t) x).resolve_right (fun e =>
      noLt (band h w).1 (RelationalTail.pos k e))
  · intro t
    have k := mulPos (positive 1) (mulPos (area a b u).pos q.pos)
    refine ⟨_,k,0,?_⟩
    rintro x ⟨n,_,w⟩
    exact (split (gapSep t) x).resolve_left (fun e =>
      noLt (band h w).2 (RelationalTail.pos k e))

private theorem ltle {z : Value} (h : lt x y) (q : le y z) : lt x z := by
  have r := ltScale z.pos h
  have s := scale x.pos q
  rw [switch z.d x.v,timesComm z.d y.d,switch x.v y.d,switch z.d y.v,timesComm z.d x.d,
    switch y.v x.d] at r
  rw [switch x.d z.v,timesComm x.d y.d,switch z.v y.d] at s
  exact ltUnscale y.pos (tri r s)

private theorem lelt {z : Value} (h : le x y) (q : lt y z) : lt x z := by
  have r := scale z.pos h
  have s := ltScale x.pos q
  rw [switch z.d x.v,timesComm z.d y.d,switch x.v y.d,switch z.d y.v,timesComm z.d x.d,switch y.v x.d] at r
  rw [switch x.d z.v,timesComm x.d y.d,switch z.v y.d] at s
  exact ltUnscale y.pos (weakStrict r s)

theorem inner (h : Band G a b l u) (s : Supply (window G a b)) (q : Value) :
    (Lower (window G a b) q → lt q (area a b u)) ∧
    (Upper (window G a b) q → lt (area a b l) q) := by
  constructor
  · rintro ⟨k,hk,n,t⟩
    obtain ⟨x,i,ni,w⟩ := s n
    exact ltle (RelationalTail.pos hk (t x ⟨i,ni,w⟩)) (band h w).2
  · rintro ⟨k,hk,n,t⟩
    obtain ⟨x,i,ni,w⟩ := s n
    exact lelt (band h w).1 (RelationalTail.pos hk (t x ⟨i,ni,w⟩))

#print axioms outer
#print axioms inner

theorem subband {r s : Value} (h : Band G r s l u) (ra : le r a) (bs : le b s) :
    Band G a b l u :=
  fun x y g ax xb => h x y g (trans ra ax) (trans xb bs)

private theorem area_lt (ab : lt a b) (h : lt x y) : lt (area a b x) (area a b y) := by
  have d : 0<delta b a := (gap _ _).mp ab
  have e := ltScale d (ltScale (mulPos b.pos a.pos) h)
  unfold lt area
  dsimp only
  rw [slide (delta b a) x.v,slide (delta b a) y.v,switch x.v,switch y.v]
  exact e

-- Local oscillation at one point: no global sampler, integral or rate.
def Local (G : Value → Value → Prop) (x y : Value) :=
  ∀ l u, lt l y → lt y u → ∃ r s, lt r x ∧ lt x s ∧ Band G r s l u

theorem all_secants (h : Local G x y) (lo : lt l y) (hi : lt y u) :
    ∃ r s, lt r x ∧ lt x s ∧
      ∀ a b, le r a → lt a b → le b s →
        (∀ n z, window G a b n z → lt (area a b l) z ∧ lt z (area a b u)) ∧
        Lower (window G a b) (area a b l) ∧ Upper (window G a b) (area a b u) := by
  have d := mulPos (positive 1) (mulPos l.pos y.pos)
  have e := mulPos (positive 1) (mulPos y.pos u.pos)
  obtain ⟨i,j⟩ := halve (gapSep lo)
  obtain ⟨m,n⟩ := halve (gapSep hi)
  obtain ⟨r,s,rx,xs,g⟩ := h _ _ (RelationalTail.pos d j) (RelationalTail.pos e m)
  refine ⟨r,s,rx,xs,?_⟩
  intro a b ra ab bs
  have t := subband g ra bs
  have dl := area_lt ab (RelationalTail.pos d i)
  have du := area_lt ab (RelationalTail.pos e n)
  exact ⟨fun _ _ w => ⟨ltle dl (band t w).1,lelt (band t w).2 du⟩,
    (outer t _).1 dl,(outer t _).2 du⟩

#print axioms all_secants
end WindowSlope
