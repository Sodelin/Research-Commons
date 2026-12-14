import DenseStarts
import RightSupply
set_option autoImplicit false
namespace RightAnchor
open ReverseLocal (atPoint Local)
open EndpointMotion (add)
open OrientedCut (neg)
open MovingWindow (Near)
open ModulusZone (Value)
open RelationalTail SignedOrderCore PairArithmetic WindowAddition
open CoordinateStocks ArbitraryTag OverlayGeometry
open AdjacentSplice (Same Sat delta)
open ReverseWindow (Cell Ledger Remainder)

variable {G : Value → Value → Prop} {a b x y : Value} {p : Native}
variable {P : Value → Family} {j : Int}

-- P is a relation of actual primitive approximants, not necessarily
-- representation invariant. Saturate only the abscissa.
private theorem move {n : Nat} (h : Same a b) (s : Late (atPoint P a) n x) :
    Late (atPoint P b) n x := by
  obtain ⟨i,t,z,e,q⟩ := s
  exact ⟨i,t,z,AdjacentSplice.same_trans e h,q⟩

theorem chain (V : Nat → Family) (E : Nat → Value → Value → Prop)
    (N : Nat)
    (h : ∀ i, i<N → ∀ m, ∃ k, ∀ x, Late (V i) k x →
      ∃ y, Late (V (i+1)) m y ∧ E i x y) (m : Nat) :
    ∃ k, ∀ x, Late (V 0) k x → ∃ f : Nat → Value, f 0 = x ∧ Late (V N) m (f N) ∧
      ∀ i, i<N → E i (f i) (f (i+1)) := by
  induction N generalizing m with
  | zero =>
    exact ⟨m,fun x u => ⟨fun _ => x,rfl,u,fun _ t => False.elim (Nat.not_lt_zero _ t)⟩⟩
  | succ n ih =>
    obtain ⟨k,g⟩ := h n (Nat.lt_succ_self _) m
    obtain ⟨j,w⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi)) k
    refine ⟨j,?_⟩
    intro x hx
    obtain ⟨f,l,r,t⟩ := w x hx
    obtain ⟨y,a,e⟩ := g _ r
    let z := fun i => if i=n+1 then y else f i
    have keep (i : Nat) (u : i<n+1) : z i=f i := if_neg (Nat.ne_of_lt u)
    have fin : z (n+1)=y := if_pos rfl
    refine ⟨z,?_,?_,?_⟩
    · rw [keep _ (Nat.zero_lt_succ _)]
      exact l
    · rw [fin];exact a
    intro i u
    rw [keep i u]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with
    | inl a' => subst i;rw [fin];exact e
    | inr v => rw [keep _ (Nat.succ_lt_succ v)];exact t _ v

private theorem node (p : Native) {i j : Nat} (a : i≤j) (b : j≤p.last) :
    p.node i≤p.node j := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero a]; exact refl _
  | succ j ih =>
    cases Nat.eq_or_lt_of_le a with
    | inl e => rw [e]; exact refl _
    | inr d => exact tri (ih (Nat.le_of_lt_succ d) (Nat.le_of_lt b)) (p.ordered _ b)


private theorem ends {Q : Int} (q : 0<Q) {u w : Int}
    (l : Same x ⟨u,Q,q⟩) (r : Same y ⟨w,Q,q⟩) :
    Same ⟨w-u,Q,q⟩ (EndpointMotion.add y (OrientedCut.neg x)) := by
  change x.v*Q=u*x.d at l
  change y.v*Q=w*y.d at r
  change (w-u)*(y.d*x.d)=(y.v*x.d + -x.v*y.d)*Q
  rw [timesComm (-x.v),timesNeg,timesComm y.d x.v,←Int.sub_eq_add_neg,
    subTimes,subTimes,←slide w,timesComm y.d x.d,←slide u,←l,←r]
  rw [slide y.v,timesComm Q x.d,←slide y.v,slide x.v,timesComm Q y.d,←slide x.v]

theorem continue_supply (h : Local P G a b) (ab : WindowSlope.le a b)
    (s : Supply (window G a b))
    (k : Int) (hk : 0<k) (m : Nat) :
    ∃ z i, ∀ x, Late (atPoint P a) i x →
      ∃ y, Late (atPoint P b) m y ∧ Near k z (add y (neg x)) := by
  have d := mulPos (positive 1) hk
  let j := ReverseWindow.precision (2*k) a b
  obtain ⟨n,u⟩ := h j (ReverseWindow.prec_pos d ab)
  obtain ⟨_,z⟩ := s n
  obtain ⟨p,pa,pb,A,fine,rfl⟩ := at_cutoff z
  let V := fun i => atPoint P ⟨p.node i,p.stock,p.stockPos⟩
  let E := fun (i : Nat) (x y : Value) =>
    ∀ Q : Int, ∀ q : 0<Q, ∀ r t : Int, Same x ⟨r,Q,q⟩ → Same y ⟨t,Q,q⟩ →
      Cell p.stock A.S Q j (p.node (i+1)-p.node i) (A.val i) (t-r)
  have path : ∀ i, i<p.last → ∀ m, ∃ k, ∀ x, Late (V i) k x →
      ∃ y, Late (V (i+1)) m y ∧ E i x y := by
    intro i hi
    apply u _ _ p.stockPos A.pos _ _ (A.tag i)
    · change p.node 0*a.d=a.v*p.stock at pa
      rw [←pa]
      exact rightScale a.pos (node p (Nat.zero_le _) (Nat.le_of_lt hi))
    · change p.node p.last*b.d=b.v*p.stock at pb
      rw [←pb]
      exact rightScale b.pos (node p hi (Nat.le_refl _))
    · exact (A.inside i hi).1
    · exact (A.inside i hi).2
    · exact weakStrict (scale (positive n) (A.mesh i hi)) fine
    · exact A.valid i hi
  obtain ⟨i,w⟩ := chain V E p.last path m
  refine ⟨AdjacentSplice.read A,i,?_⟩
  intro x hx
  obtain ⟨f,l,r,v⟩ := w x (move (show Same a (left p) from pa.symm) hx)
  let d := fun i => (f i).d
  let Q := TableSupply.product d (p.last+1)
  have q : 0<Q := TableSupply.product_pos d _ (fun i => (f i).pos)
  let z := fun i => (f i).v*TableSupply.complement d i (p.last+1)
  have eq (i : Nat) (hi : i≤p.last) : Same (f i) ⟨z i,Q,q⟩ := by
    change (f i).v*Q=(f i).v*TableSupply.complement d i (p.last+1)*d i
    rw [slide,timesComm (TableSupply.complement d i _),TableSupply.factor d i _ (Nat.lt_succ_of_le hi)]
  have cells : Ledger A j Q z :=
    fun i hi => v _ hi _ q _ _ (eq i (Nat.le_of_lt hi)) (eq (i+1) hi)
  have e := ReverseWindow.estimate (mulPos (positive 1) hk) ab pa pb A z q cells
  have same := ends q (eq 0 (Nat.zero_le _)) (eq _ (Nat.le_refl _))
  rw [l] at same
  have d' := mulPos (positive 1) hk
  refine ⟨f p.last,move pb r,?_,?_⟩
  · intro bad
    have t := RelationalTail.pos d' ((RelationalTail.split bad _).resolve_left e.1)
    unfold Same at same
    rw [same] at t
    exact noLt (refl _) t
  · intro bad
    have t := RelationalTail.pos d' ((RelationalTail.split bad _).resolve_right e.2)
    unfold Same at same
    rw [same] at t
    exact noLt (refl _) t
private theorem sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _

private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]

private theorem shiftSep (x y z : Value) (k : Int) :
    Sep k (add x z) (add y z) ↔ Sep k x y := by
  have e (a b c : Int) : a+c-(b+c)=a-b := by
    rw [Int.sub_eq_add_neg,flipSum,shuffle,inverse,Int.add_zero]; rfl
  dsimp only [RelationalTail.Sep,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix y.v,mix x.v,mix z.v y.d,mix z.v x.d,
    e,←subTimes,←slide k,mix x.d z.d,
    timesComm (x.d*y.d),timesComm (k*_)]
  have d := mulPos z.pos z.pos
  exact ⟨fun h => unscale d h,fun h => scale d h⟩

theorem force_supply (h : Local P G a b) (ab : WindowSlope.le a b)
    (s : Supply (window G a b))
    (cr : Cauchy (atPoint P b)) : Cauchy (atPoint P a) := by
  intro k hk
  have l := mulPos (positive 1) hk
  obtain ⟨m,q⟩ := cr _ l
  obtain ⟨z,i,w⟩ := continue_supply h ab s _ (mulPos (positive 1) l) m
  refine ⟨i,?_⟩
  intro x y hx hy bad
  obtain ⟨u,hu,g⟩ := w x hx
  obtain ⟨v,hv,t⟩ := w y hy
  have e := (shiftSep (neg x) (neg y) u k).mpr (OrientedCut.reflected.mpr bad)
  rw [sym (neg x),sym (neg y)] at e
  rcases RelationalTail.split e (add v (neg y)) with a|b
  · exact (RelationalTail.split a z).elim g.2 t.1
  exact q u v hu hv ((shiftSep v u (neg y) _).mp b)

theorem continue_from (h : Local P G a b) (ab : WindowSlope.le a b)
    (tags : ∀ t : Value, a.v*t.d<t.v*a.d → t.v*b.d<b.v*t.d → ∃ v, Sat G t v)
    (k : Int) (hk : 0<k) (m : Nat) :
    ∃ z i, ∀ x, Late (atPoint P a) i x →
      ∃ y, Late (atPoint P b) m y ∧ Near k z (add y (neg x)) :=
  continue_supply h ab (supplied (WindowSupply.every ab tags)) k hk m

theorem force_left (h : Local P G a b) (ab : WindowSlope.le a b)
    (tags : ∀ t : Value, a.v*t.d<t.v*a.d → t.v*b.d<b.v*t.d → ∃ v, Sat G t v)
    (cr : Cauchy (atPoint P b)) : Cauchy (atPoint P a) :=
  force_supply h ab (supplied (WindowSupply.every ab tags)) cr

theorem minimal (h : Local P G a b) (l : Supply (atPoint P a))
    (cr : Cauchy (atPoint P b)) (s : Supply (window G a b)) :
    Cauchy (window G a b) ∧ CutShape.IsCut (window G a b) ∧
    ∀ p, (Lower (window G a b) p ↔
      Lower (PrimitiveIncrement.difference (atPoint P b) (atPoint P a)) p) ∧
      (Upper (window G a b) p ↔
      Upper (PrimitiveIncrement.difference (atPoint P b) (atPoint P a)) p) := by
  obtain ⟨_,z⟩ := s 0
  exact RightSupply.reverse h l (force_supply h (SecantAudit.ordered (at_cutoff z)) s cr) cr s

#print axioms continue_supply
#print axioms force_supply
#print axioms minimal
private theorem restrict {t : Value} {l D : Int} (at' : WindowSlope.le a t)
    (d : 0<D) (tl : t.v*D≤l*t.d) : a.v*D≤l*a.d := by
  have h := scale d at'
  have u := scale a.pos tl
  simp only [slide,timesComm,switch] at h u
  apply unscale t.pos
  simp only [slide,timesComm,switch]
  exact tri h u

theorem nodes (h : Local P G a b)
    (tags : ∀ t : Value, a.v*t.d<t.v*a.d → t.v*b.d<b.v*t.d → ∃ v, Sat G t v)
    (cr : Cauchy (atPoint P b)) :
    ∀ t, WindowSlope.le a t → WindowSlope.le t b → Cauchy (atPoint P t) := by
  intro t at' tb
  have hl : Local P G t b := by
    intro j hj
    obtain ⟨n,u⟩ := h j hj
    exact ⟨n,fun D S d s l r i v tl => u D S d s l r i v (restrict at' d tl)⟩
  refine force_left hl tb ?_ cr
  intro x tx xb
  apply tags x _ xb
  have p := scale x.pos at'
  have q := ltScale a.pos tx
  apply ltUnscale t.pos
  simp only [slide,timesComm,switch] at p q ⊢
  exact weakStrict p q

theorem reverse (ab : WindowSlope.le a b) (h : Local P G a b)
    (l : Supply (atPoint P a)) (r : Supply (atPoint P b))
    (cr : Cauchy (atPoint P b))
    (tags : ∀ t : Value, a.v*t.d<t.v*a.d → t.v*b.d<b.v*t.d → ∃ v, Sat G t v) :
    Cauchy (window G a b) ∧ CutShape.IsCut (window G a b) ∧
    ∀ p, (Lower (window G a b) p ↔
      Lower (PrimitiveIncrement.difference (atPoint P b) (atPoint P a)) p) ∧
      (Upper (window G a b) p ↔
      Upper (PrimitiveIncrement.difference (atPoint P b) (atPoint P a)) p) :=
  ReverseLocal.reverse ab h l r (force_left h ab tags cr) cr tags

#print axioms continue_from
#print axioms force_left
#print axioms nodes
#print axioms reverse
end RightAnchor
