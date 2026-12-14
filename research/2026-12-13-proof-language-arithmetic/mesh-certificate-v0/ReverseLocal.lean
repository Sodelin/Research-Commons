import ReverseWindow
set_option autoImplicit false
namespace ReverseLocal
open ModulusZone (Value)
open RelationalTail SignedOrderCore PairArithmetic WindowAddition
open CoordinateStocks ArbitraryTag OverlayGeometry
open AdjacentSplice (Same Sat delta)
open ReverseWindow (Cell Ledger Remainder)

variable {G : Value → Value → Prop} {a b x y : Value} {p : Native}
variable {P : Value → Family} {j : Int}

-- P is a relation of actual primitive approximants, not necessarily
-- representation invariant. Saturate only the abscissa.
def atPoint (P : Value → Family) (a : Value) : Family :=
  fun n x => ∃ t, Same t a ∧ P t n x

private theorem move {n : Nat} (h : Same a b) (s : Late (atPoint P a) n x) :
    Late (atPoint P b) n x := by
  obtain ⟨i,t,z,e,q⟩ := s
  exact ⟨i,t,z,AdjacentSplice.same_trans e h,q⟩

def Local (P : Value → Family) (G : Value → Value → Prop) (a b : Value) :=
  ∀ j : Int, 0<j → ∃ n : Nat,
    ∀ D S : Int, ∀ d : 0<D, ∀ s : 0<S, ∀ l r t v : Int,
    a.v*D≤l*a.d → r*b.d≤b.v*D → l≤t → t≤r →
    (Int.ofNat n+1)*(r-l)<D → Sat G ⟨t,D,d⟩ ⟨v,S,s⟩ →
    ∀ m, ∃ k, ∀ x, Late (atPoint P ⟨l,D,d⟩) k x →
      ∃ y, Late (atPoint P ⟨r,D,d⟩) m y ∧
        ∀ Q : Int, ∀ q : 0<Q, ∀ u w : Int,
          Same x ⟨u,Q,q⟩ → Same y ⟨w,Q,q⟩ → Cell D S Q j (r-l) v (w-u)

-- Local transition times may vary with the cell and required end cutoff.
-- Back-propagate the requested cutoff, then extend a finite prefix.
theorem chain (V : Nat → Family) (E : Nat → Value → Value → Prop)
    (s : Supply (V 0)) (N : Nat)
    (h : ∀ i, i<N → ∀ m, ∃ k, ∀ x, Late (V i) k x →
      ∃ y, Late (V (i+1)) m y ∧ E i x y) (m : Nat) :
    ∃ f : Nat → Value, Late (V 0) m (f 0) ∧ Late (V N) m (f N) ∧
      ∀ i, i<N → E i (f i) (f (i+1)) := by
  induction N generalizing m with
  | zero =>
    obtain ⟨x,u⟩ := s m
    exact ⟨fun _ => x,u,u,fun _ t => False.elim (Nat.not_lt_zero _ t)⟩
  | succ n ih =>
    obtain ⟨k,g⟩ := h n (Nat.lt_succ_self _) m
    obtain ⟨f,l,r,t⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi)) (m+k)
    obtain ⟨y,a,e⟩ := g _ (lower_cutoff (Nat.le_add_left _ _) r)
    let z := fun i => if i=n+1 then y else f i
    have keep (i : Nat) (u : i<n+1) : z i=f i := if_neg (Nat.ne_of_lt u)
    have fin : z (n+1)=y := if_pos rfl
    refine ⟨z,?_,?_,?_⟩
    · rw [keep _ (Nat.zero_lt_succ _)]
      exact lower_cutoff (Nat.le_add_right _ _) l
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

theorem ledger (h : Local P G a b) (s : Supply (atPoint P a)) :
    Remainder G a b (PrimitiveIncrement.difference (atPoint P b) (atPoint P a)) := by
  intro j hj
  obtain ⟨n,u⟩ := h j hj
  refine ⟨n,?_⟩
  intro p pa pb A fine m
  let V := fun i => atPoint P ⟨p.node i,p.stock,p.stockPos⟩
  let E := fun (i : Nat) (x y : Value) =>
    ∀ Q : Int, ∀ q : 0<Q, ∀ r t : Int, Same x ⟨r,Q,q⟩ → Same y ⟨t,Q,q⟩ →
      Cell p.stock A.S Q j (p.node (i+1)-p.node i) (A.val i) (t-r)
  have sv : Supply (V 0) := by
    intro i
    obtain ⟨x,t⟩ := s i
    exact ⟨x,move (show Same a (left p) from pa.symm) t⟩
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
  obtain ⟨f,l,r,v⟩ := chain V E sv p.last path m
  let d := fun i => (f i).d
  let Q := TableSupply.product d (p.last+1)
  have q : 0<Q := TableSupply.product_pos d _ (fun i => (f i).pos)
  let z := fun i => (f i).v*TableSupply.complement d i (p.last+1)
  have eq (i : Nat) (hi : i≤p.last) : Same (f i) ⟨z i,Q,q⟩ := by
    change (f i).v*Q=(f i).v*TableSupply.complement d i (p.last+1)*d i
    rw [slide,timesComm (TableSupply.complement d i _),TableSupply.factor d i _ (Nat.lt_succ_of_le hi)]
  refine ⟨Q,q,z,fun i hi => v _ hi _ q _ _ (eq i (Nat.le_of_lt hi)) (eq (i+1) hi),
    _,PrimitiveIncrement.late.mpr ⟨f p.last,f 0,move pb r,move pa l,rfl⟩,?_⟩
  exact ends q (eq 0 (Nat.zero_le _)) (eq _ (Nat.le_refl _))

#print axioms chain
#print axioms ledger

theorem reverse (ab : WindowSlope.le a b) (h : Local P G a b)
    (l : Supply (atPoint P a)) (r : Supply (atPoint P b))
    (cl : Cauchy (atPoint P a)) (cr : Cauchy (atPoint P b))
    (tags : ∀ t : Value, a.v*t.d<t.v*a.d → t.v*b.d<b.v*t.d → ∃ v, Sat G t v) :
    Cauchy (window G a b) ∧ CutShape.IsCut (window G a b) ∧
    ∀ p, (Lower (window G a b) p ↔
      Lower (PrimitiveIncrement.difference (atPoint P b) (atPoint P a)) p) ∧
      (Upper (window G a b) p ↔
      Upper (PrimitiveIncrement.difference (atPoint P b) (atPoint P a)) p) :=
  ReverseWindow.reverse ab (ledger h l) l r cl cr (supplied (WindowSupply.every ab tags))

#print axioms reverse
end ReverseLocal
