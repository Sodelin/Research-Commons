import IncrementSecant
set_option autoImplicit false
namespace IncrementFTC
open ModulusZone (Value)
open AdjacentSplice (Same delta)
open WindowSlope (le area)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open PrimitiveChord (Error merge)
open GaugeLedger (unit)
open RelationalTail (Late Sep Supply Cauchy)
open OrdinaryTag (Sum ordinary)
open MovingWindow (Near)
open RationalAnchor (At)
open RationalDensity (Dense Graph)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open CutShape (IsCut)
open GaugeReplay (carryLe carryAdd)
variable {a b x y z u v t w : Value} {k j m : Int} {G : Graph} {D : Changes}

open GaugeReplay (carrySep carryArea carryLt)
open GaugeBalls (low high interval)
variable {P : Graph}

private theorem sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _

private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)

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


private theorem puncture (ab : lt a b) (g : Dense G a b) (ax : le a x) (xb : le x b)
    (hm : 0<m) : ∃ t v, le a t ∧ le t b ∧ G t v ∧ Near m x t ∧ (lt x t ∨ lt t x) := by
  have notSep : ¬Sep m x x := fun h => noLt (refl _) (RelationalTail.pos hm h)
  have h := (interval hm).mpr ⟨notSep,notSep⟩
  by_cases l : x.v*b.d < b.v*x.d
  · have i := FreeReflection.interior (G:=fun t v => G t v ∧ lt x t) g ax l (refl _)
      (fun _ _ p _ q => ⟨q,p⟩)
    obtain ⟨t,v,xt,tb,u,w,tv,r⟩ := i x _ _ (refl _) (weak l) h.1 h.2
    have z := (interval (t:=x) (x:=t) hm).mp ⟨u,w⟩
    exact ⟨t,v,trans ax xt,tb,tv,⟨z.2,z.1⟩,.inl r⟩
  have l' : lt a x := by
    apply ltUnscale b.pos
    have p := ltScale x.pos ab
    have q := scale a.pos (order l)
    simp only [slide,switch,timesComm] at p q ⊢
    exact tri p q
  have i := FreeReflection.interior (G:=fun t v => G t v ∧ lt t x) g (refl _) l' xb
    (fun _ _ _ p q => ⟨q,p⟩)
  obtain ⟨t,v,at',tx,u,w,tv,r⟩ := i x _ _ (weak l') (refl _) h.1 h.2
  have z := (interval (t:=x) (x:=t) hm).mp ⟨u,w⟩
  exact ⟨t,v,at',trans tx xb,tv,⟨z.2,z.1⟩,.inr r⟩

def Coarse (D : Changes) (G : Graph) (a b : Value) :=
  ∃ m : Int, 0<m ∧ ∀ x y t w v, le a x → ∀ xy : lt x y, le y b → ¬Sep m x y →
      (t=x ∨ t=y) → D x y w → G t v → Near 1 (RawRatio.rising x y w xy) v

private theorem together (p : Near (2*k) x u) (q : Near (2*k) y v) (s : Same u v) :
    ¬Sep k x y := fun bad => (RelationalTail.split bad u).elim p.1
      (fun z => q.2 (carrySep s rfl z))

-- A single coarse secant bound at the punctured tag, not the full
-- convergence hypothesis, forces endpoint readings to respect equal inputs.
theorem respect (ab : lt a b) (s : Total P a b) (g : Dense G a b)
    (e : Coarse (changes P) G a b) (ax : le a x) (eq : Same x y) (yb : le y b)
    (p : P x u) (q : P y v) (hk : 0<k) : ¬Sep k u v := by
  obtain ⟨m,hm,h⟩ := e
  have xb : le x b := carryLe eq.symm rfl yb
  have ay : le a y := carryLe rfl eq ax
  have d : 0<2*k := mulPos (positive 1) hk
  have im := orderJoin (refl m) (weak d)
  have ik := orderJoin (weak hm) (refl (2*k))
  rw [Int.add_zero] at im
  rw [comm 0,Int.add_zero] at ik
  obtain ⟨t,l,at',tb,tag,z,r⟩ := puncture ab g ax xb (tri hm im)
  obtain ⟨w,W⟩ := s _ at' tb
  have near {i j : Value} {u : Value} (ai : le a i) (ij : lt i j) (jb : le j b)
      (sm : ¬Sep (m+2*k) i j) (edge : t=i ∨ t=j) (c : changes P i j u) :
      Near (2*k) u (area i j l) := by
    have down {n : Int} (a' : n≤m+2*k) : ¬Sep n i j :=
      fun r' => sm (tri r' (rightScale ((gap _ _).mp ij) a'))
    have f := h i j t u l ai ij jb (down im) edge c tag
    have a' := weight (hk:=positive 0) (weak ij) ((RawRatio.rising_iff ij).mp rfl) f
    have o : 2*k*delta j i < 1*(j.d*i.d) := by
      rw [Int.one_mul,timesComm j.d i.d]
      by_cases bad : 2*k*delta j i < i.d*j.d
      · exact bad
      exact False.elim (down ik (order bad))
    exact ⟨GaugeLedger.small d (positive 0) o a'.2,GaugeLedger.small d (positive 0) o a'.1⟩
  rcases r with l'|r'
  · have i := near ax l' tb z.1 (.inr rfl) ⟨u,w,p,W,rfl⟩
    have j := near ay (carryLt eq rfl l') tb (fun bad => z.1 (carrySep eq.symm rfl bad))
      (.inr rfl) ⟨v,w,q,W,rfl⟩
    have N := together j i (carryArea eq.symm rfl rfl)
    rw [sym w (neg v),sym w (neg u)] at N
    exact fun bad => N ((shiftSep _ _ _ _).mpr (OrientedCut.reflected.mpr bad))
  have i := near at' r' xb z.2 (.inl rfl) ⟨w,u,W,p,rfl⟩
  have j := near at' (carryLt rfl eq r') yb (fun bad => z.2 (carrySep rfl eq.symm bad))
    (.inl rfl) ⟨w,v,W,q,rfl⟩
  have N := together i j (carryArea rfl eq rfl)
  exact fun bad => N ((shiftSep _ _ _ _).mpr bad)


private theorem separate (r : lt u v) : Sep (u.d*v.d) u v := by
  have h := scale (mulPos u.pos v.pos) (show 1≤v.v*u.d-u.v*v.d from (gap _ _).mp r)
  rw [timesComm _ 1,Int.one_mul] at h
  exact h

theorem consistent (ab : lt a b) (s : Total P a b) (g : Dense G a b)
    (e : Coarse (changes P) G a b) (ax : le a x) (eq : Same x y) (yb : le y b)
    (p : P x u) (q : P y v) : Same u v := by
  apply anti
  · exact order (fun z => respect ab s g e (carryLe rfl eq ax) eq.symm (carryLe eq.symm rfl yb)
      q p (mulPos v.pos u.pos) (separate z))
  exact order (fun z => respect ab s g e ax eq yb p q (mulPos u.pos v.pos) (separate z))

theorem flat (ab : lt a b) (s : Total P a b) (g : Dense G a b)
    (e : Coarse (changes P) G a b) : Flat (changes P) a b := by
  rintro x y _ ax xy yb ⟨u,v,p,q,rfl⟩
  have h := consistent ab s g e ax xy yb p q
  dsimp only [add,AdjacentSplice.plus,OrientedCut.neg]
  rw [timesComm (-u.v),timesNeg,timesComm v.d u.v,show u.v*v.d=v.v*u.d from h,inverse]

theorem recover (ab : lt a b) (s : Total P a b) (g : Dense G a b)
    (h : Secants (changes P) G a b) (ax : le a x) (xy : lt x y) (yb : le y b)
    (p : P x u) (q : P y v) :
    Supply (ordinary G x y) ∧ IsCut (ordinary G x y) ∧
      At (ordinary G x y) (add v (neg u)) :=
  graph ab s (flat ab s g (h 1 (positive 0))) h g ax xy yb p q

#print axioms puncture
#print axioms consistent
#print axioms flat
#print axioms recover
#print axioms respect
end IncrementFTC
