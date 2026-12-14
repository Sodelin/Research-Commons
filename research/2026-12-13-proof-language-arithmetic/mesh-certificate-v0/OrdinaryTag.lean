import FreeReflection
set_option autoImplicit false
namespace OrdinaryTag
open FreeSeam
open RawRatio (rising)
open RelationalTail (Sep)
open MixedMesh
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open WindowSlope (le area)
open CutAudit (lt Core)
open EndpointMotion (add)
open StepMesh (Step Grid Sample total budget ordered)
open RationalDensity (Graph Uniform Dense)
open RelationalTail (Family Late Supply Cauchy Lower Upper)
open GaugeLedger (unit linear telescope)
open MovingWindow (Near)
open IntrinsicCharts (Trace compare)
open MovingSeam (Exact PlusCuts)
open GaugeBalls (low high)
variable {a b c d x y z p q r l u : Value} {i j k : Int}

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

private theorem bigger (p q : Value) : ∃ r, le p r ∧ le q r := by
  by_cases h : p.v*q.d<q.v*p.d
  · exact ⟨q,weak h,refl _⟩
  exact ⟨p,refl _,order h⟩



variable {G H : Graph} {v w : Value}

private theorem tt (p : lt x y) (q : le y z) : lt x z := by
  have f := ltScale z.pos p
  have g := scale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact tri f g

-- Positive cells, closed-cell tags at rational coordinates. No tag outside
-- its own cell, no assumed value at any distinguished endpoint.
inductive Sum (G : Graph) (k : Int) : Value → Value → Value → Prop where
  | leaf {x y t v} : lt x y → ¬Sep k x y → le x t → le t y → G t v → Sum G k x y (area x y v)
  | join {x y z p q} : Sum G k x y p → Sum G k y z q → Sum G k x z (add p q)

def ordinary (G : Graph) (a c : Value) : Family := fun n => Sum G (stage n) a c

theorem positive_span (r : Sum G k x y v) : lt x y := by
  induction r with
  | leaf xy _ _ _ _ => exact xy
  | join _ _ l r => exact tt l (weak r)

theorem embed (hk : 0<k) (r : Sum G k x y v) (ax : le a x) (yc : le y c) :
    Block G a c k x y v := by
  induction r with
  | leaf xy fine xt ty g =>
    exact ⟨.leaf (weak xy) fine,.leaf (inside hk ax xt ty yc g fine)⟩
  | join p q l r =>
    exact FreeSeam.join (l ax (trans (weak (positive_span q)) yc)) (r (trans ax (weak (positive_span p))) yc)

theorem include_late {n : Nat} (h : Late (ordinary G a c) n v) : Late (base G a c) n v := by
  obtain ⟨m,t,r⟩ := h
  exact ⟨m,t,embed (positive m) r (refl _) (refl _)⟩

open GaugeBar (Child)
open RelationalTail (mid)
open AdjacentSplice (delta)
variable {t : Value}
private def Wide (k w : Int) (x y : Value) :=
  w*(x.d*y.d) ≤ k*(y.v*x.d-x.v*y.d)

private theorem grow {k w : Int} (p : 0<w) (c : Child x y u v)
    (s : Wide k w u v) : Wide k (w+1) x y := by
  have d := rightScale (mulPos x.pos y.pos) (orderJoin (refl w) (show 1≤w from p))
  apply tri d
  have eq : w+w=w*2 := by
    change w+w=w*(1+1)
    rw [distribute,timesComm w 1,Int.one_mul]
  rw [eq,slide]
  rcases c with ⟨m,o⟩|⟨m,o⟩ <;> rw [m,o] at s
  · have e : x.v*(2*(x.d*y.d))=x.d*(x.v*y.d)+x.d*(x.v*y.d) := by
      rw [switch x.v 2,switch x.v x.d]
      change (1+1:Int)*_ = _
      rw [distributeLeft,Int.one_mul]
    dsimp only [Wide,mid] at s
    rw [e,timesComm (_+_) x.d,distribute x.d,←subJoin,diag,comm 0,Int.add_zero,
        ←timesSub,switch k x.d,switch w x.d] at s
    exact unscale x.pos s
  · have e : y.v*(2*(x.d*y.d))=y.d*(y.v*x.d)+y.d*(y.v*x.d) := by
      rw [switch y.v 2,timesComm x.d y.d,switch y.v y.d]
      change (1+1:Int)*_ = _
      rw [distributeLeft,Int.one_mul]
    dsimp only [Wide,mid] at s
    rw [e,timesComm (_+_) y.d,distribute y.d,←subJoin,diag,Int.add_zero,
        ←timesSub,switch k y.d,timesComm _ y.d,switch w y.d] at s
    exact unscale y.pos s


private theorem shrink (x y : Value) (k : Int) : ∃ n : Nat, ¬Wide k (Int.ofNat n+1) x y := by
  let B := k*(y.v*x.d-x.v*y.d)
  by_cases p : 0<B
  · obtain ⟨i,e⟩ := oneRep p
    refine ⟨i+1,fun bad => ?_⟩
    have h := scale (positive (i+1)) (show 1≤x.d*y.d from mulPos x.pos y.pos)
    rw [timesComm _ 1,Int.one_mul] at h
    have q : Int.ofNat (i+1)+1≤B := tri h bad
    rw [←e] at q
    exact noLt (refl _) q
  refine ⟨0,fun bad => ?_⟩
  change 1*(x.d*y.d)≤B at bad
  rw [Int.one_mul] at bad
  exact p (tri (mulPos x.pos y.pos) bad)


-- As in JumpBand.mesh but every bisection cell has strictly positive width.
theorem make (ac : lt a c) (d : Dense G a c) (k : Int) : ∃ v, Sum G k a c v := by
  have step (n : Nat) (x y : Value) (ax : le a x) (xy : lt x y) (yc : le y c)
      (bound : ¬Wide k (Int.ofNat n+1) x y) : ∃ v, Sum G k x y v := by
    induction n generalizing x y with
    | zero =>
      obtain ⟨m,xm,my⟩ := (CutHost.rat y).core.left x xy
      obtain ⟨t,v,_,_,xt,ty,e⟩ := d m _ _ (trans ax (weak xm)) (trans (weak my) yc) xm my
      refine ⟨_,.leaf xy ?_ (weak xt) (weak ty) e⟩
      intro e
      apply bound
      change 1*(x.d*y.d)≤_
      rw [Int.one_mul]
      exact e
    | succ n ih =>
      have gap' : Sep (x.d*y.d) x y := by
        have r := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp xy)
        rw [timesComm _ 1,Int.one_mul] at r
        exact r
      obtain ⟨p,q⟩ := RelationalTail.halve gap'
      have h := mulPos (positive 1) (mulPos x.pos y.pos)
      have xm := RelationalTail.pos h p
      have my := RelationalTail.pos h q
      obtain ⟨_,e⟩ := ih _ _ ax xm (trans (weak my) yc)
        (fun bad => bound (grow (positive n) (.inl ⟨rfl,rfl⟩) bad))
      obtain ⟨_,f⟩ := ih _ _ (trans ax (weak xm)) my yc
        (fun bad => bound (grow (positive n) (.inr ⟨rfl,rfl⟩) bad))
      exact ⟨_,.join e f⟩
  obtain ⟨n,h⟩ := shrink a c k
  exact step n a c (refl _) ac (refl _) h

theorem supply : Supply (ordinary G a c) ↔ lt a c ∧ Dense G a c := by
  constructor
  · intro s
    obtain ⟨_,_,_,h⟩ := s 0
    have t : Supply (base G a c) := fun n => let ⟨v,e⟩ := s n; ⟨v,include_late e⟩
    exact ⟨positive_span h,(MixedCriterion.support t).2⟩
  rintro ⟨ac,d⟩ n
  obtain ⟨v,r⟩ := make ac d (stage n)
  exact ⟨v,n,Nat.le_refl _,r⟩

private theorem bound (r : Sum G k x y v) (s : ∀ w, Sum G k x y w → Near 1 w v) :
    ∃ l u, Box G x y l u := by
  induction r with
  | @leaf x y t b xy fine _ _ _ =>
    let v := area x y b
    refine ⟨rising x y (low v 1 (positive 0)) xy,rising x y (high v 1 (positive 0)) xy,?_⟩
    intro z w xz zy g
    have w' := s _ (.leaf xy fine xz zy g)
    obtain ⟨p,q⟩ := (GaugeBalls.interval (t:=v) (positive 0)).mpr w'
    exact FixedBox.unweight xy (weak p) (weak q)
  | @join x m y p q r t left right =>
    obtain ⟨i,j,h⟩ := left (fun w f =>
      let ⟨l,u⟩ := s _ (.join f t)
      ⟨fun bad => l ((shiftSep _ _ _ _).mpr bad),fun bad => u ((shiftSep _ _ _ _).mpr bad)⟩)
    have sr : ∀ w, Sum G k m y w → Near 1 w q := by
      intro w f
      obtain ⟨l,u⟩ := s _ (.join r f)
      rw [sym p w,sym p q] at l u
      exact ⟨fun bad => l ((shiftSep _ _ _ _).mpr bad),fun bad => u ((shiftSep _ _ _ _).mpr bad)⟩
    obtain ⟨a,b,g⟩ := right sr
    obtain ⟨l,li,la,_⟩ := BoundedSeam.smaller i a
    obtain ⟨u,ju,bu⟩ := bigger j b
    refine ⟨l,u,?_⟩
    intro z w xz zy f
    by_cases e : z.v*m.d<m.v*z.d
    · obtain ⟨z₁,z₂⟩ := h z w xz (weak e) f
      exact ⟨trans li z₁,trans z₂ ju⟩
    obtain ⟨z₁,z₂⟩ := g z w (order e) zy f
    exact ⟨trans la z₁,trans z₂ bu⟩

theorem bounded (s : Supply (ordinary G a c)) (h : Cauchy (ordinary G a c)) :
    ∃ l u, Box G a c l u := by
  obtain ⟨n,f⟩ := h 1 (positive 0)
  obtain ⟨v,i,ni,r⟩ := s n
  have e : Late (ordinary G a c) n v := ⟨i,ni,r⟩
  exact bound r (fun w t => ⟨f v w e ⟨i,ni,t⟩,f w v ⟨i,ni,t⟩ e⟩)

#print axioms positive_span
#print axioms embed
#print axioms include_late
#print axioms make
#print axioms supply
#print axioms bounded
end OrdinaryTag
