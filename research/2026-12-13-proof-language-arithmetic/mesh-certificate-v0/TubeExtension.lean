import TubeRecovery
import FamilyContinuous
set_option autoImplicit false
namespace TubeFTC
open ModulusZone (Value)
open AdjacentSplice (Same delta)
open WindowSlope (le area)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open PrimitiveChord (Error merge)
open GaugeLedger (unit)
open RelationalTail (Late Sep Supply Cauchy)
open OrdinaryTag (Sum)
open MovingWindow (Near)
open RationalAnchor (At)
open RationalDensity (Dense Graph)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open CutShape (IsCut)
open GaugeReplay (carryLe carryAdd)
open RelationalTail (Family lower_cutoff Lower Upper)
open NamedGraph (Agree)
open GaugeReplay (carrySep carryArea carryLt)
open GaugeBalls (low high interval)
open IncrementFTC (weight)
open PrimitiveIncrement (difference)
variable {a b x y z u v t w : Value} {k j m : Int} {G : Graph} {P : Value → Family} {n : Nat}

open FamilyFTC (Total trans)
open MetricChart (Close)
open GridReadout (Tube)
variable {H : NameGraph} {U V : Family}

open FamilyFTC (sym shiftSep extension)
open CutHost (Point)
open RealGrid (guess)
open RealWindow (Span)
open MovingWindow (atom)
open FreeSeam (Block Box)
variable {X Y Z T : Point} {l r p q : Value}

open RawRatio (rising)
private theorem bigger (p q : Value) : ∃ r, le p r ∧ le q r := by
  by_cases h : p.v*q.d<q.v*p.d
  · exact ⟨q,weak h,refl _⟩
  exact ⟨p,refl _,order h⟩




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


private theorem budget (i j : Int) : ∃ m : Int, 0<m ∧ i≤m ∧ j≤m := by
  have cap (x : Int) : ∃ n, 0<n ∧ x≤n := by
    by_cases h : 0<x
    · exact ⟨x,h,refl _⟩
    exact ⟨1,positive 0,tri (order h) (weak (positive 0))⟩
  obtain ⟨s,a,b⟩ := cap i
  obtain ⟨t,c,d⟩ := cap j
  have e := orderJoin b (weak c)
  have f := orderJoin (weak a) d
  have m := orderJoin (refl s) (weak c)
  rw [Int.add_zero] at e m
  rw [comm 0,Int.add_zero] at f
  exact ⟨_,tri a m,e,f⟩

private theorem width (hk : 0<k) (xy : lt x y) (sm : ¬Sep m x y)
    (box : FreeSeam.Box G a b l r)
    (lo : k*delta (atom 0) l ≤ m) (hi : k*delta r (atom 0) ≤ m)
    (f : FreeSeam.Block G a b j x y v) : Near k (atom 0) v := by
  obtain ⟨d,u⟩ := FreeSeam.bound box f
  have zz : Same (atom 0) (area x y (atom 0)) := by
    dsimp only [Same,atom,area]
    rw [zeroTimes,timesComm _ 0,zeroTimes,zeroTimes]
  exact ⟨fun bad => BoundedSeam.small (weak xy) sm hi
      (carrySep zz rfl (CutMesh.right hk u bad)),
    fun bad => BoundedSeam.small (weak xy) sm lo
      (carrySep rfl zz (CutMesh.left hk d bad))⟩

private theorem substZero (x : Value) : Same (add x (neg x)) (atom 0) := by
  dsimp only [Same,add,AdjacentSplice.plus,OrientedCut.neg,atom]
  rw [timesComm (-x.v),timesNeg,timesComm x.d x.v,inverse,zeroTimes,zeroTimes]


theorem stageLe {i j : Nat} (h : i≤j) : stage i ≤ stage j := by
  have r : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  have g : Int.ofNat i ≤ Int.ofNat j := by
    change Int.NonNeg (Int.ofNat j-Int.ofNat i)
    rw [←r,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
    exact Int.NonNeg.mk _
  exact orderJoin g (refl _)




-- One settled row bounds every later tubed ordinate, even though
-- no individual fixed-thickness rational graph need be integrable.
theorem clip {i : Int} (hi : 0<i) (ij : i≤j) (p : graph H j x v) : graph H i x v := by
  obtain ⟨V,h,n,f⟩ := p
  exact ⟨V,h,n,fun w l => RationalProgram.clip hi ij (f w l)⟩

theorem bounded (ab : lt a b) (s : Total P a b) (g : Domain H a b) (h : Secants P H a b) :
    ∃ i : Nat, ∃ l r, ∀ j, i≤j → Box (graph H (stage j)) a b l r := by
  obtain ⟨n,f⟩ := mesh_stable ab s g h (positive 0)
  obtain ⟨v,i,p,t⟩ := available ab s g h (refl _) ab (refl _) n
  obtain ⟨l,r,q⟩ := bound t (fun w e => f _ _ w v (refl _) (refl _) ⟨i,p,e⟩ ⟨i,p,t⟩)
  exact ⟨i,l,r,fun _ j x y u v w => q _ _ u v (clip (positive i) (stageLe j) w)⟩

-- The secant rule implies a uniform modulus for the completed primitive
-- values on rational inputs, even with no common observation schedule.
theorem continuity (ab : lt a b) (s : Total P a b) (g : Domain H a b)
    (h : Secants P H a b) (hk : 0<k) :
    ∃ m : Int, 0<m ∧ ∀ x y, le a x → le x b → le a y → le y b →
      Near m x y → Close k (P x) (P y) := by
  obtain ⟨N,l,r,box⟩ := bounded ab s g h
  have q : 0<2*k := mulPos (positive 1) hk
  obtain ⟨m,hm,lo,hi⟩ := budget (2*k*delta (atom 0) l) (2*k*delta r (atom 0))
  have one {x y : Value} (ax : le a x) (xy : lt x y) (yb : le y b)
      (sm : ¬Sep m x y) : Close k (P x) (P y) := by
    obtain ⟨n,f⟩ := approximation ab s g h q
    obtain ⟨d',_⟩ := recover ab s g h ax xy yb
    obtain ⟨v,hv⟩ := d' (n+N)
    obtain ⟨i,j⟩ := f _ _ _ ax yb (lower_cutoff (Nat.le_add_right _ _) hv)
    obtain ⟨u,hu,w⟩ := hv
    have z := width q xy sm (box _ (Nat.le_trans (Nat.le_add_left _ _) hu)) lo hi (OrdinaryTag.embed (positive u) w ax yb)
    refine ⟨i,?_⟩
    intro p q hp hq
    have b' := j (add q (neg p)) (PrimitiveIncrement.late.mpr ⟨q,p,hq,hp,rfl⟩)
    constructor
    · intro bad
      exact (RelationalTail.split (carrySep (substZero p) rfl
        ((shiftSep _ _ (neg p) _).mpr bad)) v).elim z.1 b'.1
    intro bad
    exact (RelationalTail.split (carrySep rfl (substZero p)
      ((shiftSep _ _ (neg p) _).mpr bad)) v).elim b'.2 z.2
  refine ⟨m,hm,?_⟩
  intro x y ax xb ay yb p
  by_cases i : x.v*y.d<y.v*x.d
  · exact one ax i yb p.1
  by_cases j : y.v*x.d<x.v*y.d
  · exact NamedContinuity.reverse (one ay j xb p.2)
  exact NamedContinuity.close_of_agree (compatible ab s g h ax (anti (order j) (order i)) yb) hk



theorem eligible (ab : lt a b) (s : Total P a b) (g : Domain H a b)
    (h : Secants P H a b) (ax : le a x) (xb : le x b) (n : Nat) :
    ∃ i, ∀ v, Late (P x) i v → Tube (stage n) (P x) v := by
  obtain ⟨i,r⟩ := (compatible ab s g h ax rfl xb).1 _ (positive n)
  exact ⟨i,fun _ d => ⟨i,fun _ e => ⟨r _ _ e d,r _ _ d e⟩⟩⟩

theorem supply (ab : lt a b) (s : Total P a b) (g : Domain H a b)
    (h : Secants P H a b) (e : ClosureTag.Inside a b X) :
    Supply (extension a b P X) := by
  intro n
  obtain ⟨_,l,r,p,q,w,_⟩ := ClosureTag.exists_estimate X (positive n)
  obtain ⟨x,ax,xb,lx,xr,_⟩ := IntrinsicCharts.common (weak ab) X.core e.1 e.2 p q p q
  obtain ⟨i,f⟩ := eligible ab s g h ax xb n
  obtain ⟨v,z⟩ := s _ ax xb i
  exact ⟨v,n,Nat.le_refl _,x,⟨n,Nat.le_refl _,l,r,p,q,w,weak lx,weak xr⟩,ax,xb,f _ z⟩

theorem transfer (ab : lt a b) (s : Total P a b) (g : Domain H a b)
    (h : Secants P H a b) (hk : 0<k) :
    ∃ m : Int, 0<m ∧ ∀ X Y, Close m (guess X) (guess Y) →
      Close k (extension a b P X) (extension a b P Y) := by
  have p : 0<2*k := mulPos (positive 1) hk
  have q : 0<2*(2*k) := mulPos (positive 1) p
  obtain ⟨m,hm,f⟩ := continuity ab s g h q
  obtain ⟨n,t⟩ := oneRep q
  refine ⟨m,hm,?_⟩
  rintro X Y ⟨i,o⟩
  refine ⟨i+n,?_⟩
  rintro v w ⟨j,ij,x,l,ax,xb,r,c⟩ ⟨z,iz,y,u,ay,yb,d,a'⟩
  have J := Nat.le_trans (Nat.le_add_right _ _) ij
  have Z := Nat.le_trans (Nat.le_add_right _ _) iz
  have C : 2*k ≤ stage j := by
    have m' := rightScale p (show (1:Int)≤2 from by decide)
    rw [Int.one_mul] at m'
    exact tri m' (t.symm ▸ stageLe (Nat.le_trans (Nat.le_add_left _ _) ij))
  have D : 2*(2*k) ≤ stage z := t.symm ▸ stageLe (Nat.le_trans (Nat.le_add_left _ _) iz)
  obtain ⟨m',b'⟩ := f _ _ ax xb ay yb (o _ _ (lower_cutoff J l) (lower_cutoff Z u))
  obtain ⟨p',hp⟩ := s _ ax xb (m'+r)
  obtain ⟨q',hq⟩ := s _ ay yb (m'+d)
  have L := RationalProgram.clip p C (c p' (lower_cutoff (Nat.le_add_left _ _) hp))
  have R := RationalProgram.clip q D (a' q' (lower_cutoff (Nat.le_add_left _ _) hq))
  have M := b' p' q' (lower_cutoff (Nat.le_add_right _ _) hp) (lower_cutoff (Nat.le_add_right _ _) hq)
  have A : Near (2*k) p' w :=
    ⟨fun bad => (RelationalTail.split bad q').elim M.1 R.2,
     fun bad => (RelationalTail.split bad q').elim R.1 M.2⟩
  exact ⟨fun bad => (RelationalTail.split bad p').elim L.1 A.1,
    fun bad => (RelationalTail.split bad p').elim A.2 L.2⟩

theorem stable_extension (ab : lt a b) (s : Total P a b) (g : Domain H a b)
    (h : Secants P H a b) (X : Point) : Cauchy (extension a b P X) := by
  intro k hk
  obtain ⟨_,hm,t⟩ := transfer ab s g h hk
  have c := (RealGrid.ready X).2
  obtain ⟨i,f⟩ := t X X (NamedContinuity.close_of_agree ⟨c,c⟩ hm)
  exact ⟨i,fun _ _ v w => (f _ _ v w).2⟩

theorem restriction (ab : lt a b) (s : Total P a b) (g : Domain H a b)
    (h : Secants P H a b) (ax : le a x) (xb : le x b) :
    Agree (extension a b P (CutHost.rat x)) (P x) := by
  have b' := (compatible ab s g h ax rfl xb).1
  have c := stable_extension ab s g h (CutHost.rat x)
  have t := supply ab s g h (X:=CutHost.rat x)
    ⟨fun z f => by
      apply ltUnscale a.pos
      have l := ltScale x.pos f
      have r := scale z.pos ax
      simp only [slide,switch,timesComm] at l r ⊢
      exact tri l r,fun z f => by
      apply ltUnscale b.pos
      have l := ltScale x.pos f
      have r := scale z.pos xb
      simp only [slide,switch,timesComm] at l r ⊢
      exact weakStrict r l⟩
  apply (RelationalTail.same_iff t (s _ ax xb) c b').mpr
  apply JoinAudit.exact_enough t (s _ ax xb) c b'
  intro n
  obtain ⟨i,f⟩ := eligible ab s g h ax xb n
  obtain ⟨v,d⟩ := s _ ax xb (n+i)
  obtain ⟨_,l,r,u,w,z,_⟩ := ClosureTag.exists_estimate (CutHost.rat x) (positive n)
  exact ⟨v,v,⟨n,Nat.le_refl _,x,⟨n,Nat.le_refl _,l,r,u,w,z,weak u,weak w⟩,ax,xb,
    f v (lower_cutoff (Nat.le_add_left _ _) d)⟩,lower_cutoff (Nat.le_add_right _ _) d,rfl⟩

#print axioms clip
#print axioms bounded
#print axioms restriction
#print axioms continuity
#print axioms eligible
#print axioms supply
#print axioms transfer
#print axioms stable_extension
end TubeFTC
