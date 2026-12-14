import ReadingLevels
import NamedContinuity
set_option autoImplicit false
namespace MeshSpike
open ModulusZone (Value)
open RelationalTail (Family Late Supply Cauchy Lower Upper Sep)
open SignedOrderCore PairArithmetic
open WindowAddition (window left right)
open AdjacentSplice (Same Sat Adj ends joined raw_join read)
open ArbitraryTag (Table)
open CoordinateStocks (Native)
open EndpointMotion (add)
open MovingWindow (atom Near)
open NamedGraph (constant Agree)
open ReadingLevels (rows graph Valid)
open ReverseLocal (atPoint)
variable {F : Value → Family} {x y z : Value} {n : Nat} {D t v : Int}

-- The elementary shift and joining lemmas from EndpointMotion.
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
private theorem join {G : Value → Value → Prop} {a b c x y : Value} {n : Nat}
    (l : window G a b n x) (r : window G b c n y) :
    window G a c n (add x y) := by
  obtain ⟨p,pa,pb,P⟩ := l
  obtain ⟨q,qb,qc,Q⟩ := r
  have sym {u v : Value} (h : Same u v) : Same v u := h.symm
  have adj : Adj p q := AdjacentSplice.same_trans pb (sym qb)
  have e := ends adj
  have first : Same (left (joined adj)) (left p) := by
    change (joined adj).node 0 * p.stock = p.node 0 * (p.stock*q.stock)
    rw [e.1, SignedOrderCore.slide (p.node 0) q.stock p.stock, PairArithmetic.timesComm q.stock p.stock]
  have last : Same (right (joined adj)) (right q) := by
    change (joined adj).node (joined adj).last * q.stock =
      q.node q.last * (p.stock*q.stock)
    rw [e.2, ←SignedOrderCore.slide]
  exact ⟨joined adj, AdjacentSplice.same_trans first pa, AdjacentSplice.same_trans last qc,
    raw_join adj (fun _ _ h => AdjacentSplice.stable h) P Q⟩

def tick (d : 0<D) : Value := ⟨1,D,d⟩
def weight (d : 0<D) (v : Int) : Value := ⟨v,D,d⟩

theorem cell {G : Value → Value → Prop} (d : 0<D) (fine : Int.ofNat n+1<D)
    (a : 0≤t) (b : t≤1) (g : Sat G ⟨t,D,d⟩ (atom v)) :
    window G (atom 0) (tick d) n (weight d v) := by
  let p : Native := ⟨D,d,1,Int.ofNat,fun i _ => weak (show Int.ofNat i<Int.ofNat i+1 from refl _)⟩
  let A : Table (Sat G) p :=
    ⟨1,positive 0,1,fun _ => t,fun _ => v,
      fun i hi => by rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)]; exact ⟨a,b⟩,
      fun i hi => by rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)]; exact refl 1,
      fun _ _ => g⟩
  refine ⟨p,?_,rfl,A,?_,?_⟩
  · change 0*1=0*D
    rw [zeroTimes,zeroTimes]
  · change (Int.ofNat n+1)*1<D
    rw [timesComm,Int.one_mul]
    exact fine
  have ext {u v : Value} (h : u.v=v.v) (d : u.d=v.d) : u=v := by
    cases u;cases v;dsimp only at h d;cases h;cases d;rfl
  apply ext
  · change 0+1*v=v
    rw [Int.one_mul,comm,Int.add_zero]
  change D*1=D
  rw [timesComm,Int.one_mul]

theorem retag {G : Value → Value → Prop} {k : Int} (d : 0<D) (fine : Int.ofNat n+1<D)
    (l : G (atom 0) (atom 0)) (r : G (tick d) (atom v)) (w : window G (tick d) (atom 1) n z) :
    ∃ x y, window G (atom 0) (atom 1) n x ∧ window G (atom 0) (atom 1) n y ∧
      (Sep k x y ↔ D≤k*v) := by
  have a : Sat G ⟨0,D,d⟩ (atom 0) := by
    refine ⟨_,_,l,?_,rfl⟩
    change 0*D=0*1
    rw [zeroTimes,zeroTimes]
  have b : Sat G ⟨1,D,d⟩ (atom v) := AdjacentSplice.includes r
  refine ⟨_,_,join (cell d fine (refl _) (weak (positive 0)) a) w,
    join (cell d fine (weak (positive 0)) (refl _) b) w,(shiftSep _ _ _ _).trans ?_⟩
  dsimp only [RelationalTail.Sep,weight]
  rw [zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,←slide k,timesComm (k*v)]
  exact ⟨fun h => unscale d h, fun h => scale d h⟩

theorem admissible (h : Agree (atPoint F x) (constant y)) (n : Nat) : graph F n x y := by
  obtain ⟨i,r⟩ := NamedContinuity.close_of_agree h (positive n)
  refine ⟨i,?_⟩
  intro z hz
  have t := r z y hz ⟨i,Nat.le_refl _,rfl⟩
  exact ⟨t.2,t.1⟩

#print axioms cell
#print axioms retag
#print axioms admissible

private theorem suffixRow (h : Valid F (atom 0) (atom 1)) (d : 0<D) (n : Nat) :
    ∃ z, window (graph F n) (tick d) (atom 1) n z := by
  apply ReadingLevels.every (F:=F)
  · intro x hx
    refine h x ⟨?_,hx.2⟩
    have w : 1*x.d≤x.v*D := hx.1
    rw [Int.one_mul,timesComm] at w
    have p := reflectPos d (tri x.pos w)
    change 0*x.d≤x.v*1
    rw [zeroTimes,timesComm,Int.one_mul]
    exact weak p
  change 1*1≤1*D
  rw [Int.one_mul,Int.one_mul]
  exact d

-- Ordinary mesh Cauchy forces reciprocal-endpoint integer readings
-- to satisfy a one-sided bound: for each k, eventually k*v < D at 1/D.
theorem necessary (h : Valid F (atom 0) (atom 1))
    (o : Agree (atPoint F (atom 0)) (constant (atom 0)))
    (c : Cauchy (rows F (atom 0) (atom 1))) (k : Int) (hk : 0<k) :
    ∃ n : Nat, ∀ D v : Int, ∀ d : 0<D, Int.ofNat n+1<D →
      Agree (atPoint F (tick d)) (constant (atom v)) → ¬D≤k*v := by
  obtain ⟨n,q⟩ := c k hk
  refine ⟨n,?_⟩
  intro D v d fine e bad
  obtain ⟨z,w⟩ := suffixRow h d n
  obtain ⟨x,y,a,b,t⟩ := retag (k:=k) d fine (admissible o n) (admissible e n) w
  exact q y x ⟨n,Nat.le_refl _,b⟩ ⟨n,Nat.le_refl _,a⟩ (t.mpr bad)

def Marks (F : Value → Family) :=
  Agree (atPoint F (atom 0)) (constant (atom 0)) ∧
    ∀ D : Int, ∀ d : 0<D, 1<D → Agree (atPoint F (tick d)) (constant (atom D))

theorem separate (h : Valid F (atom 0) (atom 1)) (m : Marks F) (n : Nat) :
    ∃ x y, rows F (atom 0) (atom 1) n x ∧ rows F (atom 0) (atom 1) n y ∧ Sep 1 x y := by
  let D := Int.ofNat n+1+1
  have d : 0<D := positive (n+1)
  have g : 1<D := orderJoin (show 1≤Int.ofNat n+1 from positive n) (refl 1)
  have fine : Int.ofNat n+1<D := refl _
  obtain ⟨z,w⟩ := suffixRow h d n
  obtain ⟨x,y,a,b,t⟩ := retag (k:=1) d fine (admissible m.1 n) (admissible (m.2 D d g) n) w
  exact ⟨x,y,a,b,t.mpr (by rw [Int.one_mul];exact refl _)⟩

theorem not_cauchy (h : Valid F (atom 0) (atom 1)) (m : Marks F) :
    ¬ Cauchy (rows F (atom 0) (atom 1)) := by
  intro c
  obtain ⟨n,q⟩ := c 1 (positive 0)
  obtain ⟨x,y,a,b,t⟩ := separate h m n
  exact q y x ⟨n,Nat.le_refl _,b⟩ ⟨n,Nat.le_refl _,a⟩ t

#print axioms necessary
#print axioms separate
#print axioms not_cauchy
end MeshSpike
