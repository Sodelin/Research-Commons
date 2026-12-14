import PellLinear
set_option autoImplicit false
namespace PellSquare
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Lower Upper Sep Late lower_cutoff)
open SignedOrderCore PairArithmetic
open PellAudit (Pell defect)
open MovingWindow (atom)
open RealLinear (product mul center)
open NamedGraph (constant Agree)
variable {X Y : Family} {x y : Value} {k : Int}

theorem pos : Lower Pell (atom 0) := by
  refine ⟨1,positive 0,0,?_⟩
  rintro x ⟨i,_,p⟩
  dsimp only [RelationalTail.Sep,atom]
  rw [Int.one_mul,Int.one_mul,timesComm x.v 1,Int.one_mul,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero]
  exact p.2.1

private theorem fixed : Supply (constant (atom 2)) :=
  fun n => ⟨_,n,Nat.le_refl _,rfl⟩

private theorem stable : Cauchy (constant (atom 2)) := by
  intro k hk
  refine ⟨0,?_⟩
  rintro y z ⟨_,_,a⟩ ⟨_,_,b⟩ h
  change y=atom 2 at a
  change z=atom 2 at b
  subst y z
  exact noLt (refl _) (RelationalTail.pos hk h)

private theorem cert (h : 0<k) (d : k<x.d) (p : defect x=1) :
    ¬Sep k (mul x x) (atom 2) ∧ ¬Sep k (atom 2) (mul x x) := by
  unfold defect at p
  have g := (gap _ _).mpr (show 0<x.v*x.v-2*(x.d*x.d) from p.symm ▸ positive 0)
  have t := rightScale x.pos (show 1≤x.d from x.pos)
  rw [Int.one_mul] at t
  constructor
  · intro z
    have f := RelationalTail.pos h z
    dsimp only [mul,atom] at f
    rw [timesComm _ 1,Int.one_mul] at f
    exact noLt (weak g) f
  intro z
  dsimp only [RelationalTail.Sep,mul,atom] at z
  rw [Int.one_mul,timesComm _ 1,Int.one_mul,p,timesComm k 1,Int.one_mul] at z
  exact noLt (tri t z) d

theorem square : Agree (product Pell Pell) (constant (atom 2)) := by
  have s := PellAudit.supply
  have c := PellAudit.input_cauchy
  have a := RealLinear.supply (center _ _) s s
  have b := RealLinear.compare (center _ _) (center _ _) s c s c ⟨c,c⟩
  apply (RelationalTail.same_iff a fixed b stable).mpr
  apply (JoinAudit.close_iff a fixed b stable).mp
  intro n k hk
  obtain ⟨m,rfl⟩ := oneRep hk
  obtain ⟨x,p,e⟩ := (PellAudit.both ((m+1)+n)).2
  have u : Late Pell n x := ⟨_,Nat.le_add_left _ _,p⟩
  have d : Int.ofNat (m+1)≤Int.ofNat (m+1+n) := by
    have t := orderJoin (refl (Int.ofNat (m+1))) (show (0:Int)≤Int.ofNat n from Int.NonNeg.mk n)
    rw [Int.add_zero] at t
    exact t
  exact ⟨_,_,(center Pell Pell).pack _ _ _ u u,⟨n,Nat.le_refl _,rfl⟩,cert hk (weakStrict d p.1) e⟩

#print axioms pos
#print axioms square

private theorem norm (a b : Int) : (a-b)*(a+b)=a*a-b*b := by
  rw [subTimes,distribute,distribute,timesComm b a,Int.sub_eq_add_neg,flipSum,←asc,asc _ (a*b),inverse,Int.add_zero]
  rfl

theorem amplify (hk : 0<k) (h : Sep k x y) (p : x.d*y.d ≤ y.v*x.d+x.v*y.d) :
    Sep k (mul x x) (mul y y) := by
  have hp := (gap _ _).mp (RelationalTail.pos hk h)
  have u := tri (rightScale (mulPos x.pos y.pos) h) (scale (mulPos hk hp) p)
  rw [slide k,norm] at u
  dsimp only [RelationalTail.Sep,mul]
  simp only [slide,timesComm,switch] at u ⊢
  exact u

theorem unique (p : Lower X (atom 0)) (e : Agree (product X X) (constant (atom 2))) :
    Agree X Pell := by
  obtain ⟨m,hm,r,j⟩ := p
  have a := NamedGraph.trans fixed e (show Agree (constant (atom 2)) (product Pell Pell) from
    ⟨square.2,square.1⟩)
  have ij {x y : Value} {n : Nat} (hx : Late X (r+n) x) (hy : Late Pell (r+n) y) :
      x.d*y.d≤y.v*x.d+x.v*y.d := by
    have t := RelationalTail.pos hm (j x (lower_cutoff (Nat.le_add_right _ _) hx))
    dsimp only [atom] at t
    rw [zeroTimes,timesComm x.v 1,Int.one_mul] at t
    obtain ⟨_,_,q⟩ := hy
    have w := orderJoin (rightScale x.pos q.2.1) (weak (mulPos t y.pos))
    rw [Int.add_zero,timesComm y.d x.d] at w
    exact w
  constructor
  · intro k hk
    obtain ⟨n,f⟩ := a.1 k hk
    refine ⟨r+n,?_⟩
    intro x y hx hy h
    have i := lower_cutoff (Nat.le_add_left _ _) hx
    have l := lower_cutoff (Nat.le_add_left _ _) hy
    exact f _ _ ((center X X).pack _ _ _ i i) ((center Pell Pell).pack _ _ _ l l)
      (amplify hk h (by rw [timesComm y.d x.d,comm]; exact ij hx hy))
  intro k hk
  obtain ⟨n,f⟩ := a.2 k hk
  refine ⟨r+n,?_⟩
  intro y x hy hx h
  have i := lower_cutoff (Nat.le_add_left _ _) hx
  have l := lower_cutoff (Nat.le_add_left _ _) hy
  exact f _ _ ((center Pell Pell).pack _ _ _ l l) ((center X X).pack _ _ _ i i)
    (amplify hk h (ij hx hy))

#print axioms amplify
#print axioms unique

private theorem swap (X Y : Family) : RealLinear.Reads Y X (product X Y) := by
  have sym (p q : Value) : mul p q=mul q p := by
    have ext {u v : Value} (h : u.v=v.v) (d : u.d=v.d) : u=v := by
      cases u;cases v;dsimp only at h d;cases h;cases d;rfl
    exact ext (timesComm p.v q.v) (timesComm p.d q.d)
  constructor
  · intro n z h
    obtain ⟨x,y,u,v,d⟩ := (center X Y).unpack _ _ h
    rw [sym] at d
    exact ⟨_,_,v,u,d⟩
  intro n y x u v
  rw [sym]
  exact (center X Y).pack _ _ _ v u

theorem square_congr (s : Supply X) (t : Supply Y) (e : Agree X Y) :
    Agree (product X X) (product Y Y) := by
  have f : Agree Y X := ⟨e.2,e.1⟩
  have c := (NamedGraph.trans t e f).1
  have d := (NamedGraph.trans s f e).1
  apply NamedGraph.trans (RealLinear.supply (center X Y) s t)
  · exact ⟨RealLinear.compare (center X X) (swap X Y) t d s c e,
      RealLinear.compare (swap X Y) (center X X) s c s c f⟩
  exact ⟨RealLinear.compare (center X Y) (center Y Y) t d t d e,
    RealLinear.compare (center Y Y) (center X Y) s c t d f⟩

theorem criterion (s : Supply X) :
    Agree X Pell ↔ Lower X (atom 0) ∧ Agree (product X X) (constant (atom 2)) := by
  constructor
  · intro e
    have t := PellAudit.supply
    exact ⟨RelationalTail.lower_transfer t e.2 pos,
      NamedGraph.trans (RealLinear.supply (center Pell Pell) t t) (square_congr s t e) square⟩
  exact fun h => unique h.1 h.2

def integral := ReadingLevels.rows (RealLinear.density Pell) (atom 0) (atom 1)

theorem integral_root (bar : GaugeBar.Bar (atom 0) (atom 1)) :
    Lower integral (atom 0) ∧ Agree (product integral integral) (constant (atom 2)) := by
  obtain ⟨h,q,d⟩ := PellLinear.fixture (atom 0) (atom 1)
  obtain ⟨s,c,_⟩ := LevelPoint.reverse (show CutAudit.lt (atom 0) (atom 1) from positive 0) bar d q h
  exact (criterion s).mp ((RelationalTail.same_iff s PellAudit.supply c PellAudit.input_cauchy).mpr
    (fun p => (PellLinear.unit bar p).1))

#print axioms square_congr
#print axioms criterion
#print axioms integral_root
end PellSquare
