import FixedCount
set_option autoImplicit false
namespace RationalProgram.Fixed
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open WindowSlope (le)
open MovingWindow (Near atom)
open PoleFixture (In Box)
open RelationalTail (Sep)
open AdjacentSplice (Same)
open EndpointMotion (add)
open RealLinear (mul)
variable {a b x y z w : Value} {n m k : Int}

open CutHost (Point)
open ClosureTag (Inside Adheres)
open OrdinaryTag (ordinary)
open RealWindow (readings Span)
open RelationalTail (Supply Lower Upper)
open CutShape (IsCut)
open CutAudit (lt)
open RationalDensity (Graph Uniform Dense)
variable {s : Tree} {f : Form} {G : Graph} {T V X Y Z : Point} {p q t : Value}


open AdjacentSplice (delta)
open WindowSlope (area)
open OrdinaryTag (Sum)
open GaugeBalls (low high)
variable {H : Graph} {i j : Int} {v u : Value}

open MixedMesh (stage)
open FreeSeam (Block)
variable {l r : Value}

variable {u' : Value}
-- No programming or selection principle: any admitted positive core, zero if it vanishes.
def Admits (a b : Value) (f : Form) (k : Int) (x y v : Value) :=
  (le a x → lt x y → le y b → Sum (graph f) (resolution a b f k) x y v) ∧
  (¬lt x y → v=atom 0)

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
  

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)


private theorem plus (e : Near (2*k) x y) (f : Near (2*k) z w) :
    Near k (add x z) (add y w) := by
  have step {a b c d : Value} (s : ¬Sep (2*k) a b) (t : ¬Sep (2*k) c d) :
      ¬Sep k (add a c) (add b d) := by
    intro bad
    rcases RelationalTail.split bad (add b c) with g|g
    · exact s ((shiftSep _ _ _ _).mp g)
    rw [sym b c,sym b d] at g
    exact t ((shiftSep _ _ _ _).mp g)
  exact ⟨step e.1 f.1,step e.2 f.2⟩


private theorem zero (l : Value) : add (atom 0) l=l := by
  have ex {r s : Value} (i : r.v=s.v) (j : r.d=s.d) : r=s := by
    cases r;cases s;dsimp only at i j;cases i;cases j;rfl
  apply ex <;> dsimp only [atom,add,AdjacentSplice.plus]
  · rw [zeroTimes,comm,Int.add_zero,timesComm _ 1,Int.one_mul]
  exact Int.one_mul _


private theorem two_le (hk : 0<k) : k≤2*k := by
  have e := rightScale hk (show (1:Int)≤2 from by decide)
  rw [Int.one_mul] at e
  exact e

private theorem carry (e : Near k x y) (a : le y z) (b : le z y) : Near k x z :=
  let q : Same y z := anti a b
  ⟨fun r => e.1 (GaugeReplay.carrySep rfl q.symm r),fun r => e.2 (GaugeReplay.carrySep q.symm rfl r)⟩


theorem trim (ab : lt a b) (h : Safe a b f) (hk : 0<k) (g : Samples G a b f)
    (fi : resolution a b f (2*(2*k)) ≤ i)
    (ap : le a p) (qb : le q b) (px : le p x) (yq : le y q)
    (l : ¬Sep (2*(2*k)*bound a b f) p x) (u : ¬Sep (2*(2*k)*bound a b f) y q)
    (r : Block G a b i p q v) (ad : Admits a b f (2*(2*k)) x y u') : Near k u' v := by
  have h2 := mulPos (positive 1) hk
  have h4 := mulPos (positive 1) h2
  have hi := tri (resolves ab h h4) fi
  by_cases w : x.v*y.d < y.v*x.d
  · obtain ⟨c,d,s,t,e,j⟩ := FreeSeam.divide hi r px (trans (weak w) yq)
    obtain ⟨m,n,bm,bn,z,w'⟩ := FreeSeam.divide hi t (weak w) yq
    have c1 := capped g h h4 s l
    have c2 := capped g h h4 bn u
    have a₀ := trans ap px
    have b₀ := trans yq qb
    have acc := resolves ab h h4
    have z₀ := OrdinaryTag.embed acc (ad.1 a₀ w b₀) a₀ b₀
    have m' : Near (2*(2*k)) u' m := ⟨core_sum ab h h4 g (full a b f) fi (refl _) a₀ b₀ bm z₀,
      core_sum ab h h4 (full a b f) g (refl _) fi a₀ b₀ z₀ bm⟩
    have r' := plus m' c2
    rw [sym _ (atom 0),zero] at r'
    have z' := plus (clip h2 (two_le h2) c1) (carry r' z w')
    rw [zero] at z'
    exact carry z' e j
  rw [ad.2 w]
  apply clip hk (two_le hk)
  apply capped g h h2 r
  intro bad
  have v := RelationalTail.split bad x
  rw [←slide (2:Int)] at v
  exact v.elim l (fun j => u (CutMesh.left (mulPos h4 (bounded h).1) (order w) j))


private theorem stageLe {i j : Nat} (h : i≤j) : stage i ≤ stage j := by
  have r : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  have g : Int.ofNat i ≤ Int.ofNat j := by
    change Int.NonNeg (Int.ofNat j-Int.ofNat i)
    rw [←r,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
    exact Int.NonNeg.mk _
  exact orderJoin g (refl _)



open RelationalTail (Late lower_cutoff)

private theorem dbl (hk : 0<k) : 0<2*k := mulPos (positive 1) hk

private theorem eventually_in (d : Snap X k l r) :
    ∃ n, ∀ v, Late (RealGrid.guess X) n v → le l v ∧ le v r := by
  obtain ⟨i,p⟩ := RealGrid.left d.1
  obtain ⟨j,q⟩ := RealGrid.right d.2.1
  exact ⟨i+j,fun v h => ⟨weak (p v (lower_cutoff (Nat.le_add_right _ _) h)),
    weak (q v (lower_cutoff (Nat.le_add_left _ _) h))⟩⟩

theorem all_readings (ab : lt a b) (h : Safe a b f) (hk : 0<k) (g : Samples G a b f)
    (e : Span a b X Y)
    (c : Snap X (accuracy a b f k) l x) (d : Snap Y (accuracy a b f k) y r) (ad : Admits a b f (reserve k) x y u')
    (t : Late (readings G a b X Y) (depth a b f k) v) :
    Near (2*k) u' v := by
  obtain ⟨j,hj,S,s,n,w⟩ := t
  have h4 := dbl (dbl hk)
  have ht := exact_precision h hk
  have hm := resolves ab h (k:=reserve k) (dbl (dbl h4))
  let D := resolution a b f (reserve k) + 2*(2*k)
  obtain ⟨p,i,u⟩ := both hm h4
  have big : D ≤ stage j := by
    apply tri _ (stageLe hj)
    change D≤Int.ofNat D.toNat + 1
    rw [recast (n:=D) p]
    exact weak (show D<D+1 from refl _)
  obtain ⟨m,z⟩ := RealGrid.synchronize s (positive j) n
  obtain ⟨i₁,m₁⟩ := eventually_in c
  obtain ⟨i₂,m₂⟩ := eventually_in d
  obtain ⟨p,q,_,_,ap,_,qb,px,qy,_,_⟩ := RealWindow.edges g.1 e (m+(i₁+i₂))
  obtain ⟨w',sw,block⟩ := z p q (lower_cutoff (Nat.le_add_right _ _) px)
    (lower_cutoff (Nat.le_add_right _ _) qy)
  obtain ⟨lp,pX⟩ := m₁ p (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) px)
  obtain ⟨Yq,qr⟩ := m₂ q (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)) qy)
  have a1 := trim (x:=x) (y:=y) ab h h4 g (tri i big) ap qb pX Yq
    (fun bad => c.2.2 (CutMesh.left ht lp bad)) (fun bad => d.2.2 (CutMesh.right ht qr bad)) block ad
  have a2 := clip h4 (tri u big) (w w' sw)
  exact ⟨fun bad => (RelationalTail.split bad w').elim a1.1 a2.2,
    fun bad => (RelationalTail.split bad w').elim a2.1 a1.2⟩

theorem represented (ab : lt a b) (h : Safe a b f) (hk : 0<k) (g : Samples G a b f)
    (e : Span a b X Y)
    (c : Snap X (accuracy a b f k) l x) (d : Snap Y (accuracy a b f k) y r) (ad : Admits a b f (reserve k) x y u') :
    Bracket k hk u' (readings G a b X Y) := by
  have close := fun v => all_readings (v:=v) ab h hk g e c d ad
  obtain ⟨lo,hi⟩ := sides u' hk
  exact ⟨⟨_,dbl hk,depth a b f k,fun u z =>
      (RelationalTail.split lo u).resolve_right (close u z).2⟩,
    ⟨_,dbl hk,depth a b f k,fun u z =>
      (RelationalTail.split hi u).resolve_left (close u z).1⟩⟩


#print axioms trim
#print axioms all_readings
#print axioms represented
end RationalProgram.Fixed
