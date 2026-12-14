import WindowSupply
import AffineGraph
set_option autoImplicit false
namespace AffineMidpoint
open CoordinateStocks ModulusZone RelationalTail AdjacentSplice WindowAddition
open PairArithmetic SignedOrderCore OverlayGeometry WindowSupply AffineGraph

private theorem two : (0:Int)<2 := positive 1

def mass (s t D A B : Int) := (B-A)*(s*(A+B)+2*(t*D))

private theorem sq (x y : Int) : (y-x)*(x+y) = y*y-x*x := by
  rw [distribute,subTimes,subTimes,subJoin,timesComm y x,comm (x*x),Int.sub_eq_add_neg,
    flipSum,shuffle, inverse,comm 0,Int.add_zero]
  rfl

private theorem expand (s t D A B : Int) :
    mass s t D A B = s*(B*B-A*A)+(B-A)*(2*(t*D)) := by
  rw [mass,distribute,switch _ s,sq]

private theorem append (s t D A B C : Int) :
    mass s t D A B + mass s t D B C = mass s t D A C := by
  rw [expand,expand,expand,shuffle,←distribute,close,←distributeLeft,close]

theorem midpoint (s t : Int) (p : Native) (z : Nat → Int)
    (h : ∀ i, i<p.last → 2*z i=p.node i+p.node (i+1)) :
    2*CoordinateStocks.score p (fun i => s*z i + t*p.stock) =
      mass s t p.stock (p.node 0) (p.node p.last) := by
  have aux (n : Nat) (hn : n≤p.last) :
      2*roll (fun i => (p.node (i+1)-p.node i)*(s*z i+t*p.stock)) n =
      mass s t p.stock (p.node 0) (p.node n) := by
    induction n with
    | zero => rw [roll,Int.mul_zero,mass,diag,zeroTimes]
    | succ n ih =>
      rw [roll,distribute,ih (Nat.le_of_lt hn),switch 2,distribute,switch 2 s,h n hn]
      exact append _ _ _ _ _ _
  exact aux _ (Nat.le_refl _)

def target (s t : Int) (a b : Value) : Value :=
  let D := a.d*b.d
  let pos := mulPos a.pos b.pos
  ⟨mass s t D (a.v*b.d) (b.v*a.d),2*(D*D),mulPos two (mulPos pos pos)⟩

private theorem squared (W D : Int) : (W*D)*(W*D)=(W*W)*(D*D) := by
  rw [slide, switch D W, ←slide W W]

private theorem rescale (s t W D A B : Int) :
    mass s t (W*D) (W*A) (W*B) = (W*W)*mass s t D A B := by
  rw [mass,←timesSub,←distribute W,switch s W,switch t W,switch 2 W,
    ←distribute W,slide W,switch (B-A) W,←slide W W,mass]

theorem normalize {s t D A B W r : Int}
    (h : 2*r=mass s t (W*D) (W*A) (W*B)) :
    r*(2*(D*D))=mass s t D A B*((W*D)*(W*D)) := by
  rw [←slide,timesComm r,h,rescale,squared,timesComm (W*W),slide]

#print axioms midpoint
#print axioms normalize

private theorem double (x : Int) : 2*x=x+x := by
  rw [show (2:Int)=(1+1:Int) from rfl,distributeLeft]
  have u : (1:Int)*x=x := by
    have e := next 0 x
    change 1*x=0*x+x at e
    rw [zeroTimes,comm 0,Int.add_zero] at e
    exact e
  rw [u]

private theorem step {U D : Int} {d : 0<D} {m : Nat} (i : Nat) :
    (lattice U D d m).node (i+1)=(lattice U D d m).node i+2 := by
  change 2*(U+(Int.ofNat i+1)) = 2*(U+Int.ofNat i)+2
  rw [←asc,distribute];rfl


private theorem grid (U D : Int) (d : 0<D) (m : Nat) :
    let p := lattice U D d m
    ∀ i, i<p.last →
      (p.node i≤tag p i ∧ tag p i≤p.node (i+1)) ∧
      p.node (i+1)-p.node i≤2 ∧ 2*tag p i = p.node i+p.node (i+1) := by
  intro p i hi
  have a : p.node i<tag p i := SignedOrderCore.refl _
  have b : tag p i<p.node (i+1) := by
    change p.node i+1+1≤p.node (i+1)
    rw [asc,step]
    exact SignedOrderCore.refl _
  refine ⟨⟨weak a, weak b⟩,?_,?_⟩
  · rw [step,comm _ (2:Int),Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
    exact SignedOrderCore.refl _
  · rw [tag,double,shuffle,step,asc]
    rfl

private theorem align (x y z K : Int) :
    2*(x*y*K)*z = x*(2*(z*y*K)) := by
  rw [slide x y K,switch 2 x,slide x,slide 2,timesComm (y*K) z,slide z]


theorem exact_every (s t : Int) {a b : Value} (ab : a.v*b.d≤b.v*a.d)
    (n : Nat) : ∃ z, window (graph s t) a b n z ∧ Same z (target s t a b) := by
  let k := Int.ofNat n+1
  let K := k+1
  have pk : 0<K := positive (n+1)
  let U := a.v*b.d*K
  let V := b.v*a.d*K
  let D := a.d*b.d*K
  have pd : 0<D := mulPos (mulPos a.pos b.pos) pk
  have fine : k*2<2*D := by
    have h := rightScale pk (show 1≤a.d*b.d from mulPos a.pos b.pos)
    rw [timesComm 1 K] at h
    have e : K*1=K := by
      change Int.ofNat (n+2)*Int.ofNat 1=Int.ofNat (n+2)
      exact congrArg Int.ofNat (Nat.mul_one _)
    rw [e] at h
    rw [timesComm k]
    exact ltScale two (show k<D from h)
  obtain ⟨m,len⟩ := Int.le.dest_sub (show U≤V from rightScale pk ab)
  let p := lattice U D pd m
  have geo := grid U D pd m
  have l : Same (left p) a := by
    change 2*(U+0)*a.d=a.v*(2*D)
    rw [Int.add_zero]
    dsimp only [U,D]
    exact align _ _ _ _
  have r : Same (right p) b := by
    have fin : U+Int.ofNat m=V := by
      change V-U=Int.ofNat m at len
      rw [←len,comm,Int.sub_eq_add_neg,asc,comm (-U),inverse,Int.add_zero]
    change 2*(U+Int.ofNat m)*b.d=b.v*(2*D)
    rw [fin]
    dsimp only [V,D]
    rw [timesComm a.d b.d]
    exact align _ _ _ _

  let T : ArbitraryTag.Table (Sat (graph s t)) p :=
    ⟨p.stock,p.stockPos,2,tag p,fun i => s*tag p i+t*p.stock,
      fun i hi => (geo i hi).1,fun i hi => (geo i hi).2.1,
      fun i _ => includes (show graph s t _ _ from rfl)⟩
  refine ⟨read T,⟨p,l,r,T,fine,rfl⟩,?_⟩
  have fin : U+Int.ofNat m=V := by
    change V-U=Int.ofNat m at len
    rw [←len,comm,Int.sub_eq_add_neg,asc,comm (-U),inverse,Int.add_zero]
  have e := midpoint s t p (tag p) (fun i hi => (geo i hi).2.2)
  change 2*CoordinateStocks.score p T.val = mass s t (2*D) (2*(U+0)) (2*(U+Int.ofNat m)) at e
  rw [Int.add_zero,fin] at e
  have unit (x : Int) : 2*(x*K)=2*K*x := by rw [timesComm x K,slide]
  dsimp only [D,U,V] at e
  rw [unit,unit,unit] at e
  change CoordinateStocks.score p T.val*(2*((a.d*b.d)*(a.d*b.d)))=
    mass s t (a.d*b.d) (a.v*b.d) (b.v*a.d)*((2*D)*(2*D))
  dsimp only [D]
  rw [unit]
  exact normalize e

#print axioms exact_every
end AffineMidpoint
