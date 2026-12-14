import WindowAddition
set_option autoImplicit false
namespace WindowSupply
open CoordinateStocks ModulusZone RelationalTail AdjacentSplice WindowAddition
open PairArithmetic SignedOrderCore

private theorem cast_le {i j : Nat} (h : i≤j) : Int.ofNat i≤Int.ofNat j := by
  have p : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  change Int.NonNeg (Int.ofNat j-Int.ofNat i)
  rw [←p,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _

private theorem two : (0:Int)<2 := positive 1

def lattice (U D : Int) (d : 0<D) (m : Nat) : Native :=
  ⟨2*D,mulPos two d,m,fun i => 2*(U+Int.ofNat i),
    fun i _ => scale two (orderJoin (SignedOrderCore.refl _) (cast_le (Nat.le_succ i)))⟩

def tag (p : Native) (i : Nat) := p.node i+1

private theorem step {U D : Int} {d : 0<D} {m : Nat} (i : Nat) :
    (lattice U D d m).node (i+1)=(lattice U D d m).node i+2 := by
  change 2*(U+(Int.ofNat i+1)) = 2*(U+Int.ofNat i)+2
  rw [←asc,distribute];rfl

private theorem geometry (U D : Int) (d : 0<D) (m : Nat) :
    let p := lattice U D d m
    ∀ i, i<p.last →
      (p.node i≤tag p i ∧ tag p i≤p.node (i+1)) ∧
      p.node (i+1)-p.node i≤2 ∧
      p.node 0<tag p i ∧ tag p i<p.node p.last := by
  let p := lattice U D d m
  have mono (i j : Nat) (h : i≤j) : p.node i≤p.node j :=
    scale two (orderJoin (SignedOrderCore.refl _) (cast_le h))
  intro p' i hi
  have a : p.node i<tag p i := SignedOrderCore.refl _
  have b : tag p i<p.node (i+1) := by
    change p.node i+1+1≤p.node (i+1)
    rw [asc,step]
    exact SignedOrderCore.refl _
  refine ⟨⟨weak a, weak b⟩,?_,weakStrict (mono _ _ (Nat.zero_le i)) a,
    tri b (mono _ _ hi)⟩
  change p.node (i+1)-p.node i≤2
  rw [step,comm _ (2:Int),Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact SignedOrderCore.refl _

private theorem readable {G : Value → Value → Prop} (p : Native) (k : Int)
    (fine : k*2<p.stock)
    (h : ∀ i, i<p.last →
      (p.node i≤tag p i ∧ tag p i≤p.node (i+1)) ∧
      p.node (i+1)-p.node i≤2 ∧
      p.node 0<tag p i ∧ tag p i<p.node p.last)
    (val : ∀ i, i<p.last → ∃ v, Sat G (TableSupply.tagPoint p (tag p) i) v) :
    ∃ z, Output (Sat G) p k z := by
  have mesh := fun i hi => (h i hi).2.1
  have respect (x y z : Value) (a : Sat G x y) (e : y.v*z.d=z.v*y.d) : Sat G x z :=
    stable ⟨x,y,a,rfl,e⟩
  obtain ⟨A⟩ := TableSupply.exists_table p (tag p) 2 (fun i hi => (h i hi).1) mesh val respect
  let B : ArbitraryTag.Table (Sat G) p := ⟨A.S,A.pos,2,A.tag,A.val,A.inside,mesh,A.valid⟩
  exact ⟨_,B,fine,rfl⟩


variable {a b : Value} {G : Value → Value → Prop}

private theorem align (x y z K : Int) :
    2*(x*y*K)*z = x*(2*(z*y*K)) := by
  rw [slide x y K,switch 2 x,slide x,slide 2,timesComm (y*K) z,slide z]

theorem every (ab : a.v*b.d≤b.v*a.d)
    (s : ∀ x : Value, a.v*x.d<x.v*a.d → x.v*b.d<b.v*x.d → ∃ y, Sat G x y)
    (n : Nat) : ∃ z, window G a b n z := by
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
  have geo := geometry U D pd m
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
  have valid (i : Nat) (hi : i<p.last) : ∃ v, Sat G (TableSupply.tagPoint p (tag p) i) v := by
    apply s
    · change a.v*p.stock<tag p i*a.d
      change p.node 0*a.d=a.v*p.stock at l
      rw [←l,timesComm _ a.d,timesComm _ a.d]
      exact ltScale a.pos (geo i hi).2.2.1
    · change tag p i*b.d<b.v*p.stock
      change p.node p.last*b.d=b.v*p.stock at r
      rw [←r,timesComm _ b.d,timesComm _ b.d]
      exact ltScale b.pos (geo i hi).2.2.2
  obtain ⟨z,h⟩ := readable p k fine geo valid
  exact ⟨z,p,l,r,h⟩

theorem raw (ab : a.v*b.d≤b.v*a.d)
    (s : ∀ x : Value, a.v*x.d<x.v*a.d → x.v*b.d<b.v*x.d → ∃ y, G x y)
    (n : Nat) : ∃ z, window G a b n z := by
  refine every ab ?_ n
  intro x l r
  obtain ⟨y,g⟩ := s x l r
  exact ⟨y,includes g⟩

#print axioms geometry
#print axioms every
#print axioms raw
end WindowSupply
