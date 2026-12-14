import EdgeOverlay
set_option autoImplicit false
namespace EdgeOverlay
open GaussianCleared TriangleResidual DirectContourSums

def z (a h : G) (n i : Nat) := add (sc (2*n) a) (sc (2*i+1) h)

theorem two_guard {d : Int} {p : G} (g : Clear d p) : Clear (2*d) (twice p) := by
  have e : normSq (twice p)=4*normSq p := by
    simp only [normSq,twice,add,Int.mul_add,Int.add_mul];omega
  unfold Clear at *
  rw [e,show 2*d*(2*d)=4*(d*d) by
    rw [show (4:Int)=2*2 by rfl];simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]]
  exact Int.mul_le_mul_of_nonneg_left g (by decide)

def uniform {a h : G} (n : Nat) (hn : 0<n) (g : ∀ i, i<n → Clear n (z a h n i)) :
    Mesh a h where
  n := n
  d := 2*n
  H := 2
  x i := 2*i
  t i := 2*i+1
  hd := by omega
  start := rfl
  last := rfl
  tags i _ := by exact ⟨by omega,by omega,by omega⟩
  guard i hi := two_guard (g i hi)

theorem midCells {a h : G} (n : Nat) (hn : 0<n) (g : ∀ i, i<n → Clear n (z a h n i))
    {S : Int} {v : Nat → G} (p : ∀ i, i<n → pay S (z a h n i) (twice h) (v i)) :
    Cells (uniform n hn g) S v := by
  intro i hi
  change pay S (twice (z a h n i)) (step (2*((i+1:Nat):Int)-2*i) h) (v i)
  rw [show 2*((i+1:Nat):Int)-2*i=2 by omega]
  have e : step 2 h=twice (twice h) := by
    apply Prod.ext <;> simp only [step,twice,sc,add] <;> omega
  have t (x y : G) : mul x (twice y)=twice (mul x y) := by
    apply Prod.ext <;> simp only [mul,twice,add,Int.mul_add] <;> omega
  unfold pay
  rw [e,t,t (S,0),p i hi]

theorem midpoint {a h : G} (n : Nat) (hn : 0<n) (g : ∀ i, i<n → Clear n (z a h n i))
    {x : Mesh a h} {R S : Int} {u v : Nat → G} (hr : 0<R) (hs : 0<S)
    (c : Cells x R u) (p : ∀ i, i<n → pay S (z a h n i) (twice h) (v i)) (im : Bool) :
    let E := R*S*((x.H*n+x.d)*C h)
    let F := x.d*n*(S*total (fun i => part im (u i)) x.n - R*total (fun j => part im (v j)) n);
    -E≤F ∧ F≤E := by
  have m := midCells n hn g p
  have l := compare hs hr m c im
  have r := compare hr hs c m im
  dsimp only [uniform] at l r ⊢
  simp only [show (2:Int)=1+1 by rfl,Int.mul_add,Int.add_mul,Int.one_mul,Int.mul_one,
    Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at l r ⊢
  constructor <;> omega

theorem horizontal (a h k : G) (n i : Nat) : z a h n i=hz n a h k i 0 := by
  simp [z,hz,port,sc,add]
theorem vertical (a h k : G) (n i : Nat) : z a k n i=vz n a h k 0 i := by
  simp [z,vz,port,sc,add]
theorem diagonal (a h k : G) (n i : Nat) (hi : i<n) :
    z (add a h) (sub k h) n i=jz n a h k (n-i-1) i := by
  have e : 2*((n-i-1:Nat):Int)+1=2*n-(2*i+1) := by omega
  apply Prod.ext <;> simp only [z,jz,port,sc,add,sub,e,Int.mul_add,Int.mul_sub,Int.sub_mul] <;> omega

#print axioms midpoint
#print axioms diagonal
end EdgeOverlay
