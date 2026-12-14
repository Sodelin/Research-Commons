import TriangleTags
set_option autoImplicit false
namespace TriangleResidual
open GaussianCleared

-- The j-th axis displacement is e*h+f*k. Both endpoint weights are legal.
theorem guardedTag {n : Nat} {a h k : G} (sep : ∀ m, protectedGrid m a h k)
    (s t e f l r : Int) (hl : 0<l) (low : -l≤r) (high : r≤l)
    (ls : 0≤s-e) (lt : 0≤t-f) (lb : s-e+(t-f)≤2*n)
    (us : 0≤s+e) (ut : 0≤t+f) (ub : s+e+(t+f)≤2*n) :
    Clear (n*l) (add (sc l (port n a h k s t)) (sc r (add (sc e h) (sc f k)))) := by
  have L := show 0≤l-r by omega
  have U := show 0≤l+r by omega
  have l1 := Int.mul_nonneg L ls
  have l2 := Int.mul_nonneg L lt
  have l3 := Int.mul_le_mul_of_nonneg_left lb L
  have u1 := Int.mul_nonneg U us
  have u2 := Int.mul_nonneg U ut
  have u3 := Int.mul_le_mul_of_nonneg_left ub U
  let m := (n*l : Int).toNat
  have em : (m:Int)=n*l := Int.toNat_of_nonneg (Int.mul_nonneg (Int.ofNat_nonneg n) (Int.le_of_lt hl))
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul] at l1 l2 l3 u1 u2 u3
  have g := sep m (l*s+r*e) (l*t+r*f) (by omega) (by omega)
    (by rw [em,Int.mul_comm (n:Int) l];rw [Int.mul_left_comm l 2] at l3 u3;omega)
  rw [em] at g
  have eq : add (sc l (port n a h k s t)) (sc r (add (sc e h) (sc f k))) =
      port m a h k (l*s+r*e) (l*t+r*f) := by
    apply Prod.ext <;> simp only [port,sc,add,em,Int.mul_add,Int.add_mul,Int.mul_assoc,
      Int.mul_left_comm,Int.mul_comm] <;> omega
  rwa [eq]

def sample (S : Int) (z h v : G) :=
  ∃ l t : Int, 0<l ∧ -l≤t ∧ t≤l ∧
    pay S (add (sc l z) (sc t h)) (sc l (twice h)) v

theorem liftTag {n : Nat} {a h k : G} (sep : ∀ m, protectedGrid m a h k)
    (s t e f : Int) (ls : 0≤s-e) (lt : 0≤t-f) (lb : s-e+(t-f)≤2*n)
    (us : 0≤s+e) (ut : 0≤t+f) (ub : s+e+(t+f)≤2*n)
    {S : Int} {u v : G} (hu : u=add (sc e h) (sc f k))
    (p : sample S (port n a h k s t) u v) :
    tagged n S (port n a h k s t) u v := by
  obtain ⟨l,r,hl,x,y,c⟩ := p
  exact ⟨l,r,hl,x,y,by rw [hu];exact guardedTag sep s t e f l r hl x y ls lt lb us ut ub,c⟩

theorem freeTags (n : Nat) (S : Int) (a h k : G) (H V J : Table) (hn : 0<n) (hs : 0<S)
    (sep : ∀ m, protectedGrid m a h k)
    (th : ∀ i, i<n → sample S (hz n a h k i 0) h (H i 0))
    (tv : ∀ i, i<n → sample S (vz n a h k 0 i) k (V 0 i))
    (tj : ∀ i, i<n → sample S (jz n a h k (n-i-1) i) (sub k h) (J (n-i-1) i))
    (im : Bool) :
    let E := S*(2*budget h k+(n:Int)*tariff h k);
    -E≤((n:Int)*n)*boundary n H V J im ∧ ((n:Int)*n)*boundary n H V J im≤E := by
  refine replace n S a h k H V J hn hs (sep n) ?_ ?_ ?_ im
  · intro i hi
    exact liftTag (n:=n) sep (2*i+1) (2*((0:Nat):Int)) 1 0 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by simp [sc,add]) (th i hi)
  · intro i hi
    exact liftTag (n:=n) sep (2*((0:Nat):Int)) (2*i+1) 0 1 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by simp [sc,add]) (tv i hi)
  · intro i hi
    exact liftTag (n:=n) sep (2*((n-i-1:Nat):Int)+1) (2*i+1) (-1) 1
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by apply Prod.ext <;> simp [sub,sc,add] <;> omega) (tj i hi)

#print axioms guardedTag
#print axioms freeTags
end TriangleResidual
