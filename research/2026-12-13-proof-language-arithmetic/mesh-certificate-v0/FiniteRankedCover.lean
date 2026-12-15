import FiniteUniformCover
set_option autoImplicit false
namespace FiniteUniformCover
open ModulusZone (Value)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open GaugeConnectivity (Ball)

private theorem promote {i k : Int} {x y : Value} (p : 0<i) (h : i≤k)
    (e : RelationalTail.Sep i x y) : RelationalTail.Sep k x y :=
  tri e (rightScale ((gap _ _).mp (RelationalTail.pos p e)) h)

private theorem bound {n k : Nat} (e : n ≤ k) : Int.ofNat n+1 ≤ Int.ofNat k+1 := by
  apply orderJoin _ (refl _)
  change Int.NonNeg (Int.ofNat k - Int.ofNat n)
  have eq : Int.ofNat k - Int.ofNat n = Int.ofNat (k-n) := by
    calc
      _ = Int.ofNat (n+(k-n)) - Int.ofNat n :=
        congrArg (fun z : Nat => Int.ofNat z - Int.ofNat n) (PairArithmetic.cut e).symm
      _ = _ := by
        change (Int.ofNat n + Int.ofNat (k-n)) - Int.ofNat n = Int.ofNat (k-n)
        rw [Int.sub_eq_add_neg,comm (Int.ofNat n),asc,inverse,Int.add_zero]
  rw [eq]
  exact .mk _

theorem ranked_cover {a b : Value} (ab : le a b) (m n : Nat) :
    GaugeBalls.Finite a b (fun _ j => j=m) n := by
  obtain ⟨N,t,w,h⟩ := uniform_cover ab (n+m)
  refine ⟨N,t,fun _ => m,?_⟩
  intro x ax xb
  obtain ⟨i,hi,l,r,_,e⟩ := h x ax xb
  have z {u v : Value} (bad : ¬RelationalTail.Sep (Int.ofNat (n+m)+1) u v) :
      GaugeFront.closeAt n m u v := by
    exact ⟨fun q => bad (promote (positive n) (bound (Nat.le_add_right _ _)) q),
      fun q => bad (promote (positive m) (bound (Nat.le_add_left _ _)) q)⟩
  have np {u v : Value} (b' : GaugeFront.closeAt (n+m) (w i) u v) :
      GaugeFront.closeAt n m u v := z b'.1
  exact ⟨i,hi,l,r,rfl,np e.1,np e.2⟩

#print axioms ranked_cover
end FiniteUniformCover
