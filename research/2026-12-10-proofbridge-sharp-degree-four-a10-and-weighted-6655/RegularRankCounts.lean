import Std

namespace ProofBridge.RegularRank

def interiorRank (n d : Int) : Int := min (2*n-1) (4*d-3)

theorem evenBelow (q d : Int) (hd : d ≤ q) :
    interiorRank (2*q) d = 4*d-3 := by
  unfold interiorRank
  omega

theorem oddBelow (q d : Int) (hd : d ≤ q) :
    interiorRank (2*q+1) d = 4*d-3 := by
  unfold interiorRank
  omega

theorem evenSharp (q : Int) :
    interiorRank (2*q) (q+1) = 2*(2*q)-1 := by
  unfold interiorRank
  omega

theorem oddSharp (q : Int) :
    interiorRank (2*q+1) (q+1) = 2*(2*q+1)-1 := by
  unfold interiorRank
  omega

theorem evenTwoRowsInsufficient (q d : Int) (hd : d ≤ q) :
    interiorRank (2*q) d + 2 < 2*(2*q) := by
  rw [evenBelow q d hd]
  omega

theorem oddTwoRowsInsufficient (q d : Int) (hd : d ≤ q) :
    interiorRank (2*q+1) d + 2 < 2*(2*q+1) := by
  rw [oddBelow q d hd]
  omega

end ProofBridge.RegularRank
