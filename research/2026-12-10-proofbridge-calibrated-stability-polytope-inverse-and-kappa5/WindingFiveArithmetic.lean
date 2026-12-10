import Std

namespace ProofBridge.WindingFive

theorem pumpExcess (m j e : Int)
    (hm : m-1=2*j+e) (he0 : 0≤e) (he1 : e≤1) :
    3*j+2*e=(3*m-2)/2 := by omega

theorem pentawindingPump (j e : Int)
    (hm : 5-1=2*j+e) (he0 : 0≤e) (he1 : e≤1) :
    j=2 ∧ e=0 ∧ 3*j+2*e=6 := by omega

theorem residualExcess (k : Int)
    (h4 : 4≤k) (hn4 : k≠4) (hn5 : k≠5) : 6≤k := by omega

end ProofBridge.WindingFive
