import Bob.Core
import Lean

namespace Bob.Shifts

def delta (h : Int) (f : Int → Int) (x : Int) : Int := f (x + h) - f x
def mixed (hs : List Int) (f : Int → Int) : Int → Int := Bob.foldOps delta hs f

theorem mixed_eq_foldOps (hs : List Int) (f : Int → Int) :
    mixed hs f = Bob.foldOps delta hs f := rfl

theorem delta_comm (h k : Int) (f : Int → Int) :
    delta h (delta k f) = delta k (delta h f) := by
  funext x
  simp only [delta]
  have he : x + h + k = x + k + h := by omega
  rw [he]
  omega

theorem mixed_zero_of_period (hs : List Int) (f : Int → Int)
    (h : Int) (hm : h ∈ hs) (hp : ∀ x, f (x + h) = f x) :
    mixed hs f = (fun _ => 0) := by
  have hz : ∀ j, delta j (fun _ => 0) = (fun _ => 0) := by intro j; rfl
  have hx : delta h f = (fun _ => 0) := by
    funext x
    simp [delta, hp]
  exact Bob.foldOps_zero_member delta (fun _ => 0) hz h (delta_comm h) hs f hm hx

end Bob.Shifts
