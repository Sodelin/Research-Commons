import Std
set_option maxRecDepth 4096
set_option maxHeartbeats 0

namespace GapTwelveWindingSix
abbrev Label := Option (Int × Int)
abbrev Arrow := Int × Int
def a : Nat := 12
def t : Int := 14
def d : Int := 13
def i : Label := some (0,1)
def b : Label := some (d,1)
def j : Label := some (0,Int.ofNat a)
def e : Label := some (t,1)
def f : Label := some (Int.ofNat a,1)
def l : Label := some (0,t)
def q : List Label := List.replicate (a-3) i
def v : List Label := q ++ [j,e,f,i,j] ++ List.replicate (a-5) none ++ [i,i,b,none]
def z : List Label := q ++ [l,f] ++ List.replicate (a-2) none ++ [b,none]
def w : List Label := q ++ [j,b] ++ List.replicate (a-2) none ++ [l,f] ++
  List.replicate (a-2) none ++ [e,none,i]
def rows : List Label := [b,i] ++ v ++ z ++ v ++ z ++ w ++ List.replicate (a-1) i
def labels : List (Int × Int) := rows.filterMap id
def allowed : List Int := [0,1,12,13,14]

def toArrows : Nat → List Label → List Arrow
  | _, [] => []
  | r+1, none :: xs => toArrows (r+2) xs
  | r+1, some (p,n) :: xs =>
      let u := Int.ofNat (r+1)
      (2*u, 2*(u+p)-1) :: (2*(u+n)-1, 2*u) :: toArrows (r+2) xs
  | 0, none :: xs => toArrows 1 xs
  | 0, some (p,n) :: xs => (0, 2*p-1) :: (2*n-1, 0) :: toArrows 1 xs
def arrows : List Arrow := toArrows 0 rows
def profile (k : Int) : Int :=
  Int.ofNat (labels.filter (fun p => p.1 == k)).length
    - Int.ofNat (labels.filter (fun p => p.2 == k)).length
def advance (u : Int) : Int :=
  ((arrows.find? (fun p => p.1 == u)).map Prod.snd).getD (-99999)
def tour : Nat → Int → List Int
  | 0, _ => []
  | n+1, u => u :: tour n (advance u)

theorem rowCount : labels.length = 86 := by decide
theorem span : rows.length = 145 := by decide
theorem width : arrows.length = 172 := by decide
theorem allLabelsAllowed :
  labels.all (fun p => allowed.contains p.1 && allowed.contains p.2) = true := by decide
theorem signedProfile : allowed.map profile = [72,-78,0,6,0] := by decide
theorem oneOut : (arrows.map Prod.fst).Nodup := by decide
theorem oneIn : (arrows.map Prod.snd).Nodup := by decide
theorem walkVisitsEveryVertex : (tour 172 0).Nodup ∧
    (tour 172 0).all (fun x => (arrows.map Prod.fst).contains x) = true ∧
    (tour 173 0).getLast? = some 0 := by decide

#print axioms signedProfile
#print axioms walkVisitsEveryVertex
end GapTwelveWindingSix
