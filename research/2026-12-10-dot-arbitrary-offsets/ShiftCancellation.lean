import Lean
namespace ProofBridge.Differences
def delta (h : Int) (f : Int → Int) (x : Int) : Int := f (x+h)-f x

def Dgree : Nat → (Int → Int) → Prop
  | 0, f => ∀ h x, delta h f x = 0
  | n+1, f => ∀ h, Dgree n (delta h f)

theorem degreeConst (n : Nat) (c : Int) : Dgree n (fun _ => c) := by
  induction n generalizing c with
  | zero => intro h x; simp [delta]
  | succ n ih =>
    intro h
    have hz : delta h (fun _ => c) = (fun _ => 0) := by
      funext x
      simp [delta]
    rw [hz]
    exact ih 0

theorem degreeWeaken (n : Nat) (f : Int → Int) (hf : Dgree n f) : Dgree (n+1) f := by
  induction n generalizing f with
  | zero =>
    intro h
    have hz : delta h f = (fun _ => 0) := funext (fun x => hf h x)
    rw [hz]
    exact degreeConst 0 0
  | succ n ih =>
    intro h
    exact ih (delta h f) (hf h)

theorem deltaAdd (h : Int) (f g : Int → Int) :
    delta h (fun x => f x + g x) = (fun x => delta h f x + delta h g x) := by
  funext x
  simp only [delta]
  omega

theorem deltaScale (h c : Int) (f : Int → Int) :
    delta h (fun x => c*f x) = (fun x => c*delta h f x) := by
  funext x
  simp only [delta, Int.mul_sub]

theorem deltaShift (h b : Int) (f : Int → Int) :
    delta h (fun x => f (x+b)) = (fun x => delta h f (x+b)) := by
  funext x
  have hx : x+h+b = x+b+h := by omega
  simp only [delta, hx]

theorem degreeAdd (n : Nat) (f g : Int → Int) (hf : Dgree n f) (hg : Dgree n g) :
    Dgree n (fun x => f x+g x) := by
  induction n generalizing f g with
  | zero =>
    intro h x
    rw [deltaAdd]
    simp only [hf h x, hg h x, Int.add_zero]
  | succ n ih =>
    intro h
    rw [deltaAdd]
    exact ih _ _ (hf h) (hg h)

theorem degreeScale (n : Nat) (c : Int) (f : Int → Int) (hf : Dgree n f) :
    Dgree n (fun x => c*f x) := by
  induction n generalizing f with
  | zero =>
    intro h x
    rw [deltaScale]
    simp only [hf h x, Int.mul_zero]
  | succ n ih =>
    intro h
    rw [deltaScale]
    exact ih _ (hf h)

theorem degreeShift (n : Nat) (b : Int) (f : Int → Int) (hf : Dgree n f) :
    Dgree n (fun x => f (x+b)) := by
  induction n generalizing f with
  | zero =>
    intro h x
    rw [deltaShift]
    exact hf h (x+b)
  | succ n ih =>
    intro h
    rw [deltaShift]
    exact ih _ (hf h)

theorem deltaMulX (h : Int) (f : Int → Int) :
    delta h (fun x => x*f x) = (fun x => x*delta h f x + h*f (x+h)) := by
  funext x
  simp only [delta, Int.add_mul, Int.mul_sub]
  omega

theorem degreeMulX (n : Nat) (f : Int → Int) (hf : Dgree n f) :
    Dgree (n+1) (fun x => x*f x) := by
  induction n generalizing f with
  | zero =>
    intro h
    rw [deltaMulX]
    have hz : (fun x => x*delta h f x + h*f (x+h)) = (fun x => h*f (x+h)) := by
      funext x
      simp only [hf h x, Int.mul_zero, Int.zero_add]
    rw [hz]
    exact degreeScale 0 h _ (degreeShift 0 h f hf)
  | succ n ih =>
    intro h
    rw [deltaMulX]
    exact degreeAdd (n+1) _ _
      (ih (delta h f) (hf h))
      (degreeScale (n+1) h _ (degreeShift (n+1) h f hf))

def fromCoeffs : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c+x*fromCoeffs cs x

theorem coeffDegree (c : Int) (cs : List Int) :
    Dgree cs.length (fromCoeffs (c :: cs)) := by
  induction cs generalizing c with
  | nil =>
    simpa [fromCoeffs] using degreeConst 0 c
  | cons a rest ih =>
    exact degreeAdd (rest.length+1) _ _
      (degreeConst (rest.length+1) c) (degreeMulX rest.length _ (ih a))

def mixedDelta : List Int → (Int → Int) → Int → Int
  | [], f => f
  | h :: hs, f => mixedDelta hs (delta h f)

theorem degreeCancellation (n : Nat) (f : Int → Int) (hf : Dgree n f)
    (hs : List Int) (hlen : hs.length = n+1) : mixedDelta hs f = (fun _ => 0) := by
  induction n generalizing f hs with
  | zero =>
    cases hs with
    | nil => simp at hlen
    | cons h rest =>
      have hr : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hlen; omega)
      subst rest
      exact funext (fun x => hf h x)
  | succ n ih =>
    cases hs with
    | nil => simp at hlen
    | cons h rest =>
      exact ih (delta h f) (hf h) rest (by simp only [List.length_cons] at hlen; omega)

theorem arbitraryShiftPolynomialCancellation (c : Int) (cs hs : List Int)
    (hlen : hs.length = cs.length+1) : mixedDelta hs (fromCoeffs (c :: cs)) = (fun _ => 0) :=
  degreeCancellation _ _ (coeffDegree c cs) hs hlen
end ProofBridge.Differences
#print axioms ProofBridge.Differences.arbitraryShiftPolynomialCancellation