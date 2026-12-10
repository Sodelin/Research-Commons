import Lean
namespace ProofBridge.MixedStencil

def delta (h : Int) (f : Int → Int) (x : Int) : Int := f (x+h)-f x

def mixed : List Int → (Int → Int) → Int → Int
  | [], f => f
  | h :: hs, f => mixed hs (delta h f)

def offsets : List Int → List (Int × Int)
  | [] => [(0,1)]
  | h :: hs => (offsets hs).map (fun p => (p.1+h,p.2)) ++
      (offsets hs).map (fun p => (p.1,-p.2))

def stencilEval (f : Int → Int) (x : Int) : List (Int × Int) → Int
  | [] => 0
  | p :: rest => p.2*f (x+p.1) + stencilEval f x rest

theorem evalAppend (f : Int → Int) (x : Int) (ps qs : List (Int × Int)) :
    stencilEval f x (ps++qs) = stencilEval f x ps+stencilEval f x qs := by
  induction ps with
  | nil => simp [stencilEval]
  | cons p rest ih =>
    simp only [List.cons_append, stencilEval, ih]
    omega

theorem evalDelta (f : Int → Int) (x h : Int) (ps : List (Int × Int)) :
    stencilEval (delta h f) x ps =
      stencilEval f x (ps.map (fun p => (p.1+h,p.2))) +
      stencilEval f x (ps.map (fun p => (p.1,-p.2))) := by
  induction ps with
  | nil => simp [stencilEval]
  | cons p rest ih =>
    simp only [stencilEval, delta, Int.mul_sub, List.map_cons, Int.neg_mul, ih]
    have hh : x+p.1+h = x+(p.1+h) := by omega
    rw [hh]
    omega

theorem exactStencil (hs : List Int) (f : Int → Int) (x : Int) :
    mixed hs f x = stencilEval f x (offsets hs) := by
  induction hs generalizing f with
  | nil => simp [mixed, stencilEval, offsets]
  | cons h hs ih =>
    rw [mixed, ih, evalDelta, offsets, evalAppend]

theorem deltaComm (h k : Int) (f : Int → Int) :
    delta h (delta k f) = delta k (delta h f) := by
  funext x
  simp only [delta]
  have h : x+h+k = x+k+h := by omega
  rw [h]
  omega

theorem deltaCommMixed (h : Int) (hs : List Int) (f : Int → Int) :
    mixed hs (delta h f) = delta h (mixed hs f) := by
  induction hs generalizing f with
  | nil => rfl
  | cons k rest ih =>
    rw [mixed, deltaComm k h, ih, mixed]

theorem mixedZero (hs : List Int) : mixed hs (fun _ => 0) = (fun _ => 0) := by
  induction hs with
  | nil => rfl
  | cons k rest ih =>
    rw [mixed]
    have h : delta k (fun _ => 0) = (fun _ => 0) := by funext x; simp [delta]
    rw [h, ih]

theorem zeroIfPeriodicShift (hs : List Int) (f : Int → Int) (h : Int)
    (hmem : h ∈ hs) (hp : ∀ x, f (x+h)=f x) :
    mixed hs f = (fun _ => 0) := by
  have hzero : delta h f = (fun _ => 0) := by funext x; simp [delta, hp]
  induction hs with
  | nil => simp at hmem
  | cons k rest ih =>
    rcases List.mem_cons.mp hmem with rfl | hr
    · rw [mixed, hzero, mixedZero]
    · rw [mixed, deltaCommMixed, ih hr]
      funext x
      simp [delta]

end ProofBridge.MixedStencil
#print axioms ProofBridge.MixedStencil.exactStencil
#print axioms ProofBridge.MixedStencil.zeroIfPeriodicShift
namespace ProofBridge.MixedStencil
theorem zeroIfModularShift (q h : Int) (hs : List Int) (g : Int → Int)
    (hmem : h ∈ hs) (hd : q ∣ h) :
    mixed hs (fun x => g (x%q)) = (fun _ => 0) := by
  apply zeroIfPeriodicShift hs _ h hmem
  intro x
  have hz := Int.emod_eq_zero_of_dvd hd
  rw [Int.add_emod, hz, Int.add_zero, Int.emod_emod]
end ProofBridge.MixedStencil
#print axioms ProofBridge.MixedStencil.zeroIfModularShift