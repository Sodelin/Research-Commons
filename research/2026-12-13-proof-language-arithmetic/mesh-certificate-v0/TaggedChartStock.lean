import GaussianSimilarity
import ArcReceiptSupply
set_option autoImplicit false
namespace TaggedChartStock
open GaussianCleared GaussianSimilarity QuarterArcBridge

def Renders (r : Nat → G × Int) (stock : Int) (v : Nat → G) (n : Nat) : Prop :=
  0<stock ∧ ∀ i, i<n → 0<(r i).2 ∧
    (r i).2*(v i).1=stock*(r i).1.1 ∧ (r i).2*(v i).2=stock*(r i).1.2

theorem cross_congr (p q : G × Int) (h : same p q) (hp : 0<p.2)
    (R : Int) (v : G)
    (x : p.2*v.1=R*p.1.1) (y : p.2*v.2=R*p.1.2) :
    q.2*v.1=R*q.1.1 ∧ q.2*v.2=R*q.1.2 := by
  constructor
  · apply cancel_left _ _ _ hp
    calc
      p.2*(q.2*v.1) = q.2*(p.2*v.1) := by ac_rfl
      _ = R*(q.2*p.1.1) := by rw [x]; ac_rfl
      _ = p.2*(R*q.1.1) := by rw [←h.1]; ac_rfl
  · apply cancel_left _ _ _ hp
    calc
      p.2*(q.2*v.2) = q.2*(p.2*v.2) := by ac_rfl
      _ = R*(q.2*p.1.2) := by rw [y]; ac_rfl
      _ = p.2*(R*q.1.2) := by rw [←h.2]; ac_rfl

theorem stock_for (r : Nat → G × Int) (n : Nat) (hp : ∀ i, i<n → 0<(r i).2) :
    ∃ R v, Renders r R v n := by
  obtain ⟨R,hR,t,ht⟩ := finite_stock (fun i => (r i).2) n 1 (by decide) hp
  refine ⟨R,fun i => (t i*(r i).1.1,t i*(r i).1.2),hR,?_⟩
  intro i hi
  have rt := (ht i hi).2
  rw [Int.one_mul] at rt
  exact ⟨hp i hi,by rw [←Int.mul_assoc,rt],by rw [←Int.mul_assoc,rt]⟩

-- Independent affine charts may be chosen for every cell. They do not
-- have to share a rotation, a translation, or a scaling factor. There is
-- *one* positive stock and the very same coefficient rows are valid in
-- all the chosen charts and the original roster.
theorem independent_charts (pole a t b w c : Nat → G) (n : Nat)
    (ht : ∀ i, i<n → 0<normSq (sub (t i) (pole i)))
    (hw : ∀ i, i<n → 0<normSq (w i)) :
    let p := fun i => tagged (pole i) (a i) (t i) (b i)
    let q := fun i => tagged (affine (w i) (c i) (pole i)) (affine (w i) (c i) (a i))
      (affine (w i) (c i) (t i)) (affine (w i) (c i) (b i))
    ∃ R v, Renders p R v n ∧ Renders q R v n := by
  dsimp only
  obtain ⟨R,v,p⟩ := stock_for (fun i => tagged (pole i) (a i) (t i) (b i)) n ht
  refine ⟨R,v,p,p.1,?_⟩
  intro i hi
  have ar := affine_tagged (w i) (c i) (pole i) (a i) (t i) (b i) (hw i hi) (ht i hi)
  have pr := p.2 i hi
  exact ⟨ar.2.1,cross_congr _ _ ar.2.2 pr.1 _ _ pr.2.1 pr.2.2⟩

-- A supplied stock is immaterial: both signed coordinate totals agree
-- after cross-multiplication. No division or relation on grid sizes.
theorem stock_unique (p q : Nat → G × Int) (R W : Int) (v u : Nat → G) (n : Nat)
    (hp : Renders p R v n) (hq : Renders q W u n)
    (same_row : ∀ i, i<n → same (p i) (q i)) :
    W*total (fun i => (v i).1) n=R*total (fun i => (u i).1) n ∧
    W*total (fun i => (v i).2) n=R*total (fun i => (u i).2) n := by
  have rows (i : Nat) (hi : i<n) :
      W*(v i).1=R*(u i).1 ∧ W*(v i).2=R*(u i).2 := by
    obtain ⟨dp,x,y⟩ := hp.2 i hi
    obtain ⟨dq,z,t⟩ := hq.2 i hi
    obtain ⟨cx,cy⟩ := cross_congr _ _ (same_row i hi) dp R (v i) x y
    constructor
    · apply cancel_left _ _ _ dq
      calc
        _=(q i).2*(v i).1*W := by ac_rfl
        _=(q i).2*(u i).1*R := by rw [cx,z]; ac_rfl
        _=_ := by ac_rfl
    · apply cancel_left _ _ _ dq
      calc
        _=(q i).2*(v i).2*W := by ac_rfl
        _=(q i).2*(u i).2*R := by rw [cy,t]; ac_rfl
        _=_ := by ac_rfl
  have congrTotal (f g : Nat → Int) (m : Nat) (h : ∀ i, i<m → f i=g i) : total f m=total g m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [total]
      rw [ih (fun i hi => h i (by omega)),h m (by omega)]
  constructor <;> rw [←total_scale,←total_scale] <;> apply congrTotal
  · exact fun i hi => (rows i hi).1
  · exact fun i hi => (rows i hi).2

def weight (c : Int) (z : G × Int) : G × Int := (scale c z.1,z.2)

theorem weighted_same (c : Int) (p q : G × Int) (h : same p q) :
    same (weight c p) (weight c q) := by
  change p.2*(c*q.1.1)=q.2*(c*p.1.1) ∧ p.2*(c*q.1.2)=q.2*(c*p.1.2)
  rw [Int.mul_left_comm p.2 c,Int.mul_left_comm q.2 c,h.1,
    Int.mul_left_comm p.2 c,Int.mul_left_comm q.2 c,h.2]
  exact ⟨rfl,rfl⟩

theorem render_weights (r : Nat → G × Int) (v : Nat → G) (R : Int) (n : Nat)
    (w : Nat → Int) (h : Renders r R v n) :
    Renders (fun i => weight (w i) (r i)) R (fun i => scale (w i) (v i)) n := by
  refine ⟨h.1,?_⟩
  intro i hi
  obtain ⟨p,x,y⟩ := h.2 i hi
  change 0<(r i).2 ∧ (r i).2*(w i*(v i).1)=R*(w i*(r i).1.1) ∧
    (r i).2*(w i*(v i).2)=R*(w i*(r i).1.2)
  rw [Int.mul_left_comm (r i).2,Int.mul_left_comm R,x,
      Int.mul_left_comm (r i).2,Int.mul_left_comm R,y]
  exact ⟨p,rfl,rfl⟩

-- The transport supports independent signed multiplicities and
-- orientations, not only the all-positive unweighted sum.
theorem weighted_totals (p q : Nat → G × Int) (R W : Int) (v u : Nat → G) (n : Nat)
    (w : Nat → Int) (hp : Renders p R v n) (hq : Renders q W u n)
    (same_row : ∀ i, i<n → same (p i) (q i)) :
    W*total (fun i => w i*(v i).1) n=R*total (fun i => w i*(u i).1) n ∧
    W*total (fun i => w i*(v i).2) n=R*total (fun i => w i*(u i).2) n := by
  exact stock_unique _ _ R W _ _ n (render_weights p v R n w hp)
    (render_weights q u W n w hq) (fun i hi => weighted_same (w i) _ _ (same_row i hi))

#print axioms weighted_totals
#print axioms independent_charts
#print axioms stock_unique
end TaggedChartStock
