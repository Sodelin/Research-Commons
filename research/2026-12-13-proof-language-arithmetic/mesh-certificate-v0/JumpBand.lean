import IntervalOverlap
set_option autoImplicit false

namespace IntervalOverlap

def flag (t u : Int) : Int := if t≤u then 1 else 0
def tagReport (t a b sample : Int) : Int := if t≤sample then b-a else 0

theorem jump_local (t a b sample D : Int)
    (h₁ : a≤sample) (h₂ : sample≤b) (d : b-a≤D) :
    -(D*(flag t b-flag t a)) ≤ tagReport t a b sample - (hi t b-hi t a) ∧
    tagReport t a b sample - (hi t b-hi t a) ≤ D*(flag t b-flag t a) := by
  if ha : t≤a then
    have hs : t≤sample := Int.le_trans ha h₁
    have hb : t≤b := Int.le_trans hs h₂
    simp only [flag,tagReport,hi,if_pos hs,if_pos hb,if_pos ha,Int.sub_self,Int.mul_zero,Int.neg_zero,Int.le_refl,and_self]
  else if hb : t≤b then
    if hs : t≤sample then
      simp only [flag,tagReport,hi,if_pos hb,if_neg ha,if_pos hs,Int.sub_zero,Int.mul_one]
      constructor <;> omega
    else
      simp only [flag,tagReport,hi,if_pos hb,if_neg ha,if_neg hs,Int.sub_zero,Int.mul_one]
      constructor <;> omega
  else
    have hs : ¬t≤sample := fun h => hb (Int.le_trans h h₂)
    simp only [flag,tagReport,hi,if_neg hb,if_neg ha,if_neg hs,Int.sub_self,Int.mul_zero,
      Int.neg_zero, Int.le_refl,and_self]

theorem jump_prefix (t D : Int) (nodes tags : Nat → Int) (n : Nat)
    (valid : ∀ i, i<n → nodes i≤tags i ∧ tags i≤nodes (i+1) ∧ nodes (i+1)-nodes i≤D) :
    let ref := hi t (nodes n)-hi t (nodes 0);
    let charge := D*(flag t (nodes n)-flag t (nodes 0));
    -(charge) ≤ tally (fun i => tagReport t (nodes i) (nodes (i+1)) (tags i)) n-ref ∧
    tally (fun i => tagReport t (nodes i) (nodes (i+1)) (tags i)) n-ref≤charge := by
  induction n with
  | zero => simp [tally,Int.le_refl]
  | succ n ih =>
    have h0 := ih (fun i hi' => valid i (by omega))
    obtain ⟨h1,h2,h3⟩ := valid n (by omega)
    have h := jump_local t (nodes n) (nodes (n+1)) (tags n) D h1 h2 h3
    simp only at h0 ⊢
    simp only [tally,Int.mul_sub] at h0 h ⊢
    constructor <;> omega

theorem jump_band (t D : Int) (nodes tags : Nat → Int) (n : Nat)
    (nonneg : 0≤D)
    (valid : ∀ i, i<n → nodes i≤tags i ∧ tags i≤nodes (i+1) ∧ nodes (i+1)-nodes i≤D) :
    let ref := hi t (nodes n)-hi t (nodes 0);
    -D ≤ tally (fun i => tagReport t (nodes i) (nodes (i+1)) (tags i)) n-ref ∧
    tally (fun i => tagReport t (nodes i) (nodes (i+1)) (tags i)) n-ref≤D := by
  have h := jump_prefix t D nodes tags n valid
  have c : D*(flag t (nodes n)-flag t (nodes 0))≤D := by
    unfold flag
    split <;> split <;> (try simp only [Int.sub_self,Int.sub_zero,Int.mul_zero,Int.mul_one]) <;>
      first | exact nonneg | exact Int.le_refl _ | (simpa only [Int.mul_one] using (Int.mul_le_mul_of_nonneg_left (by decide : (0-1:Int)≤1) nonneg))
  dsimp only at h ⊢
  constructor <;> omega

theorem compare_jumps (t D E : Int) (x y sx sy : Nat → Int) (n m : Nat)
    (left : x 0=y 0) (right : x n=y m)
    (d : 0≤D) (e : 0≤E)
    (vx : ∀ i, i<n → x i≤sx i ∧ sx i≤x (i+1) ∧ x (i+1)-x i≤D)
    (vy : ∀ j, j<m → y j≤sy j ∧ sy j≤y (j+1) ∧ y (j+1)-y j≤E) :
    let p := tally (fun i => tagReport t (x i) (x (i+1)) (sx i)) n;
    let q := tally (fun j => tagReport t (y j) (y (j+1)) (sy j)) m;
    -(D+E)≤p-q ∧ p-q≤D+E := by
  have a := jump_band t D x sx n d vx
  have b := jump_band t E y sy m e vy
  dsimp only at a b ⊢
  rw [left,right] at a
  constructor <;> omega

#print axioms jump_local
#print axioms jump_prefix
#print axioms jump_band
#print axioms compare_jumps
end IntervalOverlap
