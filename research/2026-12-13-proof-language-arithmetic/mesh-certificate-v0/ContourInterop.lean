import CanonicalContour
set_option autoImplicit false
namespace ContourInterop
open Strict CanonicalContour
abbrev Reading := Int × Int
abbrev Stream := Int → Reading

-- A report can be rounded. Its evidence may switch actual contour, grid,
-- stock and error witness independently, even between successive indices.
def Receipt (k : Int) (x : Reading) :=
  ∃ v r, (Arc k v r ∨ Sq k v r) ∧ Close k x (v,r)
def Certified (x : Stream) :=
  ∀ k : Int, 0<k → ∃ N : Int, ∀ i, N≤i → Receipt k (x i)
def Same (x y : Stream) :=
  ∀ m : Int, 0<m → ∃ N : Int, ∀ i j, N≤i → N≤j → Close m (x i) (y j)

theorem flip {k : Int} {x y : Reading} (h : Close k x y) : Close k y x := by
  unfold Close
  rw [Int.mul_comm y.2 x.2]
  exact ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

private theorem step {k : Int} {x y z : Reading}
    (h : Close (2*k) x y) (g : Close (2*k) y z) :
    k*(z.2*x.1-x.2*z.1)<x.2*z.2 := by
  have a := Int.mul_lt_mul_of_pos_left h.2.2.1 g.2.1
  have b := Int.mul_lt_mul_of_pos_left g.2.2.1 h.1
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt h.2.1)
  rw [Int.mul_assoc] at a b
  rw [Int.mul_left_comm _ 2] at a b
  simp only [Int.mul_sub,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at a b ⊢
  omega

theorem triangle {k : Int} {x y z : Reading}
    (h : Close (2*k) x y) (g : Close (2*k) y z) : Close k x z :=
  ⟨h.1,g.2.1,step h g,by rw [Int.mul_comm x.2 z.2]; exact step (flip g) (flip h)⟩

theorem smaller {m k : Int} (hm : 0<m) (hk : m≤k) {x y : Reading}
    (h : Close k x y) : Close m x y := by
  have aux (a : Int) (ha : k*a<x.2*y.2) : m*a<x.2*y.2 := by
    if hs : 0≤a then exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right hk hs) ha
    else exact Int.lt_of_le_of_lt
                (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hm) (by omega)) (Int.mul_pos h.1 h.2.1)
  exact ⟨h.1,h.2.1,aux _ h.2.2.1,aux _ h.2.2.2⟩

-- Explicit conversion: any tail bound N at precision 4m works against
-- every canonical index j at least 4m, not merely a synchronized sample.
theorem modulus {x : Stream} {m N : Int} (hm : 0<m)
    (h : ∀ i, N≤i → Receipt (4*m) (x i)) :
    ∀ i j, N≤i → 4*m≤j → Close m (x i) (sample j) := by
  intro i j hi hj
  obtain ⟨v,r,p,g⟩ := h i hi
  rw [show 4*m=2*(2*m) by omega] at p hj
  exact triangle (smaller (by omega) (by omega) g) (flip (unrelated (by omega) hj p))

theorem criterion (x : Stream) : Certified x ↔ Same x sample := by
  constructor
  · intro h m hm
    obtain ⟨N,t⟩ := h (4*m) (by omega)
    exact ⟨max N (4*m),fun i j hi hj => modulus hm t i j (by omega) (by omega)⟩
  · intro h k hk
    obtain ⟨N,t⟩ := h k hk
    refine ⟨N,fun i hi => ⟨_,_,Or.inr (realization hk (Int.le_max_left k N)),?_⟩⟩
    exact t i (max k N) hi (Int.le_max_right _ _)

theorem interoperable {x y : Stream} (hx : Certified x) (hy : Certified y) : Same x y := by
  intro m hm
  obtain ⟨N,h⟩ := (criterion x).mp hx (2*m) (by omega)
  obtain ⟨M,g⟩ := (criterion y).mp hy (2*m) (by omega)
  exact ⟨max N M, fun i j hi hj =>
    triangle (h i (max N M) (by omega) (by omega)) (flip (g j (max N M) (by omega) (by omega)))⟩

#print axioms triangle
#print axioms modulus
#print axioms criterion
#print axioms interoperable

-- Eventual strict margin, without fixing any relationship between the
-- margin and the index. Negating both arguments gives the upper test.
def Clears (x : Stream) (a b : Int) : Prop :=
  ∃ M N : Int, 0<M ∧ ∀ i, N≤i → (x i).2 ≤ M*(b*(x i).1-a*(x i).2)

private theorem carry {x y : Reading} {M a b c : Int}
    (hm : 0<M) (ab : -c≤b ∧ b≤c)
    (h : Close (2*M*c) x y) (p : x.2≤M*(b*x.1-a*x.2)) :
    y.2≤2*M*(b*y.1-a*y.2) := by
  let e := y.2*x.1-x.2*y.1
  have s : 2*M*(b*e)<x.2*y.2 := by
    have t : 0≤2*M := by omega
    if he : 0≤e then
      have u := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right ab.2 he) t
      rw [←Int.mul_assoc (2*M) c] at u
      exact Int.lt_of_le_of_lt u h.2.2.1
    else
      have u := Int.mul_le_mul_of_nonneg_left
        (Int.mul_le_mul_of_nonneg_right (show -b≤c by omega) (show 0≤ -e by omega)) t
      rw [Int.neg_mul_neg,←Int.mul_assoc (2*M) c,show -e=x.2*y.1-y.2*x.1 by unfold e; omega] at u
      exact Int.lt_of_le_of_lt u h.2.2.2
  have f := Int.mul_le_mul_of_nonneg_left p (Int.le_of_lt h.2.1)
  apply Int.le_of_mul_le_mul_left _ h.1
  unfold e at s
  rw [show 2*M=M+M by omega] at s ⊢
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at f s ⊢
  omega

theorem same_tests {x y : Stream} (h : Same x y) (a b : Int) :
    Clears x a b ↔ Clears y a b := by
  let c := (b.natAbs:Int)+1
  have hc : 0<c := by unfold c; omega
  have ab : -c≤b ∧ b≤c := by unfold c; constructor <;> omega
  constructor
  · rintro ⟨M,N,hm,p⟩
    obtain ⟨B,t⟩ := h (2*M*c) (Int.mul_pos (by omega) hc)
    exact ⟨2*M,B,by omega,fun j hj =>
      carry hm ab (t (max N B) j (by omega) hj) (p _ (by omega))⟩
  · rintro ⟨M,N,hm,p⟩
    obtain ⟨B,t⟩ := h (2*M*c) (Int.mul_pos (by omega) hc)
    exact ⟨2*M,B,by omega,fun i hi =>
      carry hm ab (flip (t i (max N B) hi (by omega))) (p _ (by omega))⟩

private theorem bind_margin {a b d : Int} (hd : 0<d) :
    Clears sample a b ↔ ∃ M : Int, 0<M ∧
      ∀ v r, Tail (M*d) v r → r≤M*(b*v-a*r) := by
  constructor
  · rintro ⟨M,N,hm,h⟩
    let K := max M N
    have hp : 0<K := by unfold K; omega
    have hk := Int.mul_le_mul_of_nonneg_left (show 1≤d by omega) (Int.le_of_lt hp)
    rw [Int.mul_one] at hk
    refine ⟨K,hp,?_⟩
    rintro _ _ ⟨j,hj,rfl,rfl⟩
    have f := h j (by unfold K at *; omega)
    have g := (sound (K*d) _ _ (Int.mul_pos hp hd) ⟨j,hj,rfl,rfl⟩).1
    apply Int.le_trans f
    apply Int.mul_le_mul_of_nonneg_right (Int.le_max_left _ _)
    apply Int.le_of_mul_le_mul_left _ hm
    rw [Int.mul_zero]
    omega
  · rintro ⟨M,hm,h⟩
    exact ⟨M,M*d,hm,fun i hi => h _ _ ⟨i,hi,rfl,rfl⟩⟩

theorem threshold {x : Stream} (h : Certified x) (a b : Int) (hb : 0<b) :
    ((Clears x a b ↔ Lower Arc a b) ∧ (Clears x (-a) (-b) ↔ Upper Arc a b)) ∧
    ((Clears x a b ↔ Lower Sq a b) ∧ (Clears x (-a) (-b) ↔ Upper Sq a b)) := by
  have e := (criterion x).mp h
  have l : Clears x a b ↔ Lower Tail a b :=
    (same_tests e a b).trans (bind_margin hb)
  have u : Clears x (-a) (-b) ↔ Upper Tail a b := by
    rw [same_tests e,bind_margin hb]
    unfold Upper
    simp only [Int.neg_mul,show ∀ i j : Int, -i - -j = j-i from fun i j => by omega]
  obtain ⟨⟨p,q⟩,⟨r,s⟩⟩ := names a b hb
  exact ⟨⟨l.trans p,u.trans q⟩,⟨l.trans r,u.trans s⟩⟩

#print axioms same_tests
#print axioms threshold

-- Independent, nonmonotone rational absolute-error budgets A/B. No
-- preselected receipt schedule and no prescribed coupling to grid size.
def Budget (A B : Int) (x y : Reading) :=
  0<x.2 ∧ 0<y.2 ∧ 0≤A ∧ 0<B ∧
  B*(y.2*x.1-x.2*y.1)≤A*(x.2*y.2) ∧ B*(x.2*y.1-y.2*x.1)≤A*(x.2*y.2)

theorem budget {k A B : Int} {x y : Reading} (hk : 0<k) (h : Budget A B x y)
    (thin : k*A<B) : Close k x y := by
  obtain ⟨hx,hy,_,hb,l,u⟩ := h
  have one (v : Int) (p : B*v≤A*(x.2*y.2)) : k*v<x.2*y.2 := by
    have s := Int.mul_le_mul_of_nonneg_left p (Int.le_of_lt hk)
    rw [Int.mul_left_comm k B,←Int.mul_assoc k A] at s
    exact Int.lt_of_mul_lt_mul_left (Int.lt_of_le_of_lt s
      (Int.mul_lt_mul_of_pos_right thin (Int.mul_pos hx hy))) (Int.le_of_lt hb)
  exact ⟨hx,hy,one _ l,one _ u⟩

theorem adaptive (x : Stream) :
    (∀ k : Int, 0<k → ∃ N : Int, ∀ i, N≤i → ∃ v r A B,
      (Arc k v r ∨ Sq k v r) ∧ Budget A B (x i) (v,r) ∧ k*A<B) ↔ Same x sample := by
  rw [←criterion]
  constructor
  · intro h k hk
    obtain ⟨N,t⟩ := h k hk
    refine ⟨N,?_⟩
    intro i hi
    obtain ⟨v,r,A,B,p,g,f⟩ := t i hi
    exact ⟨v,r,p,budget hk g f⟩
  · intro h k hk
    obtain ⟨N,t⟩ := h k hk
    refine ⟨N,?_⟩
    intro i hi
    obtain ⟨v,r,p,g⟩ := t i hi
    have hr : 0<r := g.2.1
    let z := r*(x i).1-(x i).2*v
    let A := max z (-z)
    have hx := g.1
    have ht : k*A<(x i).2*r := by
      have l : k*z<(x i).2*r := g.2.2.1
      have u : k*(-z)<(x i).2*r := by
        rw [show -z=(x i).2*v-r*(x i).1 by unfold z; omega]
        exact g.2.2.2
      unfold A
      if h' : z≤ -z then rwa [Int.max_eq_right h']
      else rwa [Int.max_eq_left (by omega)]
    refine ⟨v,r,A,(x i).2*r,p,⟨hx,hr,by unfold A; omega,Int.mul_pos hx hr,?_,?_⟩,ht⟩
    · rw [Int.mul_comm A]
      exact Int.mul_le_mul_of_nonneg_left (Int.le_max_left z (-z)) (Int.le_of_lt (Int.mul_pos hx hr))
    · rw [Int.mul_comm A,show (x i).2*v-r*(x i).1= -z by unfold z; omega]
      exact Int.mul_le_mul_of_nonneg_left (Int.le_max_right z (-z)) (Int.le_of_lt (Int.mul_pos hx hr))

#print axioms budget
#print axioms adaptive
end ContourInterop
