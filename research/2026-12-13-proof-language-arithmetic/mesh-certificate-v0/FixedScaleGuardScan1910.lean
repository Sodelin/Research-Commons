import BezoutTaylorReserve1905
set_option autoImplicit false
namespace FixedScaleGuardScan
open ModulusZone (Value)
open WindowSlope (le)
open PoleFixture (In)
open RationalProgram (Form Away eval Tree tree far scan verify need modulus Safe)
open StepMesh (Grid ordered)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep)
variable {a b x y z : Value} {n m : Int} {f : Form}

def sample : {x y : Value} → Grid m x y → List Value
  | x,_,.leaf _ _ => [x]
  | _,_,.join l r => sample l ++ sample r

def test (f : Form) (n : Int) {x y : Value} (g : Grid m x y) : Bool :=
  (sample g).all (fun t => far (2*n) (eval f t))

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have w := scale x.pos q
  apply unscale y.pos
  simp only [slide,switch,timesComm] at v w ⊢
  exact tri v w

theorem sample_inside (g : Grid m x y) (h : z ∈ sample g) : In x y z := by
  induction g with
  | leaf xy _ =>
    cases h with
    | head => exact ⟨refl _,xy⟩
    | tail _ h => exact False.elim (List.not_mem_nil h)
  | join l r i j =>
    rcases List.mem_append.mp h with L|R
    · exact ⟨(i L).1,trans (i L).2 (ordered r)⟩
    exact ⟨trans (ordered l) (j R).1,(j R).2⟩

theorem sample_exact (n : Int) (t : Value) : far (2*n) t = true ↔ Away n t := by
  constructor
  · intro h
    rcases of_decide_eq_true h with p|p
    · left
      rw [slide] at p
      exact unscale (positive 1) p
    right
    rw [slide] at p
    exact unscale (positive 1) p
  intro h
  apply decide_eq_true
  rcases h with h|h
  · exact .inl (by rw [slide]; exact scale (positive 1) h)
  exact .inr (by rw [slide]; exact scale (positive 1) h)

theorem exact_scan (g : Grid m x y) :
    scan f (2*n) m (tree g) x y = test f n g := by
  induction g with
  | @leaf x y xy N =>
    have F : ¬ x.d*y.d ≤ m*(y.v*x.d-x.v*y.d) := N
    rw [tree,scan,decide_eq_true F]
    unfold test
    change _ = (far (2*n) (eval f _) && true)
    cases far (2*n) (eval f _) <;> rfl
  | @join x y z l r i j =>
    have E : x.v*y.d≤y.v*x.d ∧ y.v*z.d≤z.v*y.d := ⟨ordered l,ordered r⟩
    rw [tree,scan,decide_eq_true E,i,j]
    unfold test
    rw [sample,List.all_append]
    rfl

/-- A negative response supplies a represented point failing the sharper budget. -/
theorem reject (g : Grid m a b) (H : test f n g = false) :
    ∃ t, t ∈ sample g ∧ In a b t ∧ ¬Away n (eval f t) := by
  have find (ts : List Value) (Q : ts.all (fun t=>far (2*n) (eval f t)) = false) :
      ∃ t, t ∈ ts ∧ ¬Away n (eval f t) := by
    induction ts with
    | nil => cases Q
    | cons t ts ih =>
      cases ht : far (2*n) (eval f t)
      · exact ⟨t,.head _,fun h => Bool.noConfusion (ht.symm.trans ((sample_exact _ _).mpr h))⟩
      have P : ts.all (fun t=>far (2*n) (eval f t)) = false := by
        rw [List.all_cons,ht] at Q
        exact Q
      obtain ⟨u,U,N⟩ := ih P
      exact ⟨u,.tail _ U,N⟩
  obtain ⟨t,T,N⟩ := find (sample g) H
  exact ⟨t,T,sample_inside g T,N⟩

theorem accept (h : Safe a b f) (pn : 0<n)
    (g : Grid (need a b f (2*n)) a b) (H : test f n g = true) :
    ∀ t, In a b t → Away (2*n) (eval f t) := by
  have P := modulus h (mulPos (positive 1) pn)
  have T := exact_scan (f:=f) (n:=n) g
  rw [H] at T
  rcases GuardConverse.common T P.1 P.2 with C|C
  · exact fun t G => .inl (C t G)
  exact fun t G => .inr (C t G)

theorem finite_test (h : Safe a b f) (pn : 0<n) (ab : le a b) :
    ∃ g : Grid (need a b f (2*n)) a b,
      (test f n g = true ∧ ∀ t, In a b t → Away (2*n) (eval f t)) ∨
      (test f n g = false ∧ ∃ t, t ∈ sample g ∧ In a b t ∧ ¬Away n (eval f t)) := by
  obtain ⟨g⟩ := StepMesh.supply ab (need a b f (2*n))
  cases T : test f n g
  · exact ⟨g,.inr ⟨T,reject g T⟩⟩
  exact ⟨g,.inl ⟨T,accept h pn g T⟩⟩

/-- The two thresholds are genuinely different: a constant half is
    uniformly away at the relaxed budget, yet the strict test rejects. -/
theorem sharp_gap (g : Grid m a b) :
    test (.const ⟨1,2,positive 1⟩) 1 g = false ∧
    ∀ t, In a b t → Away 2 (eval (.const ⟨1,2,positive 1⟩) t) := by
  constructor
  · induction g with
    | leaf xy H => rfl
    | join l r i j =>
      unfold test at i j ⊢
      rw [sample,List.all_append,i,j]
      rfl
  intro t _
  exact .inl (by change (2:Int) ≤ 2*1; decide)

#print axioms sharp_gap
#print axioms sample_exact
#print axioms exact_scan
#print axioms reject
#print axioms accept
#print axioms finite_test
end FixedScaleGuardScan
