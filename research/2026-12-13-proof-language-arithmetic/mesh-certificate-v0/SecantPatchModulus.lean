import CanonicalSecant
set_option autoImplicit false
namespace SecantPatchModulus
open ModulusZone (Value)
open WindowOscillation (InWindow)
open MovingWindow (Near)
open RelationalTail (Sep)
open SignedOrderCore PairArithmetic
open FiniteModulusSum (int_sum monotone)
variable {a b x y z w : Value} {j : Int}

private theorem chain (l : Near (2*j) x y) (r : Near (2*j) y z) : Near j x z :=
  ⟨fun h => (RelationalTail.split h y).elim l.1 r.1,
   fun h => (RelationalTail.split h y).elim r.2 l.2⟩

private theorem triple (l : Near (2*(2*j)) x y) (r : Near (2*(2*j)) y z)
    (h : Near (2*(2*j)) z w) (pos : 0<j) : Near j x w := by
  have e := int_sum (2*j) (2*j) (mulPos (positive 1) pos) (mulPos (positive 1) pos)
  have f : (2:Int)*(2*j)=(2*j)+(2*j) := by rw [show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]
  exact chain (chain l r) (monotone (mulPos (positive 1) pos) (f.symm ▸ e.1) h)

private theorem sym (h : Near j x y) : Near j y x := ⟨h.2,h.1⟩

private instance decide_near (k : Int) (x y : Value) : Decidable (Near k x y) :=
  inferInstanceAs (Decidable (¬ x.d*y.d≤k*(y.v*x.d-x.v*y.d) ∧ ¬ y.d*x.d≤k*(x.v*y.d-y.v*x.d)))

theorem glue (S : Value → Value → Value) (D : Value → Value)
    (diag : CompletedPacket.ValueMod D a b)
    (locality : ∀ j, 0<j → ∃ k : Int, 0<k ∧ ∀ x y, InWindow x a b → InWindow y a b →
      Near k x y → Near j (S x y) (D x))
    (apart : ∀ j, 0<j → ∀ k, 0<k → ∃ m : Int, 0<m ∧ ∀ x y u v,
      InWindow x a b → InWindow y a b → InWindow u a b → InWindow v a b →
      ¬Near k x y → Near m x u → Near m y v → Near j (S x y) (S u v)) :
    CanonicalSecant.HasMod S a b := by
  intro j hj
  have h₂ := mulPos (positive 1) hj
  have h₄ := mulPos (positive 1) h₂
  obtain ⟨i,hi,f⟩ := locality _ h₄
  obtain ⟨d,hd,g⟩ := diag _ h₄
  have hi₄ := mulPos (positive 1) (mulPos (positive 1) hi)
  obtain ⟨m,hm,h⟩ := apart j hj (2*(2*i)) hi₄
  have t := int_sum d m hd hm
  have pos := tri hd t.1
  have ord := int_sum (2*(2*i)) (d+m) hi₄ pos
  obtain ⟨n,e⟩ := oneRep (tri hi₄ ord.1)
  change 2*(2*i)+(d+m)=Int.ofNat n+1 at e
  refine ⟨n,?_⟩
  rw [←e]
  intro x y u v hx hy hu hv xu yv
  by_cases q : Near (2*(2*i)) x y
  · have xa := monotone hi₄ ord.1 xu
    have ya := monotone hi₄ ord.1 yv
    have uu := triple (sym xa) q ya hi
    have e₂ := int_sum i i hi hi
    have h₂i := mulPos (positive 1) hi
    have d₂ : i+i=2*i := by rw [show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]
    have d₄ : (2*i)+(2*i)=2*(2*i) := by
      calc
        _ = 1*(2*i)+1*(2*i) := by rw [Int.one_mul]
        _ = _ := (distributeLeft 1 1 (2*i)).symm
    have ik : i≤2*(2*i) := tri (d₂ ▸ e₂.1) (d₄ ▸ (int_sum _ _ h₂i h₂i).1)
    exact triple (f x y hx hy (monotone hi ik q))
      (g x u hx hu (monotone hd (tri t.1 ord.2) xu)) (sym (f u v hu hv uu)) hj
  exact h x y u v hx hy hu hv q
    (monotone hm (tri t.2 ord.2) xu) (monotone hm (tri t.2 ord.2) yv)

#print axioms glue
end SecantPatchModulus
