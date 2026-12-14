import SignedQuotient
set_option autoImplicit false
namespace SignedCut
open ModulusZone (Value)
open RelationalTail (Family Late Supply Cauchy Sep Lower Upper lower_cutoff)
open SignedOrderCore PairArithmetic
open AnchoredMean (Up)
open NamedGraph (Agree)
open PrimitiveRate (formed)
open SignedQuotient (rate Apart)
variable {X Y F G A B M N : Family} {x y z : Value} {n : Nat} {k : Int}

private theorem double (h : 0<k) : 0<2*k := mulPos (positive 1) h

private theorem propel (hk : 0<k) (s : Sep k x y)
    (a : Late X n x) (b : Late Y n y)
    (l : ∀ p q, Late X n p → Late X n q → ¬Sep (2*k) q p)
    (r : ∀ p q, Late Y n p → Late Y n q → ¬Sep (2*(2*k)) q p) : Up X Y := by
  refine ⟨_,double (double hk),n,?_⟩
  intro u v hu hv
  have t := (RelationalTail.split s u).resolve_left (l _ _ hu a)
  exact (RelationalTail.split t v).resolve_right (r _ _ b hv)

private theorem pair (cx : Cauchy X) (cy : Cauchy Y) (hk : 0<k) :
    ∃ n, (∀ x y, Late X n x → Late X n y → ¬Sep k x y) ∧
      (∀ x y, Late Y n x → Late Y n y → ¬Sep k x y) := by
  obtain ⟨i,h⟩ := cx k hk
  obtain ⟨j,g⟩ := cy k hk
  exact ⟨i+j,fun _ _ p q => h _ _ (lower_cutoff (Nat.le_add_right _ _) q)
    (lower_cutoff (Nat.le_add_right _ _) p),fun _ _ p q => g _ _
    (lower_cutoff (Nat.le_add_left _ _) q) (lower_cutoff (Nat.le_add_left _ _) p)⟩

theorem side (sx : Supply X) (cx : Cauchy X) (sy : Supply Y) (cy : Cauchy Y)
    (p : Apart X Y) : Up X Y ∨ Up Y X := by
  obtain ⟨k,hk,bad⟩ := p
  have q := double hk
  have t := double q
  obtain ⟨i,h,g⟩ := pair cx cy q
  obtain ⟨j,h',g'⟩ := pair cx cy t
  obtain ⟨r,hr,gr⟩ := pair cx cy (double t)
  obtain ⟨m,hm,gm⟩ := pair cx cy (double (double t))
  let N := i+j+(r+m)
  have ci : i≤N := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have cj : j≤N := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have cr : r≤N := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have cm : m≤N := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)
  obtain ⟨x,a⟩ := sx N
  obtain ⟨y,b⟩ := sy N
  by_cases u : x.d*y.d≤2*(2*k)*(y.v*x.d-x.v*y.d)
  · exact .inl (propel t u a b
      (fun _ _ e f => hr _ _ (lower_cutoff cr f) (lower_cutoff cr e))
      (fun _ _ e f => gm _ _ (lower_cutoff cm f) (lower_cutoff cm e)))
  by_cases v : y.d*x.d≤2*(2*k)*(x.v*y.d-y.v*x.d)
  · exact .inr (propel t v b a
      (fun _ _ e f => gr _ _ (lower_cutoff cr f) (lower_cutoff cr e))
      (fun _ _ e f => hm _ _ (lower_cutoff cm f) (lower_cutoff cm e)))
  apply False.elim
  apply bad
  refine ⟨N,?_⟩
  intro f d hf hd
  constructor
  · intro e
    have z := (RelationalTail.split e x).resolve_left (h _ _ (lower_cutoff ci hf) (lower_cutoff ci a))
    exact u ((RelationalTail.split z y).resolve_right (g' _ _ (lower_cutoff cj b) (lower_cutoff cj hd)))
  intro e
  have z := (RelationalTail.split e y).resolve_left (g _ _ (lower_cutoff ci hd) (lower_cutoff ci b))
  exact v ((RelationalTail.split z x).resolve_right (h' _ _ (lower_cutoff cj a) (lower_cutoff cj hf)))

#print axioms side
end SignedCut
