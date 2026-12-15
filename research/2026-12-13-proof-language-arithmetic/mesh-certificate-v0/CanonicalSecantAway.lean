import SecantApartGuard
set_option autoImplicit false
namespace CanonicalSecantAway
open ModulusZone (Value)
open AdjacentSplice (Same delta same_trans)
open WindowSlope (area)
open WindowOscillation (InWindow)
open MovingWindow (Near atom)
open EndpointMotion (add)
open OrientedCut (neg)
open RealLinear (mul)
open RationalProgram (Away inv)
open SignedOrderCore PairArithmetic
open SecantApartGuard (displacement)
open FiniteQuotientModulus (Control)
open FiniteModulusSum (int_sum monotone)
variable {a b x y u v z : Value} {j k : Int}

private theorem area_product (x y z : Value) : Same (area x y z) (mul (displacement x y) z) := by
  have e : delta y x = y.v*x.d+(-x.v)*y.d := by
    rw [delta,Int.sub_eq_add_neg,RationalProgram.nt]
  dsimp only [Same,displacement,area,mul,add,AdjacentSplice.plus,OrientedCut.neg]
  rw [e]

private theorem swap (p q s : Value) : mul p (mul q s)=mul q (mul p s) := by
  have ext {x y : Value} (n : x.v=y.v) (d : x.d=y.d) : x=y := by
    cases x;cases y;dsimp only at n d;cases n;cases d;rfl
  exact ext (switch _ _ _) (switch _ _ _)

private theorem identity (p : Value) : Same (mul p (atom 1)) p := by
  dsimp only [Same,mul,atom]
  rw [timesComm p.v 1,timesComm p.d 1,Int.one_mul,Int.one_mul]

theorem reading {F D : Value → Value} (hk : 0<k) (h : Away k (displacement x y))
    (ne : ¬Same x y) :
    Same (mul (CanonicalSecant.change F x y) (inv (displacement x y))) (CanonicalSecant.reading F D x y) := by
  apply CanonicalSecant.unique_off ne
  refine same_trans (area_product _ _ _) ?_
  rw [swap]
  exact same_trans (CubicTiltFTC.prod rfl (RationalProgram.inv_exact hk h)) (identity _)

theorem away_monotone {n m : Int} (hn : 0<n) (nm : n≤m) (h : Away n x) : Away m x := by
  rcases h with e|e
  · exact .inl (tri e (rightScale (reflectPos hn (tri x.pos e)) nm))
  exact .inr (tri e (rightScale (reflectPos hn (tri x.pos e)) nm))

theorem width_control (a b : Value) : Control displacement a b := by
  obtain ⟨M,hm,bnd⟩ := CubicTiltFTC.major a b
  have v : Control (fun x _ => x) a b :=
    ⟨⟨M,hm,fun x _ h _ => bnd x h⟩,fun j hj => ⟨j,hj,fun _ _ _ _ _ _ _ _ e _ => e⟩⟩
  exact v.flip.sum v.reflect

theorem separated {F D : Value → Value} (c : NamedQuotient.Controlled F a b) (hj : 0<j) (hk : 0<k) :
    ∃ m : Int, 0<m ∧ ∀ x y u v,
      InWindow x a b → InWindow y a b → InWindow u a b → InWindow v a b →
      ¬Near k x y → Near m x u → Near m y v →
      Near j (CanonicalSecant.reading F D x y) (CanonicalSecant.reading F D u v) := by
  let K : Int := 2*(2*k)
  have h₂ := mulPos (positive 1) hk
  have hK : 0<K := mulPos (positive 1) h₂
  have kK : k≤K := by
    have two (x : Int) : x+x=2*x := by
      calc
        _ = 1*x+1*x := by rw [Int.one_mul]
        _ = _ := (distributeLeft 1 1 x).symm
    have e : k≤2*k := (two k) ▸ (int_sum k k hk hk).1
    have f : 2*k≤2*(2*k) := (two (2*k)) ▸ (int_sum (2*k) (2*k) h₂ h₂).1
    exact tri e f
  have n : Control (CanonicalSecant.change F) a b := c.flip.sum c.reflect
  obtain ⟨A,hA,nB⟩ := n.bound
  have hJ := mulPos (positive 1) hj
  obtain ⟨o,ho,nN⟩ := n.near ((2*j)*K) (mulPos hJ hK)
  obtain ⟨p,hp,dN⟩ := (width_control a b).near ((2*j)*A*(K*K))
    (mulPos (mulPos hJ hA) (mulPos hK hK))
  have i := int_sum o p ho hp
  have l := int_sum K (o+p) hK (tri ho i.1)
  refine ⟨K+(o+p),tri hK l.1,?_⟩
  intro x y u v hx hy hu hv h xu yv
  obtain ⟨f,g,ne,ne'⟩ := SecantApartGuard.stable hk h (monotone hK l.1 xu) (monotone hK l.1 yv)
  have ff := away_monotone hk kK f
  have left := nN x y u v hx hy hu hv (monotone ho (tri i.1 l.2) xu) (monotone ho (tri i.1 l.2) yv)
  have right := dN x y u v hx hy hu hv (monotone hp (tri i.2 l.2) xu) (monotone hp (tri i.2 l.2) yv)
  have t := FiniteProductModulus.bounded_product_near hj (nB u v hu hv)
    (RationalProgram.inv_box hK ff) left (RationalProgram.inv_near hK ff g right)
  have ex := reading (F:=F) (D:=D) hK ff ne
  have ey := reading (F:=F) (D:=D) hK g ne'
  exact ⟨fun q => t.1 (GaugeReplay.carrySep ex.symm ey.symm q),
    fun q => t.2 (GaugeReplay.carrySep ey.symm ex.symm q)⟩

theorem modulus {F D : Value → Value} (c : NamedQuotient.Controlled F a b)
    (diag : CompletedPacket.ValueMod D a b)
    (locality : ∀ j, 0<j → ∃ k : Int, 0<k ∧ ∀ x y, InWindow x a b → InWindow y a b →
      Near k x y → Near j (CanonicalSecant.reading F D x y) (D x)) :
    CanonicalSecant.HasMod (CanonicalSecant.reading F D) a b :=
  SecantPatchModulus.glue _ D diag locality (fun _ hj _ hk => separated c hj hk)

#print axioms reading
#print axioms away_monotone
#print axioms width_control
#print axioms separated
#print axioms modulus
end CanonicalSecantAway
