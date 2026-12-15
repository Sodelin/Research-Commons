import SpikeTwinRead
set_option autoImplicit false
namespace Spike.Stack
open ModulusZone (Value)
open AdjacentSplice (Same)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Sep Supply Cauchy Family lower_cutoff Lower Upper)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open GaugeReplay (carryAdd)
open NamedGraph (Agree)
open RateGate (Ready)
open FamilyFTC (shiftSep)
open CutHost (Point rat less)
open RealGrid (guess)
open ClosureTag (Inside)
open MovingWindow (atom)
open WindowSlope (le)
open GaugeLedger (unit)
variable {a b x y z u v t w d e : Value} {k i j m : Int} {n : Nat}
variable {A B X Y Z T : Point} {l r p q : Value} {F J K : Data}
variable {I O : Type} {c : I → Value} {f : O → Value}

open PiecewiseMesh (pair assemble)
open MovingSeam (Exact PlusCuts)
open WindowSlope (area)
open GridReadout (Tube)
open MovingWindow (Near)
open GaugeReplay (carrySep)
variable {L R S U V W : Family} {E : Point}

open RealWindow (Span)
open RealGrid (Tagged)
open Path (signed)


namespace Twin
open RealGrid (score Fine)
open PrimitiveIncrement (difference)
open Path (accum)


variable {i' j' : Nat}

-- Any two certified individual tubes, not just conveniently chosen
-- centres, admit nearby readings whose sum is an actual twin reading.
theorem combine (h : Link F J (stage n) X Y L R S)
    (a : Tube (stage n) L x) (b : Tube (stage n) R y) :
    ∃ p q, Near (stage n) x p ∧ Near (stage n) y q ∧ read F J X Y n (add p q) := by
  obtain ⟨_,_,u,d⟩ := unzip h
  obtain ⟨i,f⟩ := a
  obtain ⟨j,g⟩ := b
  obtain ⟨m,w⟩ := center u.2 (positive n)
  obtain ⟨p,q,z,l,r,t,e⟩ := d ((i+j)+m)
  exact ⟨p,q,f _ (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) l),
    g _ (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) r),
    L,R,S,h,retube e (w _ (lower_cutoff (Nat.le_add_left _ _) t))⟩

theorem shift_gap (hk : 0<k) (h : Sep k x y) (l : Near (2*(2*k)) x p)
    (r : Near (2*(2*k)) y q) : Sep (2*(2*k)) p q := by
  have w := mulPos (positive 1) hk
  have e := rightScale w (show (1:Int)≤2 from by decide)
  rw [Int.one_mul] at e
  have f := (RelationalTail.split h p).resolve_left (RationalProgram.clip w e l).1
  exact (RelationalTail.split f q).resolve_right r.2

abbrev Four (k : Int) := 2*(2*k)
abbrev Eight (k : Int) := 2*Four k
abbrev Cost (k : Int) := Four (Eight k)

-- Any positive gap in the first marginal forces a reversed gap
-- for EVERY independent retagging of the other marginal on these trees.
theorem forces (c : Cauchy (read F J X Y)) (hk : 0<k) :
    ∃ m, ∀ i j : Nat, m≤i → m≤j → ∀ L R S U V W x y p q,
    Link F J (stage i) X Y L R S → Link F J (stage j) X Y U V W →
    Tube (stage i) L x → Tube (stage j) U y →
    Tube (stage i) R p → Tube (stage j) V q →
    Sep k x y → Sep (Cost k) q p := by
  have g (u : Int) (p : 0<u) : 0<2*u ∧ u≤2*u := by
    have e := rightScale p (show (1:Int)≤2 from by decide)
    rw [Int.one_mul] at e
    exact ⟨mulPos (positive 1) p,e⟩
  have a := g _ (g _ hk).1
  have b := g _ a.1
  have d := g _ b.1
  have z := g _ d.1
  obtain ⟨n,e⟩ := oneRep z.1
  change Cost k = stage n at e
  obtain ⟨m,r⟩ := c _ b.1
  refine ⟨n+m,?_⟩
  intro i j mi mj L R S U V W x y p q s t l u v w h
  obtain ⟨x',p',xx,pp,hx⟩ := combine s l v
  obtain ⟨y',q',yy,qq,hy⟩ := combine t u w
  have i' : Cost k≤stage i := e.symm ▸ TubeFTC.stageLe (Nat.le_trans (Nat.le_add_right _ _) mi)
  have j' : Cost k≤stage j := e.symm ▸ TubeFTC.stageLe (Nat.le_trans (Nat.le_add_right _ _) mj)
  have bound := tri b.2 (tri d.2 z.2)
  have t' := shift_gap hk h (RationalProgram.clip a.1 (tri bound i') xx)
    (RationalProgram.clip a.1 (tri bound j') yy)
  have o := r _ _ ⟨j,Nat.le_trans (Nat.le_add_left _ _) mj,hy⟩
    ⟨i,Nat.le_trans (Nat.le_add_left _ _) mi,hx⟩
  have k' := (RelationalTail.split ((shiftSep _ _ p' _).mpr t') (add y' q')).resolve_left o
  rw [symV y' q',symV y' p'] at k'
  have p₀ := RationalProgram.clip z.1 i' pp
  have q₀ := RationalProgram.clip z.1 j' qq
  exact shift_gap b.1 ((shiftSep _ _ _ _).mp k') ⟨q₀.2,q₀.1⟩ ⟨p₀.2,p₀.1⟩

-- Only a one-sided comparison is required. It need not be decidable,
-- furnish a uniform retagging function, or approach a fixed benchmark.
def Cross (F J : Data) (X Y : Point) :=
  ∀ k : Int, 0<k → ∃ m, ∀ i j : Nat, m≤i → m≤j → ∀ L U,
    Mesh F (stage i) X Y L → Mesh F (stage j) X Y U →
    ¬¬∃ R S V W p q, Link F J (stage i) X Y L R S ∧ Link F J (stage j) X Y U V W ∧
       Tube (stage i) R p ∧ Tube (stage j) V q ∧ ¬Sep k q p

theorem recover (c : Cauchy (read F J X Y)) (h : Cross F J X Y) :
    Cauchy (ordinary F X Y) := by
  intro k hk
  obtain ⟨m,d⟩ := forces c hk
  have p (k : Int) (u : 0<k) := mulPos (positive 1) u
  obtain ⟨n,e⟩ := h _ (p _ (p _ (p _ (p _ (p _ hk)))))
  refine ⟨m+n,?_⟩
  rintro y x ⟨j,mj,U,u,v⟩ ⟨i,mi,L,l,t⟩ bad
  apply e i j (Nat.le_trans (Nat.le_add_left _ _) mi) (Nat.le_trans (Nat.le_add_left _ _) mj) _ _ l u
  rintro ⟨R,S,V,W,p,q,s,r,a,b,g⟩
  exact g (d i j (Nat.le_trans (Nat.le_add_right _ _) mi) (Nat.le_trans (Nat.le_add_right _ _) mj)
    _ _ _ _ _ _ _ _ _ _ s r t v a b bad)

#print axioms combine
#print axioms shift_gap
#print axioms forces
#print axioms recover
end Twin
end Spike.Stack
