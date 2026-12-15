import SpikeAnchor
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


open RelationalTail (Below)
open AdjacentSplice (delta)
variable {C D M N : Point} {P Q H I' : Family → Prop}

structure Dom (L R : Family) : Prop where
  lo : Ready L
  hi : Ready R
  bound : Below L R

theorem stay (l : Ready L) : Dom L L := ⟨l,l,l.2⟩

theorem plus_ready (l : Ready L) (r : Ready R) : Ready (pair L R) :=
  ⟨PiecewiseMesh.supply.mpr ⟨l.1,r.1⟩,PiecewiseMesh.close l.2 r.2⟩

theorem Dom.chain (f : Dom L R) (g : Dom R S) : Dom L S := by
  refine ⟨f.lo,g.hi,?_⟩
  intro k hk
  have d := mulPos (positive 1) hk
  obtain ⟨i,l⟩ := f.bound _ d
  obtain ⟨j,r⟩ := g.bound _ d
  obtain ⟨z,t⟩ := f.hi.1 (i+j)
  refine ⟨i+j,?_⟩
  intro x y u v h
  exact (RelationalTail.split h z).elim
    (r _ _ (lower_cutoff (Nat.le_add_left _ _) t) (lower_cutoff (Nat.le_add_left _ _) v))
    (l _ _ (lower_cutoff (Nat.le_add_right _ _) u) (lower_cutoff (Nat.le_add_right _ _) t))

theorem Dom.sum (f : Dom L R) (g : Dom U V) : Dom (pair L U) (pair R V) := by
  refine ⟨plus_ready f.lo g.lo,plus_ready f.hi g.hi,?_⟩
  intro k hk
  have d := mulPos (positive 1) hk
  obtain ⟨i,l⟩ := f.bound _ d
  obtain ⟨j,r⟩ := g.bound _ d
  refine ⟨i+j,?_⟩
  rintro _ _ ⟨m,a,x,y,u,v,rfl⟩ ⟨n,b,w,z,p,q,rfl⟩ h
  have o := (RelationalTail.split h (add x z)).resolve_left (fun t =>
    l _ _ (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) a) u)
      (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) b) p) ((shiftSep _ _ _ _).mp t))
  rw [symV x z,symV x y] at o
  exact r _ _ (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) a) v)
    (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) b) q) ((shiftSep _ _ _ _).mp o)

theorem cofinal_dom (l : Ready L) (r : Ready R)
    (e : ∀ n, ∃ x y, Late L n x ∧ Late R n y ∧ le x y) : Dom L R := by
  refine ⟨l,r,PositiveComparison.closed l.2 r.2 ?_⟩
  rintro ⟨k,h,n,d⟩
  obtain ⟨x,y,a,b,p⟩ := e n
  exact noLt p (RelationalTail.pos h (d y x b a))

theorem rotate_sum (l : Ready L) (r : Ready R) (s : Ready S) :
    Dom (pair (pair L R) S) (pair L (pair R S)) ∧
    Dom (pair L (pair R S)) (pair (pair L R) S) := by
  have p := plus_ready (plus_ready l r) s
  have q := plus_ready l (plus_ready r s)
  constructor
  · apply cofinal_dom p q
    intro n
    obtain ⟨x,a⟩ := l.1 n
    obtain ⟨y,b⟩ := r.1 n
    obtain ⟨z,c⟩ := s.1 n
    exact ⟨_,_,assemble (assemble a b) c,assemble a (assemble b c),by rw [assoc]; exact refl _⟩
  apply cofinal_dom q p
  intro n
  obtain ⟨x,a⟩ := l.1 n
  obtain ⟨y,b⟩ := r.1 n
  obtain ⟨z,c⟩ := s.1 n
  exact ⟨_,_,assemble a (assemble b c),assemble (assemble a b) c,by rw [assoc]; exact refl _⟩

theorem mono (h : less X Y) (e : ¬less B A) : Dom (score X Y A) (score X Y B) := by
  apply cofinal_dom (RealGrid.weight _ _ _) (RealGrid.weight _ _ _)
  intro n
  obtain ⟨z,l,r⟩ := h
  obtain ⟨i,f⟩ := RealGrid.right l
  obtain ⟨j,g⟩ := RealGrid.left r
  obtain ⟨x,p⟩ := RealGrid.supply X (n+i)
  obtain ⟨y,q⟩ := RealGrid.supply Y (n+j)
  have xy := TubePatch.smaller (f _ (lower_cutoff (Nat.le_add_left _ _) p))
    (weak (g _ (lower_cutoff (Nat.le_add_left _ _) q)))
  obtain ⟨_,a,b,aa,ab,w,_⟩ := ClosureTag.exists_estimate A (positive n)
  obtain ⟨_,c,d,bc,bd,v,_⟩ := ClosureTag.exists_estimate B (positive n)
  have ad : le a d := order (fun t => e ⟨d,bd,CutAudit.down A.core (weak t) aa⟩)
  have u : Late (guess A) n a := ⟨n,Nat.le_refl _,a,b,aa,ab,w,refl _,weak (CutAudit.separated A.core aa ab)⟩
  have o : Late (guess B) n d := ⟨n,Nat.le_refl _,c,d,bc,bd,v,weak (CutAudit.separated B.core bc bd),refl _⟩
  have hx := lower_cutoff (Nat.le_add_right _ _) p
  have hy := lower_cutoff (Nat.le_add_right _ _) q
  refine ⟨area x y a,area x y d,⟨n,Nat.le_refl _,x,y,a,hx,hy,u,rfl⟩,
    ⟨n,Nat.le_refl _,x,y,d,hx,hy,o,rfl⟩,?_⟩
  have h : 0<delta y x := (gap _ _).mp xy
  have m := scale h (scale (mulPos y.pos x.pos) ad)
  dsimp only [le,area]
  simp only [slide,timesComm,SignedOrderCore.switch] at m ⊢
  exact m

theorem split_score (X Y Z T : Point) :
    Dom (score X Z T) (pair (score X Y T) (score Y Z T)) ∧
    Dom (pair (score X Y T) (score Y Z T)) (score X Z T) := by
  have l := RealGrid.weight X Z T
  have r := plus_ready (RealGrid.weight X Y T) (RealGrid.weight Y Z T)
  have g : ∀ n, ∃ x y, Late (score X Z T) n x ∧
      Late (pair (score X Y T) (score Y Z T)) n y ∧ Same y x := by
    intro n
    obtain ⟨x,a⟩ := RealGrid.supply X n
    obtain ⟨y,b⟩ := RealGrid.supply Y n
    obtain ⟨z,c⟩ := RealGrid.supply Z n
    obtain ⟨t,d⟩ := RealGrid.supply T n
    have i : Late (score X Y T) n (area x y t) := ⟨n,Nat.le_refl _,x,y,t,a,b,d,rfl⟩
    have j : Late (score Y Z T) n (area y z t) := ⟨n,Nat.le_refl _,y,z,t,b,c,d,rfl⟩
    exact ⟨area x z t,_,⟨n,Nat.le_refl _,x,z,t,a,c,d,rfl⟩,assemble i j,GaugeLedger.telescope _ _ _ _⟩
  exact ⟨cofinal_dom l r (fun n => let ⟨x,y,p,q,t⟩ := g n; ⟨x,y,p,q,asle t.symm⟩),
    cofinal_dom r l (fun n => let ⟨x,y,p,q,t⟩ := g n; ⟨y,x,q,p,asle t⟩)⟩

#print axioms stay
#print axioms plus_ready
#print axioms Dom.chain
#print axioms Dom.sum
#print axioms cofinal_dom
#print axioms rotate_sum
#print axioms mono
#print axioms split_score
end Twin
end Spike.Stack
