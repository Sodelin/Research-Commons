import SpikeTwin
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

theorem joint (s : Supply (read F J X Y)) :
    Exact (ordinary F X Y) (ordinary J X Y) (read F J X Y) := by
  intro n
  obtain ⟨_,m,nm,L,R,S,h,_⟩ := s n
  obtain ⟨p,q,c,t⟩ := unzip h
  obtain ⟨i,f⟩ := center (ready p).2 (positive m)
  obtain ⟨j,g⟩ := center (ready q).2 (positive m)
  obtain ⟨o,a⟩ := center c.2 (positive m)
  obtain ⟨x,y,z,l,r,v,e⟩ := t ((i+j)+o)
  exact ⟨x,y,⟨m,nm,L,p,f _ (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) l)⟩,
    ⟨m,nm,R,q,g _ (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) r)⟩,
    m,nm,L,R,S,h,retube e (a _ (lower_cutoff (Nat.le_add_left _ _) v))⟩


theorem supplied :
    Supply (read F J X Y) ↔ Supply (ordinary F X Y) ∧ Supply (ordinary J X Y) := by
  constructor
  · intro s
    have p := joint s
    exact ⟨fun n => let ⟨x,_,l,_,_⟩ := p n; ⟨x,l⟩,
           fun n => let ⟨_,y,_,r,_⟩ := p n; ⟨y,r⟩⟩
  rintro ⟨f,g⟩ n
  obtain ⟨_,m,nm,L,h,_⟩ := f n
  obtain ⟨R,S,t⟩ := align g h (fun _ i => i) (fun _ i => i)
  obtain ⟨v,d⟩ := TubeDivision.possible (unzip t).2.2.1 (positive m)
  exact ⟨v,m,nm,L,R,S,t,d⟩

theorem split_read (h : read F J X Y n v) :
    ∃ x y, ordinary F X Y n x ∧ ordinary J X Y n y ∧ Near (stage n) v (add x y) := by
  obtain ⟨L,R,S,p,i,a⟩ := h
  obtain ⟨l,r,_,t⟩ := unzip p
  obtain ⟨j,f⟩ := center (ready l).2 (positive n)
  obtain ⟨o,g⟩ := center (ready r).2 (positive n)
  obtain ⟨x,y,z,h₁,h₂,h₃,e⟩ := t ((j+o)+i)
  obtain ⟨d,c⟩ := a z (lower_cutoff (Nat.le_add_left _ _) h₃)
  exact ⟨x,y,⟨L,l,f _ (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) h₁)⟩,
    ⟨R,r,g _ (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) h₂)⟩,
    fun b => d (carrySep rfl e.symm b),fun b => c (carrySep e.symm rfl b)⟩

theorem sum_cauchy (f : Cauchy (ordinary F X Y)) (g : Cauchy (ordinary J X Y)) :
    Cauchy (read F J X Y) := by
  intro k hk
  have v := mulPos (positive 1) hk
  have w := mulPos (positive 1) v
  obtain ⟨m,e⟩ := oneRep w
  obtain ⟨n,h⟩ := PiecewiseMesh.close f g _ w
  refine ⟨m+n,?_⟩
  rintro x y ⟨i,pi,u⟩ ⟨j,pj,t⟩ bad
  obtain ⟨p,q,b,c,r⟩ := split_read u
  obtain ⟨s,z,d,a,l⟩ := split_read t
  have left : 2*(2*k) ≤ stage i := e.symm ▸ TubeFTC.stageLe (Nat.le_trans (Nat.le_add_right _ _) pi)
  have right : 2*(2*k) ≤ stage j := e.symm ▸ TubeFTC.stageLe (Nat.le_trans (Nat.le_add_right _ _) pj)
  have hi := Nat.le_trans (Nat.le_add_left _ _) pi
  have hj := Nat.le_trans (Nat.le_add_left _ _) pj
  have near : Near (2*(2*k)) (add p q) (add s z) :=
    ⟨h _ _ (assemble ⟨j,hj,d⟩ ⟨j,hj,a⟩) (assemble ⟨i,hi,b⟩ ⟨i,hi,c⟩),
     h _ _ (assemble ⟨i,hi,b⟩ ⟨i,hi,c⟩) (assemble ⟨j,hj,d⟩ ⟨j,hj,a⟩)⟩
  have zz := rightScale v (show (1:Int)≤2 from by decide)
  rw [Int.one_mul] at zz
  have t' := RationalProgram.clip v (tri zz right) l
  exact (chain (chain (RationalProgram.clip w left r) near) ⟨t'.2,t'.1⟩).2 bad


theorem linear (f : Ready (ordinary F X Y)) (g : Ready (ordinary J X Y)) :
    Ready (read F J X Y) ∧ PlusCuts (ordinary F X Y) (ordinary J X Y) (read F J X Y) := by
  have h := supplied.mpr (And.intro f.1 g.1)
  have t := sum_cauchy f.2 g.2
  exact ⟨⟨h,t⟩,(PureSeam.exact_cuts (joint h) f.2 g.2 t).2.2.2⟩

theorem embeds (t : Late (ordinary (superpose F J) X Y) n v) : Late (read F J X Y) n v := by
  obtain ⟨i,h,S,g,c⟩ := t
  obtain ⟨L,R,d⟩ := same_site g
  exact ⟨i,h,L,R,S,d,c⟩

theorem common (f : Cauchy (ordinary F X Y)) (g : Cauchy (ordinary J X Y))
    (s : Supply (ordinary (superpose F J) X Y)) :
    Agree (ordinary (superpose F J) X Y) (read F J X Y) :=
  Path.cofinal s (fun n => let ⟨v,t⟩ := s n; ⟨v,embeds t⟩)
    (sum_cauchy f g) (Spike.Stack.sum_cauchy f g) (fun _ _ => embeds)

#print axioms joint
#print axioms supplied
#print axioms split_read
#print axioms sum_cauchy
#print axioms linear
#print axioms embeds
#print axioms common
end Twin
end Spike.Stack
