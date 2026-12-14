import SpikeSupply
set_option autoImplicit false
namespace Spike.Path
open ModulusZone (Value)
open AdjacentSplice (Same)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open RelationalTail (Late Sep Supply Cauchy Family lower_cutoff Lower Upper)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open GaugeReplay (carrySep)
open NamedGraph (Agree)
open PrimitiveIncrement (difference)
open TubeFTC (stageLe)
open RateGate (Ready)
open PiecewiseMesh (pair assemble)
open GridReadout (Tube)
open FamilyFTC (sym shiftSep)
open CutHost (Point rat less)
open RealGrid (guess Partition)
open RealWindow (Span)
open ClosureTag (Inside)
open MovingWindow (atom)
open WindowSlope (le)
variable {a b x y z u v t w : Value} {k i j m : Int} {G : RationalDensity.Graph} {n : Nat}
variable {U V S : Family} {A B X Y Z T : Point} {l r p q : Value} {F J : Data}
theorem weaken (t : Mesh F j X Y S) (hk : 0<k) (kj : k≤j) :
    Mesh F k X Y S := by
  induction t with
  | leaf o f g h =>
    obtain ⟨p,q,x,y,b⟩ := f
    exact .leaf o ⟨p,q,x,y,fun bad => b (tri bad
      (rightScale ((gap _ _).mp (RelationalTail.pos hk bad)) kj))⟩ g h
  | join _ _ s t => exact .join s t

private theorem swapGuess (h : CutHost.Same X Y) (f : Late (guess Y) n v) :
    Late (guess X) n v := by
  obtain ⟨i,j,l,r,a,b,c,d,e⟩ := f
  exact ⟨i,j,l,r,(h _).1.mpr a,(h _).2.mpr b,c,d,e⟩

private theorem ident (X : Point) : CutHost.Same X X :=
  fun _ => ⟨Iff.rfl,Iff.rfl⟩

-- Transport a whole tree without changing any tag, ordinate, degree of
-- fineness or even the rational coefficients allowed in its raw scores.
theorem retarget (t : Mesh F k X Y S) (l : CutHost.Same X A) (r : CutHost.Same Y B) :
    ∃ R, Mesh F k A B R ∧ ∀ n z, Late R n z → Late S n z := by
  induction t generalizing A B with
  | @leaf X Y T Z o f g h =>
    obtain ⟨p,xp,yp⟩ := o
    obtain ⟨u,v,xu,yv,i⟩ := f
    refine ⟨_,.leaf (T:=T) ⟨p,(l _).2.mp xp,(r _).1.mp yp⟩ ⟨u,v,(l _).1.mp xu,(r _).2.mp yv,i⟩
      ⟨fun _ x => g.1 _ ((l _).1.mpr x),fun _ y => g.2 _ ((r _).2.mpr y)⟩ h,?_⟩
    rintro n z ⟨j,m,x,y,w,hx,hy,hw,e⟩
    exact ⟨j,m,x,y,w,swapGuess l hx,swapGuess r hy,hw,e⟩
  | join _ _ f g =>
    obtain ⟨R,u,c⟩ := f l (ident _)
    obtain ⟨S,v,d⟩ := g (ident _) r
    refine ⟨_,.join u v,?_⟩
    rintro n z ⟨j,m,x,y,hx,hy,e⟩
    exact ⟨j,m,x,y,c _ _ hx,d _ _ hy,e⟩

theorem change (l : CutHost.Same X A) (r : CutHost.Same Y B) (s : Late (ordinary F X Y) n v) :
    Late (ordinary F A B) n v := by
  obtain ⟨i,w,S,p,j,f⟩ := s
  obtain ⟨R,u,g⟩ := retarget p l r
  exact ⟨i,w,R,u,j,fun _ h => f _ (g _ _ h)⟩

private theorem refineTube (hk : 0<k) (kj : k≤j) (t : Tube j S v) : Tube k S v :=
  let ⟨n,f⟩ := t
  ⟨n,fun _ g => RationalProgram.clip hk kj (f _ g)⟩

-- Any pair of late readings at independently chosen fine scales is
-- literally a late whole reading, with factor two for the two error tubes.
theorem threshold (n : Nat) :
    ∃ m, n≤m ∧ ∀ (F : Data) X Y Z z, Late (pair (ordinary F X Y) (ordinary F Y Z)) m z →
      Late (ordinary F X Z) n z := by
  obtain ⟨d,w⟩ := oneRep (show 0<2*stage n from mulPos (positive 1) (positive n))
  have g : 2*stage n ≤ stage d := w.symm ▸ refl _
  refine ⟨n+d,Nat.le_add_right _ _,?_⟩
  rintro F X Y Z z ⟨m,p,v,w,⟨i,mi,S,s,f⟩,⟨j,mj,U,t,h⟩,rfl⟩
  have e := stageLe (Nat.le_trans (Nat.le_add_right _ _) p)
  have a' := tri g (stageLe (Nat.le_trans (Nat.le_add_left _ _) p))
  have k := mulPos (positive 1) (positive n)
  exact ⟨n,Nat.le_refl _,pair S U,.join
    (weaken s (positive n) (tri e (stageLe mi))) (weaken t (positive n) (tri e (stageLe mj))),
    RealJoin.combine (refineTube k (tri a' (stageLe mi)) f) (refineTube k (tri a' (stageLe mj)) h)⟩


-- A single threshold works simultaneously for every represented
-- positive subwindow. A hypothetical violation would itself rule out
-- each missing strict exterior cap, which is enough to retarget.
theorem uniform (w : Ready (ordinary F (rat a) (rat b))) (hk : 0<k) :
    ∃ n, ∀ X Y, Span a b X Y → ∀ x y, Late (ordinary F X Y) n x →
      Late (ordinary F X Y) n y → ¬Sep k y x := by
  obtain ⟨m,f⟩ := w.2 _ hk
  obtain ⟨i,mi,g⟩ := threshold m
  obtain ⟨j,ij,h⟩ := threshold i
  refine ⟨j,?_⟩
  intro X Y e x y vx vy bad
  have early (u v : Value) (x' : Late (ordinary F (rat a) Y) i u)
      (y' : Late (ordinary F (rat a) Y) i v) (z : Sep k v u) : False := by
    have no : ¬less Y (rat b) := by
      intro p
      obtain ⟨q,t⟩ := supply w.1 (show Span a b Y (rat b) from
        ⟨fun r l => CutHost.left.mp (CutHost.trans (CutHost.left.mpr (e.1 r l)) e.2.1),
         p,fun _ h => h⟩) i
      exact f _ _ (g _ _ _ _ _ (assemble x' t)) (g _ _ _ _ _ (assemble y' t))
        ((shiftSep v u q k).mpr z)
    have r := CutHost.tight no (fun b => let ⟨p,bp,yp⟩ := b; Y.core.apart _ yp (e.2.2 p bp))
    exact f u v (lower_cutoff mi (change (ident _) r x')) (lower_cutoff mi (change (ident _) r y')) z
  have no : ¬less (rat a) X := by
    intro p
    obtain ⟨q,t⟩ := supply w.1 (show Span a b (rat a) X from
      ⟨fun _ h => h,p,fun r h => CutHost.right.mp (CutHost.trans e.2.1 (CutHost.right.mpr (e.2.2 r h)))⟩) j
    apply early _ _ (h _ _ _ _ _ (assemble t vx)) (h _ _ _ _ _ (assemble t vy))
    rw [sym q y,sym q x]
    exact (shiftSep y x q k).mpr bad
  have l := CutHost.tight (X:=X) (Y:=rat a) (fun p => let ⟨q,xq,qa⟩ := p; X.core.apart _ (e.1 q qa) xq) no
  exact early x y (lower_cutoff ij (change l (ident _) vx)) (lower_cutoff ij (change l (ident _) vy)) bad

theorem restriction (w : Ready (ordinary F (rat a) (rat b))) (e : Span a b X Y) :
    Ready (ordinary F X Y) := by
  refine ⟨supply w.1 e,?_⟩
  intro k hk
  obtain ⟨i,g⟩ := uniform w hk
  exact ⟨i,g X Y e⟩

#print axioms retarget
#print axioms change
#print axioms threshold
#print axioms uniform
#print axioms restriction
end Spike.Path
