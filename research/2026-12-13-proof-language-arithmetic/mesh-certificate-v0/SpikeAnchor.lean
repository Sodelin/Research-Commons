import SpikePin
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

theorem promote_right (e : ∀ T Z, K T Z → J T Z)
    (p : Link F K k X Y L R S) : Link F J k X Y L R S := by
  induction p with
  | leaf h d a b c f g => exact .leaf h d a b c (e _ _ f) g
  | join _ _ l r => exact .join l r

theorem commutes (F J : Data) (X Y : Point) (n : Nat) (v : Value) :
    read F J X Y n v → read J F X Y n v := by
  rintro ⟨L,R,S,p,f⟩
  exact ⟨R,L,S,swap p,f⟩

theorem switch (e : Cauchy (read F J X Y)) : Cauchy (read J F X Y) := by
  intro k hk
  obtain ⟨m,h⟩ := e _ hk
  refine ⟨m,?_⟩
  rintro x y ⟨i,l,p⟩ ⟨j,r,q⟩
  exact h x y ⟨i,l,commutes _ _ _ _ _ _ p⟩ ⟨j,r,commutes _ _ _ _ _ _ q⟩

-- At each accuracy a different dense subgraph is allowed.
-- Its arbitrary eligible readings need only be Cauchy to that accuracy.
def Anchor (J : Data) (X Y : Point) :=
  ∀ k : Int, 0<k → ∃ K : Data, (∀ T Z, K T Z → J T Z) ∧
    Supply (ordinary K X Y) ∧ ∃ m, ∀ x y,
    Late (ordinary K X Y) m x → Late (ordinary K X Y) m y → ¬Sep k y x

theorem subgraph (e : ∀ T Z, K T Z → J T Z) (r : Ready (ordinary K X Y)) :
    Anchor J X Y := fun _ hk => ⟨K,e,r.1,r.2 _ hk⟩

theorem benchmark (h : Anchor J X Y) : Cross F J X Y := by
  intro k hk
  obtain ⟨K,e,s,m,c⟩ := h k hk
  refine ⟨m,?_⟩
  intro i j mi mj L U l u bad
  obtain ⟨R,S,r⟩ := align s l (fun _ i => i) (fun _ i => i)
  obtain ⟨V,W,v⟩ := align s u (fun _ i => i) (fun _ i => i)
  have a := (unzip r).2.1
  have b := (unzip v).2.1
  obtain ⟨p,d⟩ := TubeDivision.possible (ready a) (positive i)
  obtain ⟨q,g⟩ := TubeDivision.possible (ready b) (positive j)
  exact bad ⟨R,S,V,W,p,q,promote_right e r,promote_right e v,d,g,
    c p q ⟨i,mi,R,a,d⟩ ⟨j,mj,V,b,g⟩⟩

-- A one-sided retag comparison for J suffices: recovering F first
-- produces a benchmark for the opposite implication automatically.
theorem converse (p : Ready (read F J X Y)) (h : Cross F J X Y) :
    Ready (ordinary F X Y) ∧ Ready (ordinary J X Y) := by
  have f : Ready (ordinary F X Y) := ⟨(supplied.mp p.1).1,recover p.2 h⟩
  exact ⟨f,(supplied.mp p.1).2,recover (switch p.2)
    (benchmark (subgraph (fun _ _ i => i) f))⟩

theorem criterion_cross (p : Ready (read F J X Y)) :
    Cross F J X Y ↔ Ready (ordinary F X Y) ∧ Ready (ordinary J X Y) :=
  ⟨converse p,fun h => benchmark (subgraph (fun _ _ i => i) h.2)⟩

theorem criterion_anchor :
    Ready (read F J X Y) ∧ Anchor J X Y ↔
    Ready (ordinary F X Y) ∧ Ready (ordinary J X Y) :=
  ⟨fun h => converse h.1 (benchmark h.2),
   fun h => ⟨(linear h.1 h.2).1,subgraph (fun _ _ i => i) h.2⟩⟩


-- The third score in the hypothesis is irrelevant: Link F F
-- simply witnesses two independently tagged copies of the same cells.
theorem pin (s : Supply (ordinary J A B)) (h : Link F F k X Y L U S)
    (left : ∀ p, X.U p → A.U p) (right : ∀ q, Y.L q → B.L q) :
    ∃ R V W, Link F J k X Y L R V ∧ Link F J k X Y U R W := by
  induction h with
  | @leaf X Y T C D E Z o f t g z d _ =>
    obtain ⟨x,l,r⟩ := o
    obtain ⟨y,yx,a⟩ := X.core.right x l
    obtain ⟨P,Q,i,j,h⟩ := Path.interior_tag s (left _ a) yx (right _ r)
    have e : Tagged X P Y :=
      ⟨fun _ u => CutAudit.down P.core (weak (CutAudit.separated X.core u a)) i,
       fun _ u => CutAudit.up P.core (weak (CutAudit.separated Y.core r u)) j⟩
    obtain ⟨R,b⟩ := adds C Q
    obtain ⟨W,c⟩ := adds D Q
    exact ⟨_,_,_,.leaf ⟨x,l,r⟩ f t g e h b,.leaf ⟨x,l,r⟩ f z d e h c⟩
  | @join X Y Z _ _ _ _ _ _ l r f g =>
    obtain ⟨p,xp,yp⟩ := ordered (unzip l).1
    obtain ⟨q,yq,zq⟩ := ordered (unzip r).1
    obtain ⟨_,_,_,a,b⟩ := f left (fun _ u =>
      right _ (CutAudit.down Z.core (weak (CutAudit.separated Y.core u yq)) zq))
    obtain ⟨_,_,_,c,d⟩ := g (fun _ v =>
      left _ (CutAudit.up X.core (weak (CutAudit.separated Y.core yp v)) xp)) right
    exact ⟨_,_,_,.join a c,.join b d⟩

theorem diameter (c : Cauchy (read F J X Y)) (s : Supply (ordinary J X Y))
    (hk : 0<k) : ∃ m, ∀ n, m≤n → ∀ L U S x y,
    Link F F (stage n) X Y L U S →
    Tube (stage n) L x → Tube (stage n) U y → ¬Sep k x y := by
  obtain ⟨m,d⟩ := forces c hk
  refine ⟨m,?_⟩
  intro n i L U S x y t l u bad
  obtain ⟨R,V,W,p,q⟩ := pin s t (fun _ e => e) (fun _ e => e)
  obtain ⟨v,h⟩ := TubeDivision.possible (ready (unzip p).2.1) (positive n)
  have e := d n n i i _ _ _ _ _ _ _ _ v v p q l u h h bad
  have a (k : Int) (z : 0<k) := mulPos (positive 1) z
  exact noLt (refl _) (RelationalTail.pos (a _ (a _ (a _ (a _ (a _ hk))))) e)

#print axioms pin
#print axioms diameter

#print axioms promote_right
#print axioms commutes
#print axioms switch
#print axioms subgraph
#print axioms benchmark
#print axioms converse
#print axioms criterion_cross
#print axioms criterion_anchor
end Twin
end Spike.Stack
