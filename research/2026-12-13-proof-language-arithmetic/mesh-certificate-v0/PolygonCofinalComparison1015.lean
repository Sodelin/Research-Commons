import PolygonReceiptComparison1010
set_option autoImplicit false
namespace PolygonCofinalComparison1015
open ModulusZone (Value)
open PlanarFTC (Vector Box)
open PlanarAlgebra (EqV)
open PolygonMesh (Path)
open PolygonChord (Read)
open StepMesh (Grid)
open SegmentMesh (coord)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same)
open MovingWindow (Near)
open RelationalTail (Sep)
open PolygonReceiptComparison1010 (Controls Coherent)
variable {a b c d : Value} {z w x y E F : Vector} {s t k : Int}
variable {P : Path a b z w} {Q : Path c d x y}

private theorem left_bound {u v : Int} (h : 0≤v) : u≤u+v := by
  have e := orderJoin (refl u) h
  rwa [Int.add_zero] at e

private theorem right_bound {u v : Int} (h : 0≤u) : v≤u+v := by
  have e := orderJoin h (refl v)
  rwa [comm 0 v,Int.add_zero] at e

private theorem add_pos {u v : Int} (h : 0<u) (p : 0<v) : 0<u+v := by
  apply weakStrict (weak h)
  apply (gap _ _).mpr
  rw [Int.sub_eq_add_neg,comm u v,asc,PairArithmetic.inverse,Int.add_zero]
  exact p

private theorem flip {u v : Vector} (h : Box k u v) : Box k v u :=
  ⟨⟨h.1.2,h.1.1⟩,⟨h.2.2,h.2.1⟩⟩

private theorem join {u v w : Vector} (a : Box (2*k) u v) (b : Box (2*k) v w) :
    Box k u w := ⟨TubeAtlas.near_join a.1 b.1,TubeAtlas.near_join a.2 b.2⟩

private theorem visible {x y : Value} (h : CutAudit.lt x y) : Sep (x.d*y.d) x y := by
  have q := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at q
  exact q

private theorem near_all {u v : Value} (n : ∀ j : Int, 0<j → Near j u v) : Same u v := by
  apply anti
  · apply order
    intro b
    exact (n _ (mulPos v.pos u.pos)).2 (visible b)
  · apply order
    intro b
    exact (n _ (mulPos u.pos v.pos)).1 (visible b)

/-- One pair at an arbitrarily fine requested resolution, not a selector,
    shared grid, or universal all-grid comparison. -/
def Cofinal (s t : Int) (P : Path a b z w) (Q : Path c d x y) :=
  ∀ k : Int, 0<k → ∀ m : Int, ∃ j l, m≤j ∧ m≤l ∧
    ∃ (g : Grid j a b) (h : Grid l c d) (u v : Vector),
      Read s P g u ∧ Read t Q h v ∧ Box k u v

theorem cofinal_iff (p : Controls s P E) (q : Controls t Q F) :
    Cofinal s t P Q ↔ Coherent s t P Q := by
  constructor
  · intro c
    apply (PolygonReceiptComparison1010.iff_gap p q).mpr
    have near (k : Int) (hk : 0<k) : Box k E F := by
      have h2 := mulPos (positive 1) hk
      have h4 := mulPos (positive 1) h2
      obtain ⟨i,hi,hp⟩ := p _ h2
      obtain ⟨l,hl,hq⟩ := q _ h4
      obtain ⟨j,r,ij,lr,g,h,u,v,ru,rv,uv⟩ := c _ h4 (i+l)
      have ie := tri (left_bound (weak hl)) ij
      have le := tri (right_bound (weak hi)) lr
      exact join (flip ((hp j ie g).2 u ru)) (join uv ((hq r le h).2 v rv))
    exact ⟨near_all (fun j hj=>(near j hj).1),near_all (fun j hj=>(near j hj).2)⟩
  · intro h k hk m
    obtain ⟨i,hi,hp⟩ := p _ hk
    obtain ⟨l,hl,hq⟩ := q _ hk
    obtain ⟨r,hr,agree⟩ := h k hk
    let top := if m≤i+l+r then i+l+r else m
    have below : i+l+r≤top := by
      unfold top
      by_cases e : m≤i+l+r
      · rw [if_pos e]
        exact refl _
      · rw [if_neg e]
        exact order (fun b=>e (weak b))
    have mt : m≤top := by
      unfold top
      by_cases e : m≤i+l+r
      · rwa [if_pos e]
      · rw [if_neg e]
        exact refl _
    have it : i≤top := tri (tri (left_bound (weak hl)) (left_bound (weak hr))) below
    have lt : l≤top := tri (tri (right_bound (weak hi)) (left_bound (weak hr))) below
    have rt : r≤top := tri (right_bound (weak (add_pos hi hl))) below
    obtain ⟨g⟩ := StepMesh.supply (weak (PolygonMesh.ordered P)) top
    obtain ⟨h'⟩ := StepMesh.supply (weak (PolygonMesh.ordered Q)) top
    obtain ⟨u,ru⟩ := (hp top it g).1
    obtain ⟨v,rv⟩ := (hq top lt h').1
    exact ⟨top,top,mt,mt,g,h',u,v,ru,rv,agree top top rt rt g h' u v ru rv⟩

def Polarity (rev : Bool) (k : Int) (u v : Value) :=
  if rev then Sep k v u else Sep k u v

def Separated (s t : Int) (P : Path a b z w) (Q : Path c d x y) :=
  ∃ (i rev : Bool) (k m : Int), 0<k ∧ 0<m ∧
    ∀ j l, m≤j → m≤l → ∀ (g : Grid j a b) (h : Grid l c d) u v,
      Read s P g u → Read t Q h v → Polarity rev k (coord i u) (coord i v)

private theorem coordinate {u v : Vector} (i : Bool) (h : Box k u v) :
    Near k (coord i u) (coord i v) := by
  cases i
  · exact h.2
  · exact h.1

private theorem ordered_gap {u v U V : Value} (s : Sep k U V)
    (a : Near (2*k) U u) (b : Near (2*(2*k)) v V) :
    Sep (2*(2*k)) u v :=
  ((RelationalTail.split s u).resolve_left a.1 |> fun t=>RelationalTail.split t v).resolve_right b.1

private theorem eventual_left (p : Controls s P E) (q : Controls t Q F)
    (i : Bool) (hk : 0<k) (e : Sep k (coord i E) (coord i F)) : Separated s t P Q := by
  have h2 := mulPos (positive 1) hk
  have h4 := mulPos (positive 1) h2
  obtain ⟨a,ha,hp⟩ := p _ h2
  obtain ⟨b,hb,hq⟩ := q _ h4
  refine ⟨i,false,_,a+b,h4,add_pos ha hb,?_⟩
  intro j l hj hl g h u v A B
  have ej := tri (left_bound (weak hb)) hj
  have el := tri (right_bound (weak ha)) hl
  exact ordered_gap e (coordinate i (flip ((hp j ej g).2 u A))) (coordinate i ((hq l el h).2 v B))

private theorem swap (e : Separated t s Q P) : Separated s t P Q := by
  obtain ⟨i,rev,k,m,hk,hm,h⟩ := e
  refine ⟨i,!rev,k,m,hk,hm,?_⟩
  intro j l hj hl g q u v U V
  have t := h l j hl hj q g v u V U
  cases rev <;> exact t

theorem distinct_separates (p : Controls s P E) (q : Controls t Q F)
    (e : ¬EqV E F) : Separated s t P Q := by
  by_cases a : E.1.v*F.1.d<F.1.v*E.1.d
  · exact eventual_left p q true (mulPos E.1.pos F.1.pos) (visible a)
  by_cases b : F.1.v*E.1.d<E.1.v*F.1.d
  · exact swap (eventual_left q p true (mulPos F.1.pos E.1.pos) (visible b))
  by_cases c : E.2.v*F.2.d<F.2.v*E.2.d
  · exact eventual_left p q false (mulPos E.2.pos F.2.pos) (visible c)
  by_cases d : F.2.v*E.2.d<E.2.v*F.2.d
  · exact swap (eventual_left q p false (mulPos F.2.pos E.2.pos) (visible d))
  exact False.elim (e ⟨anti (order b) (order a),anti (order d) (order c)⟩)

theorem separated_excludes (e : Separated s t P Q) : ¬Cofinal s t P Q := by
  intro cf
  obtain ⟨i,rev,k,m,hk,_,h⟩ := e
  obtain ⟨j,l,hj,hl,g,q,u,v,U,V,c⟩ := cf k hk m
  have r := coordinate i c
  have e := h j l hj hl g q u v U V
  cases rev
  · exact r.1 e
  · exact r.2 e

theorem separated_iff_distinct (p : Controls s P E) (q : Controls t Q F) :
    Separated s t P Q ↔ ¬EqV E F :=
  ⟨fun e eq=>separated_excludes e ((cofinal_iff p q).mpr ((PolygonReceiptComparison1010.iff_gap p q).mpr eq)),
    distinct_separates p q⟩

#print axioms distinct_separates
#print axioms separated_excludes
#print axioms separated_iff_distinct
#print axioms cofinal_iff
end PolygonCofinalComparison1015
