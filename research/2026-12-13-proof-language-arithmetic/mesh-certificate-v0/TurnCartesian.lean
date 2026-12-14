import TurnPolar
set_option autoImplicit false
namespace TurnFlux
open SignedOrderCore PairArithmetic
open ChartOrder (Positive precision)
open ChartChord (Site)
open CircleChart (Vertex UnitVertex sq)
open RealTurn (Circle Sample embed)
open TurnPair (Raw det product)
variable {P Q A B : Vertex} {S T : Site} {k m x y a b : Int}

variable {U V : Vertex} {C D : Site} {t l : Int}
open CutHost (Point less)
open CircleSigned (Snap)
open ModulusZone (Value)
open RelationalTail (Sep)
variable {X Y : Point} {r : Value}

def Receipt (S T : Site) := ∃ k : Int, 0<k ∧ ∃ P Q,
  Sample (precision (2*k)) S P ∧ Sample (precision (2*k)) T Q ∧ Far k P Q

private theorem obs (e : less X Y ∨ less Y X) :
    ∃ k : Int, 0<k ∧ ∀ x y, Snap k X x → Snap k Y y → Wide k x y := by
  rcases e with h|h
  · obtain ⟨k,p,f⟩ := ChartOrder.apart h
    exact ⟨k,p,fun x y a b => .inl (f x y a b)⟩
  obtain ⟨k,p,f⟩ := ChartOrder.apart h
  exact ⟨k,p,fun x y a b => .inr (f y x b a)⟩

def component (S : Site) (i : Bool) := if i then S.y else S.x
theorem lower (a : Sample (precision (2*k)) S P) (hk : 0<k) (i : Bool) :
    Snap k (component S i) (RealTurn.coord i P) := by
  have v : k≤precision (2*k) := by
    have t := enough hk (positive 31)
    unfold precision
    rw [←slide,←slide,←slide,←slide]
    exact t
  cases i
  · exact CircleSigned.trim hk v a.2.1
  exact CircleSigned.trim hk v a.2.2

theorem measure (s : Circle S) (t : Circle T) (e : Apart (opposite S) T) : Receipt S T := by
  have w : ∃ i : Bool, less (component (opposite S) i) (component T i) ∨
      less (component T i) (component (opposite S) i) := by
    rcases e with h|h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  obtain ⟨i,h⟩ := w
  obtain ⟨k,p,r⟩ := obs h
  have f := ChartOrder.prec (mulPos (positive 1) p)
  obtain ⟨P,a⟩ := RealTurn.dense s _ f
  obtain ⟨Q,b⟩ := RealTurn.dense t _ f
  exact ⟨k,p,P,Q,a,b,radius i (r _ _ (lower (opposite_sample a) p i) (lower b p i))⟩

def normal (P : Vertex) : Vertex := ⟨perp P,P.den,P.pos⟩

theorem normal_unit (p : UnitVertex P) : UnitVertex (normal P) := by
  change P.num.2*P.num.2+(-P.num.1)*(-P.num.1)=_
  rw [timesNeg,timesComm (-_),timesNeg,Int.neg_neg,comm]
  exact p

theorem normal_dot (P Q : Vertex) : det (normal P).num Q.num=dot P Q := by
  dsimp only [normal,perp,det,dot]
  rw [timesComm (-_),timesNeg,Int.sub_eq_add_neg,Int.neg_neg,comm,timesComm Q.num.1]

theorem normal_self (p : UnitVertex P) : hit 2 (normal P) P := by
  rw [hit,normal_dot]
  change P.den*P.den≤2*TurnPair.norm P.num
  rw [show TurnPair.norm P.num=P.den*P.den from p]
  exact enough (mulPos P.pos P.pos) (positive 1)

theorem interpret (r : Receipt S T) : Short S T := by
  obtain ⟨k,h,P,Q,p,q,z⟩ := r
  have w := mulPos (positive 1) h
  rcases polar p.1 q.1 h z with b|b
  · have f := RealTurn.fix (normal_unit p.1) (ChartOrder.prec w)
    have u := rightScale (positive 1) (show 1≤k from h)
    rw [Int.one_mul,timesComm k] at u
    have g : hit 2 (normal P) Q := by rw [hit,normal_dot];exact b
    exact .inr ⟨_,true,RealTurn.embedded (normal_unit p.1),
      realize w f p (enlarge_hit (positive 1) u (normal_self p.1)),
      realize w f q (enlarge_hit (positive 1) u g)⟩
  exact .inl (b.imp (realize w p q) (realize w q p))

theorem cartesian (s : Circle S) (t : Circle T) : Short S T ↔ Apart (opposite S) T :=
  ⟨required s,fun e => interpret (measure s t e)⟩

theorem observed (s : Circle S) (t : Circle T) : Short S T ↔ Receipt S T :=
  ⟨fun h => measure s t (required s h),interpret⟩

def Clear (n : Nat) (F : Vertices) :=
  ∀ j, j<n → Apart (opposite (F j)) (F (j+1))
variable {n : Nat} {F : Vertices}

theorem precise (c : ∀ j, j≤n → Circle (F j)) : Loose n F ↔ Clear n F :=
  ⟨fun h j l => required (c j (Nat.le_of_lt l)) (h.2 j l),
   fun e => ⟨c,fun j l => (cartesian (c j (Nat.le_of_lt l)) (c _ l)).mpr (e j l)⟩⟩

theorem emission (c : ∀ j, j≤n → Circle (F j)) :
    Clear n F ↔ ∃ k U z, Frame n F k U ∧ softEmit n k U=some z :=
  (precise c).symm.trans (loose_iff c)

#print axioms lower
#print axioms measure
#print axioms interpret
#print axioms cartesian
#print axioms observed
#print axioms precise
#print axioms emission
end TurnFlux
