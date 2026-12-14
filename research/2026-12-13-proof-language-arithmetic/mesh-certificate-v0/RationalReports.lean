import RationalWindow
import RealJoin
set_option autoImplicit false
namespace RationalProgram
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open WindowSlope (le)
open MovingWindow (Near atom)
open PoleFixture (In Box)
open RelationalTail (Sep)
open AdjacentSplice (Same)
open EndpointMotion (add)
open RealLinear (mul)
variable {a b x y z w : Value} {n m k : Int}

open CutHost (Point)
open ClosureTag (Inside Adheres)
open OrdinaryTag (ordinary)
open RealWindow (readings Span)
open RelationalTail (Supply Lower Upper)
open CutShape (IsCut)
open CutAudit (lt)
open RationalDensity (Graph Uniform Dense)
variable {s : Tree} {f : Form} {G : Graph} {T V X Y Z : Point} {p q t : Value}


open AdjacentSplice (delta)
open WindowSlope (area)
open OrdinaryTag (Sum)
open GaugeBalls (low high)
variable {H : Graph} {i j : Int} {v u : Value}

open RelationalTail (Late lower_cutoff)

def Report (a b : Value) (f : Form) (X Y : Point) (k : Int) (v : Value) :=
  ∃ l x y r, Snap X (accuracy a b f k) l x ∧ Snap Y (accuracy a b f k) y r ∧
    v=approx a b f k x y

def Left (a b : Value) (f : Form) (X Y : Point) (p : Value) :=
  ∃ k, 0<k ∧ ∃ v, Report a b f X Y k v ∧ Sep k p v
def Right (a b : Value) (f : Form) (X Y : Point) (p : Value) :=
  ∃ k, 0<k ∧ ∃ v, Report a b f X Y k v ∧ Sep k v p

theorem exists_report (h : Safe a b f) (hk : 0<k) (X Y : Point) :
    ∃ v, Report a b f X Y k v := by
  have ac := exact_precision h hk
  obtain ⟨l,x,c⟩ := available X ac
  obtain ⟨y,r,d⟩ := available Y ac
  exact ⟨_,l,x,y,r,c,d,rfl⟩

theorem all_reports (ab : lt a b) (h : Safe a b f) (hk : 0<k) (g : Samples G a b f)
    (e : Span a b X Y) (w : Report a b f X Y k v)
    (z : Late (readings G a b X Y) (depth a b f k) u) : Near (2*k) v u := by
  obtain ⟨_,_,_,_,c,d,rfl⟩ := w
  exact all_readings ab h hk g e c d z

theorem report_agree (ab : lt a b) (h : Safe a b f) (hk : 0<k)
    (e : Span a b X Y) (w : Report a b f X Y k v) (z : Report a b f X Y k u) :
    Near k v u := by
  obtain ⟨r,t⟩ := RealWindow.supply (full a b f).1 e (depth a b f k)
  have l := all_reports ab h hk (full a b f) e w t
  have r' := all_reports ab h hk (full a b f) e z t
  exact ⟨fun bad => (RelationalTail.split bad r).elim l.1 r'.2,
    fun bad => (RelationalTail.split bad r).elim r'.1 l.2⟩

private theorem hit (ab : lt a b) (h : Safe a b f) (hk : 0<k) (g : Samples G a b f)
    (e : Span a b X Y) (n : Nat) :
    ∃ v u, Report a b f X Y (2*k) v ∧ Late (readings G a b X Y) n u ∧ Near (2*k) v u := by
  have d := mulPos (positive 1) hk
  obtain ⟨v,j⟩ := exists_report h d X Y
  obtain ⟨u,t⟩ := RealWindow.supply g.1 e (n + depth a b f (2*k))
  have q := all_reports ab h d g e j (lower_cutoff (Nat.le_add_left _ _) t)
  have a := rightScale d (show (1:Int)≤2 by decide)
  rw [Int.one_mul] at a
  exact ⟨v,u,j,lower_cutoff (Nat.le_add_right _ _) t,clip d a q⟩

theorem threshold (ab : lt a b) (h : Safe a b f) (g : Samples G a b f)
    (e : Span a b X Y) (p : Value) :
    (Lower (readings G a b X Y) p ↔ Left a b f X Y p) ∧
    (Upper (readings G a b X Y) p ↔ Right a b f X Y p) := by
  constructor
  · constructor
    · rintro ⟨k,hk,n,r⟩
      obtain ⟨v,u,j,q,w⟩ := hit ab h hk g e n
      exact ⟨_,mulPos (positive 1) hk,v,j,(RelationalTail.split (r u q) v).resolve_right w.1⟩
    rintro ⟨k,hk,v,j,r⟩
    exact ⟨_,mulPos (positive 1) hk,depth a b f k,fun u q =>
      (RelationalTail.split r u).resolve_right (all_reports ab h hk g e j q).2⟩
  constructor
  · rintro ⟨k,hk,n,r⟩
    obtain ⟨v,u,j,q,w⟩ := hit ab h hk g e n
    exact ⟨_,mulPos (positive 1) hk,v,j,(RelationalTail.split (r u q) v).resolve_left w.2⟩
  rintro ⟨k,hk,v,j,r⟩
  exact ⟨_,mulPos (positive 1) hk,depth a b f k,fun u q =>
    (RelationalTail.split r u).resolve_left (all_reports ab h hk g e j q).1⟩

theorem exchange {A B : Point} (ex : CutHost.Same X A) (ey : CutHost.Same Y B) :
    Report a b f X Y k v ↔ Report a b f A B k v := by
  constructor
  · rintro ⟨l,x,y,r,⟨l',x',z⟩,⟨y',r',w⟩,e⟩
    exact ⟨l,x,y,r,⟨(ex l).1.mp l',(ex x).2.mp x',z⟩,⟨(ey y).1.mp y',(ey r).2.mp r',w⟩,e⟩
  rintro ⟨l,x,y,r,⟨l',x',z⟩,⟨y',r',w⟩,e⟩
  exact ⟨l,x,y,r,⟨(ex l).1.mpr l',(ex x).2.mpr x',z⟩,⟨(ey y).1.mpr y',(ey r).2.mpr r',w⟩,e⟩

theorem invariant {A B : Point} (ab : lt a b) (h : Safe a b f)
    (g : Samples G a b f) (d : Samples H a b f) (e : Span a b X Y)
    (ex : CutHost.Same X A) (ey : CutHost.Same Y B) (p : Value) :
    (Lower (readings G a b X Y) p ↔ Lower (readings H a b A B) p) ∧
    (Upper (readings G a b X Y) p ↔ Upper (readings H a b A B) p) := by
  obtain ⟨z,xz,zy⟩ := e.2.1
  have r : Span a b A B := ⟨fun q u => (ex q).1.mp (e.1 q u),
    ⟨z,(ex z).2.mp xz,(ey z).1.mp zy⟩,fun q u => (ey q).2.mp (e.2.2 q u)⟩
  obtain ⟨l,u⟩ := threshold ab h g e p
  obtain ⟨l',u'⟩ := threshold ab h d r p
  refine ⟨l.trans (Iff.trans ?_ l'.symm),u.trans (Iff.trans ?_ u'.symm)⟩
  all_goals
    constructor
    · rintro ⟨k,hk,v,j,t⟩; exact ⟨k,hk,v,(exchange ex ey).mp j,t⟩
    rintro ⟨k,hk,v,j,t⟩; exact ⟨k,hk,v,(exchange ex ey).mpr j,t⟩

theorem seam (ab : lt a b) (h : Safe a b f)
    (l : Span a b X Y) (r : Span a b Y Z) (p : Value) :
    (Left a b f X Z p ↔ ∃ q t, Left a b f X Y q ∧ Left a b f Y Z t ∧ lt p (add q t)) ∧
    (Right a b f X Z p ↔ ∃ q t, Right a b f X Y q ∧ Right a b f Y Z t ∧ lt (add q t) p) := by
  have g := full a b f
  obtain ⟨s,c,_⟩ := arbitrary ab g h
  have w : Span a b X Z := ⟨l.1,CutHost.trans l.2.1 r.2.1,r.2.2⟩
  obtain ⟨i,j⟩ := RealJoin.ordinary s c l r p
  obtain ⟨L,U⟩ := threshold ab h g w p
  have t := threshold ab h g l
  have v := threshold ab h g r
  refine ⟨L.symm.trans (i.trans ?_),U.symm.trans (j.trans ?_)⟩
  · constructor
    · rintro ⟨q,z,u,y,e⟩; exact ⟨q,z,(t q).1.mp u,(v z).1.mp y,e⟩
    rintro ⟨q,z,u,y,e⟩; exact ⟨q,z,(t q).1.mpr u,(v z).1.mpr y,e⟩
  constructor
  · rintro ⟨q,z,u,y,e⟩; exact ⟨q,z,(t q).2.mp u,(v z).2.mp y,e⟩
  rintro ⟨q,z,u,y,e⟩; exact ⟨q,z,(t q).2.mpr u,(v z).2.mpr y,e⟩

#print axioms seam
#print axioms exists_report
#print axioms all_reports
#print axioms report_agree
#print axioms threshold
#print axioms exchange
#print axioms invariant
end RationalProgram
