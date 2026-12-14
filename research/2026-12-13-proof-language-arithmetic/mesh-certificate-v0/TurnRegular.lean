import TurnPatch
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
variable {n i : Nat} {X : Vertices} {F : Nat → Vertex} {z : Int}

theorem trimSample (hm : 0<m) (e : m≤k) (f : Sample (precision k) S A) :
    Sample (precision m) S A := by
  have t := positive 1
  have q : precision m ≤ precision k := scale t (scale t (scale t (scale t e)))
  exact ⟨f.1,CircleSigned.trim (ChartOrder.prec hm) q f.2.1,
    CircleSigned.trim (ChartOrder.prec hm) q f.2.2⟩


def Short (S T : Site) :=
  (Positive S T ∨ Positive T S) ∨ ∃ C i, Circle C ∧ Side C S i ∧ Side C T i

def Stop (d : Int) (S T : Site) :=
  ∃ l : Int, 0<l ∧ ∀ k, l≤k → ∀ U A B, UnitVertex U → Sample (precision k) S A →
    Sample (precision k) T B → good d U A → good d U B →
      mark U A=mark U B ∨ good k A B

theorem over (m k : Int) : ∃ l : Int, m≤l ∧ k≤l := by
  by_cases e : m<k
  · exact ⟨k,weak e,refl _⟩
  exact ⟨m,refl _,order e⟩

theorem enough (hm : 0<m) (hk : 0<k) : m≤k*m := by
  have z := rightScale hm (show 1≤k from hk)
  rw [Int.one_mul] at z
  exact z

theorem enlarge (hm : 0<m) (e : m≤k) (h : good m A B) : good k A B :=
  h.imp (enlarge_hit hm e) (enlarge_hit hm e)

theorem guard (h : Positive S T ∨ Positive T S) :
    ∃ m : Int, 0<m ∧ ∀ A B, Sample (precision m) S A →
      Sample (precision m) T B → good m A B := by
  rcases h with p|p
  · obtain ⟨m,w,r⟩ := eventually_hit p
    exact ⟨m,w,fun A B a b => .inl (r m (refl _) A B a b)⟩
  obtain ⟨m,w,r⟩ := eventually_hit p
  exact ⟨m,w,fun A B a b => .inr (r m (refl _) B A b a)⟩

theorem regular (hd : 0<t) (h : Short S T) : Stop t S T := by
  rcases h with p|⟨C,i,c,x,y⟩
  · obtain ⟨m,w,r⟩ := guard p
    exact ⟨m,w,fun _ e _ _ _ _ a b _ _ =>
      .inr (enlarge w e (r _ _ (trimSample w e a) (trimSample w e b)))⟩
  have band : ∃ m : Int, 0<m ∧ ∀ V A B, Sample (precision m) C V → Sample (precision m) S A →
      Sample (precision m) T B →
      (hit m V A ∧ hit m V B) ∨ (hit m A V ∧ hit m B V) := by
    cases i
    · obtain ⟨j,r,p⟩ := eventually_hit (show Positive S C from x)
      obtain ⟨l,_,q⟩ := eventually_hit (show Positive T C from y)
      obtain ⟨m,u,v⟩ := over j l
      exact ⟨m,tri r u,fun V A B w a b => .inr ⟨p m u A V a w,q m v B V b w⟩⟩
    obtain ⟨j,r,p⟩ := eventually_hit (show Positive C S from x)
    obtain ⟨l,_,q⟩ := eventually_hit (show Positive C T from y)
    obtain ⟨m,u,v⟩ := over j l
    exact ⟨m,tri r u,fun V A B w a b => .inl ⟨p m u V A w a,q m v V B w b⟩⟩
  obtain ⟨m,w,z⟩ := band
  obtain ⟨V,v⟩ := RealTurn.dense c _ (ChartOrder.prec w)
  refine ⟨t*m,mulPos hd w,?_⟩
  intro k e U A B u a b p q
  have r := tri (enough w hd) e
  exact (patch_det u v.1 hd w p q (z _ _ _ v (trimSample w r a) (trimSample w r b))).imp
    id (enlarge (mulPos hd w) e)

private theorem supplies {i : Bool} (s : Side C S i) : Positive C S ∨ Positive S C := by
  cases i
  · exact .inr s
  exact .inl s

/-- A crossing of a transverse diameter forces a determinate edge orientation,
even when no sign for the edge was initially available. -/
theorem crossing_sign {i j : Bool} (s : Circle S) (t : Circle T) (c : Circle C)
    (h : Short S T) (p : Side C S i) (q : Side C T j) (e : i≠j) :
    ∃ u, Side S T u := by
  obtain ⟨m,w,f⟩ := guard (supplies p)
  obtain ⟨n,g,r⟩ := guard (supplies q)
  obtain ⟨d,a,b⟩ := over m n
  have hd := tri w a
  obtain ⟨l,_,u⟩ := regular hd h
  obtain ⟨k,v,z⟩ := over d l
  have hk := tri hd v
  obtain ⟨A,sa⟩ := RealTurn.dense s _ (ChartOrder.prec hk)
  obtain ⟨B,tb⟩ := RealTurn.dense t _ (ChartOrder.prec hk)
  obtain ⟨U,cu⟩ := RealTurn.dense c _ (ChartOrder.prec hk)
  have x := enlarge w a (f U A (trimSample w (tri a v) cu) (trimSample w (tri a v) sa))
  have y := enlarge g b (r U B (trimSample g (tri b v) cu) (trimSample g (tri b v) tb))
  rcases u k z U A B cu.1 sa tb x y with h|h
  · have j₁ := exclusive c s p (validated hk cu sa (enlarge hd v x))
    have j₂ := exclusive c t q (validated hk cu tb (enlarge hd v y))
    exact False.elim (e (j₁.trans (h.trans j₂.symm)))
  exact ⟨_,validated hk sa tb h⟩

#print axioms trimSample
#print axioms guard
#print axioms regular
#print axioms crossing_sign
end TurnFlux
