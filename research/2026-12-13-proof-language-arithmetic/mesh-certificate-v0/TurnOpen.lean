import TurnBoundary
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

def Apart (S T : Site) :=
  (less S.x T.x ∨ less T.x S.x) ∨ (less S.y T.y ∨ less T.y S.y)

theorem access (z : Snap k X r) (Y : Point) :
    Snap k Y r ∨ (less X Y ∨ less Y X) := by
  obtain ⟨a,b,⟨u,p,h⟩,l,q,g⟩ := z
  rcases CutHost.cotrans (CutHost.right.mpr p) Y with e|e
  · exact .inr (.inl e)
  rcases CutHost.cotrans (CutHost.left.mpr q) Y with v|v
  · exact .inl ⟨a,b,⟨u,CutHost.right.mp e,h⟩,l,CutHost.left.mp v,g⟩
  exact .inr (.inr v)

theorem transport_right (z : Positive S T) (C : Site) : Positive S C ∨ Apart C T := by
  obtain ⟨k,h,x,y,u,v,a,b,c,d,w⟩ := z
  rcases access c C.x with t|t
  · rcases access d C.y with l|l
    · exact .inl ⟨k,h,x,y,u,v,a,b,t,l,w⟩
    exact .inr (.inr l.symm)
  exact .inr (.inl t.symm)

theorem transport_left (z : Positive T S) (C : Site) : Positive C S ∨ Apart C T := by
  obtain ⟨k,h,x,y,u,v,a,b,c,d,w⟩ := z
  rcases access a C.x with t|t
  · rcases access b C.y with l|l
    · exact .inl ⟨k,h,x,y,u,v,t,l,c,d,w⟩
    exact .inr (.inr l.symm)
  exact .inr (.inl t.symm)

theorem open_short (z : Short S T) (D : Site) : Short S D ∨ Apart D T := by
  rcases z with (z|z)|⟨C,i,c,a,b⟩
  · exact (transport_right z D).imp (fun h => .inl (.inl h)) id
  · exact (transport_left z D).imp (fun h => .inl (.inr h)) id
  cases i
  · exact (transport_left (S:=C) (T:=T) b D).imp (fun h => .inr ⟨C,false,c,a,h⟩) id
  exact (transport_right (S:=C) (T:=T) b D).imp (fun h => .inr ⟨C,true,c,a,h⟩) id

theorem required (s : Circle S) (z : Short S T) : Apart (opposite S) T :=
  (open_short z _).resolve_left (excluded s
    ⟨fun _ => ⟨Iff.rfl,Iff.rfl⟩,fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩)

#print axioms access
#print axioms transport_right
#print axioms transport_left
#print axioms open_short
#print axioms required
end TurnFlux
