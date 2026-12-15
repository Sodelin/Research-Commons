import WindowFTC
set_option autoImplicit false
namespace LocalLawUnion
open ModulusZone (Value)
open RationalDensity (Graph Band)
open CutHost (Point)
open WindowSlope (le)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
variable {a b : Value} {T V : Point} {G H : Graph}

private theorem lt_le {x y z : Value} (p : lt x y) (q : le y z) : lt x z := by
  have f := ltScale z.pos p
  have g := scale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact tri f g

private theorem le_lt {x y z : Value} (p : le x y) (q : lt y z) : lt x z := by
  have f := scale z.pos p
  have g := ltScale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact weakStrict f g

def adjoin (G H : Graph) : Graph := fun t v=>G t v ∨ H t v

theorem band_iff {l u : Value} :
    Band (adjoin G H) a b T.L T.U l u ↔ Band G a b T.L T.U l u ∧ Band H a b T.L T.U l u := by
  constructor
  · rintro ⟨p,q,hp,hq,b⟩
    exact ⟨⟨p,q,hp,hq,fun t v at' tb pt tq h=>b t v at' tb pt tq (.inl h)⟩,
      ⟨p,q,hp,hq,fun t v at' tb pt tq h=>b t v at' tb pt tq (.inr h)⟩⟩
  rintro ⟨⟨p,q,hp,hq,bg⟩,⟨r,s,hr,hs,bh⟩⟩
  have left : ∃ x,T.L x ∧ le p x ∧ le r x := by
    by_cases e : p.v*r.d<r.v*p.d
    · exact ⟨r,hr,weak e,refl _⟩
    · exact ⟨p,hp,refl _,order e⟩
  have right : ∃ y,T.U y ∧ le y q ∧ le y s := by
    by_cases e : q.v*s.d<s.v*q.d
    · exact ⟨q,hq,refl _,weak e⟩
    · exact ⟨s,hs,order e,refl _⟩
  obtain ⟨x,hx,px,rx⟩ := left
  obtain ⟨y,hy,yq,ys⟩ := right
  refine ⟨x,y,hx,hy,?_⟩
  intro t v at' tb xt ty z
  cases z with
  | inl g => exact bg t v at' tb (le_lt px xt) (lt_le ty yq) g
  | inr h => exact bh t v at' tb (le_lt rx xt) (lt_le ty ys) h

theorem law_iff : WindowFTC.Law (adjoin G H) a b T V ↔
    WindowFTC.Law G a b T V ∧ WindowFTC.Law H a b T V := by
  constructor
  · intro h
    exact ⟨fun l u p q => (band_iff.mp (h l u p q)).1,
      fun l u p q => (band_iff.mp (h l u p q)).2⟩
  · rintro ⟨g,h⟩ l u p q
    exact band_iff.mpr ⟨g l u p q,h l u p q⟩

theorem retain_iff (base : WindowFTC.Law G a b T V) :
    WindowFTC.Law (adjoin G H) a b T V ↔ WindowFTC.Law H a b T V :=
  ⟨fun h=> (law_iff.mp h).2,fun h=>law_iff.mpr ⟨base,h⟩⟩

#print axioms band_iff
#print axioms law_iff
#print axioms retain_iff
end LocalLawUnion
