import LiftTrap
set_option autoImplicit false
namespace TrapRigid
open ModulusZone RelationalTail SignedOrderCore PairArithmetic WindowSlope NamedGraph
open NamedSlope (Trap)
variable {G : Value → Value → Prop} {A B X Y U : Family}

-- An output family captured by every open interval of a supplied Cauchy name
-- represents that name; it need not be assumed Cauchy itself.
def Captured (Y B : Family) :=
  ∀ l u, Lower Y l → Upper Y u → ∃ n, ∀ z, Late B n z → le l z ∧ le z u

theorem captured (h : Trap G X Y) (s : Supply X) (a : Agree X A) (t : Tracks G A B) :
    Captured Y B := by
  intro l u low high
  obtain ⟨r,p,L,H,band⟩ := h l u low high
  obtain ⟨i,hi,j,f⟩ := lower_transfer s a.1 L
  obtain ⟨k,hk,n,g⟩ := H
  have hk' := mulPos (positive 1) hk
  obtain ⟨m,q⟩ := a.2 _ hk'
  obtain ⟨x,hx⟩ := s (n+m)
  obtain ⟨w,b⟩ := t (j+m)
  refine ⟨w,?_⟩
  intro z hz
  obtain ⟨y,hy,d⟩ := b z hz
  have v := (RelationalTail.split (g x (lower_cutoff (Nat.le_add_right _ _) hx)) y).resolve_left
    (q y x (lower_cutoff (Nat.le_add_left _ _) hy) (lower_cutoff (Nat.le_add_left _ _) hx))
  exact band y z d (weak (RelationalTail.pos hi (f y (lower_cutoff (Nat.le_add_right _ _) hy))))
    (weak (RelationalTail.pos hk' v))

private theorem near (s : Supply Y) (c : Cauchy Y) (h : Captured Y B)
    (k : Int) (hk : 0<k) : ∃ n, ∀ y b, Late Y n y → Late B n b →
    (¬Sep k b y) ∧ (¬Sep k y b) := by
  have h2 := mulPos (positive 1) hk
  have h4 := mulPos (positive 1) h2
  have h8 := mulPos (positive 1) h4
  have h16 := mulPos (positive 1) h8
  obtain ⟨i,f⟩ := c _ h2
  obtain ⟨j,g⟩ := c _ h16
  obtain ⟨x,hx⟩ := s (i+j)
  have ix := lower_cutoff (Nat.le_add_right _ _) hx
  have jx := lower_cutoff (Nat.le_add_left _ _) hx
  obtain ⟨l,u,ls,lt,us,ut⟩ := LiftTrap.bracket x h4
  have low : Lower Y l := ⟨_,h16,j,fun y hy =>
    (RelationalTail.split ls y).resolve_right (g x y jx hy)⟩
  have high : Upper Y u := ⟨_,h16,j,fun y hy =>
    (RelationalTail.split us y).resolve_left (g y x hy jx)⟩
  obtain ⟨n,b⟩ := h _ _ low high
  refine ⟨i+n,?_⟩
  intro y z hy hz
  obtain ⟨L,H⟩ := b z (lower_cutoff (Nat.le_add_left _ _) hz)
  have iy := lower_cutoff (Nat.le_add_right _ _) hy
  constructor
  · intro bad
    have e := (RelationalTail.split bad x).resolve_right (f y x iy ix)
    exact lt ((RelationalTail.split e l).resolve_left (fun t => noLt L (RelationalTail.pos h4 t)))
  · intro bad
    have e := (RelationalTail.split bad x).resolve_left (f x y ix iy)
    exact ut ((RelationalTail.split e u).resolve_right (fun t => noLt H (RelationalTail.pos h4 t)))

theorem agree (s : Supply Y) (c : Cauchy Y) (h : Captured Y B) : Agree Y B := by
  constructor
  · intro k hk
    obtain ⟨n,t⟩ := near s c h k hk
    exact ⟨n,fun y b hy hb => (t y b hy hb).1⟩
  · intro k hk
    obtain ⟨n,t⟩ := near s c h k hk
    exact ⟨n,fun b y hb hy => (t y b hy hb).2⟩

theorem rigid (h : Trap G X Y) (s : Supply Y) (c : Cauchy Y)
    (u : Lift G X U) : Agree Y U := by
  obtain ⟨sx,_,_,A,B,a,sb,t,v⟩ := u
  exact NamedGraph.trans sb (agree s c (captured h sx a t)) v

theorem cauchy (h : Trap G X Y) (s : Supply Y) (c : Cauchy Y)
    (u : Lift G X U) : Cauchy U := by
  have a := rigid h s c u
  exact (NamedGraph.trans s (show Agree U Y from ⟨a.2,a.1⟩) a).1

#print axioms captured
#print axioms agree
#print axioms rigid
#print axioms cauchy
end TrapRigid
