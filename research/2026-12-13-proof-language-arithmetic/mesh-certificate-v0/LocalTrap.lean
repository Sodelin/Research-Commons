import LiftTrap
set_option autoImplicit false
namespace LocalTrap
open ModulusZone RelationalTail SignedOrderCore WindowSlope
open NamedGraph (Agree Lift Tracks)
open NamedSlope (Inside Trap)

-- A purely local graph condition. The neighborhood can be different for
-- every tolerance. No output name, slope bound, or totality is mentioned.
def Oscillation (G : Value → Value → Prop) (X : Family) :=
  ∀ k : Int, 0<k → ∃ l u, Inside X l u ∧
    ∀ x y z w, G x y → G z w → le l x → le x u → le l z → le z u → ¬Sep k y w

variable {A B X Y : Family} {G : Value → Value → Prop} {l u : Value}

private theorem landing (sx : Supply X) (ax : Agree X A) (t : Tracks G A B)
    (h : Inside X l u) :
    ∃ n, ∀ y, Late B n y → ∃ x, G x y ∧ le l x ∧ le x u := by
  obtain ⟨i,hi,j,f⟩ := lower_transfer sx ax.1 h.1
  obtain ⟨k,hk,n,g⟩ := h.2
  have hk' := mulPos (positive 1) hk
  obtain ⟨m,q⟩ := ax.2 _ hk'
  obtain ⟨x,hx⟩ := sx (n+m)
  obtain ⟨w,b⟩ := t (j+m)
  refine ⟨w,?_⟩
  intro z hz
  obtain ⟨y,hy,d⟩ := b z hz
  have v := (RelationalTail.split (g x (lower_cutoff (Nat.le_add_right _ _) hx)) y).resolve_left
    (q y x (lower_cutoff (Nat.le_add_left _ _) hy) (lower_cutoff (Nat.le_add_left _ _) hx))
  exact ⟨y,d,weak (RelationalTail.pos hi (f y (lower_cutoff (Nat.le_add_right _ _) hy))),
    weak (RelationalTail.pos hk' v)⟩

theorem tracked (osc : Oscillation G X) (sx : Supply X) (ax : Agree X A) (t : Tracks G A B) :
    Cauchy B := by
  intro k hk
  obtain ⟨l,u,i,h⟩ := osc k hk
  obtain ⟨n,f⟩ := landing sx ax t i
  refine ⟨n,?_⟩
  intro v w a b
  obtain ⟨x,g,p,q⟩ := f v a
  obtain ⟨y,r,s,d⟩ := f w b
  exact h _ _ _ _ r g s d p q

-- Indeed any Lift already has Cauchy output, using its well-supplied
-- tracking representative as middle name. No global continuity needed.
theorem output (v : Lift G X Y) : Cauchy Y := by
  obtain ⟨_,_,_,_,_,_,s,_,g⟩ := v
  exact (NamedGraph.trans s (show Agree Y _ from ⟨g.2,g.1⟩) g).1

theorem trap (osc : Oscillation G X) (v : Lift G X Y) : Trap G X Y := by
  obtain ⟨sx,_,sy,A,B,ax,sb,t,by'⟩ := v
  intro l u low high
  obtain ⟨k,hk,j,f⟩ := lower_transfer sy by'.2 low
  obtain ⟨a,ha,b,g⟩ := high
  have ha' := mulPos (positive 1) ha
  obtain ⟨m,q⟩ := by'.1 _ ha'
  obtain ⟨y,hy⟩ := sy (b+m)
  have upper : ∀ z, Late B m z → Sep (2*a) z u :=
    fun z hz => (RelationalTail.split (g y (lower_cutoff (Nat.le_add_right _ _) hy)) z).resolve_left
      (q z y hz (lower_cutoff (Nat.le_add_left _ _) hy))
  have core (i : Int) (hi : 0<i) (fi : ∀ z, Late B (j+m) z → Sep i l z ∧ Sep i z u) :
      ∃ r s, Lower X r ∧ Upper X s ∧ Band G r s l u := by
    have d := mulPos (positive 1) hi
    obtain ⟨r,s,h,rho⟩ := osc _ d
    obtain ⟨n,p⟩ := landing sx ax t h
    obtain ⟨w,hw⟩ := sb (j+m+n)
    obtain ⟨x,hx,e,o⟩ := p w (lower_cutoff (Nat.le_add_left _ _) hw)
    obtain ⟨lw,wu⟩ := fi w (lower_cutoff (Nat.le_add_right _ _) hw)
    refine ⟨r,s,h.1,h.2,?_⟩
    intro z v' hv z1 z2
    exact ⟨weak (RelationalTail.pos d ((RelationalTail.split lw v').resolve_right
      (rho _ _ _ _ hv hx z1 z2 e o))),weak (RelationalTail.pos d
      ((RelationalTail.split wu v').resolve_left (rho _ _ _ _ hx hv e o z1 z2)))⟩
  have mono {i j : Int} {r s : Value} (h : 0<i) (ij : i≤j) (p : Sep i r s) : Sep j r s :=
    tri p (rightScale ((gap _ _).mp (RelationalTail.pos h p)) ij)
  by_cases d : k<2*a
  · exact core _ ha' (fun z h => ⟨mono hk (weak d) (f z (lower_cutoff (Nat.le_add_right _ _) h)),
      upper z (lower_cutoff (Nat.le_add_left _ _) h)⟩)
  exact core _ hk (fun z h => ⟨f z (lower_cutoff (Nat.le_add_right _ _) h),
    mono ha' (order d) (upper z (lower_cutoff (Nat.le_add_left _ _) h))⟩)

theorem necessary (h : Trap G X Y) (s : Supply Y) (c : Cauchy Y) : Oscillation G X := by
  intro k hk
  have h2 := mulPos (positive 1) hk
  have h4 := mulPos (positive 1) h2
  have h8 := mulPos (positive 1) h4
  have h16 := mulPos (positive 1) h8
  obtain ⟨j,g⟩ := c _ h16
  obtain ⟨x,hx⟩ := s j
  obtain ⟨l,u,ls,lt,us,ut⟩ := LiftTrap.bracket x h4
  have low : Lower Y l := ⟨_,h16,j,fun y hy =>
    (RelationalTail.split ls y).resolve_right (g x y hx hy)⟩
  have high : Upper Y u := ⟨_,h16,j,fun y hy =>
    (RelationalTail.split us y).resolve_left (g y x hy hx)⟩
  obtain ⟨r,t,a,b,f⟩ := h l u low high
  refine ⟨r,t,⟨a,b⟩,?_⟩
  intro v y z w gy gw p q m n bad
  rcases RelationalTail.split bad x with e|e
  · exact lt ((RelationalTail.split e l).resolve_left
      (fun d => noLt (f _ _ gy p q).1 (RelationalTail.pos h4 d)))
  · exact ut ((RelationalTail.split e u).resolve_right
      (fun d => noLt (f _ _ gw m n).2 (RelationalTail.pos h4 d)))

theorem characterization (v : Lift G X Y) : Trap G X Y ↔ Oscillation G X :=
  ⟨fun h => necessary h v.2.2.1 (output v),fun o => trap o v⟩

#print axioms tracked
#print axioms output
#print axioms trap
#print axioms necessary
#print axioms characterization
end LocalTrap
