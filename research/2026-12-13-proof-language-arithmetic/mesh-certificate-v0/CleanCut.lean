import CutShape
set_option autoImplicit false
namespace CleanCut
open ModulusZone RelationalTail SignedOrderCore PairArithmetic CutShape
variable {R : Family} {p q : Value}

theorem lower_closed (h : CutShape.le p q) (l : Lower R q) : Lower R p := by
  obtain ⟨k,hk,n,u⟩ := l
  have j := mulPos (positive 1) hk
  exact ⟨_,j,n,fun x t => (RelationalTail.split (u x t) p).resolve_left
    (fun bad => noLt h (RelationalTail.pos j bad))⟩

theorem upper_closed (h : CutShape.le p q) (l : Upper R p) : Upper R q := by
  obtain ⟨k,hk,n,u⟩ := l
  have j := mulPos (positive 1) hk
  exact ⟨_,j,n,fun x t => (RelationalTail.split (u x t) q).resolve_right
    (fun bad => noLt h (RelationalTail.pos j bad))⟩

theorem roundedL (s : Supply R) (c : Cauchy R) (h : Lower R p) :
    ∃ q, CutShape.lt p q ∧ Lower R q := by
  obtain ⟨k,hk,n,t⟩ := h
  have e := mulPos (positive 1) hk
  have d := mulPos (positive 1) e
  obtain ⟨m,g⟩ := c _ d
  obtain ⟨x,i⟩ := s (n+m)
  obtain ⟨u,v⟩ := halve (t _ (lower_cutoff (Nat.le_add_right _ _) i))
  exact ⟨_,RelationalTail.pos e u,_,d,m,fun y j =>
    (RelationalTail.split v y).resolve_right (g _ _ (lower_cutoff (Nat.le_add_left _ _) i) j)⟩

theorem roundedU (s : Supply R) (c : Cauchy R) (h : Upper R p) :
    ∃ q, CutShape.lt q p ∧ Upper R q := by
  obtain ⟨k,hk,n,t⟩ := h
  have e := mulPos (positive 1) hk
  have d := mulPos (positive 1) e
  obtain ⟨m,g⟩ := c _ d
  obtain ⟨x,i⟩ := s (n+m)
  obtain ⟨u,v⟩ := halve (t _ (lower_cutoff (Nat.le_add_right _ _) i))
  exact ⟨_,RelationalTail.pos e v,_,d,m,fun y j =>
    (RelationalTail.split u y).resolve_left (g _ _ j (lower_cutoff (Nat.le_add_left _ _) i))⟩

theorem separated (s : Supply R) (l : Lower R p) (u : Upper R q) : CutShape.lt p q := by
  by_cases h : p.v*q.d<q.v*p.d
  · exact h
  exact False.elim (disjoint s (lower_closed (show CutShape.le q p from order h) l) u)

theorem inhabited (s : Supply R) (c : Cauchy R) : (∃ p, Lower R p) ∧ (∃ q, Upper R q) := by
  obtain ⟨n,h⟩ := c 2 (positive 1)
  obtain ⟨x,f⟩ := s n
  let a : Value := ⟨x.v-x.d,x.d,x.pos⟩
  let b : Value := ⟨x.v+x.d,x.d,x.pos⟩
  have l : Sep 1 a x := by
    change x.d*x.d ≤ 1*(x.v*x.d-(x.v-x.d)*x.d)
    rw [Int.one_mul,subTimes,Int.sub_eq_add_neg,diff,comm,Int.sub_eq_add_neg,asc,comm (-_),inverse,Int.add_zero]
    exact refl _
  have u : Sep 1 x b := by
    change x.d*x.d ≤ 1*((x.v+x.d)*x.d-x.v*x.d)
    rw [Int.one_mul,distributeLeft,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
    exact refl _
  exact ⟨⟨a,2,positive 1,n,fun y g => (RelationalTail.split l y).resolve_right (h _ _ f g)⟩,
      ⟨b,2,positive 1,n,fun y g => (RelationalTail.split u y).resolve_left (h _ _ g f)⟩⟩

theorem cut (s : Supply R) (c : Cauchy R) : IsCut R := by
  obtain ⟨l,u⟩ := inhabited s c
  exact ⟨l,u,fun _ _ => lower_closed,fun _ _ => upper_closed,
    fun _ => roundedL s c,fun _ => roundedU s c,
    fun _ _ => separated s,fun _ _ => RelationalTail.located s c⟩

#print axioms cut
end CleanCut
