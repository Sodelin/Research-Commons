import NamedSlope
set_option autoImplicit false
namespace LiftTrap
open ModulusZone RelationalTail SignedOrderCore PairArithmetic WindowSlope NamedGraph
open NamedSlope (Trap)
open ArbitraryTag (Lip)

variable {G : Value → Value → Prop} {L k : Int} {A B X Y : Family} {x y l u : Value}

private theorem dbl (h : 0<k) : 0<2*k := mulPos (positive 1) h

private theorem small (h : 0<k) : k<2*k := by
  have p := ltScale h (show (1:Int)<2 from by decide)
  rw [timesComm k 1,Int.one_mul,timesComm k 2] at p
  exact p

private theorem gap_test {a b t : Int} (e : a=t*b) (q : 0<b) {s : Int}
    (h : s<t) : a≤t*b ∧ ¬a≤s*b := by
  rw [e]
  exact ⟨refl _,fun v => noLt v (by rw [timesComm s,timesComm t]; exact ltScale q h)⟩

theorem bracket (x : Value) (h : 0<k) :
    ∃ r s, Sep (2*k) r x ∧ (¬Sep k r x) ∧ Sep (2*k) x s ∧ (¬Sep k x s) := by
  let t := 2*k
  let r : Value := ⟨t*x.v-x.d,t*x.d,mulPos (dbl h) x.pos⟩
  let s : Value := ⟨t*x.v+x.d,t*x.d,mulPos (dbl h) x.pos⟩
  have a : x.v*r.d-r.v*x.d = x.d*x.d := by
    dsimp only [r]
    rw [subTimes,switch x.v t,←slide t x.v x.d,Int.sub_eq_add_neg,diff,
      comm,Int.sub_eq_add_neg,asc,comm (-_),inverse,Int.add_zero]
  have b : s.v*x.d-x.v*s.d = x.d*x.d := by
    dsimp only [s]
    rw [distributeLeft,switch x.v t,←slide t x.v x.d,
      comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  have w := gap_test (slide t x.d x.d) (mulPos x.pos x.pos) (small h)
  refine ⟨r,s,?_⟩
  unfold RelationalTail.Sep
  rw [a,b,timesComm x.d s.d]
  exact ⟨w.1,w.2,w⟩

private theorem mono {j : Int} (hk : 0<k) (e : k≤j) (s : Sep k x y) : Sep j x y :=
  tri s (rightScale ((gap _ _).mp (RelationalTail.pos hk s)) e)

private theorem upperMove (s : Supply X) (h : Below Y X) (a : Upper X u) :
    Upper Y u := by
  obtain ⟨k,t,n,f⟩ := a
  obtain ⟨m,g⟩ := h (2*k) (dbl t)
  obtain ⟨x,w⟩ := s (n+m)
  exact ⟨2*k,dbl t,m,fun y z =>
    (RelationalTail.split (f x (lower_cutoff (Nat.le_add_right _ _) w)) y).resolve_left
      (g y x z (lower_cutoff (Nat.le_add_left _ _) w))⟩

private theorem margins (a : Lower B l) (b : Upper B u) :
    ∃ k : Int, 0<k ∧ ∃ n, ∀ y, Late B n y → Sep k l y ∧ Sep k y u := by
  obtain ⟨k,hk,n,f⟩ := a
  obtain ⟨j,hj,m,g⟩ := b
  by_cases t : k<j
  · exact ⟨j,hj,n+m,fun y p => ⟨mono hk (weak t) (f y (lower_cutoff (Nat.le_add_right _ _) p)),
      g y (lower_cutoff (Nat.le_add_left _ _) p)⟩⟩
  exact ⟨k,hk,n+m,fun y p => ⟨f y (lower_cutoff (Nat.le_add_right _ _) p),
    mono hj (order t) (g y (lower_cutoff (Nat.le_add_left _ _) p))⟩⟩

/-- Quantitative uniform continuity in separated-pair form. Neither an
explicit modulus as data nor any globally total selector is required. -/
def Reflects (G : Value → Value → Prop) :=
  ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∀ x y z w, G x y → G z w →
    Sep k y w → Sep m x z ∨ Sep m z x

theorem uniform (lip : Lip G L) : Reflects G :=
  fun k h => ⟨_,request_pos k L,fun _ _ _ _ a b => NamedGraph.reflect lip h b a⟩

theorem trap_of_reflects (c : Reflects G) (v : Lift G X Y) : Trap G X Y := by
  obtain ⟨_,_,sy,A,B,ax,sb,g,by'⟩ := v
  intro l u low high
  obtain ⟨k,hk,n,t⟩ := margins (lower_transfer sy by'.2 low) (upperMove sy by'.1 high)
  obtain ⟨m,hm,f⟩ := c (2*k) (dbl hk)
  have d := dbl hm
  have e := dbl d
  have i := dbl e
  obtain ⟨j,p⟩ := ax.1 _ i
  obtain ⟨q,r⟩ := ax.2 _ i
  obtain ⟨w,h⟩ := g (j+q)
  obtain ⟨y,z⟩ := sb (n+w)
  obtain ⟨ly,yu⟩ := t y (lower_cutoff (Nat.le_add_right _ _) z)
  obtain ⟨x,a,b⟩ := h y (lower_cutoff (Nat.le_add_left _ _) z)
  obtain ⟨lo,hi,ls,lt,us,ut⟩ := bracket x d
  refine ⟨lo,hi,⟨_,i,q,fun v hv => (RelationalTail.split ls v).resolve_right
    (r x v (lower_cutoff (Nat.le_add_left _ _) a) hv)⟩,
    ⟨_,i,j,fun v hv => (RelationalTail.split us v).resolve_left
    (p v x hv (lower_cutoff (Nat.le_add_right _ _) a))⟩,?_⟩
  intro z w g' p' q'
  have l' : ¬Sep m z x := fun bad =>
    lt ((RelationalTail.split bad lo).resolve_left (fun s => noLt p' (RelationalTail.pos d s)))
  have u' : ¬Sep m x z := fun bad =>
    ut ((RelationalTail.split bad hi).resolve_right (fun s => noLt q' (RelationalTail.pos d s)))
  constructor
  · exact weak (RelationalTail.pos (dbl hk) ((RelationalTail.split ly w).resolve_right
      (fun bad => (f z w x y g' b bad).elim l' u')))
  · exact weak (RelationalTail.pos (dbl hk) ((RelationalTail.split yu w).resolve_left
      (fun bad => (f x y z w b g' bad).elim u' l')))

theorem trap (lip : Lip G L) (u : Lift G X Y) : Trap G X Y :=
  trap_of_reflects (uniform lip) u

#print axioms bracket
#print axioms uniform
#print axioms trap_of_reflects
#print axioms trap
end LiftTrap
