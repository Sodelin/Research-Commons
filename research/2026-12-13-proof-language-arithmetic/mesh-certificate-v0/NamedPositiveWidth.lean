import NamedGraph
set_option autoImplicit false
namespace NamedPositiveWidth
open ModulusZone RelationalTail SignedOrderCore PairArithmetic

private theorem triple (a b c : Int) : a*(b*c)=c*(b*a) := by
  rw [timesComm a,slide,switch b c]

private theorem cross (a b p : Value) :
    p.d*(b.v*a.d-a.v*b.d) =
    b.d*(p.v*a.d-a.v*p.d)+a.d*(b.v*p.d-p.v*b.d) := by
  rw [timesSub,timesSub,timesSub,triple p.d b.v a.d,triple p.d a.v b.d,
      triple b.d p.v a.d]
  exact (close _ _ _).symm

theorem widen {a b p : Value} {k : Int} (hk : 0<k) (s : RelationalTail.Sep k a p)
    (t : p.v*b.d<b.v*p.d) : RelationalTail.Sep k a b := by
  have v := scale b.pos s
  have w : 0≤a.d*(k*(b.v*p.d-p.v*b.d)) :=
    weak (mulPos a.pos (mulPos hk ((gap _ _).mp t)))
  have h := orderJoin v w
  unfold RelationalTail.Sep at h ⊢
  rw [Int.add_zero,switch b.d k,switch a.d k,←distribute k,←cross,switch k p.d,
      ←slide b.d a.d p.d,timesComm b.d a.d,slide a.d b.d p.d,timesComm b.d p.d,
      ←slide a.d p.d b.d,timesComm a.d p.d,slide p.d a.d b.d] at h
  exact unscale p.pos h

theorem cutoff {A B : Family} {p : Value} (u : Upper A p) (l : Lower B p) :
    ∃ k : Int, 0<k ∧ ∃ n, ∀ a b, Late A n a → Late B n b → RelationalTail.Sep k a b := by
  obtain ⟨k,hk,n,s⟩ := u
  obtain ⟨j,hj,m,t⟩ := l
  exact ⟨k,hk,n+m,fun a b x y =>
    widen hk (s a (lower_cutoff (Nat.le_add_right _ _) x))
      (RelationalTail.pos hj (t b (lower_cutoff (Nat.le_add_left _ _) y)))⟩

#print axioms widen
#print axioms cutoff
end NamedPositiveWidth
