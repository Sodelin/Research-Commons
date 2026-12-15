import RelaxedNameTransport1050
set_option autoImplicit false
namespace EndpointCutTransport1055
open ModulusZone (Value)
open CutHost (Point)
open RealGrid (guess)
open RealWindow (Span)
open RelationalTail (Family Late Lower Upper lower_cutoff)
open NamedWindowTransfer (restrict)
open NamedCompletedSeams (completed Supplied Anchor)
open NamedGraph (Agree)
open WindowSlope (le)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open CutAudit (lt)
variable {X Y X' Y' : Point} {a b v : Value} {n : Nat}
variable {L M : Value → Value → Family}

/-- The cut tests export exactly the same admissible endpoint probes
    at every precision, without an equality of point records. -/
theorem guess_transport (h : CutHost.Same X X') : guess X n v ↔ guess X' n v := by
  change ClosureTag.Estimate X _ v ↔ ClosureTag.Estimate X' _ v
  constructor
  · rintro ⟨l,u,p,q,r,s,t⟩
    exact ⟨l,u,(h l).1.mp p,(h u).2.mp q,r,s,t⟩
  · rintro ⟨l,u,p,q,r,s,t⟩
    exact ⟨l,u,(h l).1.mpr p,(h u).2.mpr q,r,s,t⟩

theorem late_restrict (h : CutHost.Same X X') :
    Late (restrict a b X) n v ↔ Late (restrict a b X') n v := by
  constructor
  · rintro ⟨j,J,p,q⟩
    exact ⟨j,J,(guess_transport h).mp p,q⟩
  · rintro ⟨j,J,p,q⟩
    exact ⟨j,J,(guess_transport h).mpr p,q⟩

theorem span_transport (h : CutHost.Same X X') (e : CutHost.Same Y Y') :
    Span a b X Y ↔ Span a b X' Y' := by
  constructor
  · rintro ⟨p,⟨z,r,s⟩,q⟩
    exact ⟨fun l g=>(h l).1.mp (p l g),⟨z,(h z).2.mp r,(e z).1.mp s⟩,
      fun u g=>(e u).2.mp (q u g)⟩
  · rintro ⟨p,⟨z,r,s⟩,q⟩
    exact ⟨fun l g=>(h l).1.mpr (p l g),⟨z,(h z).2.mpr r,(e z).1.mpr s⟩,
      fun u g=>(e u).2.mpr (q u g)⟩

/-- Endpoint equivalence alone preserves the literal completed relation,
    at the identical stage, before assuming any graph or name supply. -/
theorem completed_transport (h : CutHost.Same X X') (e : CutHost.Same Y Y') :
    completed a b X Y L n v ↔ completed a b X' Y' L n v := by
  constructor
  · rintro ⟨x,y,p,q,r,s⟩
    exact ⟨x,y,(late_restrict h).mp p,(late_restrict e).mp q,r,s⟩
  · rintro ⟨x,y,p,q,r,s⟩
    exact ⟨x,y,(late_restrict h).mpr p,(late_restrict e).mpr q,r,s⟩

theorem completed_late_transport (h : CutHost.Same X X') (e : CutHost.Same Y Y') :
    Late (completed a b X Y L) n v ↔ Late (completed a b X' Y' L) n v := by
  constructor
  · rintro ⟨j,J,p⟩
    exact ⟨j,J,(completed_transport h e).mp p⟩
  · rintro ⟨j,J,p⟩
    exact ⟨j,J,(completed_transport h e).mpr p⟩

/-- At once replace both endpoint objects and independently replace the
    named local readout. Only the latter step can cost precision. -/
theorem combined_cuts (h : CutHost.Same X X') (e : CutHost.Same Y Y')
    (s : Supplied a b L) (t : Supplied a b M)
    (r : ∀ x y, le a x → lt x y → le y b → Agree (L x y) (M x y)) :
    (Lower (completed a b X Y L) v ↔ Lower (completed a b X' Y' M) v) ∧
    (Upper (completed a b X Y L) v ↔ Upper (completed a b X' Y' M) v) := by
  have rr := RelaxedNameTransport1050.completed_cuts (X:=X) (Y:=Y) s t r v
  constructor
  · apply rr.1.trans
    constructor
    · rintro ⟨k,K,j,p⟩
      exact ⟨k,K,j,fun w W=>p w ((completed_late_transport h e).mpr W)⟩
    · rintro ⟨k,K,j,p⟩
      exact ⟨k,K,j,fun w W=>p w ((completed_late_transport h e).mp W)⟩
  · apply rr.2.trans
    constructor
    · rintro ⟨k,K,j,p⟩
      exact ⟨k,K,j,fun w W=>p w ((completed_late_transport h e).mpr W)⟩
    · rintro ⟨k,K,j,p⟩
      exact ⟨k,K,j,fun w W=>p w ((completed_late_transport h e).mp W)⟩

/-- Exact observation refinement, with no sampling rate or selector. -/
def Follows (F G : Family) :=
  ∀ n, ∃ m, ∀ z, Late F m z → Late G n z

def from_probes (F G : Family) (R : Value → Value → Family) : Family :=
  fun n z => ∃ x y, Late F n x ∧ Late G n y ∧ lt x y ∧ Anchor (stage n) (R x y) z

private theorem stage_monotone {i j : Nat} (h : i≤j) : stage i≤stage j := by
  have q : Int.ofNat i ≤ Int.ofNat j := by
    induction h with
    | refl => exact refl _
    | @step j _ ih => exact tri ih (weak (show Int.ofNat j<Int.ofNat j+1 from refl _))
  exact orderJoin q (refl _)

/-- The operation accepts any two independently refining probe sources.
    No common clock is assumed between the two endpoint sources. -/
theorem probe_refinement {F G F' G' : Family} (h : Follows F F') (e : Follows G G') :
    Follows (from_probes F G L) (from_probes F' G' L) := by
  intro n
  obtain ⟨i,p⟩ := h n
  obtain ⟨j,q⟩ := e n
  refine ⟨(i+j)+n,?_⟩
  rintro v ⟨r,R,x,y,P,Q,W,k,A⟩
  have ir := Nat.le_trans (Nat.le_trans (Nat.le_add_right i j) (Nat.le_add_right _ n)) R
  have jr := Nat.le_trans (Nat.le_trans (Nat.le_add_left j i) (Nat.le_add_right _ n)) R
  have nr := Nat.le_trans (Nat.le_add_left n (i+j)) R
  exact ⟨n,Nat.le_refl _,x,y,p x (lower_cutoff ir P),q y (lower_cutoff jr Q),W,k,
    fun z Z=>FiniteModulusSum.monotone (positive n) (stage_monotone nr) (A z Z)⟩

theorem probe_cuts {F G F' G' : Family}
    (h : Follows F F') (e : Follows G G') (h' : Follows F' F) (e' : Follows G' G) :
    (Lower (from_probes F G L) v ↔ Lower (from_probes F' G' L) v) ∧
    (Upper (from_probes F G L) v ↔ Upper (from_probes F' G' L) v) := by
  have r := probe_refinement (L:=L) h e
  have s := probe_refinement (L:=L) h' e'
  constructor <;> constructor <;> rintro ⟨k,K,n,p⟩
  · obtain ⟨m,q⟩ := s n
    exact ⟨k,K,m,fun z Z=>p z (q z Z)⟩
  · obtain ⟨m,q⟩ := r n
    exact ⟨k,K,m,fun z Z=>p z (q z Z)⟩
  · obtain ⟨m,q⟩ := s n
    exact ⟨k,K,m,fun z Z=>p z (q z Z)⟩
  · obtain ⟨m,q⟩ := r n
    exact ⟨k,K,m,fun z Z=>p z (q z Z)⟩

#print axioms probe_refinement
#print axioms probe_cuts
#print axioms guess_transport
#print axioms late_restrict
#print axioms span_transport
#print axioms completed_transport
#print axioms completed_late_transport
#print axioms combined_cuts
end EndpointCutTransport1055
