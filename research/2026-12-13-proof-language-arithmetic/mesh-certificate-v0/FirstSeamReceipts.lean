import FirstBadSeam
set_option autoImplicit false
namespace FirstSeamReceipts
open ModulusZone (Value)
open WindowSlope (le)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same)
open CompletedPacket (increment)
open GlobalSeamJumps (Tree raw normalized prefixSum)
open RawSeamCheck (check rejection)
variable {a b x y : Value}
open OrdinaryTag (ordinary)
open NamedGraph (Agree constant)
open GlobalSeamJumps (Certified)

private theorem constant_iff : Agree (constant x) (constant y) ↔ Same x y := by
  have sep {u v : Value} (h : lt u v) : RelationalTail.Sep (u.d*v.d) u v := by
    have q := scale (mulPos u.pos v.pos) (show 1≤v.v*u.d-u.v*v.d from (gap _ _).mp h)
    rw [timesComm _ 1,Int.one_mul] at q
    exact q
  constructor
  · intro s
    apply anti
    · apply order
      intro h
      obtain ⟨n,p⟩ := s.1 _ (mulPos y.pos x.pos)
      exact p x y ⟨n,Nat.le_refl _,rfl⟩ ⟨n,Nat.le_refl _,rfl⟩ (sep h)
    · apply order
      intro h
      obtain ⟨n,p⟩ := s.2 _ (mulPos x.pos y.pos)
      exact p y x ⟨n,Nat.le_refl _,rfl⟩ ⟨n,Nat.le_refl _,rfl⟩ (sep h)
  · intro s
    constructor
    · intro k hk
      refine ⟨0,?_⟩
      rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ f
      exact noLt (refl _) (RelationalTail.pos hk (GaugeReplay.carrySep s.symm rfl f))
    · intro k hk
      refine ⟨0,?_⟩
      rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ f
      exact noLt (refl _) (RelationalTail.pos hk (GaugeReplay.carrySep rfl s.symm f))

theorem faithful {p : Tree a b} {G : RationalDensity.Graph} (h : Certified p G)
    (ax : le a x) (xy : lt x y) (yb : le y b) :
    Agree (ordinary G x y) (constant (increment (raw p) x y)) ↔
      Same (increment (raw p) x y) (increment (normalized p) x y) := by
  obtain ⟨g,e⟩ := NormalizedSeamQuotients.exact (GlobalSeamJumps.unaligned h)
  have r := e x y ax xy yb
  have d := (OrdinaryTag.supply.mp g.1).2
  have s := OrdinaryTag.supply.mpr ⟨xy,FreeReflection.interior d ax xy yb (fun _ _ _ _ h=>h)⟩
  constructor
  · intro k
    exact constant_iff.mp (NamedGraph.trans s ⟨k.2,k.1⟩ r)
  · intro k
    have sup : RelationalTail.Supply (constant (increment (normalized p) x y)) :=
      fun n=>⟨_,n,Nat.le_refl _,rfl⟩
    exact NamedGraph.trans sup r (constant_iff.mpr k.symm)


theorem exact_iff {p : Tree a b} {G : RationalDensity.Graph} (h : Certified p G)
    (ax : le a x) (xy : lt x y) (yb : le y b) :
    Agree (ordinary G x y) (constant (increment (raw p) x y)) ↔
      Same (prefixSum p x) (prefixSum p y) :=
    (faithful h ax xy yb).trans (FirstBadSeam.interval_iff p)

/-- This is the first failed integral receipt, not just the first failed
    algebraic comparison. The graph may have different seam slopes. -/
theorem first_receipt {p : Tree a b} {G : RationalDensity.Graph}
    (h : Certified p G) (e : rejection p=some x) :
    lt a x ∧ lt x b ∧
      (∀ u v, le a u → lt u v → lt v x →
        Agree (ordinary G u v) (constant (increment (raw p) u v))) ∧
      (∀ u, le a u → lt u x →
        ¬Agree (ordinary G u x) (constant (increment (raw p) u x))) := by
  obtain ⟨ax,xb,good,bad⟩ := FirstBadSeam.earliest p e
  exact ⟨ax,xb,fun u v au uv vx=>(faithful h au uv (weak (TubePatch.smaller vx (weak xb)))).mpr
    (good u v au (weak uv) vx),fun u au ux z=>bad u au ux ((faithful h au ux (weak xb)).mp z)⟩

#print axioms faithful
#print axioms exact_iff
#print axioms first_receipt
end FirstSeamReceipts
