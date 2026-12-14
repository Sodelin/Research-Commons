import PrimitiveCut
set_option autoImplicit false
namespace PrimitiveRecode
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Below Lower Upper Late lower_cutoff)
open SignedOrderCore PairArithmetic
open AnchoredMean (Up)
open NamedGraph (Agree)
open PrimitiveRate (formed)
variable {A B X Y F G R T : Family} {n : Nat} {z : Value}

def mix (X Y : Family) : Family := fun i x => X i x ∨ Y i x

private theorem late : Late (mix X Y) n z ↔ Late X n z ∨ Late Y n z := by
  constructor
  · rintro ⟨m,h,p|q⟩
    · exact .inl ⟨m,h,p⟩
    exact .inr ⟨m,h,q⟩
  rintro (⟨m,h,p⟩|⟨m,h,p⟩)
  · exact ⟨m,h,.inl p⟩
  exact ⟨m,h,.inr p⟩

private theorem first (s : Supply X) : Supply (mix X A) :=
  fun n => let ⟨x,h⟩ := s n; ⟨x,late.mpr (.inl h)⟩

private theorem joinLeft (p : Below X B) (q : Below A B) : Below (mix X A) B := by
  intro k hk
  obtain ⟨n,f⟩ := p k hk
  obtain ⟨m,g⟩ := q k hk
  refine ⟨n+m,?_⟩
  intro x y hx hy
  rcases late.mp hx with e|e
  · exact f x y (lower_cutoff (Nat.le_add_right _ _) e) (lower_cutoff (Nat.le_add_right _ _) hy)
  exact g x y (lower_cutoff (Nat.le_add_left _ _) e) (lower_cutoff (Nat.le_add_left _ _) hy)

private theorem joinRight (p : Below B X) (q : Below B A) : Below B (mix X A) := by
  intro k hk
  obtain ⟨n,f⟩ := p k hk
  obtain ⟨m,g⟩ := q k hk
  refine ⟨n+m,?_⟩
  intro x y hx hy
  rcases late.mp hy with e|e
  · exact f x y (lower_cutoff (Nat.le_add_right _ _) hx) (lower_cutoff (Nat.le_add_right _ _) e)
  exact g x y (lower_cutoff (Nat.le_add_left _ _) hx) (lower_cutoff (Nat.le_add_left _ _) e)

theorem bridge (sx : Supply X) (cx : Cauchy X) (xa : Agree X A) : Cauchy (mix X A) :=
  WeakAnchored.through sx (joinLeft cx xa.2) (joinRight cx xa.1)

private theorem weakUp (h : Up X Y) : Below X Y := by
  obtain ⟨k,hk,n,t⟩ := h
  intro i hi
  exact ⟨n,fun _ _ a b e => noLt (weak (RelationalTail.pos hk (t _ _ a b))) (RelationalTail.pos hi e)⟩

private theorem shift (sx : Supply X) (sy : Supply Y) (p : Below A X)
    (q : Below Y B) (h : Up X Y) : Up A B := by
  have t := AnchoredMean.through sx p (weakUp h) (.inr h)
  exact AnchoredMean.through sy (weakUp t) q (.inl t)

theorem congr (sx : Supply X) (sy : Supply Y) (sf : Supply F) (sg : Supply G)
    (cx : Cauchy X) (cy : Cauchy Y) (cf : Cauchy F) (cg : Cauchy G)
    (h : Up X Y) (xa : Agree X A) (yb : Agree Y B) (fr : Agree F R) (gt : Agree G T) :
    Agree (formed X F Y G) (formed A R B T) := by
  have u := shift sx sy (joinLeft cx xa.2) (joinRight cy yb.1) h
  have c := PrimitiveCut.cauchy (first sf) (first sg) (bridge sx cx xa) (bridge sy cy yb)
    (bridge sf cf fr) (bridge sg cg gt) u
  let W := formed (mix X A) (mix F R) (mix Y B) (mix G T)
  have sub {n z} (e : Late (formed X F Y G) n z) : Late W n z := by
    obtain ⟨x,f,y,g,p,q,r,t,o,v⟩ := PrimitiveRate.late.mp e
    exact PrimitiveRate.late.mpr ⟨x,f,y,g,late.mpr (.inl p),late.mpr (.inl q),
      late.mpr (.inl r),late.mpr (.inl t),o,v⟩
  have sup {n z} (e : Late (formed A R B T) n z) : Late W n z := by
    obtain ⟨x,f,y,g,p,q,r,t,o,v⟩ := PrimitiveRate.late.mp e
    exact PrimitiveRate.late.mpr ⟨x,f,y,g,late.mpr (.inr p),late.mpr (.inr q),
      late.mpr (.inr r),late.mpr (.inr t),o,v⟩
  constructor <;> intro k hk <;> obtain ⟨n,t⟩ := c k hk
  · exact ⟨n,fun _ _ a b => t _ _ (sub a) (sup b)⟩
  exact ⟨n,fun _ _ a b => t _ _ (sup a) (sub b)⟩
#print axioms bridge
#print axioms congr

/-- Strict lower and upper probes are invariant under changing all four
    representatives. The new names need only be supplied and agree. -/
theorem probes (sx : Supply X) (sy : Supply Y) (sf : Supply F) (sg : Supply G)
    (cx : Cauchy X) (cy : Cauchy Y) (cf : Cauchy F) (cg : Cauchy G)
    (h : Up X Y) (xa : Agree X A) (yb : Agree Y B) (fr : Agree F R) (gt : Agree G T)
    (sa : Supply A) (sb : Supply B) (sr : Supply R) (st : Supply T) (z : Value) :
    (Lower (formed X F Y G) z ↔ Lower (formed A R B T) z) ∧
    (Upper (formed X F Y G) z ↔ Upper (formed A R B T) z) :=
  FixedSorted.both (PrimitiveRate.supply sx sf sy sg h)
    (PrimitiveRate.supply sa sr sb st (shift sx sy xa.2 yb.1 h))
    (congr sx sy sf sg cx cy cf cg h xa yb fr gt) z
#print axioms probes
end PrimitiveRecode
