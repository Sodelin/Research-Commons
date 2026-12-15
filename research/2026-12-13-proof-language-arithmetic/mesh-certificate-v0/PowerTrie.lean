import PowerUpdate
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once
variable {n : Nat}

/-- Full dense cache. The two slots at a leaf are the two right-hand sides.
    A missing proof differs from a present proof selecting no rows. -/
inductive SCache : Type where
  | leaf (off on : Option (List Bool))
  | fork (off on : SCache)

def SCache.read : SCache → List Bool → Bool → Option (List Bool)
  | .leaf a b,[],c => if c then b else a
  | .fork a _,false::xs,c => a.read xs c
  | .fork _ b,true::xs,c => b.read xs c
  | _,_,_ => none

def SCache.query (cache : SCache) (t : Line) := cache.read t.bits t.rhs

def materialize : Nat → (Line → Option (List Bool)) → SCache
  | 0,f => .leaf (f ⟨[],false⟩) (f ⟨[],true⟩)
  | k+1,f =>
    .fork (materialize k (fun t=>f ⟨false::t.bits,t.rhs⟩))
          (materialize k (fun t=>f ⟨true::t.bits,t.rhs⟩))

def SCache.slots : SCache → Nat
  | .leaf _ _ => 2
  | .fork a b => a.slots+b.slots

theorem read_materialized (n : Nat) (f : Line → Option (List Bool)) (t : Line) :
    (materialize n f).query t=if t.bits.length=n then f t else none := by
  cases t with
  | mk xs c =>
    induction n generalizing xs f with
    | zero =>
      cases xs with
      | nil => cases c <;> rfl
      | cons _ _ => rfl
    | succ k ih =>
      cases xs with
      | nil => rfl
      | cons b xs =>
        have e := ih (fun t=>f ⟨b::t.bits,t.rhs⟩) xs
        change _=if xs.length+1=k+1 then f ⟨b::xs,c⟩ else none
        change _=if xs.length=k then f ⟨b::xs,c⟩ else none at e
        by_cases h : xs.length=k
        · rw [if_pos (congrArg Nat.succ h)]
          rw [if_pos h] at e
          cases b <;> exact e
        rw [if_neg (fun g=>h (Nat.succ.inj g))]
        rw [if_neg h] at e
        cases b <;> exact e

def cacheStep (old : SCache) (x : Claim n) := materialize n (updateS old.query x)

def cacheDP : List (Claim n) → SCache
  | [] => materialize n (lookupS ([] : List (Claim n)))
  | x::ts => cacheStep (cacheDP ts) x

/-- Counts logical slots only, not bytes or the total work across layers. -/
theorem cache_slots (ts : List (Claim n)) : (cacheDP ts).slots=2^(n+1) := by
  have s (k : Nat) (f : Line → Option (List Bool)) : (materialize k f).slots=2^(k+1) := by
    induction k generalizing f with
    | zero => rfl
    | succ k ih =>
      rw [materialize,SCache.slots,ih,ih,Nat.pow_succ 2 (k+1),Nat.mul_two]
  cases ts with
  | nil => exact s _ _
  | cons x ts => exact s _ _

private theorem xlen (a b : List Bool) (l : a.length=b.length) :
    (xorList a b).length=b.length := by
  induction a generalizing b with
  | nil => cases b <;> first | rfl | contradiction
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys => exact congrArg Nat.succ (ih ys (Nat.succ.inj l))

private theorem widthS (ts : List (Claim n)) (bs : List Bool) : (syndrome ts bs).bits.length=n := by
  have z (k) : (List.replicate k false).length=k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,List.length_cons,ih]
  induction ts generalizing bs with
  | nil => exact z n
  | cons x xs ih =>
    cases bs with
    | nil => exact z n
    | cons b bs =>
      cases b with
      | false => exact ih bs
      | true => exact (xlen _ _ ((line_size x).trans (ih bs).symm)).trans (ih bs)

/-- Every target, including malformed widths, gets exactly the reference
    lookup result, not merely another mask of the same minimum weight. -/
theorem cache_exact (ts : List (Claim n)) (t : Line) : (cacheDP ts).query t=lookupS ts t := by
  have bad {t : Line} (xs : List (Claim n)) (h : t.bits.length≠n) : lookupS xs t=none := by
    apply (lookup_spec xs t).1.mpr
    intro bs _ e
    apply h
    rw [←e]
    exact widthS xs bs
  induction ts generalizing t with
  | nil =>
    rw [cacheDP,read_materialized]
    split
    · rfl
    next h => exact (bad [] h).symm
  | cons x ts ih =>
    rw [cacheDP,cacheStep,read_materialized]
    split
    next l =>
      rw [update_exact ts x t l]
      unfold updateS
      rw [ih,ih]
    next h => exact (bad _ h).symm

#print axioms read_materialized
#print axioms cache_slots
#print axioms cache_exact
#eval (cacheDP ([] : List (Claim 0))).slots
#eval (cacheDP [ab,ac,bc]).slots
#eval (cacheDP [ab,ac,bc]).query (pack (clash 3))
#eval (cacheDP [ab,ab,ac]).query (pack ab)
#eval (cacheDP [ab,ab,ac]).query (pack (clash 3))
#eval (cacheDP [ab,ab,ac]).query ⟨[],false⟩
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once

