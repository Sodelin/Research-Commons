import Trailing
set_option autoImplicit false
namespace FreeProofAction.RawDivisor
open ActionPrimes
open OddObserver (Odd)
open BinaryPhase (value run)
open Trailing (divisor twice D Machine)

-- Part d k means that the odd part is .app d and the raw input is
-- recovered by doubling it k times. Neither datum is input to entry.
structure Part (m : Body) where
  d : Body
  k : Nat
  odd : Odd d
  replay : divisor d k = m

variable {m : Body}

def peel : (fuel m : Body) → PrefixLE m fuel → m ≠ .x → Part m
  | .x, _, h, ne => False.elim (ne (prefix_zero_only h))
  | .app _, .x, _, ne => False.elim (ne rfl)
  | .app fuel, .app d, bound, ne => by
    letI := factorDecision double (.app d)
    if even : FactorsInto double (.app d) then
      let q := proofBodyQuotient double (.app d)
      have e : substituteArrow double q = .app d := proofBodyQuotient_spec double_irreducible.1 even
      have pos : q ≠ .x := by
        intro g
        rw [g,mul_zero_right] at e
        exact ne e.symm
      have decr := nonunit_scale_strict_suffix double_irreducible.1 double_irreducible.2.1 pos e
      let t := peel fuel q (strict_suffix_shortens_fuel decr bound) pos
      exact ⟨t.d,t.k+1,t.odd,by rw [divisor,t.replay,twice,scale_comm]; exact e⟩
    else exact ⟨d,0,even,rfl⟩

def parts (m : Body) (h : m ≠ .x) : Part m := peel m m (prefix_refl m) h

theorem unique {d e : Body} (h : Odd d) (g : Odd e) (i j : Nat)
    (eq : divisor d i = divisor e j) : d=e ∧ i=j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨Body.app.inj eq,rfl⟩
    | succ j => exact False.elim (h ⟨divisor e j,(scale_comm ..).trans eq.symm⟩)
  | succ i ih =>
    cases j with
    | zero => exact False.elim (g ⟨divisor d i,(scale_comm ..).trans eq⟩)
    | succ j =>
      obtain ⟨u,v⟩ := ih j (scale_cancel_positive double_irreducible.1 eq)
      exact ⟨u,congrArg Nat.succ v⟩

theorem canonical (a b : Part m) : a=b := by
  cases a with
  | mk d i hd u =>
    cases b with
    | mk e j he v =>
      obtain ⟨rfl,rfl⟩ := unique hd he i j (u.trans v.symm)
      rfl

def count (p : Part m) := rank (.app p.d) + p.k

-- A compiled machine and the optimality theorem for this *raw* divisor.
structure Result (m : Body) where
  part : Part m
  machine : Machine m (count part)
  lower : ∀ {n : Nat} (f : Bool → Fin n → Fin n) (a : Fin n) (P : Fin n → Prop) (b : Body),
    (∀ w, PrefixLE b (value w) → (P (run f a w) ↔ D m w)) → count part ≤ n

def build (p : Part m) : Result m := by
  refine ⟨p,?_,?_⟩
  · exact Eq.mp (congrArg (fun u => Machine u (count p)) p.replay) (Trailing.compile p.d p.k)
  intro n f a P b h
  apply Trailing.slots_needed p.odd p.k f a P b
  intro w l
  rw [p.replay]
  exact h _ l

def entry : (m : Body) → Option (Result m)
  | .x => none
  | .app d => some (build (parts (.app d) (fun e => nomatch e)))

theorem guard (m : Body) : entry m = none ↔ m = .x := by
  cases m with
  | x => exact ⟨fun _=>rfl,fun _=>rfl⟩
  | app d => exact ⟨(fun q=>nomatch q),fun q=>nomatch q⟩

theorem total (h : m ≠ .x) : ∃ c, entry m = some c := by
  cases m with
  | x => exact False.elim (h rfl)
  | app d => exact ⟨_,rfl⟩

theorem replay (c : Result m) (w : List Bool) :
    Trailing.test c.machine w = true ↔ FactorsInto m (value w) :=
  Trailing.test_iff _ _

theorem optimal {n : Nat} (c : Result m) (f : Bool → Fin n → Fin n)
    (a : Fin n) (P : Fin n → Prop) (b : Body)
    (correct : ∀ w, PrefixLE b (value w) → (P (run f a w) ↔ FactorsInto m (value w))) :
    count c.part ≤ n := c.lower f a P b correct

-- Zero is rejected explicitly, not treated as a machine accepting everything.
def query (m : Body) (w : List Bool) : Option Bool :=
  (entry m).map (fun c => Trailing.test c.machine w)

theorem checked (m : Body) (w : List Bool) :
    query m w = some true ↔ FactorsInto m (value w) := by
  cases m with
  | x =>
    refine ⟨(fun q=>nomatch q),?_⟩
    rintro ⟨t,e⟩
    exact False.elim (BinaryPhase.positive w e.symm)
  | app d =>
    obtain ⟨c,g⟩ := total (m:=.app d) (fun e=>nomatch e)
    unfold query
    rw [g]
    exact ⟨fun e => (replay _ _).mp (Option.some.inj e),
      fun h => congrArg some ((replay c _).mpr h)⟩

def stats (m : Body) : Option (Nat × Nat × Nat) :=
  (entry m).map (fun c => (rank (.app c.part.d),c.part.k,count c.part))

theorem identified (m d : Body) (k : Nat) :
    stats m = some (rank (.app d),k,rank (.app d)+k) ↔ Odd d ∧ divisor d k = m := by
  cases bodyEq m .x with
  | isTrue g =>
    subst m
    exact ⟨(fun q=>nomatch q),fun h=>False.elim (Trailing.nz d k h.2)⟩
  | isFalse ne =>
    obtain ⟨c,g⟩ := total ne
    unfold stats
    rw [g]
    constructor
    · intro e
      obtain ⟨r,s⟩ := Prod.mk.inj (Option.some.inj e)
      have h : .app c.part.d = Body.app d := prefix_antisymm
        ((rank_iff _ _).mpr (Nat.le_of_eq r)) ((rank_iff _ _).mpr (Nat.le_of_eq r.symm))
      have v : c.part.k = k := (Prod.mk.inj s).1
      rw [←Body.app.inj h,←v]
      exact ⟨c.part.odd,c.part.replay⟩
    rintro ⟨hp,hm⟩
    have t := canonical c.part ⟨d,k,hp,hm⟩
    change some (rank (.app c.part.d),c.part.k,count c.part) = _
    rw [t]
    rfl

#print axioms identified

#eval [0,1,2,7,8,12,40,72].map (fun n => stats (PrimeOrbit.body n))
#eval let twelve := [false,false,true]
      [0,1,2,7,8,12,40,72].map (fun n => query (PrimeOrbit.body n) twelve)

#print axioms peel
#print axioms parts
#print axioms unique
#print axioms canonical
#print axioms build
#print axioms entry
#print axioms guard
#print axioms total
#print axioms replay
#print axioms optimal
#print axioms checked
end FreeProofAction.RawDivisor
