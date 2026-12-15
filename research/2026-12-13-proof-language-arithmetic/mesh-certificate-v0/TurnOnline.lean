import TurnCarry
set_option autoImplicit false
namespace TurnFlux.Pivot.Batch.Address.Online
open CircleChart (Vertex UnitVertex)
variable {S : Type} {f : Poll S} {s t : S} {xs : Tape} {F : Nat → Vertex}

structure Build where
  count : Nat
  stack : Forest 0
  forks : Nat
  ok : Bool
  polls : Nat

def start : Build := ⟨0,.empty,0,true,0⟩

def accept (a : Build) (x : Vertex) : Build :=
  let z := push a.stack a.count (.tip x)
  ⟨a.count+1,z.1,a.forks+z.2,stamp x && a.ok,a.polls+1⟩

-- State is strict and accumulates from left to right. No pending transcript.
def scan (f : Poll S) (v : Live f) (a : Build) : Build × S :=
  match e : f v.val with
  | none => ({a with polls := a.polls+1},v.val)
  | some (x,t) => scan f ⟨t,Acc.inv v.property ⟨x,e⟩⟩ (accept a x)
termination_by v
decreasing_by exact ⟨x,e⟩

structure Invariant (F : Nat → Vertex) (a : Build) (terminal : Nat) : Prop where
  fits : Fits F a.stack a.count
  joins : a.forks+slots a.stack=a.count
  tests : a.ok=true ↔ ∀ i, i<a.count → UnitVertex (F i)
  polls : a.polls=a.count+terminal

theorem initial (F : Nat → Vertex) : Invariant F start 0 :=
  ⟨.empty,rfl,⟨fun _ _ e => False.elim (Nat.not_lt_zero _ e),fun _ => rfl⟩,rfl⟩

private theorem screened_one (x : Vertex) (b : Bool) :
    (stamp x && b)=true ↔ UnitVertex x ∧ b=true := by
  let d : Decidable (UnitVertex x) := by unfold UnitVertex;infer_instance
  change (decide (UnitVertex x) && b)=true ↔ _
  apply (show ∀ (p : Prop) (d : Decidable p), (@decide p d && b)=true ↔ p ∧ b=true from ?_)
  intro p d
  cases d with
  | isTrue h => exact ⟨fun t => ⟨h,t⟩,fun t => t.2⟩
  | isFalse h => exact ⟨fun v => (nomatch v),fun v => False.elim (h v.1)⟩

theorem accepted {a : Build} (p : Invariant F a 0) : Invariant F (accept a (F a.count)) 0 := by
  refine ⟨insert p.fits ?_,?_,?_,congrArg Nat.succ p.polls⟩
  · intro j u v
    exact congrArg F (Nat.le_antisymm u (Nat.le_of_lt_succ v))
  · dsimp only [accept]
    rw [Nat.add_assoc,carries,←Nat.add_assoc,p.joins]
  dsimp only [accept]
  constructor
  · intro h j u
    obtain ⟨x,y⟩ := (screened_one _ _).mp h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with rfl|v
    · exact x
    exact p.tests.mp y j v
  intro h
  exact (screened_one _ _).mpr ⟨h _ (Nat.lt_succ_self _),
    p.tests.mpr (fun j u => h _ (Nat.lt_succ_of_lt u))⟩

theorem scanned (e : Ended f s xs t) (d : Stops f s) (a : Build) (p : Invariant F a 0)
    (g : ∀ j, j<xs.length → input xs j=F (a.count+j)) :
    let b := scan f ⟨s,d⟩ a
    b.2=t ∧ b.1.count=a.count+xs.length ∧ Invariant F b.1 1 := by
  induction e generalizing a with
  | stop e =>
    rw [scan]
    split
    · exact ⟨rfl,rfl,⟨p.fits,p.joins,p.tests,congrArg Nat.succ p.polls⟩⟩
    next z =>
      dsimp only at z
      rw [e] at z
      cases z
  | @more s t u x xs e _ ih =>
    have head : x=F a.count := g 0 (Nat.succ_pos _)
    subst x
    rw [scan]
    split
    next z =>
      dsimp only at z
      rw [e] at z
      cases z
    next y r z =>
      dsimp only at z
      rw [e] at z
      cases z
      have tail (j : Nat) (w : j<xs.length) :
          input xs j=F ((accept a (F a.count)).count+j) := by
        have b := g (j+1) (Nat.succ_lt_succ w)
        unfold input at b
        rw [advance_cursor] at b
        dsimp only [accept]
        rw [Nat.succ_add]
        exact b
      obtain ⟨v,w,q⟩ := ih (Acc.inv d ⟨_,e⟩) _ (accepted p) tail
      exact ⟨v,w.trans (Nat.succ_add _ _),q⟩

-- The old transcript is a proof witness only. No drain, tape or fetch
-- occurs in the executable definitions scan, packBank, build.
def packBank (a : Build) :=
  finish a.stack a.count a.count (.tip RealTurn.one) (.tip RealTurn.one)

theorem packed {a : Build} (p : Invariant F a 1) :
    (packBank a).height=levels a.stack ∧
    (packBank a).forks=levels a.stack*2 ∧
    Range F 0 a.count (packBank a).bank := by
  obtain ⟨b,c,e⟩ := sealed p.fits a.count (r:=.tip RealTurn.one)
    (fun _ g h => False.elim (Nat.not_lt_of_ge g h)) (.tip RealTurn.one)
  exact ⟨b.trans (Nat.zero_add _),c,e⟩

theorem fed (v : Live f) (e : Ended f v.val xs t) :
    let z := scan f v start
    z.2=t ∧ z.1.count=xs.length ∧ Invariant (input xs) z.1 1 := by
  obtain ⟨a,b,c⟩ := scanned e v.property start (initial (input xs))
    (fun j _ => congrArg (input xs) (Nat.zero_add j).symm)
  exact ⟨a,b.trans (Nat.zero_add _),c⟩

structure Cache (S : Type) where
  last : S
  count : Nat
  polls : Nat
  merges : Nat
  roots : Nat
  page : Done
  ok : Bool
  valid : ok=true → ∀ i, i<count → UnitVertex (source page.bank i)

private theorem guarded (v : Live f) :
    let a := (scan f v start).1
    a.ok=true → ∀ i, i<a.count → UnitVertex (source (packBank a).bank i) := by
  have p := (fed v (trace v).1).2.2
  intro a h i g
  rw [(packed p).2.2 i (Nat.zero_le _) g]
  exact p.tests.mp h i g

def build (f : Poll S) (v : Live f) : Cache S :=
  let z := scan f v start
  let a := z.1
  ⟨z.2,a.count,a.polls,a.forks,slots a.stack,packBank a,a.ok,guarded v⟩

structure Verified (xs : Tape) (t : S) (c : Cache S) : Prop where
  last : c.last=t
  count : c.count=xs.length
  polls : c.polls=xs.length+1
  merges : c.merges+c.roots=xs.length
  finishCount : c.page.forks=c.page.height*2
  test : c.ok=true ↔ Units xs
  get : Range (input xs) 0 xs.length c.page.bank
  level : ∀ n, xs.length=n+1 → c.page.height=depth n

theorem built (v : Live f) (e : Ended f v.val xs t) : Verified xs t (build f v) := by
  obtain ⟨a,b,p⟩ := fed v e
  obtain ⟨h,u,g⟩ := packed p
  have z := p.tests
  rw [b] at z g
  refine ⟨a,b,p.polls.trans (congrArg Nat.succ b),p.joins.trans b,
    u.trans (congrArg (fun x => x*2) h.symm),z,g,?_⟩
  intro n w
  apply h.trans
  exact exact_height ((b.trans w) ▸ p.fits)

#print axioms initial
#print axioms accepted
#print axioms scanned
#print axioms packed
#print axioms fed
#print axioms built
end TurnFlux.Pivot.Batch.Address.Online
