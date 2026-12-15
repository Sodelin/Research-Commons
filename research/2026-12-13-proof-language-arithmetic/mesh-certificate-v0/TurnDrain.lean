import TurnTape
set_option autoImplicit false
namespace TurnFlux.Pivot.Batch.Address
open CircleChart (Vertex UnitVertex)
variable {S : Type} {F : Nat → Vertex} {n i : Nat}

abbrev Poll (S : Type) := S → Option (Vertex × S)

-- Proof-erased termination; only the poll supplies data.
def After (f : Poll S) (t s : S) := ∃ x, f s = some (x,t)
abbrev Stops (f : Poll S) (s : S) := Acc (After f) s
variable {f : Poll S} {s t : S} {x : Vertex}

structure BatchData (S : Type) where
  last : S
  tape : Tape
  count : Nat
  polls : Nat
  ok : Bool
  size : tape.length=count

def stamp (x : Vertex) : Bool := by
  let _ : Decidable (UnitVertex x) := by unfold UnitVertex;infer_instance
  exact decide (UnitVertex x)

def BatchData.push (x : Vertex) (b : BatchData S) : BatchData S :=
  ⟨b.last,x::b.tape,b.count+1,b.polls+1,stamp x && b.ok,congrArg Nat.succ b.size⟩

def Live (f : Poll S) := {s // Stops f s}

private theorem wf_live (f : Poll S) :
    WellFounded (fun t s : Live f => After f t.val s.val) := by
  constructor
  intro s
  obtain ⟨s,h⟩ := s
  induction h with
  | intro s next ih =>
    constructor
    rintro ⟨t,g⟩ e
    exact ih t e

instance (f : Poll S) : WellFoundedRelation (Live f) where
  rel t s := After f t.val s.val
  wf := wf_live f

def drain (f : Poll S) (s : Live f) : BatchData S :=
  match e : f s.val with
  | none => ⟨s.val,[],0,1,true,rfl⟩
  | some (x,t) => (drain f ⟨t,Acc.inv s.property ⟨x,e⟩⟩).push x
termination_by s
decreasing_by exact ⟨x,e⟩

-- A finite trace is exact: no skipped values and the very next poll fails.
inductive Ended (f : Poll S) : S → Tape → S → Prop where
  | stop {s} : f s = none → Ended f s [] s
  | more {s t u x xs} : f s = some (x,t) → Ended f t xs u → Ended f s (x::xs) u

variable {xs : Tape} {u : S}

theorem Ended.stops (r : Ended f s xs u) : Stops f s := by
  induction r with
  | stop e =>
    constructor
    rintro _ ⟨_,z⟩
    rw [e] at z
    cases z
  | more e _ ih =>
    constructor
    rintro _ ⟨_,z⟩
    rw [e] at z
    cases z
    exact ih

theorem Ended.unique (r : Ended f s xs u) {ys : Tape} (p : Ended f s ys t) :
    xs=ys ∧ u=t := by
  induction r generalizing ys with
  | stop e =>
    cases p with
    | stop => exact ⟨rfl,rfl⟩
    | more z _ => rw [e] at z;cases z
  | more e _ ih =>
    cases p with
    | stop z => rw [e] at z;cases z
    | more z q =>
      rw [e] at z
      cases z
      obtain ⟨rfl,rfl⟩ := ih q
      exact ⟨rfl,rfl⟩

theorem trace (v : Live f) :
    let z := drain f v
    Ended f v.val z.tape z.last ∧ z.polls=z.count+1 := by
  induction v using (wf_live f).induction with
  | h s ih =>
    rw [drain]
    split
    next e => exact ⟨.stop e,rfl⟩
    next x t e =>
      obtain ⟨p,q⟩ := ih ⟨t,Acc.inv s.property ⟨x,e⟩⟩ ⟨x,e⟩
      exact ⟨.more e p,congrArg Nat.succ q⟩

theorem terminates : Stops f s ↔ ∃ xs u, Ended f s xs u := by
  constructor
  · intro h
    exact ⟨_,_,(trace (f:=f) ⟨s,h⟩).1⟩
  rintro ⟨_,_,r⟩
  exact r.stops

theorem drained (v : Live f) (r : Ended f v.val xs u) :
    let z := drain f v
    z.tape=xs ∧ z.last=u ∧ z.count=xs.length ∧ z.polls=xs.length+1 := by
  obtain ⟨p,q⟩ := trace v
  obtain ⟨rfl,rfl⟩ := p.unique r
  exact ⟨rfl,rfl,(drain f v).size.symm,q.trans (congrArg Nat.succ (drain f v).size.symm)⟩

def Units (xs : Tape) := ∀ i, i<xs.length → UnitVertex (input xs i)

theorem units_cons : Units (x::xs) ↔ UnitVertex x ∧ Units xs := by
  constructor
  · intro h
    refine ⟨h 0 (Nat.succ_pos _),?_⟩
    intro i p
    have z := h (i+1) (Nat.succ_lt_succ p)
    unfold input at z
    rw [advance_cursor] at z
    exact z
  rintro ⟨a,b⟩ ( _ | i ) u
  · exact a
  unfold input
  rw [advance_cursor]
  exact b i (Nat.lt_of_succ_lt_succ u)

private theorem both {x y : Bool} : (x && y)=true ↔ x=true ∧ y=true := by
  cases x <;> cases y
  · exact ⟨fun h => (nomatch h),fun h => nomatch h.left⟩
  · exact ⟨fun h => (nomatch h),fun h => nomatch h.left⟩
  · exact ⟨fun h => (nomatch h),fun h => nomatch h.right⟩
  exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩

private theorem vote (p : Prop) [d : Decidable p] : decide p=true ↔ p := by
  cases d with
  | isTrue h => exact ⟨fun _ => h,fun _ => rfl⟩
  | isFalse h => exact ⟨fun v => (nomatch v),fun v => False.elim (h v)⟩

theorem screened (v : Live f) :
    (drain f v).ok=true ↔ Units (drain f v).tape := by
  induction v using (wf_live f).induction with
  | h s ih =>
    rw [drain]
    split
    · exact ⟨fun _ i p => False.elim (Nat.not_lt_zero i p),fun _ => rfl⟩
    next x t e =>
      have b := ih ⟨t,Acc.inv s.property ⟨x,e⟩⟩ ⟨x,e⟩
      dsimp only [BatchData.push]
      let _ : Decidable (UnitVertex x) := by unfold UnitVertex;infer_instance
      have a : stamp x = true ↔ UnitVertex x := vote _
      constructor
      · intro u
        obtain ⟨p,q⟩ := both.mp u
        exact units_cons.mpr ⟨a.mp p,b.mp q⟩
      intro u
      obtain ⟨p,q⟩ := units_cons.mp u
      exact both.mpr ⟨a.mpr p,b.mpr q⟩

#print axioms drain
#print axioms Ended.stops
#print axioms Ended.unique
#print axioms trace
#print axioms terminates
#print axioms drained
#print axioms units_cons
#print axioms screened
end TurnFlux.Pivot.Batch.Address
