import Init

set_option autoImplicit false
namespace RelationalReplay
inductive Trace where
  | start
  | step (b : Bool) (t : Trace)
variable {S : Type}
variable (Seed : S → Prop) (Edge : Bool → S → S → Prop)
inductive Run : Trace → S → Prop where
  | start {x : S} : Seed x → Run .start x
  | step {t : Trace} {b : Bool} {x y : S} : Run t x → Edge b x y → Run (.step b t) y

def Agree (Obs : S → S → Prop) : Prop :=
  ∀ t x y, Run Seed Edge t x → Run Seed Edge t y → Obs x y
def Local (Obs : S → S → Prop) : Prop :=
  (∀ x y, Seed x → Seed y → Obs x y) ∧
  (∀ t b x y u v, Run Seed Edge t x → Run Seed Edge t y →
    Obs x y → Edge b x u → Edge b y v → Obs u v)

theorem exact_agreement (Obs : S → S → Prop) :
    Agree Seed Edge Obs ↔ Local Seed Edge Obs := by
  constructor
  · intro h
    exact ⟨fun _ _ hx hy => h _ _ _ (.start hx) (.start hy),
      fun _ _ _ _ _ _ hx hy _ hu hv => h _ _ _ (.step hx hu) (.step hy hv)⟩
  · rintro ⟨hs, he⟩ t x y hx hy
    induction hx generalizing y with
    | start hx =>
      cases hy with
      | start hy => exact hs _ _ hx hy
    | step hx ex ih =>
      cases hy with
      | step hy ey => exact he _ _ _ _ _ _ hx hy (ih _ hy) ex ey

theorem coverage_iff :
    (∀ t, ∃ x, Run Seed Edge t x) ↔
      (∃ x, Seed x) ∧
        (∀ t b, (∃ x, Run Seed Edge t x) →
          ∃ x y, Run Seed Edge t x ∧ Edge b x y) := by
  constructor
  · intro h
    constructor
    · obtain ⟨x,hx⟩ := h .start
      cases hx with
      | start hs => exact ⟨x,hs⟩
    · intro t b _
      obtain ⟨y,hy⟩ := h (.step b t)
      cases hy with
      | step hr he => exact ⟨_, _, hr, he⟩
  · rintro ⟨⟨x,hx⟩, he⟩ t
    induction t with
    | start => exact ⟨x,.start hx⟩
    | step b t ih =>
      obtain ⟨x,y,hr,he⟩ := he t b ih
      exact ⟨y,.step hr he⟩

#print axioms exact_agreement
#print axioms coverage_iff
end RelationalReplay


namespace RelationalReplay
namespace BoundedSupport

variable {S : Type}

def depth : Trace → Nat
  | .start => 0
  | .step _ t => depth t + 1

structure Snapshot (S : Type) where
  states : List S
  roots : List S
  hops : List (Bool × S × S)

def Snapshot.seed (f : Snapshot S) (x : S) : Prop := x ∈ f.roots
def Snapshot.edge (f : Snapshot S) (b : Bool) (x y : S) : Prop :=
  (b,x,y) ∈ f.hops

def Snapshot.Sound (f : Snapshot S) (Seed : S → Prop)
    (Edge : Bool → S → S → Prop) : Prop :=
  (∀ x, f.seed x → Seed x) ∧ (∀ b x y, f.edge b x y → Edge b x y)

def Snapshot.Internal (f : Snapshot S) : Prop :=
  (∀ x, f.seed x → x ∈ f.states) ∧
  (∀ b x y, f.edge b x y → x ∈ f.states ∧ y ∈ f.states)

def Snapshot.merge (f g : Snapshot S) : Snapshot S :=
  ⟨f.states ++ g.states, f.roots ++ g.roots, f.hops ++ g.hops⟩

theorem mono_run {Seed Seed' : S → Prop} {Edge Edge' : Bool → S → S → Prop}
    (hs : ∀ x, Seed x → Seed' x)
    (he : ∀ b x y, Edge b x y → Edge' b x y)
    {t : Trace} {x : S} (h : Run Seed Edge t x) : Run Seed' Edge' t x := by
  induction h with
  | start h => exact .start (hs _ h)
  | step _ h ih => exact .step ih (he _ _ _ h)

/-- For computational capture retain the constructor data in Type, not only a
    proof-irrelevant proposition that a run exists. -/
inductive Certificate (Seed : S → Prop) (Edge : Bool → S → S → Prop) :
    Trace → S → Type where
  | start {x : S} : Seed x → Certificate Seed Edge .start x
  | step {t : Trace} {b : Bool} {x y : S} :
      Certificate Seed Edge t x → Edge b x y → Certificate Seed Edge (.step b t) y

variable {Seed : S → Prop} {Edge : Bool → S → S → Prop}

def Certificate.toRun {t : Trace} {x : S} :
    Certificate Seed Edge t x → Run Seed Edge t x
  | .start h => .start h
  | .step c h => .step c.toRun h

theorem run_iff_nonempty_certificate {t : Trace} {x : S} :
    Run Seed Edge t x ↔ Nonempty (Certificate Seed Edge t x) := by
  constructor
  · intro h
    induction h with
    | start h => exact ⟨.start h⟩
    | step _ he ih =>
      obtain ⟨c⟩ := ih
      exact ⟨.step c he⟩
  · rintro ⟨c⟩
    exact c.toRun

def Certificate.capture {t : Trace} {x : S} :
    Certificate Seed Edge t x → Snapshot S
  | .start (x := x) _ => ⟨[x], [x], []⟩
  | .step (b := b) (x := x) (y := y) c _ =>
    let r := c.capture
    ⟨y :: r.states, r.roots, (b,x,y) :: r.hops⟩

theorem capture_lengths {t : Trace} {x : S} (c : Certificate Seed Edge t x) :
    c.capture.roots.length = 1 ∧ c.capture.hops.length = depth t ∧
      c.capture.states.length = depth t+1 := by
  induction c with
  | start _ => exact ⟨rfl,rfl,rfl⟩
  | step _ _ ih =>
    obtain ⟨hr,hh,hs⟩ := ih
    simp only [Certificate.capture, List.length_cons, depth, hr, hh, hs, and_self, Nat.add_zero]

theorem capture_terminal {t : Trace} {x : S} (c : Certificate Seed Edge t x) :
    x ∈ c.capture.states := by
  cases c <;> exact List.Mem.head _

theorem capture_sound {t : Trace} {x : S} (c : Certificate Seed Edge t x) :
    c.capture.Sound Seed Edge := by
  induction c with
  | @start x hs =>
    constructor
    · intro y hy
      change y ∈ [x] at hy
      rw [List.mem_singleton.mp hy]
      exact hs
    · intro b u v h
      cases h
  | @step t b x y c he ih =>
    constructor
    · exact ih.1
    · intro b' u v hh
      change (b',u,v) ∈ (b,x,y) :: c.capture.hops at hh
      rcases List.mem_cons.mp hh with h | h
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        exact he
      · exact ih.2 _ _ _ h

theorem capture_internal {t : Trace} {x : S} (c : Certificate Seed Edge t x) :
    c.capture.Internal := by
  induction c with
  | start _ =>
    exact ⟨fun _ h => h, fun _ _ _ h => False.elim (List.not_mem_nil h)⟩
  | @step t b x y c he ih =>
    constructor
    · intro z hz
      exact List.Mem.tail _ (ih.1 _ hz)
    · intro b' u v hh
      change (b',u,v) ∈ (b,x,y) :: c.capture.hops at hh
      rcases List.mem_cons.mp hh with h | h
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        exact ⟨List.Mem.tail _ (capture_terminal c), List.Mem.head _⟩
      · have huv := ih.2 _ _ _ h
        exact ⟨List.Mem.tail _ huv.1, List.Mem.tail _ huv.2⟩

theorem capture_run {t : Trace} {x : S} (c : Certificate Seed Edge t x) :
    Run c.capture.seed c.capture.edge t x := by
  induction c with
  | start _ => exact .start (List.Mem.head _)
  | @step t b x y c he ih =>
    refine .step (mono_run (fun _ h => h) (fun _ _ _ h => List.Mem.tail _ h) ih) ?_
    exact List.Mem.head _

theorem merge_left {f g : Snapshot S} {t : Trace} {x : S}
    (h : Run f.seed f.edge t x) : Run (f.merge g).seed (f.merge g).edge t x :=
  mono_run (fun _ h => List.mem_append.mpr (Or.inl h))
    (fun _ _ _ h => List.mem_append.mpr (Or.inl h)) h

theorem merge_right {f g : Snapshot S} {t : Trace} {x : S}
    (h : Run g.seed g.edge t x) : Run (f.merge g).seed (f.merge g).edge t x :=
  mono_run (fun _ h => List.mem_append.mpr (Or.inr h))
    (fun _ _ _ h => List.mem_append.mpr (Or.inr h)) h

theorem merge_sound {f g : Snapshot S}
    (hf : f.Sound Seed Edge) (hg : g.Sound Seed Edge) :
    (f.merge g).Sound Seed Edge := by
  constructor
  · intro x hx
    exact (List.mem_append.mp hx).elim (hf.1 x) (hg.1 x)
  · intro b x y hxy
    exact (List.mem_append.mp hxy).elim (hf.2 b x y) (hg.2 b x y)

theorem merge_internal {f g : Snapshot S}
    (hf : f.Internal) (hg : g.Internal) : (f.merge g).Internal := by
  constructor
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append.mpr (Or.inl (hf.1 x hx))
    · exact List.mem_append.mpr (Or.inr (hg.1 x hx))
  · intro b x y hxy
    rcases List.mem_append.mp hxy with hxy | hxy
    · obtain ⟨hx,hy⟩ := hf.2 _ _ _ hxy
      exact ⟨List.mem_append.mpr (Or.inl hx), List.mem_append.mpr (Or.inl hy)⟩
    · obtain ⟨hx,hy⟩ := hg.2 _ _ _ hxy
      exact ⟨List.mem_append.mpr (Or.inr hx), List.mem_append.mpr (Or.inr hy)⟩

/-- The same endpoints and the same external trace survive within one finite
    state/edge roster. Occurrence bounds do not assume equality decidable. -/
theorem pair_finite_support {t : Trace} {x y : S}
    (hx : Run Seed Edge t x) (hy : Run Seed Edge t y) :
    ∃ f : Snapshot S, f.Sound Seed Edge ∧ f.Internal ∧
      f.roots.length = 2 ∧ f.hops.length = 2*depth t ∧
      f.states.length = 2*(depth t+1) ∧ Run f.seed f.edge t x ∧ Run f.seed f.edge t y := by
  obtain ⟨cx⟩ := run_iff_nonempty_certificate.mp hx
  obtain ⟨cy⟩ := run_iff_nonempty_certificate.mp hy
  have ⟨rx,ex,sx⟩ := capture_lengths cx
  have ⟨ry,ey,sy⟩ := capture_lengths cy
  refine ⟨cx.capture.merge cy.capture, merge_sound (capture_sound cx) (capture_sound cy),
    merge_internal (capture_internal cx) (capture_internal cy), ?_, ?_, ?_,
    merge_left (capture_run cx), merge_right (capture_run cy)⟩
  · simp only [Snapshot.merge, List.length_append, rx, ry]
  · simp only [Snapshot.merge, List.length_append, ex, ey, Nat.two_mul]
  · simp only [Snapshot.merge, List.length_append, sx, sy, Nat.two_mul]

/-- Failure of observation agreement is witnessed inside the union of two finite
    histories; no assertion that the ambient carrier is finite is used. -/
theorem ambient_agree_iff_finite (Obs : S → S → Prop) :
    Agree Seed Edge Obs ↔
      ∀ f : Snapshot S, f.Sound Seed Edge → f.Internal → Agree f.seed f.edge Obs := by
  constructor
  · intro h f hf _ t x y hx hy
    exact h t x y (mono_run hf.1 hf.2 hx) (mono_run hf.1 hf.2 hy)
  · intro h t x y hx hy
    obtain ⟨f, hs, hi, _, _, _, hfx, hfy⟩ := pair_finite_support hx hy
    exact h f hs hi t x y hfx hfy

/-- A literal finite subcarrier, not merely a list which names endpoints. -/
theorem run_on_roster {f : Snapshot S} (hf : f.Internal) {t : Trace} {x : S}
    (hx : Run f.seed f.edge t x) :
    ∃ hm : x ∈ f.states,
      Run (fun z : {z : S // z ∈ f.states} => f.seed z.val)
        (fun b (u v : {z : S // z ∈ f.states}) => f.edge b u.val v.val)
        t ⟨x,hm⟩ := by
  induction hx with
  | start hs => exact ⟨hf.1 _ hs, .start hs⟩
  | step _ he ih =>
    obtain ⟨hm,hx⟩ := ih
    exact ⟨(hf.2 _ _ _ he).2, .step hx he⟩

def zeros : Nat → Trace
  | 0 => .start
  | n+1 => .step false (zeros n)

theorem depth_zeros (n : Nat) : depth (zeros n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [zeros, depth, ih]

theorem nat_chain_run (n : Nat) :
    Run (fun x : Nat => x=0) (fun _ x y => y=x+1) (zeros n) n := by
  induction n with
  | zero => exact .start rfl
  | succ n ih => exact .step ih rfl

theorem unit_loop_run (n : Nat) :
    Run (fun _ : Unit => True) (fun _ _ _ => True) (zeros n) () := by
  induction n with
  | zero => exact .start True.intro
  | succ n ih => exact .step ih True.intro

/-- One-state total carrier, arbitrarily long required exact trace certificates.
    This is deliberately not a claim about shortest unlabelled path length. -/
theorem fixed_trace_no_carrier_only_budget (B : Nat) :
    Run (fun _ : Unit => True) (fun _ _ _ => True) (zeros (B+1)) () ∧
    (∀ c : Certificate (fun _ : Unit => True) (fun _ _ _ => True)
      (zeros (B+1)) (), B<c.capture.hops.length) := by
  refine ⟨unit_loop_run _, ?_⟩
  intro c
  rw [(capture_lengths c).2.1, depth_zeros]
  exact Nat.lt_succ_self B

#print axioms run_iff_nonempty_certificate
#print axioms capture_lengths
#print axioms capture_run
#print axioms pair_finite_support
#print axioms ambient_agree_iff_finite
#print axioms run_on_roster
#print axioms nat_chain_run
#print axioms fixed_trace_no_carrier_only_budget

end BoundedSupport
end RelationalReplay
