import WindowFTC
import ReciprocalReserveStack
set_option autoImplicit false
namespace RepresentedEditFTC
open ModulusZone (Value)
open RationalDensity (Graph)
open CutHost (Point)
open ClosureTag (Adheres)
open OrdinaryFreeSeam (Integrates)
open RelationalTail (Family Late Supply Lower Upper)
open RealWindow (Span readings)
open RealGrid (Partition guess)
open WindowRate (rate secant)
open CutAudit (lt)
open RateGate (Ready)
variable {G H : Graph} {a b : Value} {X Y Z T V : Point} {F J K L : Family}

def Extends (G H : Graph) := ∀ x v, G x v → H x v

private theorem adheres_mono (e : Extends G H) {X Y : Point} (p : Adheres G a b X Y) :
    Adheres H a b X Y := by
  intro i j k l xi xj yk yl
  obtain ⟨t,v,at',tb,g,it,tj,kv,vl⟩ := p i j k l xi xj yk yl
  exact ⟨t,v,at',tb,e _ _ g,it,tj,kv,vl⟩

theorem partition_mono (e : Extends G H) {k : Int} (p : Partition G a b k X Y F) :
    Partition H a b k X Y F := by
  induction p with
  | leaf h f t r => exact .leaf h f t (adheres_mono e r)
  | join _ _ x y => exact .join x y

theorem reading_mono (e : Extends G H) {n : Nat} {v : Value}
    (p : Late (readings G a b X Y) n v) : Late (readings H a b X Y) n v := by
  obtain ⟨i,ni,S,h,t⟩ := p
  exact ⟨i,ni,S,partition_mono e h,t⟩

private theorem formed_mono
    (f : ∀ n v, Late F n v → Late J n v) (g : ∀ n v, Late K n v → Late L n v)
    {n : Nat} {v : Value} (p : Late (PrimitiveRate.formed (guess X) F (guess Y) K) n v) :
    Late (PrimitiveRate.formed (guess X) J (guess Y) L) n v := by
  obtain ⟨x,u,y,w,h,i,j,k,l,m⟩ := PrimitiveRate.late.mp p
  exact PrimitiveRate.late.mpr ⟨x,u,y,w,h,f _ _ i,j,g _ _ k,l,m⟩

private theorem rate_mono (e : Extends G H) {n : Nat} {v : Value}
    (r : Late (rate G a b X Y) n v) : Late (rate H a b X Y) n v :=
  formed_mono (fun _ _ h=>h) (fun _ _=>reading_mono e) r

private theorem secant_mono (e : Extends G H) {n : Nat} {v : Value}
    (r : Late (secant G a b Z X Y) n v) : Late (secant H a b Z X Y) n v :=
  formed_mono (fun _ _=>reading_mono e) (fun _ _=>reading_mono e) r

theorem matching (f : Ready F) (j : Ready J) (e : ∀ n v, Late F n v → Late J n v) :
    NamedGraph.Agree F J := by
  refine (RelationalTail.same_iff f.1 j.1 f.2 j.2).mpr
    (JoinAudit.exact_enough f.1 j.1 f.2 j.2 ?_)
  intro n
  obtain ⟨v,p⟩ := f.1 n
  exact ⟨v,v,p,e _ _ p,rfl⟩

theorem integral_agree (e : Extends G H) (g : Integrates G a b) (h : Integrates H a b)
    (s : Span a b X Y) : NamedGraph.Agree (readings G a b X Y) (readings H a b X Y) :=
  matching (WindowRate.restriction g.1 g.2 s) (WindowRate.restriction h.1 h.2 s)
    (fun _ _=>reading_mono e)

theorem rate_tests (e : Extends G H) (g : Integrates G a b) (h : Integrates H a b)
    (s : Span a b X Y) (p : Value) :
      (Lower (rate G a b X Y) p ↔ Lower (rate H a b X Y) p) ∧
      (Upper (rate G a b X Y) p ↔ Upper (rate H a b X Y) p) := by
  have g' := WindowRate.ready (WindowRate.restriction g.1 g.2 s)
  have h' := WindowRate.ready (WindowRate.restriction h.1 h.2 s)
  exact FixedSorted.both g'.1 h'.1 (matching g' h' (fun _ _=>rate_mono e)) p

theorem secant_tests (e : Extends G H) (g : Integrates G a b) (h : Integrates H a b)
    (s : Span a b X Y) (z : Span a b Z X) (p : Value) :
      (Lower (secant G a b Z X Y) p ↔ Lower (secant H a b Z X Y) p) ∧
      (Upper (secant G a b Z X Y) p ↔ Upper (secant H a b Z X Y) p) := by
  have o := rate_tests e g h s p
  have r := WindowRate.transport g.1 g.2 s z p
  have t := WindowRate.transport h.1 h.2 s z p
  exact ⟨r.1.symm.trans (o.1.trans t.1),r.2.symm.trans (o.2.trans t.2)⟩

theorem limit (e : Extends G H) (g : Integrates G a b) (h : Integrates H a b)
    (l : WindowFTC.Limit G a b T V) : WindowFTC.Limit H a b T V := by
  intro k hk
  obtain ⟨p,q,lp,uq,bracket⟩ := MetricProbe.tight (RealGrid.supply V) (RealGrid.ready V).2 hk
  obtain ⟨j,hj,slack⟩ := MetricChart.slack (RealGrid.supply V) lp uq
  obtain ⟨m,hm,f⟩ := l j hj
  refine ⟨m,hm,?_⟩
  intro X Y s x y
  obtain ⟨r,u⟩ := f X Y s x y
  obtain ⟨rl,ru⟩ := slack _ r
  refine ⟨bracket _ ((rate_tests e g h s p).1.mp rl) ((rate_tests e g h s q).2.mp ru),?_⟩
  intro Z z
  obtain ⟨sl,su⟩ := slack _ (u Z z)
  exact bracket _ ((secant_tests e g h s z p).1.mp sl) ((secant_tests e g h s z q).2.mp su)

theorem dense_edits (ab : lt a b) (g : Integrates G a b) (law : WindowFTC.Law G a b T V) :
    WindowFTC.Limit (DirectedOptionalLayers.union G ReciprocalReserveStack.dense_layers) a b T V :=
  limit (fun _ _ p=>⟨0,p⟩) g (ReciprocalReserveStack.dense_roster ab g).1 (WindowFTC.limit g.1 g.2 law)

#print axioms partition_mono
#print axioms matching
#print axioms integral_agree
#print axioms rate_tests
#print axioms secant_tests
#print axioms limit
#print axioms dense_edits
end RepresentedEditFTC
