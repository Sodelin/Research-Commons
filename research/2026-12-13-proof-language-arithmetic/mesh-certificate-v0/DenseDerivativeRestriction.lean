import WindowFTC
import OrdinaryDirectedUnion
import OrdinaryCutReplacement
set_option autoImplicit false
namespace DenseDerivativeRestriction
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open CutHost (Point)
open CutAudit (lt)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open OrdinaryDirectedUnion (Includes)
open RelationalTail (Late Supply Cauchy)
open NamedGraph (Agree)
open RealGrid (Partition)
open RealWindow (Span readings)

theorem ordinary_late {G H : Graph} (inc : Includes H G) {a b x : Value} {n : Nat}
    (h : Late (ordinary H a b) n x) : Late (ordinary G a b) n x := by
  obtain ⟨i,hi,p⟩ := h
  exact ⟨i,hi,OrdinaryDirectedUnion.lift inc p⟩

theorem ordinary_cut {G H : Graph} {a b : Value} (g : Integrates G a b)
    (inc : Includes H G) (dense : Dense H a b) :
    Integrates H a b ∧ Agree (ordinary G a b) (ordinary H a b) := by
  have s : Supply (ordinary H a b) := OrdinaryTag.supply.mpr ⟨(OrdinaryTag.supply.mp g.1).1,dense⟩
  have c := MixedCriterion.law g.2
  have hc : Cauchy (ordinary H a b) := by
    intro k hk
    obtain ⟨n,f⟩ := c k hk
    exact ⟨n,fun x y p q=>f x y (ordinary_late inc p) (ordinary_late inc q)⟩
  refine ⟨⟨s,CleanCut.cut s hc⟩,?_⟩
  constructor <;> intro k hk <;> obtain ⟨n,f⟩ := c k hk
  · exact ⟨n,fun x y p q=>f x y p (ordinary_late inc q)⟩
  · exact ⟨n,fun x y p q=>f x y (ordinary_late inc p) q⟩

theorem partition {G H : Graph} (inc : Includes H G) {a b : Value} {k : Int}
    {X Y : Point} {S : RelationalTail.Family} (h : Partition H a b k X Y S) :
    Partition G a b k X Y S := by
  induction h with
  | leaf f h t z =>
    refine .leaf f h t ?_
    intro p q l u pl qu vl vu
    obtain ⟨x,v,ax,xb,tag,px,xq,lv,vu⟩ := z p q l u pl qu vl vu
    exact ⟨x,v,ax,xb,inc x v tag,px,xq,lv,vu⟩
  | join _ _ p q => exact .join p q

theorem represented_late {G H : Graph} (inc : Includes H G)
    {a b z : Value} {X Y : Point} {n : Nat} (h : Late (readings H a b X Y) n z) :
    Late (readings G a b X Y) n z := by
  obtain ⟨i,hi,S,p,e⟩ := h
  exact ⟨i,hi,S,partition inc p,e⟩

theorem represented_agreement {G H : Graph} {a b : Value} {X Y : Point}
    (g : Integrates G a b) (inc : Includes H G) (span : Span a b X Y) :
    Agree (readings G a b X Y) (readings H a b X Y) := by
  have c := (WindowRate.restriction g.1 g.2 span).2
  constructor <;> intro k hk <;> obtain ⟨n,f⟩ := c k hk
  · exact ⟨n,fun x y p q=>f x y p (represented_late inc q)⟩
  · exact ⟨n,fun x y p q=>f x y (represented_late inc p) q⟩

theorem derivative {G H : Graph} {a b : Value} {T V : Point}
    (g : Integrates G a b) (inc : Includes H G) (dense : Dense H a b)
    (law : WindowFTC.Law G a b T V) :
    WindowFTC.Law H a b T V ∧ WindowFTC.Limit H a b T V := by
  obtain ⟨h,_⟩ := ordinary_cut g inc dense
  have lawH : WindowFTC.Law H a b T V := by
    intro l u vl vu
    obtain ⟨x,y,lx,yu,f⟩ := law l u vl vu
    exact ⟨x,y,lx,yu,fun t v at' tb xt ty hv=>f t v at' tb xt ty (inc t v hv)⟩
  exact ⟨lawH,WindowFTC.limit h.1 h.2 lawH⟩

#print axioms ordinary_cut
#print axioms partition
#print axioms represented_agreement
#print axioms derivative
private theorem formed_map {X Y F G U V : RelationalTail.Family}
    (fg : ∀ n x,Late F n x → Late G n x) (uv : ∀ n x,Late U n x → Late V n x)
    {n : Nat} {z : Value} (h : Late (PrimitiveRate.formed X F Y U) n z) :
    Late (PrimitiveRate.formed X G Y V) n z := by
  obtain ⟨x,f,y,u,hx,hf,hy,hu,e,q⟩ := PrimitiveRate.late.mp h
  exact PrimitiveRate.late.mpr ⟨x,f,y,u,hx,fg _ _ hf,hy,uv _ _ hu,e,q⟩

private theorem agree_from_lift {A B : RelationalTail.Family} (c : Cauchy A)
    (inc : ∀ n x,Late B n x → Late A n x) : Agree A B := by
  constructor <;> intro k hk <;> obtain ⟨n,f⟩ := c k hk
  · exact ⟨n,fun x y p q=>f x y p (inc _ _ q)⟩
  · exact ⟨n,fun x y p q=>f x y (inc _ _ p) q⟩

theorem rate_agreement {G H : Graph} {a b : Value} {X Y : Point}
    (g : Integrates G a b) (inc : Includes H G) (span : Span a b X Y) :
    Agree (WindowRate.rate G a b X Y) (WindowRate.rate H a b X Y) :=
  agree_from_lift (WindowRate.ready (WindowRate.restriction g.1 g.2 span)).2
    (fun _ _ h=>formed_map (fun _ _ p=>p) (fun _ _ p=>represented_late inc p) h)

theorem secant_agreement {G H : Graph} {a b : Value} {Z X Y : Point}
    (g : Integrates G a b) (inc : Includes H G) (span : Span a b X Y)
    (preceding : Span a b Z X) :
    Agree (WindowRate.secant G a b Z X Y) (WindowRate.secant H a b Z X Y) := by
  have zy : Span a b Z Y := ⟨preceding.1,CutHost.trans preceding.2.1 span.2.1,span.2.2⟩
  apply agree_from_lift (WindowRate.formed_ready (WindowRate.restriction g.1 g.2 preceding)
    (WindowRate.restriction g.1 g.2 zy) span.2.1).2
  exact fun _ _ h=>formed_map (fun _ _ p=>represented_late inc p)
    (fun _ _ p=>represented_late inc p) h

#print axioms rate_agreement
#print axioms secant_agreement
end DenseDerivativeRestriction
