import RealTagTree0420
set_option autoImplicit false

namespace CompletedMeshSupply0425
open ModulusZone (Value)
open CutAudit (lt)
open CutHost (Point less rat)
open RelationalTail (Family Sep)
open RealGrid (Fine Tagged)
open RealTagTree0420 (Graph Tree)
open MovingWindow (atom)

private theorem tagged {X T Y : Point} (A : less X T) (B : less T Y) : Tagged X T Y :=
  ⟨fun _ P => CutHost.left.mp (CutHost.trans (CutHost.left.mpr P) A),
    fun _ Q => CutHost.right.mp (CutHost.trans B (CutHost.right.mpr Q))⟩

private theorem leftNarrow {X : Point} {s : Value} {k : Int} (K : 0<k) (S : X.U s) :
    ∃ p q, X.L p ∧ X.U q ∧ lt q s ∧ ¬Sep k p q := by
  obtain ⟨u,U,H⟩ := X.core.right s S
  obtain ⟨l,L⟩ := X.left
  obtain ⟨p,q,P,Q,N⟩ := CutMesh.narrow X.core L H K
  by_cases D : q.v*u.d<u.v*q.d
  · exact ⟨p,q,P,Q,TubePatch.smaller D (Int.le_of_lt U),N⟩
  · exact ⟨p,u,P,H,U,fun E => N (CutMesh.right K (Int.le_of_not_gt D) E)⟩

private theorem rightNarrow {X : Point} {s : Value} {k : Int} (K : 0<k) (S : X.L s) :
    ∃ p q, X.L p ∧ X.U q ∧ lt s p ∧ ¬Sep k p q := by
  obtain ⟨l,L,H⟩ := X.core.left s S
  obtain ⟨u,U⟩ := X.right
  obtain ⟨p,q,P,Q,N⟩ := CutMesh.narrow X.core H U K
  by_cases D : l.v*p.d<p.v*l.d
  · exact ⟨p,q,P,Q,TubePatch.smaller L (Int.le_of_lt D),N⟩
  · exact ⟨l,q,H,Q,L,fun E => N (CutMesh.left K (Int.le_of_not_gt D) E)⟩

/-- Narrow endpoint cells can meet rational seams strictly inside the
    interval, even when the original endpoints are not rational. -/
theorem collars {X Y : Point} {k : Int} (K : 0<k) (XY : less X Y) :
    ∃ q r : Value, less X (rat q) ∧ lt q r ∧ less (rat r) Y ∧
      Fine k X (rat q) ∧ Fine k (rat r) Y := by
  obtain ⟨s,XS,SY⟩ := XY
  obtain ⟨p,q,P,Q,QS,N⟩ := leftNarrow (k:=2*k) (Int.mul_pos (by decide) K) XS
  obtain ⟨r,t,R,T,SR,M⟩ := rightNarrow (k:=2*k) (Int.mul_pos (by decide) K) SY
  have QR := TubePatch.smaller QS (Int.le_of_lt SR)
  have KK : 0<2*k := Int.mul_pos (by decide) K
  have fineSelf (z : Value) : ¬Sep (2*k) z z := fun E => Int.lt_irrefl _ (RelationalTail.pos KK E)
  have GQ := ((GaugeBalls.interval (t:=q) (x:=q) KK).mpr ⟨fineSelf q,fineSelf q⟩).2
  obtain ⟨q',QQ,Q'⟩ := (rat (GaugeBalls.high q (2*k) KK)).core.left q GQ
  have Q'Q : ¬Sep (2*k) q q' := by
    apply ((GaugeBalls.interval (t:=q) (x:=q') KK).mp ⟨?_,Q'⟩).2
    exact TubePatch.larger (Int.le_of_lt ((GaugeBalls.interval (t:=q) (x:=q) KK).mpr
      ⟨fineSelf q,fineSelf q⟩).1) QQ
  have GR := ((GaugeBalls.interval (t:=r) (x:=r) KK).mpr ⟨fineSelf r,fineSelf r⟩).1
  obtain ⟨r',RR,R'⟩ := (rat (GaugeBalls.low r (2*k) KK)).core.right r GR
  have R'R : ¬Sep (2*k) r' r := by
    apply ((GaugeBalls.interval (t:=r) (x:=r') KK).mp ⟨R',?_⟩).1
    exact TubePatch.smaller RR (Int.le_of_lt ((GaugeBalls.interval (t:=r) (x:=r) KK).mpr
      ⟨fineSelf r,fineSelf r⟩).2)
  exact ⟨q,r,CutHost.right.mpr Q,QR,CutHost.left.mpr R,
    ⟨p,q',P,QQ,fun E => (RelationalTail.split E q).elim N Q'Q⟩,
    ⟨r',t,RR,T,fun E => (RelationalTail.split E r).elim R'R M⟩⟩

private def dummy : RationalDensity.Graph := fun _ _ => True

private theorem rationalMesh {G : Graph} {a b : Value} {k : Int} (K : 0<k)
    (H : ∀ t, WindowSlope.le a t → WindowSlope.le t b → ∃ V, G (rat t) V) (AB : lt a b) :
    ∃ S : Family, Tree G k (rat a) (rat b) S := by
  have D : RationalDensity.Dense dummy a b := fun t _ _ A B LT UT => ⟨t,atom 0,A,B,LT,UT,True.intro⟩
  obtain ⟨w,W⟩ := OrdinaryTag.make AB D k
  have transfer {x y v : Value} (M : OrdinaryTag.Sum dummy k x y v)
      (AX : WindowSlope.le a x) (YB : WindowSlope.le y b) :
      ∃ S : Family, Tree G k (rat x) (rat y) S := by
    induction M with
    | @leaf x y t v XY N XT TY _ =>
      obtain ⟨V,G0⟩ := H t (Spike.Stack.transV AX XT) (Spike.Stack.transV TY YB)
      exact ⟨_,Tree.leaf (CutHost.embed.mpr XY) (RealGrid.fine_rat K XY N)
        (show Tagged (rat x) (rat t) (rat y) from
          ⟨fun _ P => TubePatch.smaller P XT,fun _ Q => TubePatch.larger TY Q⟩) G0⟩
    | @join x z y v w L R LH RH =>
      obtain ⟨S,LS⟩ := LH AX (Spike.Stack.transV (Int.le_of_lt (OrdinaryTag.positive_span R)) YB)
      obtain ⟨U,RU⟩ := RH (Spike.Stack.transV AX (Int.le_of_lt (OrdinaryTag.positive_span L))) YB
      exact ⟨_,Tree.join LS RU⟩
  exact transfer W (SignedOrderCore.refl _) (SignedOrderCore.refl _)

/-- Only rational tags strictly between the original completed endpoints
    need ordinates. Both endpoint collars and every interior seam use that
    same weak totality hypothesis; no choice or sampling function. -/
theorem openSupply {G : Graph} {X Y : Point} {k : Int} (K : 0<k) (XY : less X Y)
    (G0 : ∀ t : Value, less X (rat t) → less (rat t) Y → ∃ V, G (rat t) V) :
    ∃ S : Family, Tree G k X Y S := by
  obtain ⟨q,r,XQ,QR,RY,FQ,FR⟩ := collars K XY
  have QR' := CutHost.embed.mpr QR
  obtain ⟨u,XU,UQ⟩ := CutHost.dense XQ
  obtain ⟨v,RV,VY⟩ := CutHost.dense RY
  obtain ⟨OU,GU⟩ := G0 u XU (CutHost.trans UQ (CutHost.trans QR' RY))
  obtain ⟨OV,GV⟩ := G0 v (CutHost.trans XQ (CutHost.trans QR' RV)) VY
  obtain ⟨S,H⟩ := rationalMesh K (fun t QT TR =>
    G0 t (CutHost.right.mpr (CutAudit.up X.core QT (CutHost.right.mp XQ)))
      (CutHost.left.mpr (CutAudit.down Y.core TR (CutHost.left.mp RY)))) QR
  exact ⟨_,Tree.join (Tree.join (Tree.leaf XQ FQ (tagged XU UQ) GU) H)
    (Tree.leaf RY FR (tagged RV VY) GV)⟩

theorem supply {G : Graph} {X Y : Point} {k : Int} (K : 0<k) (XY : less X Y)
    (G0 : ∀ T : Point, ∃ V, G T V) :
    ∃ S : Family, Tree G k X Y S :=
  openSupply K XY (fun t _ _ => G0 (rat t))

#print axioms collars
#print axioms openSupply
#print axioms supply
end CompletedMeshSupply0425
