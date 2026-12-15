import MasonGeneralRationalABC1740
set_option autoImplicit false
namespace CoefficientPole.MasonGeneralRationalAlias
open MasonGeneralRationalABC
open IntegerRowArithmetic (scale scale_coeff plus plus_coeff)
open ListDegree (coefficients last_exact)
open MasonStripScale (Rel flip gcd_read)
open MasonStripRunScale (source_scan)
open PairArithmetic SignedOrderCore

abbrev RowSame (a b : Row) : Prop := ∀ k,b.den*coefficients a.num k=a.den*coefficients b.num k

structure Same (T U : Triple) where
  a : RowSame T.a U.a
  b : RowSame T.b U.b
  c : RowSame T.c U.c

def Same.flip {T U : Triple} (S : Same T U) : Same U T :=
  ⟨fun k=>(S.a k).symm,fun k=>(S.b k).symm,fun k=>(S.c k).symm⟩

private theorem grid (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide a,slide a,switch b c d]

private theorem scale_link {a b : Row} (S : RowSame a b) (u v : Int) (k : Nat) :
    (b.den*v)*coefficients (scale u a.num) k=(a.den*u)*coefficients (scale v b.num) k := by
  rw [scale_coeff,scale_coeff,timesComm b.den v,timesComm a.den u,
    grid v b.den u (coefficients a.num k),grid u a.den v (coefficients b.num k),S,
    timesComm v u]

private theorem den_b (T : Triple) : den T=T.b.den*fb T :=
  switch _ _ _

private theorem den_c (T : Triple) : den T=T.c.den*fc T := by
  unfold den fc
  rw [←slide,timesComm _ T.c.den]

/-- Re-encoding each of three entries independently still restocks all
    cleared entries by the same two global denominator scalars. -/
def clearA {T U : Triple} (S : Same T U) : Rel (A T) (A U) :=
  ⟨den U,den T,den_live U,den_live T,scale_link S.a (fa T) (fa U)⟩

def clearB {T U : Triple} (S : Same T U) : Rel (B T) (B U) :=
  ⟨den U,den T,den_live U,den_live T,fun k=>by
    rw [den_b U,den_b T]
    exact scale_link S.b (fb T) (fb U) k⟩

def clearC {T U : Triple} (S : Same T U) : Rel (C T) (C U) :=
  ⟨den U,den T,den_live U,den_live T,fun k=>by
    rw [den_c U,den_c T]
    exact scale_link S.c (fc T) (fc U) k⟩

theorem sum_same {T U : Triple} (S : Same T U) (H : WeightedSum T) : WeightedSum U := by
  have H := (sum_iff T).mp H
  apply (sum_iff U).mpr
  intro k
  have ec := (clearC S).eq k
  have ea := (clearA S).eq k
  have eb := (clearB S).eq k
  change den U*coefficients (C T) k=den T*coefficients (C U) k at ec
  change den U*coefficients (A T) k=den T*coefficients (A U) k at ea
  change den U*coefficients (B T) k=den T*coefficients (B U) k at eb
  rw [plus_coeff]
  apply Int.eq_of_mul_eq_mul_left (den_live T)
  rw [←ec,distribute,←ea,←eb,←distribute,←plus_coeff,H k]

theorem gate_to {T U : Triple} (S : Same T U) (H : MasonRawAlias.Gate (A T) (B T) (C T)) :
    MasonRawAlias.Gate (A U) (B U) (C U) := by
  obtain ⟨w,g,i,j,k,ai,bj,ck,P⟩ := H
  have HA := (source_scan (clearA S)).symm.trans ai
  have HB := (source_scan (clearB S)).symm.trans bj
  have HC := (source_scan (clearC S)).symm.trans ck
  have w0 : WeightedSum T := (sum_iff T).mpr ((MasonCertificateCheck.sameRows_exact _ _).mp w)
  have w1 := (sum_iff U).mp (sum_same S w0)
  have G := gcd_read (clearA S) (clearB S) ⟨i,((last_exact _ _).mp ai).2⟩
  exact ⟨(MasonCertificateCheck.sameRows_exact _ _).mpr w1,G.symm.trans g,i,j,k,HA,HB,HC,P⟩

theorem criteria_iff {T U : Triple} (S : Same T U) : Criterion T ↔ Criterion U :=
  ⟨fun h=>(gate_iff U).mp (gate_to S ((gate_iff T).mpr h)),
   fun h=>(gate_iff T).mp (gate_to S.flip ((gate_iff U).mpr h))⟩

theorem accepted_iff {T U : Triple} (S : Same T U) :
    (∃ O,compute T=some O) ↔ (∃ O,compute U=some O) :=
  (exact T).trans ((criteria_iff S).trans (exact U).symm)

theorem same_reports {T U : Triple} (S : Same T U) (P : Report T) (Q : Report U) :
    P.ra.entries=Q.ra.entries ∧ P.rb.entries=Q.rb.entries ∧ P.rc.entries=Q.rc.entries :=
  ⟨MasonReportAlgebra.congr_entries (flip (clearA S)) P.actualA Q.actualA,
    MasonReportAlgebra.congr_entries (flip (clearB S)) P.actualB Q.actualB,
    MasonReportAlgebra.congr_entries (flip (clearC S)) P.actualC Q.actualC⟩

theorem report_measures {T U : Triple} (S : Same T U) (P : Report T) (Q : Report U) :
    P.proof.original.da.source=Q.proof.original.da.source ∧
      P.proof.original.db.source=Q.proof.original.db.source ∧
      P.proof.original.dc.source=Q.proof.original.dc.source ∧
      MasonSparseSupportCheck.support P=MasonSparseSupportCheck.support Q := by
  obtain ⟨a,b,c⟩ := same_reports S P Q
  refine ⟨Option.some.inj (((last_exact _ _).mpr P.proof.original.da.sourceExact).symm.trans
      ((source_scan (clearA S)).trans ((last_exact _ _).mpr Q.proof.original.da.sourceExact))),
    Option.some.inj (((last_exact _ _).mpr P.proof.original.db.sourceExact).symm.trans
      ((source_scan (clearB S)).trans ((last_exact _ _).mpr Q.proof.original.db.sourceExact))),
    Option.some.inj (((last_exact _ _).mpr P.proof.original.dc.sourceExact).symm.trans
      ((source_scan (clearC S)).trans ((last_exact _ _).mpr Q.proof.original.dc.sourceExact))),?_⟩
  unfold MasonSparseSupportCheck.support
  rw [a,b,c]

#print axioms clearA
#print axioms clearB
#print axioms clearC
#print axioms criteria_iff
#print axioms accepted_iff
#print axioms report_measures
end CoefficientPole.MasonGeneralRationalAlias
