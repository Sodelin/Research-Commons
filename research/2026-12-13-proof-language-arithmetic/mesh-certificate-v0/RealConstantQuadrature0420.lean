import RealTagTree0420
set_option autoImplicit false
namespace RealConstantQuadrature0420
open CutHost (Point)
open RelationalTail (Family Late)
open NamedGraph (Agree)
open PrimitiveIncrement (difference)
open RateGate (Ready)
open RealGrid (guess score)
open RealLinear (product center)
open RealTagTree0420 (Tree)

def primitive (V X : Point) : Family := product (guess X) (guess V)

theorem ready (V X : Point) : Ready (primitive V X) := by
  have a := RealGrid.ready X
  have b := RealGrid.ready V
  exact ⟨RealLinear.supply (center _ _) a.1 b.1,
    RealLinear.compare (center _ _) (center _ _) a.1 a.2 b.1 b.2 ⟨a.2,a.2⟩⟩

theorem cell (V X Y : Point) : Agree (score X Y V) (difference (primitive V Y) (primitive V X)) := by
  have s := RealGrid.weight X Y V
  have p := ready V X
  have q := ready V Y
  have t : Ready (difference (primitive V Y) (primitive V X)) :=
    ⟨PrimitiveIncrement.supply q.1 p.1,PrimitiveIncrement.below q.2 p.2⟩
  apply (RelationalTail.same_iff s.1 t.1 s.2 t.2).mpr
  apply JoinAudit.exact_enough s.1 t.1 s.2 t.2
  intro n
  obtain ⟨x,hx⟩ := RealGrid.supply X n
  obtain ⟨y,hy⟩ := RealGrid.supply Y n
  obtain ⟨z,hz⟩ := RealGrid.supply V n
  exact ⟨_,_,⟨n,Nat.le_refl _,x,y,z,hx,hy,hz,rfl⟩,
    PrimitiveIncrement.late.mpr ⟨_,_,(center _ _).pack _ _ _ hy hz,(center _ _).pack _ _ _ hx hz,rfl⟩,
    RealLinear.slope x y z⟩

/-- Any completed constant (including a nonrational one) has exactly
    width times ordinate as the readout of every admitted finite grid. -/
theorem allTrees (V : Point) {k : Int} {X Y : Point} {S : Family}
    (h : Tree (fun _ W => W = V) k X Y S) : Agree S (score X Y V) := by
  have r := RealTagTree0420.exactTelescope (primitive V) (ready V)
    (fun A B _ W _ _ _ H => by
      change W = V at H
      subst W
      exact cell V A B) h
  exact NamedGraph.trans (PrimitiveIncrement.supply (ready V Y).1 (ready V X).1)
    r ⟨(cell V X Y).2,(cell V X Y).1⟩

#print axioms cell
#print axioms allTrees
end RealConstantQuadrature0420
