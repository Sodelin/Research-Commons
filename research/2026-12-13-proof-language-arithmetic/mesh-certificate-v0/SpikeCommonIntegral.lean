import SpikeDifferential
import SpikeTriangle
import SpikeDerivativeAgreement
set_option autoImplicit false
namespace Spike.Stack.Twin.Stair
open CutHost (Point rat)
open Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice (integral)
open RelationalTail (Supply lower_transfer)
open RateGate (Ready)
open ModulusZone (Value)

variable {F G J : Data} {A B : Point} {a b c d : Value}

/-- A supplied common subgraph compares both exact integral readings
    without global field equality or a separate subgraph modulus. -/
theorem common_integral_dom (f : Ready (ordinary F A B)) (g : Ready (ordinary G A B))
    (ef : ∀ T Z, J T Z → F T Z) (eg : ∀ T Z, J T Z → G T Z)
    (s : Supply (ordinary J A B)) :
    Dom (ordinary F A B) (ordinary G A B) ∧ Dom (ordinary G A B) (ordinary F A B) := by
  obtain ⟨jf,fj⟩ := subdom ef f s
  obtain ⟨jg,gj⟩ := subdom eg g s
  exact ⟨fj.chain jg,gj.chain jf⟩

theorem common_integral_value (f : Ready (ordinary F A B)) (g : Ready (ordinary G A B))
    (ef : ∀ T Z, J T Z → F T Z) (eg : ∀ T Z, J T Z → G T Z)
    (s : Supply (ordinary J A B)) :
    CutHost.Same (integral f) (integral g) := by
  obtain ⟨fg,gf⟩ := common_integral_dom f g ef eg s
  intro p
  exact ⟨⟨lower_transfer f.1 fg.bound,lower_transfer g.1 gf.bound⟩,
    ⟨Dom.upper gf,Dom.upper fg⟩⟩

/-- Each of the two ordinary integral implementations may live in a
    different original window. Only the chosen subspan needs common data. -/
theorem common_restricted_value (f : Ready (ordinary F (rat a) (rat b)))
    (g : Ready (ordinary G (rat c) (rat d))) (sf : RealWindow.Span a b A B)
    (sg : RealWindow.Span c d A B)
    (ef : ∀ T Z, J T Z → F T Z) (eg : ∀ T Z, J T Z → G T Z)
    (s : Supply (ordinary J A B)) :
    CutHost.Same (integral (Path.restriction f sf)) (integral (Path.restriction g sg)) :=
  common_integral_value (Path.restriction f sf) (Path.restriction g sg) ef eg s

/-- Common supplied prefix meshes give agreement of the two primitive
    readouts, regardless of separate ambient right endpoints. -/
theorem common_primitive {X : Point}
    (f : Ready (ordinary F (rat a) (rat b))) (g : Ready (ordinary G (rat a) (rat d)))
    (fi : ClosureTag.Inside a b X) (gi : ClosureTag.Inside a d X) (p : X.L a)
    (ef : ∀ T Z, J T Z → F T Z) (eg : ∀ T Z, J T Z → G T Z)
    (s : Supply (ordinary J (rat a) X)) :
    NamedGraph.Agree (Path.accum F a b X) (Path.accum G a d X) := by
  have fr := Path.paths f fi
  have gr := Path.paths g gi
  have share n : ∃ x, RelationalTail.Late (Path.accum F a b X) n x ∧
      RelationalTail.Late (Path.accum G a d X) n x := by
    obtain ⟨x, i, k, S, m, z⟩ := s n
    exact ⟨x,Path.direct p ⟨i,k,S,embed_mesh ef m,z⟩,
      Path.direct p ⟨i,k,S,embed_mesh eg m,z⟩⟩
  refine ⟨(cofinal_dom fr gr ?_).bound,(cofinal_dom gr fr ?_).bound⟩
  · intro n
    obtain ⟨x,h,k⟩ := share n
    exact ⟨x,x,h,k,SignedOrderCore.refl _⟩
  · intro n
    obtain ⟨x,h,k⟩ := share n
    exact ⟨x,x,k,h,SignedOrderCore.refl _⟩

/-- Shared supplied prefix meshes also transport the guarded secant
    quotients. The positive test-span width is the quotient guard. -/
theorem common_secant {X Y : Point}
    (f : Ready (ordinary F (rat a) (rat b))) (g : Ready (ordinary G (rat a) (rat d)))
    (sf : RealWindow.Span a b X Y) (sg : RealWindow.Span a d X Y) (p : X.L a)
    (ef : ∀ T Z, J T Z → F T Z) (eg : ∀ T Z, J T Z → G T Z)
    (sx : Supply (ordinary J (rat a) X)) (sy : Supply (ordinary J (rat a) Y)) :
    Dom (Stair.slope F a b X Y) (Stair.slope G a d X Y) ∧
    Dom (Stair.slope G a d X Y) (Stair.slope F a b X Y) := by
  have e := Path.endpoints sf
  have j := Path.endpoints sg
  have p' := CutHost.left.mp (CutHost.trans (CutHost.left.mpr p) sf.2.1)
  have xf := Path.paths f e.1
  have yf := Path.paths f e.2
  have xg := Path.paths g j.1
  have yg := Path.paths g j.2
  have x := RealGrid.ready X
  have y := RealGrid.ready Y
  have d := RateMarkov.apart (RealGrid.supply X) (RealGrid.supply Y)
    (.inl (WindowRate.wide sf.2.1))
  have cf := RateGate.quotient x xf y yf d
  have cg := RateGate.quotient x xg y yg d
  have h := RateGate.preserve x xf y yf ⟨x.2,x.2⟩ ⟨y.2,y.2⟩
    (common_primitive f g e.1 j.1 p ef eg sx)
    (common_primitive f g e.2 j.2 p' ef eg sy) d
  exact ⟨⟨cf,cg,h.1⟩,⟨cg,cf,h.2⟩⟩

/-- To transfer the derivative, common supplied prefix data are needed
    only on cofinal pairs of tested endpoints, not on every subinterval. -/
theorem derivative_from_common_prefixes {T U Z W : Point}
    (f : Ready (ordinary F (rat a) (rat b))) (g : Ready (ordinary G (rat a) (rat d)))
    (ef : ∀ T Z, J T Z → F T Z) (eg : ∀ T Z, J T Z → G T Z)
    (h : StrictDerivative F a b T Z) (k : StrictDerivative G a d U W)
    (probes : ∀ l u p q, T.L l → T.U u → U.L p → U.U q →
      ∃ X Y : Point, RealWindow.Span a b X Y ∧ RealWindow.Span a d X Y ∧
        X.L l ∧ Y.U u ∧ X.L p ∧ Y.U q ∧ X.L a ∧
          Supply (ordinary J (rat a) X) ∧ Supply (ordinary J (rat a) Y)) :
    CutHost.Same Z W := by
  apply Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.derivative_agreement _ h k
  intro l u p q tl tu up uq
  obtain ⟨X,Y,fx,gx,xl,yu,xp,yq,xa,sx,sy⟩ := probes l u p q tl tu up uq
  exact ⟨X,Y,fx,gx,xl,yu,xp,yq,common_secant f g fx gx xa ef eg sx sy⟩

#print axioms common_integral_dom
#print axioms common_integral_value
#print axioms common_restricted_value
#print axioms common_primitive
#print axioms common_secant
#print axioms derivative_from_common_prefixes
end Spike.Stack.Twin.Stair
