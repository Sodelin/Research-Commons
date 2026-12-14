import Polygon
set_option autoImplicit false
namespace BenchmarkOracles
open Slit
def ccw : Nat → Pt
  | 0 => E | 1 => N | 2 => W | 3 => S | _ => E
def cw : Nat → Pt
  | 0 => E | 1 => S | 2 => W | 3 => N | _ => E
def retrace : Nat → Pt
  | 0 => E | 1 => N | 2 => W | 3 => N | _ => E
def twice : Nat → Pt
  | 0 => E | 1 => N | 2 => W | 3 => S
  | 4 => E | 5 => N | 6 => W | 7 => S | _ => E

theorem ccw_hit : path hit ccw 4=1 := by decide
theorem cw_hit : path hit cw 4=(-1) := by decide
theorem retrace_hit : path hit retrace 4=0 := by decide
theorem twice_hit : path hit twice 8=2 := by decide
theorem one_cell_diamond : Slit.period (Polygon.q 1 2 1 true)=16 := by decide
theorem two_cell_diamond : Slit.period (Polygon.q 1 10 2 true)=64 := by decide
theorem different_resolution_not_equal :
    10*Slit.period (Polygon.q 1 2 1 true) ≠ 2*Slit.period (Polygon.q 1 10 2 true) := by decide
#print axioms one_cell_diamond
#print axioms two_cell_diamond
#print axioms different_resolution_not_equal
#print axioms ccw_hit
#print axioms cw_hit
#print axioms retrace_hit
#print axioms twice_hit
end BenchmarkOracles
