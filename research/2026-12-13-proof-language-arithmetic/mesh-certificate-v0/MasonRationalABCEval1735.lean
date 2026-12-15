import MasonSeparateRationalABC1735
set_option autoImplicit false
namespace CoefficientPole.MasonRationalABCEval
open MasonSeparateRationalABC (Input clear)
open MasonRationalStockABC (A B C den)
open MasonSparseSupportCheck (compute support)
open StockSparseBasis (Entry)

private def check (R : Input) : Option (Int×Nat×List Entry×List Entry×List Entry) :=
  (compute (A (clear R)) (B (clear R)) (C (clear R))).map (fun O=>
    (den (clear R),support O,O.ra.entries,O.rb.entries,O.rc.entries))

private def p : Input := ⟨[2,4],2,6,2,by decide,by decide,by decide⟩
private def q : Input := ⟨[-3,-6],-3,-9,-3,by decide,by decide,by decide⟩

#eval check p
#eval check q
end CoefficientPole.MasonRationalABCEval
