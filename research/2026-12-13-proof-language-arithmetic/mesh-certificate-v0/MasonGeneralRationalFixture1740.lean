import MasonGeneralRationalAlias1740
set_option autoImplicit false
namespace CoefficientPole.MasonGeneralRationalFixture
open MasonGeneralRationalABC
open MasonGeneralRationalAlias (Same)
open StockSparseBasis (Entry)

private def T : Triple :=
  ⟨⟨[0,0,1],2,by decide⟩,⟨[1,0,-1],3,by decide⟩,⟨[2,0,1],6,by decide⟩⟩
private def U : Triple :=
  ⟨⟨[0,0,-3],-6,by decide⟩,⟨[5,0,-5],15,by decide⟩,⟨[-4,0,-2],-12,by decide⟩⟩

def alias : Same T U :=
  ⟨fun k=>by cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl,
   fun k=>by cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl,
   fun k=>by cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl⟩

private def read (S : Triple) : Option (Int×Nat×List Entry×List Entry×List Entry) :=
  (compute S).map (fun O=>(den S,MasonSparseSupportCheck.support O,O.ra.entries,O.rb.entries,O.rc.entries))

#eval read T
#eval read U
#print axioms alias
end CoefficientPole.MasonGeneralRationalFixture
