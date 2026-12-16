import B9T5
namespace BlindB9T5
open Tree
theorem nested : J (P (P (S (S e)) (S e)) (S (S e))) (S (S (S (S (S e))))) :=
  let a01 := J.r1 (S (S e))
  let a02 := J.r3 a01
  let a03 := J.r2 (S (S e)) e
  let a04 := J.r4 a03 a02
  let a05 := J.r5 (S (S e))
  let a06 := J.r7 a04 a05
  let a07 := J.r1 (S (S (S e)))
  let a08 := J.r3 a07
  let a09 := J.r2 (S (S (S e))) e
  let a10 := J.r4 a09 a08
  let a11 := J.r3 a10
  let a12 := J.r2 (S (S (S e))) (S e)
  let a13 := J.r4 a12 a11
  J.r4 a06 a13
#check nested
#print axioms nested
end BlindB9T5
