namespace BlindB9T5
inductive Tree where
| e
| S : Tree → Tree
| P : Tree → Tree → Tree
open Tree
inductive J : Tree → Tree → Prop where
| r1 (x) : J (P x e) x
| r2 (x y) : J (P x (S y)) (S (P x y))
| r3 {x y} : J x y → J (S x) (S y)
| r4 {x y z} : J x y → J y z → J x z
| r5 (x) : J x x
| r6 {x y} : J x y → J y x
| r7 {x y u v} : J x u → J y v → J (P x y) (P u v)

theorem closed : J (P (S (S e)) (S (S e))) (S (S (S (S e)))) :=
  let l1 := J.r1 (S (S e))
  let l2 := J.r3 l1
  let l3 := J.r2 (S (S e)) e
  let l4 := J.r4 l3 l2
  let l5 := J.r3 l4
  let l6 := J.r2 (S (S e)) (S e)
  J.r4 l6 l5
#check closed
#print axioms closed
end BlindB9T5

