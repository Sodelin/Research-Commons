namespace BlindK7Q3
inductive Word where
| Z
| S : Word → Word
inductive Term where
| Z
| S : Term → Term
| A : Term → Term → Term
inductive C : Word → Word → Word → Prop where
| c0 (x) : C x .Z x
| cs {x y w} : C x y w → C x (.S y) (.S w)
inductive V : Term → Word → Prop where
| vz : V .Z .Z
| vs {t w} : V t w → V (.S t) (.S w)
| va {t u x y w} : V t x → V u y → C x y w → V (.A t u) w
inductive J : Term → Term → Prop where
| eq {t u w} : V t w → V u w → J t u

theorem closed : J (.A (.S (.S .Z)) (.S (.S .Z))) (.S (.S (.S (.S .Z)))) :=
  let l01 := V.vz
  let l02 := V.vs l01
  let l03 := V.vs l02
  let l04 := V.vs l03
  let l05 := V.vs l04
  let l06 := C.c0 (.S (.S .Z))
  let l07 := C.cs l06
  let l08 := C.cs l07
  let l09 := V.va l03 l03 l08
  J.eq l09 l05
#check closed
#print axioms closed
end BlindK7Q3

