import K7Q3
namespace BlindK7Q3
theorem nested : J (.A (.A (.S (.S .Z)) (.S .Z)) (.S (.S .Z))) (.S (.S (.S (.S (.S .Z))))) :=
  let g01 := V.vz
  let g02 := V.vs g01
  let g03 := V.vs g02
  let g04 := V.vs g03
  let g05 := V.vs g04
  let g06 := V.vs g05
  let g07 := C.c0 (.S (.S .Z))
  let g08 := C.cs g07
  let g09 := V.va g03 g02 g08
  let g10 := C.c0 (.S (.S (.S .Z)))
  let g11 := C.cs g10
  let g12 := C.cs g11
  let g13 := V.va g09 g03 g12
  J.eq g13 g06
#check nested
#print axioms nested
end BlindK7Q3
