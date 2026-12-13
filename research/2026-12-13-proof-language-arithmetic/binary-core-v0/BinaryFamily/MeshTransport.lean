import BinaryFamily.MeshBody
import BinaryFamily.MeshWire

namespace ProofBodyWire
open FreeProofAction ProofBodyUnevenMesh

def decode : Body → Nat
  | .x => 0
  | .app u => Nat.succ (decode u)

def encode : Nat → Body
  | 0 => .x
  | n+1 => .app (encode n)

theorem decode_encode (n : Nat) : decode (encode n)=n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem encode_decode (u : Body) : encode (decode u)=u := by
  induction u with
  | x => rfl
  | app u ih => exact congrArg Body.app ih

theorem splice_decode (u v : Body) : decode (splice u v)=decode u+decode v := by
  induction u with
  | x => exact (Nat.zero_add _).symm
  | app u ih =>
    change Nat.succ (decode (splice u v)) = Nat.succ (decode u) + decode v
    rw [ih, Nat.succ_add]

theorem scale_decode (u v : Body) : decode (substituteArrow u v)=decode u*decode v := by
  induction u with
  | x => exact (Nat.zero_mul _).symm
  | app u ih =>
    change decode (splice v (substituteArrow u v))=(decode u+1)*decode v
    rw [splice_decode,ih,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem width_decode (hs : List Body) :
    decode (meshWidth hs)=MeshReplay.lengthOf (hs.map decode) := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    simp only [meshWidth,List.map_cons,MeshReplay.lengthOf,splice_decode,ih]

theorem squares_decode (hs : List Body) :
    decode (meshSquares hs)=MeshReplay.squareSum (hs.map decode) := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    simp only [meshSquares,List.map_cons,MeshReplay.squareSum,meshSquare,splice_decode,scale_decode,ih]

theorem rect_decode (a : Body) (hs : List Body) :
    decode (meshRect a hs)=MeshReplay.rectangle (decode a) (hs.map decode) := by
  induction hs generalizing a with
  | nil => rfl
  | cons h hs ih =>
    simp only [meshRect,List.map_cons,MeshReplay.rectangle,splice_decode,scale_decode,ih]
    change 2*(decode a*decode h)+_ = 2*decode a*decode h+_
    rw [Nat.mul_assoc]

def emitFromBody (d : Body) (en ed : Nat) (hs : List Body) : MeshReplay.Wire :=
  ⟨decode d,en,ed,decode (meshRect .x hs),decode (meshSquares hs),hs.map decode⟩

theorem emitFromBody_eq (d : Body) (en ed : Nat) (hs : List Body) :
    emitFromBody d en ed hs = MeshReplay.emit (decode d) en ed (hs.map decode) := by
  unfold emitFromBody MeshReplay.emit
  rw [MeshReplay.run_spec,rect_decode,squares_decode]
  rfl

theorem emitFromBody_replays (d : Body) (en ed : Nat) (hs : List Body)
    (hd : 0<decode d) (he : 0<ed)
    (hw : ∀ h∈hs.map decode, 0<h) (ht : meshWidth hs=d) :
    MeshReplay.replayTokens (MeshReplay.encodeTokens (emitFromBody d en ed hs)) =
      some (decide (decode (meshSquares hs)*ed ≤ en*decode d*decode d)) := by
  rw [MeshReplay.replay_token_roundtrip,emitFromBody_eq]
  have hl := (width_decode hs).symm
  rw [ht] at hl
  rw [MeshReplay.emit_replays _ _ _ _ hd he hw hl, squares_decode]

end ProofBodyWire

#print axioms ProofBodyWire.decode_encode
#print axioms ProofBodyWire.encode_decode
#print axioms ProofBodyWire.width_decode
#print axioms ProofBodyWire.squares_decode
#print axioms ProofBodyWire.rect_decode

#print axioms ProofBodyWire.emitFromBody_eq
#print axioms ProofBodyWire.emitFromBody_replays

example : MeshReplay.replayTokens (MeshReplay.encodeTokens
    (ProofBodyWire.emitFromBody (ProofBodyWire.encode 6) 7 18
      ([1,2,3].map ProofBodyWire.encode)))=some true := by decide
