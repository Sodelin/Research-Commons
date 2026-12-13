import MeshBodyTransport

def main (args : List String) : IO UInt32 := do
  let tol := if args == ["miss"] then (1, 3) else (7, 18)
  let widths := [1,2,3].map ProofBodyWire.encode
  let bodyWire := ProofBodyWire.emitFromBody (ProofBodyWire.encode 6) tol.1 tol.2 widths
  let tokens := MeshReplay.encodeTokens bodyWire
  IO.println (String.intercalate " " (tokens.map toString))
  pure 0
