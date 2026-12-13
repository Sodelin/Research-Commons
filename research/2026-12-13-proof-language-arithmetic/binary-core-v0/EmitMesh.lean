import BinaryFamily.MeshTransport

def main : IO Unit := do
  let fields := MeshReplay.encodeTokens (ProofBodyWire.emitFromBody (ProofBodyWire.encode 6) 7 18
    ([1,2,3].map ProofBodyWire.encode))
  IO.println (String.intercalate " " (fields.map toString))
