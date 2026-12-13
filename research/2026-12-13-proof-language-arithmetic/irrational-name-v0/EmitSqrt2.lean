import Sqrt2Wire
def main : IO Unit := do
  let tokens := DyadicRootReplay.encode (DyadicRootReplay.emit 8 6)
  IO.println (String.intercalate " " (tokens.map toString))
