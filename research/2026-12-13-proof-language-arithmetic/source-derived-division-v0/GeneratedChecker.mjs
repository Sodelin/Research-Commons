// Generated from SourceDiv.source by EmitChecker.lean. Inputs must be nonnegative BigInts.
export function check(n, d, q, r) {
  return (0n < d) && (((d * q) + r) === n) && (r < d);
}
