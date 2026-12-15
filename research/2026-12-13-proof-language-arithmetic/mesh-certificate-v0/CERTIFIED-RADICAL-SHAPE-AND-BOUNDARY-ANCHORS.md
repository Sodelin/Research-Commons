# Certified radical shape and boundary anchors (13:45 UTC)

Lean 4.19.0 (6caaee842e94), independent replay exit 0; all 22 printed axiom probes are empty.

- **No supplied degrees.** Scan each factor of a finite certified squarefree-and-coprime roster and derive the exact source, derivative-GCD, and quotient degrees. A three-factor test with powers 3, 4 and 5 reports (12,9,3).
- **More than degree equality.** The computed derivative GCD and quotient match the roster’s actual common and multiplicity-one products up to explicit nonzero integer scales. The computed quotient itself passes the squarefree stock-GCD test. This does not discover a factor roster for an arbitrary polynomial; it compares the raw computation to every roster certified by this interface.
- **Rigidity.** For an accepted triple A+B=C, the equation sA+tB=uC already forces s=t=u (even when zero scalars are allowed). The argument extracts linear independence from the nonvanishing Wronskian. No second checker run is needed.
- **Boundary anchor.** Each prefix anchor can coincide semantically with its own window start, represented by an exact zero instead of a required earlier strict interval. The signed comparison works when either or both anchors coincide, without choosing a path or identifying distinct records that denote the same endpoint.

Replay SHA-256 in source order: `a1f004e5a138758988255db50bb307c1de990f6a8cc3715c378dfda37367b355`, `4ce2b424d3c4a83711312fb579bcec34ab9521da130347db9e327f1243ce1f3c`, `03e7f77a08e94dd1e1749a71a67a61ab7d99857055af11b978d27ab77f54d775`, `4313aa8be9fc39cd09e9adc1f6d8043d17afb37bd5a1a294e1bda6d28f3dcf80`, `171b5f6f91551fdb2ad08de224fb207e9b6f9deab037e99711d1370d9f2765dd`.
