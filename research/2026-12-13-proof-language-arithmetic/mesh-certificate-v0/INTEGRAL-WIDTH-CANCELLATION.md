# Named-integral addition and width cancellation

The same ordered named-endpoint additivity statement for both strict integral tests now has no printed axiom dependencies. The proof uses a late exact seam witness and the Cauchy estimates directly, rather than the previous cut-addition adapter.

For a strictly separated pair of endpoint names, one strict rational separator certifies a uniform positive width for all sufficiently late endpoint pairs. A still weaker condition suffices for cancellation: at every cutoff at least one pair has width above the same positive bound. Under that condition, multiplying by the width reflects order between rate names. In particular, if a family of width-scaled rates agrees with a supplied integral name, the rate is Cauchy and uniquely determined among such names. This argument does not assume a quotient primitive or already-Cauchy rate.

These width results apply to each nondegenerate window. They do not claim one positive lower width bound across shrinking windows, or yet identify the limit of the rates at a real point.

Stock Lean 4.19.0: all listed theorem probes have no printed axiom dependencies. The Cauchy substrate, input hypotheses, and the ordered-endpoint assumptions remain explicit.

Replay after [named integral addition](NAMED-INTEGRAL-ADDITION.md): [PureSeam.lean](PureSeam.lean), [NamedPositiveWidth.lean](NamedPositiveWidth.lean), [WidthCancel.lean](WidthCancel.lean).
