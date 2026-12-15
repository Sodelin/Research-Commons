import SpikeSignedSqueeze
import SpikeSignedWaveTail
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs

theorem exact_signed_total : CutHost.Same (integral whole) (CutHost.rat fifth) :=
  signed_squeeze signedTailReady signed_tail_bounds

#print axioms exact_signed_total
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
