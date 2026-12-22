import Extracted
import Nethermind.PQ.Ethereum.LeanSphincs.Positions
open CIL.Safety

namespace LeanSphincsProof.PositionLeaf

-- `PositionLeaf` returns `positionLeaf` and leaves memory unchanged.
prove_position_leaf_run correctness 0

#print axioms correctness

end LeanSphincsProof.PositionLeaf
