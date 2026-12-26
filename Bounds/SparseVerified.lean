import Bounds.SparseProfile
import Bounds.LocalVerified
import Bounds.Loops
import Bounds.ReplaceVerified

/-! The same three finite certificates as in the forward quadratic proof. -/

namespace Bounds

theorem sparseProfiles : Sparse.Profiles :=
  Sparse.profiles_of_rules localRule loopRule choiceRule

theorem linearBlocks : LinearBlocks := sparseProfiles.linear

theorem sparseBlocks : SparseBlocks := linearBlocks.sparse

end Bounds
