import Bounds.Local

/-! Generated data are not tracked. Run the certificate script first. -/

namespace Bounds

theorem localRule : LocalRule :=
  local_of_check (xs:=parseLocal (include_str "../.lake/inputs/local.txt")) (by native_decide)

end Bounds
