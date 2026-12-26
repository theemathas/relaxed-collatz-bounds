import Bounds.Rectangles

/-! Verify the generated affine chains for D. -/

namespace Bounds

theorem replaceRule : ReplaceRule :=
  replace_of_check (xs:=parseRects (include_str "../.lake/inputs/rectangles.txt"))
    (by native_decide)

end Bounds
