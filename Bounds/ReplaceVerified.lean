import Bounds.Rectangles

/-! Verify the generated affine chains for D. -/

namespace Bounds

theorem choiceRule : ChoiceRule :=
  choices_of_check (xs:=parseRects (include_str "../.lake/inputs/rectangles.txt"))
    (by native_decide)

theorem replaceRule : ReplaceRule := choiceRule.replace

end Bounds
