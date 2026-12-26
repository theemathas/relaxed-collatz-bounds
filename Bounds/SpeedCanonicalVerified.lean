import Bounds.SpeedCanonicalPressure

/-! Run bash research/speed/canonical.sh to generate the transient
input. No properties of the search or input parser are trusted. -/

namespace Bounds.SpeedCanonical

def parse (s : String) : Table :=
  ((s.splitOn "\n").filterMap fun line =>
    match RelaxedCollatz.Certificate.numbers line with
    | [k,w,h,d,u] => some (Row.mk k w h d u)
    | _ => none).toArray

theorem certified : Pressure (67009/100000) (43600/100000) := by
  have h := pressure_of_check
    (r:=parse (include_str "../.lake/inputs/canonical.txt"))
    (p:=⟨67009,43600,100000⟩) (by native_decide) (by decide)
  simpa only [Pair.down,Pair.up,Nat.cast_ofNat] using h

end Bounds.SpeedCanonical
