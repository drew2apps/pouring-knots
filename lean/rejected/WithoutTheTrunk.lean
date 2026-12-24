import PouringKnots

namespace PouringKnots.ClosedCurve

/- False statement: every knot with bridge number at least two needs `2b - 1` pours. It fails for the sum of three
two-bridge knots; the hypothesis on the trunk cannot be left out. -/
theorem should_fail {K : ClosedCurve} (h : ∃ L, SameKnot K L ∧ L.IsPosition) (hb : 2 ≤ K.bridgeNumber) :
    K.pourNumber = 2 * K.bridgeNumber - 1 := by
  have := pourNumber_bounds h hb
  first | exact pourNumber_eq_of_trunk h (by omega) | omega

end PouringKnots.ClosedCurve
