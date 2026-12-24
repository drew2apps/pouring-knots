import PouringKnots

namespace PouringKnots.ClosedCurve

/- False statement: the upper bound in Theorem B(1) lowered by one. -/
theorem should_fail {K : ClosedCurve} (h : ∃ L, SameKnot K L ∧ L.IsPosition) :
    K.pourNumber ≤ 2 * K.bridgeNumber - 2 := by
  have := pourNumber_le h
  first | exact this | omega

end PouringKnots.ClosedCurve
