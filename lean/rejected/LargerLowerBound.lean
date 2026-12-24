import PouringKnots

namespace PouringKnots.ClosedCurve

/- False statement: the lower bound in Theorem B(1) raised by one. It fails for the knots with bridge number two. -/
theorem should_fail {K : ClosedCurve} (h : ∃ L, SameKnot K L ∧ L.IsPosition) (hb : 2 ≤ K.bridgeNumber) :
    K.bridgeNumber + 2 ≤ K.pourNumber := by
  have := pourNumber_bounds h hb
  first | exact this.1 | omega

end PouringKnots.ClosedCurve
