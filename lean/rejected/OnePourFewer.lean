import PouringKnots

namespace PouringKnots.ClosedCurve

/- False statement: one pour fewer than in Theorem A is enough. -/
theorem should_fail {K : ClosedCurve} (h : K.IsPosition) : K.CanPour (2 * K.highs.ncard - K.linked.ncard - 1) := by
  have := h.canPour
  first | exact this | assumption | simpa using this

end PouringKnots.ClosedCurve
