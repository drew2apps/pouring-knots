/- The build fails here if one of the theorems below depends on an axiom other than the three standard ones of Lean. -/
import PouringKnots.Example

open Lean Elab Command

/-- Fails unless each theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. -/
elab "#assert_standard_axioms " names:ident+ : command => do
  for id in names do
    let name ← liftCoreM <| realizeGlobalConstNoOverload id
    let used ← liftCoreM <| collectAxioms name
    let other := used.filter fun a => !([``propext, ``Classical.choice, ``Quot.sound].contains a)
    unless other.isEmpty do throwErrorAt id "{name} depends on {other}"
    logInfoAt id m!"{name}: standard axioms only"

namespace PouringKnots.ClosedCurve

#assert_standard_axioms
  Pouring.isPosition
  Pouring.lows_ncard_eq_highs_ncard
  Pouring.two_mul_highs_le
  Pouring.highs_encard_le_pred
  Pouring.level_encard_le
  Pouring.level_eq_two
  bridgeNumber_lt_pourNumber
  three_le_pourNumber
  trunk_le
  trunk_le_pourNumber_add_one
  linkedCount_le_pourNumber
  exists_bottlenecks
  exists_track
  exists_sink
  exists_rise
  IsPosition.exists_strands
  Strands.canPour
  IsPosition.canPour
  exists_canPour_iff
  pourNumber_eq_linkedCount
  pourNumber_le
  pourNumber_bounds
  pourNumber_eq_three_iff
  pourNumber_eq_of_trunk
  twoCurve_highs
  highs_bound_sharp
  twoCurve_level
  twoCurve_canPour
  twoCurve_pourNumber

end PouringKnots.ClosedCurve
