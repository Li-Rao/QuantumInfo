import Oracle.Protocol
import Oracle.Independence
import Oracle.Regression
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let expected : List Name := [
    `Oracle.Attainment,
    `Oracle.BitLayout,
    `Oracle.Born,
    `Oracle.Bridge,
    `Oracle.Convolution,
    `Oracle.Coordinates,
    `Oracle.Core,
    `Oracle.Covariance,
    `Oracle.Cycles,
    `Oracle.Delta,
    `Oracle.Density,
    `Oracle.Device,
    `Oracle.Diagonalization,
    `Oracle.Dimension,
    `Oracle.Effects,
    `Oracle.Entry,
    `Oracle.EntryError,
    `Oracle.EuclideanError,
    `Oracle.Finite,
    `Oracle.FiniteFamily,
    `Oracle.Fresh,
    `Oracle.GapCharacter,
    `Oracle.GapCount,
    `Oracle.GapDual,
    `Oracle.GapShift,
    `Oracle.GapSymmetric,
    `Oracle.GapTrace,
    `Oracle.GapWeight,
    `Oracle.Generators,
    `Oracle.Grid,
    `Oracle.GridWidth,
    `Oracle.Implementation,
    `Oracle.Independence,
    `Oracle.IndexMeasurement,
    `Oracle.Interp,
    `Oracle.Labels,
    `Oracle.Local,
    `Oracle.LowConvolution,
    `Oracle.Main,
    `Oracle.Mass,
    `Oracle.Mixing,
    `Oracle.MomentSpan,
    `Oracle.Negative,
    `Oracle.Normalized,
    `Oracle.Observable,
    `Oracle.OrbitLaw,
    `Oracle.Orbits,
    `Oracle.Overlap,
    `Oracle.Parameters,
    `Oracle.PlaneSpec,
    `Oracle.PlaneTrick,
    `Oracle.Polynomial,
    `Oracle.ProductDensity,
    `Oracle.Projection,
    `Oracle.Protocol,
    `Oracle.Readout,
    `Oracle.Regression,
    `Oracle.Results,
    `Oracle.Sampling,
    `Oracle.Scales,
    `Oracle.Schur,
    `Oracle.Score,
    `Oracle.Spectral,
    `Oracle.Tables,
    `Oracle.Target,
    `Oracle.Tensor,
    `Oracle.ToricDensity,
    `Oracle.Transfer,
    `Oracle.Translations,
    `Oracle.Tree,
    `Oracle.Twirl,
    `Oracle.UnitaryPower,
    `Oracle.Verifier,
    `Oracle.Weight,
    `Oracle.WeightSeparate,
    `Oracle.WeightSplit,
    `Oracle.Width]
  let mut checked := 0
  let mut mods : NameSet := {}
  for (n, ci) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`Oracle).isPrefixOf mod do continue
    mods := mods.insert mod
    if let .axiomInfo info := ci then
      if !info.isUnsafe then throwError "New safe axiom {n}"
    if !ci.isTheorem then continue
    let as ← collectAxioms n
    for a in as do
      unless [`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "Unexpected axiom {a} in {n}"
    checked := checked + 1
  for mod in expected do
    unless mods.contains mod do throwError "Missing module {mod}"
  for mod in mods.toList do
    unless expected.contains mod do throwError "Unexpected module {mod}"
  if checked == 0 then throwError "No theorems found."
  logInfo m!"Audited {checked} theorem declarations including auxiliary lemmas in {mods.toList.length} modules. Allowed axioms: propext, Classical.choice, Quot.sound."

#print axioms Oracle.proposition4
#print axioms Oracle.labels_of_three
#print axioms Oracle.theorem7
#print axioms Oracle.theorem8
#print axioms Oracle.excludeMajority
#print axioms Oracle.paperBounds
#print axioms Oracle.parameter_depth

#print axioms Oracle.Haar.mixing
#print axioms Oracle.Neg.threeFactors
#print axioms Oracle.Neg.schur
#print axioms Oracle.Neg.EntryPolynomial.polynomial
#print axioms Oracle.Overlap.overlap_formula
#print axioms Oracle.Overlap.no_bound
#print axioms Oracle.Overlap.yes_max
#print axioms Oracle.Neg.Verifier.no_sharp
#print axioms Oracle.Neg.Verifier.yes_sharp
#print axioms Oracle.Neg.concreteProposition4
#print axioms Oracle.Neg.concreteLabels
#print axioms Oracle.Neg.concreteBounds
#print axioms Oracle.Neg.independentHaar
#print axioms Oracle.Neg.spareRegression
#print axioms Oracle.Neg.spareOne_target
#print axioms Oracle.Cert.noFactorTwo

#print axioms Oracle.GapCount.small_weight_binomial
#print axioms Oracle.Neg.weight_span
#print axioms Oracle.Neg.plane_trick
#print axioms Oracle.Neg.weights_split
#print axioms Oracle.Neg.class_coords
#print axioms Oracle.Neg.small_character_binomial
#print axioms Oracle.Neg.character_obstruction
#print axioms Oracle.Neg.binomialGap
#print axioms Oracle.Neg.binomialMixing
#print axioms Oracle.Neg.binomialProposition4
#print axioms Oracle.Neg.dimensionGap
#print axioms Oracle.Neg.cutoffGap
#print axioms Oracle.Neg.threeFactorsSU
#print axioms Oracle.Neg.proposition4SU
#print axioms Oracle.Neg.labelsSU
#print axioms Oracle.Neg.queryBounds

#print axioms Oracle.Neg.prepare_mass
#print axioms Oracle.Neg.minus_ideal
#print axioms Oracle.Neg.mass_diff
#print axioms Oracle.Neg.Layer.Close.replace
#print axioms Oracle.Neg.ProbClose.pull
#print axioms Oracle.Neg.error_iff
#print axioms Oracle.Neg.synthesis_iff
#print axioms Oracle.Neg.good_closed
#print axioms Oracle.Neg.select_code
#print axioms Oracle.Neg.sequence_ideal
#print axioms Oracle.Neg.experiment_trial
#print axioms Oracle.Neg.pair_maximum
#print axioms Oracle.Neg.born_linear
#print axioms Oracle.Neg.density_spectral
#print axioms Oracle.Neg.density_maximum
#print axioms Oracle.Neg.score_max
#print axioms Oracle.Neg.score_range
#print axioms Oracle.Neg.score_eq
#print axioms Oracle.Neg.score_density
#print axioms Oracle.Neg.realizes
#print axioms Oracle.Neg.tableBounds
#print axioms Oracle.Neg.eventualBounds
#print axioms Oracle.Neg.bounds_by_width
#print axioms Oracle.Neg.grid_close
#print axioms Oracle.Neg.entry_synthesis
#print axioms Oracle.Neg.grid_covers
#print axioms Oracle.Neg.grid_bounds
#print axioms Oracle.Neg.grid_exponential
#print axioms Oracle.Neg.grid_eventual

#print axioms Oracle.Neg.outcome_sum
#print axioms Oracle.Neg.outcome_smul_residual
#print axioms Oracle.Neg.honest_index
#print axioms Oracle.Neg.has_measurement
#print axioms Oracle.Neg.Agrees.mixed
#print axioms Oracle.Neg.orScore_blocks
#print axioms Oracle.Neg.Agrees.or_bound
#print axioms Oracle.Neg.Agrees.honest
#print axioms Oracle.Neg.protocol_of_bounds
#print axioms Oracle.Neg.tableProtocol
#print axioms Oracle.Neg.uniformProtocol
#print axioms Oracle.Neg.gridProtocol
