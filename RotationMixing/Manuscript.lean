import RotationMixing.MainUpperUnconditional
import RotationMixing.FourierFactor
import RotationMixing.LocalCubicRemainder
import RotationMixing.TriangularTopology
import RotationMixing.RealExponentWasserstein
import RotationMixing.SupportSeparationReal
import RotationMixing.StrongLower
import RotationMixing.HaarBallAsymptotic
import RotationMixing.AbsoluteAsymptoticCoefficients
import RotationMixing.NormalizationMeaning
import RotationMixing.IntrinsicChordComparison
import RotationMixing.DimensionTwo
import RotationMixing.MixingTimes
import RotationMixing.MixingMonotonicity
import RotationMixing.DeterminantCorrection
import RotationMixing.DeterminantCorrectedMixingTimes
import RotationMixing.DiagonalDeterminantCorrection
import RotationMixing.ManuscriptDeterminantCorrectedMixingTimes
import RotationMixing.OrderedTreeManuscript
import RotationMixing.OrderedTreeExtensions
import RotationMixing.OrderedTreeMixingTimes
import RotationMixing.OrderedTreeCorrectedMixingTimes

/-!
# Formalization companion to arXiv:2609.13424v2

This is the public umbrella module for the mathematical results of the
manuscript.  Its imports expose the concrete sampler and Fourier factor, the
unconditional sharp Wasserstein upper bound, the local squared contraction,
the triangular angle homeomorphisms and exact Haar preservation, the
real-exponent explicit lower bound, the sublinear-depth and total-variation
obstructions, both mixing-time corollaries, the exact two-dimensional endpoint,
sweep-count monotonicity, the normalized-distance interpretation, the exact
Hilbert--Schmidt intrinsic/chordal comparison, the fixed-absolute-accuracy
asymptotic coefficients, and the determinant-corrected and ordered-rooted-tree
extensions.  In particular, the public correction map is
the manuscript's literal `diag(-1, 1, ..., 1)` map; the older transposition
representative remains available only as auxiliary component machinery.

All declarations are proved from mathlib; this module introduces no axioms.
-/
