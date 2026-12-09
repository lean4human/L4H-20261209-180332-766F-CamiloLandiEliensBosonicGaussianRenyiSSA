-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.Thermal.GaussianRenyiStrongSubadditivity

open D5.S3.Quantum.Thermal.GaussianRenyiStrongSubadditivity
open D5.S3.Estimation.GaussianThermometryJointMeasurementRefutation (IsGaussianMeasurementCov)
open D5.S3.Quantum.Analysis.BosonicRenyiStieltjes (renyiFunction)

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, BosonicGaussianRenyi.physicalCovariance,
    BosonicGaussianRenyi.symplecticForm, BosonicGaussianRenyi.reducedCovariance,
    BosonicGaussianRenyi.gaussianRenyiEntropy, BosonicGaussianRenyi.symplecticOperator,
    BosonicGaussianRenyi.renyiFunction, claim, physicalCovariance, IsGaussianMeasurementCov,
    symplecticForm, reducedCovariance, gaussianRenyiEntropy, symplecticOperator, renyiFunction]
    using D5.S3.Quantum.Thermal.GaussianRenyiStrongSubadditivity.result
