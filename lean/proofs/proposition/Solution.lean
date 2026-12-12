-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.Thermal.GaussianRenyiStrongSubadditivity

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder
open D5.S3.Quantum.Thermal.GaussianRenyiStrongSubadditivity
open D5.S3.Estimation.GaussianThermometryJointMeasurementRefutation (IsGaussianMeasurementCov)
open D5.S3.Quantum.Analysis.BosonicRenyiStieltjes (renyiFunction)

private theorem upstreamPhysicalCovariance {n : ℕ}
    (V : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (hV : BosonicGaussianRenyi.physicalCovariance V) : physicalCovariance V := by
  unfold BosonicGaussianRenyi.physicalCovariance at hV
  unfold physicalCovariance IsGaussianMeasurementCov
  obtain ⟨hSymm, hPos⟩ := hV
  refine ⟨?_, ?_⟩
  · with_unfolding_all exact hSymm
  · first
    | with_unfolding_all exact hPos
    | convert hPos using 1 <;>
        (congr! <;> first
          | with_unfolding_all rfl
          | exact Subsingleton.elim _ _)

private theorem subsystemEntropy_eq {n : ℕ}
    (V : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (X : Finset (Fin n)) (α : ℝ) :
    gaussianRenyiEntropy α (reducedCovariance V X)
        (reducedCovariance (symplecticForm n) X) =
      BosonicGaussianRenyi.gaussianRenyiEntropy α
        (BosonicGaussianRenyi.reducedCovariance V X)
        (BosonicGaussianRenyi.reducedCovariance (BosonicGaussianRenyi.symplecticForm n) X) := by
  -- Compare the entropy values in each Hermitian branch.
  simp only [gaussianRenyiEntropy, BosonicGaussianRenyi.gaussianRenyiEntropy,
    symplecticOperator, BosonicGaussianRenyi.symplecticOperator,
    reducedCovariance, BosonicGaussianRenyi.reducedCovariance,
    symplecticForm, BosonicGaussianRenyi.symplecticForm,
    renyiFunction, BosonicGaussianRenyi.renyiFunction] <;> first
      | with_unfolding_all rfl
      | split_ifs <;> first
        | with_unfolding_all rfl
        | contradiction
        | congr! <;> first
          | with_unfolding_all rfl
          | exact Subsingleton.elim _ _

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n V hV A B C hAB hAC hBC α hα hα₂ hα₁
  have upstream := D5.S3.Quantum.Thermal.GaussianRenyiStrongSubadditivity.result
  unfold claim at upstream
  have inequality := upstream n V (upstreamPhysicalCovariance V hV)
    A B C hAB hAC hBC α hα hα₂ hα₁
  simpa only [subsystemEntropy_eq] using inequality
