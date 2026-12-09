import Mathlib

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

/-- The standard symplectic form in mode–quadrature coordinates. -/
noncomputable def BosonicGaussianRenyi.symplecticForm (n : ℕ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  let e := ((Equiv.prodComm (Fin n) (Fin 2)).trans
    (Equiv.prodCongr finTwoEquiv (Equiv.refl (Fin n)))).trans
      (Equiv.boolProdEquivSum (Fin n))
  (-Matrix.J (Fin n) ℝ).submatrix e e

/-- Symmetry and the positive semidefinite uncertainty matrix in interleaved
quadrature coordinates. The even and odd indices select the two blocks of J. -/
def BosonicGaussianRenyi.physicalCovariance {n : ℕ}
    (V : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) : Prop :=
  let e : Fin (2 * n) ≃ Fin n × Fin 2 :=
    (finCongr (Nat.mul_comm 2 n)).trans finProdFinEquiv.symm
  let W := V.submatrix e e
  let toBlock (i : Fin (2 * n)) : Fin n ⊕ Fin n :=
    if i.val % 2 = 0 then Sum.inl ((Fin.cast (Nat.mul_comm 2 n) i).divNat)
    else Sum.inr ((Fin.cast (Nat.mul_comm 2 n) i).divNat)
  W.IsSymm ∧
    (W.map Complex.ofReal + Complex.I • (-Matrix.J (Fin n) ℂ).submatrix toBlock toBlock).PosSemidef

/-- The principal submatrix retaining both quadratures of every mode in X. -/
def BosonicGaussianRenyi.reducedCovariance {n : ℕ}
    (V : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (X : Finset (Fin n)) :
    Matrix {p : Fin n × Fin 2 // p.1 ∈ X} {p : Fin n × Fin 2 // p.1 ∈ X} ℝ :=
  V.submatrix (fun p : {q : Fin n × Fin 2 // q.1 ∈ X} => p.1)
    (fun p : {q : Fin n × Fin 2 // q.1 ∈ X} => p.1)

/-- The Hermitian representative of the signed symplectic spectrum on physical data. -/
noncomputable def BosonicGaussianRenyi.symplecticOperator {ι : Type*}
    [Fintype ι] [DecidableEq ι] (V ω : Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  CFC.sqrt (V.map Complex.ofReal) * (Complex.I • ω.map Complex.ofReal) *
    CFC.sqrt (V.map Complex.ofReal)

/-- The entropy contribution of one symplectic eigenvalue. -/
noncomputable def BosonicGaussianRenyi.renyiFunction (α ν : ℝ) : ℝ :=
  Real.log (((ν + 1) / 2) ^ α - ((ν - 1) / 2) ^ α) / (α - 1)

/-- Half the sum over the absolute values of the signed symplectic eigenvalues. -/
noncomputable def BosonicGaussianRenyi.gaussianRenyiEntropy {ι : Type*}
    [Fintype ι] [DecidableEq ι] (α : ℝ) (V ω : Matrix ι ι ℝ) : ℝ :=
  if h : (BosonicGaussianRenyi.symplecticOperator V ω).IsHermitian then
    (1 / 2 : ℝ) * ∑ i, BosonicGaussianRenyi.renyiFunction α |h.eigenvalues i|
  else 0

/-- Strong subadditivity of bosonic Gaussian covariance Rényi entropy. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (V : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ),
    BosonicGaussianRenyi.physicalCovariance V → ∀ A B C : Finset (Fin n),
      Disjoint A B → Disjoint A C → Disjoint B C → ∀ α : ℝ,
        0 < α → α ≤ 2 → α ≠ 1 →
          let S := fun X : Finset (Fin n) =>
            BosonicGaussianRenyi.gaussianRenyiEntropy α
              (BosonicGaussianRenyi.reducedCovariance V X)
              (BosonicGaussianRenyi.reducedCovariance (BosonicGaussianRenyi.symplecticForm n) X)
          S (A ∪ B) + S (B ∪ C) ≥ S (A ∪ B ∪ C) + S B
