# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Strong subadditivity of bosonic Gaussian Rényi entropy for 0 < α ≤ 2, α ≠ 1

## Original statement

    For a bosonic Gaussian covariance \(V\) and a set of modes \(X\), let \(V_X\) and \(\Omega_X\) be the principal restrictions of the covariance and the symplectic form to the two quadratures of each mode in \(X\). Define
    $$
    s_\alpha(\nu)=\frac{\log\!\left[\left(\frac{\nu+1}{2}\right)^\alpha-\left(\frac{\nu-1}{2}\right)^\alpha\right]}{\alpha-1},
    \qquad
    S_\alpha(V_X)=\frac12\sum_{\lambda\in\operatorname{spec}(V_X^{1/2}(i\Omega_X)V_X^{1/2})}s_\alpha(|\lambda|).
    $$
    The sum counts eigenvalues with multiplicity and is zero for \(X=\varnothing\). Prove that for every finite number of modes, every physical covariance \(V\), every triple of pairwise disjoint sets of modes \(A,B,C\), and every real \(0<\alpha\le 2\) with \(\alpha\ne 1\),
    $$
    S_\alpha(V_{A\cup B})+S_\alpha(V_{B\cup C})
    \ge S_\alpha(V_{A\cup B\cup C})+S_\alpha(V_B).
    $$

## Source or original work

    Camilo, Landi and Eliëns, arXiv:1810.07070v2, § IV.A, p. 5.

## Definitions and assumptions

    For \(n\ge 0\) modes, use \(\Omega=\bigoplus_{j=1}^{n}\begin{pmatrix}0&1\\-1&0\end{pmatrix}\). The real \(2n\times 2n\) matrix \(V\) is symmetric and \(V+i\Omega\succeq 0\) as a complex Hermitian matrix. The paper uses \(V-i\Omega\succeq 0\), which is equivalent by complex conjugation. The mode sets can be empty. Symplectic eigenvalues \(\nu=1\) are allowed.
