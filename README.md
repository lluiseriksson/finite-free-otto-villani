# Finite Free Otto–Villani Theory: Exact Transport-Entropy, Log-Sobolev, HWI, and Vieta–Sturm–Liouville Spectral Curvature Inequalities Across Classical Weyl Chambers

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)  
**License:** Code & Lean 4 formalization under MIT; manuscript under CC-BY-4.0.

## Overview

This repository establishes an exact, non-asymptotic **Finite Free Otto–Villani Theory** across all four classical root-system ensembles of random matrix theory and orthogonal polynomials—**Hermite** ($A_{d-1}$, finite free additive convolution $\boxplus_d$), **Circular Unitary** ($\widetilde{A}_{d-1}$, unitary convolution $\star_d$), **Laguerre** ($B_d/C_d$, multiplicative convolution $\boxtimes_d$), and **Jacobi** ($BC_d$)—valid for every finite degree $d \ge 2$ with zero $d \to \infty$ approximation:

1. **Theorem 1 (Unified Finite-Free Otto–Villani Quartet Across All Four Classical Weyl Chambers):**  
   In canonical Weyl coordinates—Euclidean roots $x \in \mathcal{W}_d$ (Hermite $He_d$), circular angles $\theta \in \mathcal{A}_d/\mathbf{1}$ (roots of unity $z^d-1$), singular values $y_i = \sqrt{\lambda_i} \in \mathcal{W}_d^+$ (Laguerre $L_d^{(\alpha)}$, $\alpha \ge -1$), and angular cosines $\theta_i = \arccos(x_i) \in (0,\pi)_<^d$ (Jacobi $P_d^{(\alpha,\beta)}$, $\alpha,\beta \ge -1$)—the finite-free relative free energy $F$ is globally $\kappa_{\mathrm{glob}}$-strongly convex with exact closed-form constants:
   $$\kappa_{\mathrm{Herm}} = \frac{1}{2}, \qquad \kappa_{\mathbb{T}} = \frac{d}{4}, \qquad \kappa_{\mathrm{Lag}} = 1, \qquad \kappa_{\mathrm{Jac}} = \frac{(\sqrt{\alpha+1}+\sqrt{\beta+1})^2}{4} + \frac{d-1}{2}.$$
   This immediately establishes the exact finite-degree **Talagrand ($T_2$)**, **Log-Sobolev (LSI)**, **HWI**, and **exponential Wasserstein-2 / entropy / Fisher contraction** inequalities for every $d \ge 2$.

2. **Theorem 2 (Exact Vieta–Sturm–Liouville Linearization Duality & Equilibrium Spectra):**  
   Under the Vieta root-to-coefficient diffeomorphism $p_t(x) = \prod_{i=1}^d (x - \lambda_i(t))$, the nonlinear Calogero–Moser / Dyson gradient flow $\dot{q} = -\nabla F(q)$ in each of the four Weyl chambers is *exact-conjugate* to the classical linear Sturm–Liouville PDE (Hermite Ornstein–Uhlenbeck, circular heat generator, Laguerre, and Jacobi). Consequently, the complete Hessian spectrum $\operatorname{Spec}(\nabla^2 F^\star)$ at the orthogonal-polynomial equilibrium is exact in closed form:
   - Hermite $He_d$: $\{k/2 : k = 1, \dots, d\}$;
   - Circular $z^d - 1$: $\{k(d-k)/2 : k = 0, \dots, d-1\}$;
   - Laguerre $L_d^{(\alpha)}$: $\{2k : k = 1, \dots, d\}$ (*completely independent of $\alpha > -1$!*);
   - Jacobi $P_d^{(\alpha,\beta)}$: $\{k(2d+\alpha+\beta+1-k)/2 : k = 1, \dots, d\}$.

3. **Theorem 3 (Universal Factor-of-2 Curvature–Spectral Gap Law & Scaling Sharpness):**  
   Across all four classical root systems, the local equilibrium spectral gap $\lambda_{\min}(\nabla^2 F^\star)$ strictly exceeds the global Weyl curvature $\kappa_{\mathrm{glob}}$ with exact asymptotic ratio $\lambda_{\min}/\kappa_{\mathrm{glob}} \to 2$ (and exact ratio $2$ for all $d \ge 2, \alpha > -1$ in Laguerre and centered Hermite). Moreover, under global dilation $q = R q^\star$ ($R \to \infty$), both $\kappa_{\mathrm{Herm}} = \frac{1}{2}$ (centered) and $\kappa_{\mathrm{Lag}} = 1$ are *globally sharp* for both $T_2$ and LSI despite $\lambda_{\min} = 2\kappa_{\mathrm{glob}}$.

4. **Theorem 4 (Fixed-Variance Hermite Phase Transition at $d = 3$ vs.\ $d \ge 4$ & Circular Spectral-Gap Obstruction):**  
   On the centered fixed-variance sphere $\sum x_i = 0, \sum x_i^2 = d(d-1)$:
   - For $d = 3$, the trigonometric discriminant identity $\Delta(\phi) = 6\sqrt{3}\sin(3\phi)$ proves that the global $T_2$, LSI, and HWI constant jumps *exactly* to the local spectral gap $\frac{3}{2} = 3\gamma$.
   - For $d = 4$, the exact rational witness $x = \sqrt{6/79}\,(-9, -2, 3, 8)$ certifies $\exp(27743731/229408200) < 243087455521/215070187500$, proving $\kappa_{\mathrm{LSI}}^{\mathrm{var}}(He_4) < \frac{3}{2}$ strictly!
   - On the circular alcove ($d = 3$), the exact Weierstrass witness $u = \tan(\alpha/2) = 3/2$ certifies $\exp(1/32) < 28561/27648$, proving $\kappa_{\mathrm{LSI}}(\mathbb{T}, 3) < (d-1)/2 = 1$ strictly!

## Four-Layer Verification Architecture

1. **Standalone Lean 4.36.0 (`lean/FiniteFreeOttoVillani.lean`, `lean/AuditAxioms.lean`):** 25 constructive theorems compiled under `-DwarningAsError=true` with zero Mathlib imports, `0 sorryAx`, `0 Classical.choice`, `0 Lean.ofReduceBool`, and `0 Lean.trustCompiler` (pure `[propext, Quot.sound]`).
2. **AST-Pure Zero-Float Exact SymPy Verifier (`scripts/verify_finite_free_otto_villani.py`, `tests/test_finite_free_otto_villani.py`):** Self-audited `ZERO_FLOAT_AST_CLEAN`, `master_sha256: 663013a58657b3483e08bd8a8cc2f0bcaea3b457c92ab32fe84e9306e2875aca`.
3. **Analytic Proofs (`paper/main.tex`):** Complete self-contained proofs of all theorems, lemmas, and corollaries.
4. **Segregated Open-Problem Numerics (`scripts/adversarial_open_problems.py`):** Fixed-seed (`20261203`) exploratory probes strictly separated from proved claims.
