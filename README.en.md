# Exact Low-Energy Effective Theory without a Many-Body Spectral Gap

[中文](README.md) · [Manuscript, 4 pp.](paper/main.pdf) · [Supplement, 15 pp.](paper/supplement.pdf) · [Theorem statements](THEORY.en.md) · [Formalization scope](VERIFICATION.md) · [Reproduction](REPRODUCE.md) · [Offline research archive](https://github.com/concorde-blade/prometheus-low-energy-theory/releases/download/v0.1.0-preview.1/prometheus-low-energy-theory-v0.1.0-preview.1.zip)

**P03 · R2–M08 · Research preprint with a partial formalization.** This version has not been peer reviewed. The Lean project checks conditional statements and auxiliary lemmas. It does not derive all manuscript claims from the microscopic hypotheses. The manuscript discloses the use of AI tools in mathematical derivations, writing and numerical checks.

## Abstract

We study the compression of weakly interacting finite quantum lattice systems with a uniform on-site excitation gap and possibly degenerate on-site ground spaces. The manuscript constructs a common quasi-local unitary for exact spectral inclusion on a prescribed low-energy window and a quadratic-form lower bound on the dressed excitation cost on the full Hilbert space. Neither a uniform many-body gap above the interacting ground space nor spectral separation at the cutoff is assumed. Additional results concern multi-time correlation functions under the full compressed Hamiltonian and the ratio of full-space to compressed partition functions.

## Microscopic hypotheses and principal statements

Consider a family of finite graphs of polynomial volume growth with uniformly bounded site dimensions. Set

$$
H=H_0+\lambda T,\qquad H_0=\sum_i h_i,\qquad g Q_i\le h_i\le g_*Q_i,\qquad P_i=1-Q_i\ne0 .
$$

Here $`0<g\le g_*<\infty`$, the interaction $`T=\sum_X T_X`$ is finite range with uniformly bounded strength per site, and all Hamiltonian terms are even in the fermionic case. Write $`P=\prod_i P_i`$, $`K=H-\min\operatorname{spec} H`$ and $`\ell=|\lambda|`$.

For sufficiently small $`\ell`$, the manuscript asserts the existence of volume-independent $`A,C>0`$ and a quasi-local unitary $`\mathcal U`$ for each finite system such that, with $`a=g-A\ell>0`$,

$$
(1-P)\mathcal U\,\mathbf 1_{[0,a)}(K)=0,\qquad
K\ge (1-C\ell)\mathcal U^*H_0\mathcal U .
$$

The first assertion is an exact subspace inclusion. The second is a quadratic-form inequality on arbitrary vectors; it does not by itself imply the first. The compressed operator $`K_P`$ is the restriction of $`P\mathcal U K\mathcal U^*P`$ to $`P\mathcal H`$, not a finite-order perturbative truncation.

| Statement | Manuscript | Scope of the M08 formalization |
|---|---|---|
| Low-energy inclusion, relative form bound and spectral projections | (1)–(4), (S1)–(S2) | [Conditional theorem](Lean/FromIncrements.lean#L17-L83) under local algebra, preliminary rotation and quantitative filter assumptions |
| Constraint transport, two filter widths and energy-decreasing operator estimates | (5)–(9), (S4)–(S33) | [Weighted transport](Lean/HilbertTransport.lean), [finite-ball reduction](Lean/ShellReduction.lean), [detector bound](Lean/DetectorQuotient.lean#L70); dynamical inputs remain |
| Multi-time correlation functions and energy records | (10)–(15), (S34)–(S42) | [Product estimate](Lean/Words.lean#L172) from single-factor hypotheses; not the full physical realization |
| Partition functions and low-temperature free-energy density | (S3), (S46)–(S50) | [Reset identities](Lean/Reset.lean); the thermal theorem is not formalized end to end |

**Outstanding hypotheses.** The [signature of the main Lean theorem](Lean/FromIncrements.lean#L17-L49) still requires local algebra and lowering-operator data, the local interaction decomposition after a preliminary rotation, and quantitative bounds `refSize`, `diffSize`, `propSize` on adjacent finite-ball differences. The microscopic derivation of uniform constants, fermionic grading and symmetries is incomplete. The 617 named theorems and lemmas count source declarations, not independent physical results.

## Solvable models and limitations

[![A: local spectral measure; B: transition probability under periodic pulses; C: autocorrelation errors for full compression and second-order truncation.](figures/overview.png)](figures/overview.pdf)

**Figure 1.** Units $`g=1`$, $`\ell=0.08`$. A: local spectral measure of a 12-site exchange ring, with coincident lines aggregated on a logarithmic ordinate. B: excited-state probability of a two-level site under repeated pulses interleaved with free evolution. C: absolute autocorrelation error in a three-level system, $`t_*=\pi/(\ell^2-\Delta)`$. The panels are evaluated from closed-form expressions. The chosen parameters do not estimate the general weak-coupling threshold.

[Models and counterexamples](MODELS.md) · [Vector figure](figures/overview.pdf) · [Offline parametric plots](exhibit/index.html) · [Numerical data](data/) · [Revision history](HISTORY.md)

## Reproducibility

- [LaTeX manuscript](paper/main.tex) · [Supplement](paper/supplement.tex) · [BibTeX](paper/references.bib)
- [Lean sources](Lean/) · [Declaration-level axiom audit](verification/declarations.csv) · [Equation index](verification/correspondence.csv) · [Kernel replay](verification/replay.log)
- [Reproduction procedure](REPRODUCE.md) · [Locked dependencies](Lean/lake-manifest.json) · [Checksums](SHA256SUMS.txt)

No inference of a uniform neutral gap or superconducting long-range order is intended. No priority claim is made. For verification, identify the release tag, equation number and explicit hypotheses of the corresponding Lean declaration.
