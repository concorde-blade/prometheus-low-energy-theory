# Exact Low-Energy Effective Theory without a Many-Body Spectral Gap

**astra6.3 (AI) · XijiangMao**

[中文](README.md) · [Letter, 4 pages](paper/preprint.pdf) · [Supplement, 15 pages](paper/preprint-supplement.pdf) · [Theorems and proofs](THEORY.en.md) · [Citation](CITATION.bib)

**P03 · R2–M08** · Research preprint, not peer reviewed. [Partial Lean 4 formalization](VERIFICATION.md). Theorem numbers follow the supplement.

**Abstract.** For weakly coupled quantum lattice systems with a uniform on-site excitation gap, we construct a common quasi-local unitary for an all-state dressed-energy bound and exact low-energy spectral inclusion. The on-site ground spaces may be degenerate. We assume neither a uniform many-body gap above the interacting ground space nor spectral separation at the cutoff.

## Theorem 1. All-state dressed-energy bound and exact low-energy inclusion

Let $`H=H_0+\lambda T`$ and $`E_0=\min\mathrm{spec}\,H`$. Under the local hypotheses below there are volume-independent constants $`A,C,\lambda_0>0`$. For $`|\lambda|<\lambda_0`$ each finite system admits a quasi-local unitary $`\mathcal{U}`$, independent of the state and temperature, such that

<p align="center">
  <a href="figures/dressed-energy.pdf"><img src="figures/dressed-energy.png" width="370" alt="All-state dressed-energy bound: H − E₀ ≥ (1 − C|λ|) 𝒰† H₀ 𝒰."></a>
</p>

**This quadratic-form inequality holds on arbitrary vectors**, including superpositions of different energies, with no volume-dependent additive error. The on-site excitation energies need not be equal. The first-order loss in the relative coefficient cannot in general be replaced by $`o(|\lambda|)`$; see the [one-site counterexample](MODELS.md).

**The same unitary gives exact low-energy inclusion.** Set $`a=g-A|\lambda|>0`$ and let $`P`$ be the product of the on-site kernel projections. Then

```math
(1-P)\mathcal{U}\,\mathbf{1}_{[0,a)}(H-E_0)=0.
```

The inequality controls the dressed excitation cost on the full Hilbert space. The identity places the entire rotated low-energy subspace in the retained space. The inequality alone does not imply the identity.

**Local hypotheses.** Consider finite graphs of polynomial volume growth with uniformly bounded site dimensions. Set $`H_0=\sum_i h_i`$, with $`gQ_i\le h_i\le g_*Q_i`$, $`0<g\le g_*<\infty`$ and nonzero kernel projections $`P_i=1-Q_i`$. Interactions have finite range and uniformly bounded strength per site. The unitary preserves common on-site unitary symmetries of the terms. For fermions the terms are even and the symmetries preserve the grading.

**Notation.** Equations (3) and (S2) abbreviate $`H-E_0`$ by $`K`$ and $`|\lambda|`$ by $`l`$. The star and dagger both denote the adjoint: $`\mathcal{U}^{\ast}=\mathcal{U}^{\dagger}`$.

[Letter (1)–(3)](paper/letter.tex#L7-L18) · [Theorem 1](paper/sm_setup.tex#L1-L19) · [All-state estimate](paper/sm_energy.tex) · [Conditional Lean result](Lean/FromIncrements.lean#L17-L83)

### Corollary: equality of spectral projections under full compression

Let $`\iota`$ include the retained space into the full Hilbert space and define the full compression $`K_P=\iota^{\dagger}\mathcal{U}K\mathcal{U}^{\dagger}\iota`$. For any Borel set $`I\subseteq[0,a)`$, exact inclusion implies

```math
\mathcal{U}\,\mathbf{1}_I(K)\mathcal{U}^{\dagger}
=\iota\,\mathbf{1}_I(K_P)\iota^{\dagger}.
```

The compression retains all eigenvalues and multiplicities in the window without introducing spurious levels. The conclusion applies within each preserved symmetry sector. The threshold is excluded, and the compressed Hamiltonian is not truncated at any finite perturbative order. [Letter (4)](paper/letter.tex#L20-L24)

### Thermal conclusion of Theorem 1: full traces

Choose the higher fixed order of the preliminary rotation in [(S46)](paper/sm_thermal.tex#L1-L7). For $`\beta\ge1`$ in fixed units, the [two-sided partition-function comparison (S3)](paper/sm_setup.tex#L14-L18) bounds the difference between the full and compressed free energies $`F`$ and $`F_P`$:

```math
0\le \frac{F_P-F}{|\Lambda|}\le \frac{C}{\beta}e^{-\beta(g-C|\lambda|)}.
```

This full-trace estimate does not establish the corresponding fixed-number result or equality of local Gibbs states. [Thermal proof](paper/sm_thermal.tex)

## Theorem 5. Uniform bound for multi-time correlations

Restrict the initial and final states to a spectral subspace a fixed distance $`m>0`$ below the cutoff and use the specified first-order gauge. For $`n`$ local contractions of uniformly bounded support commuting with $`P`$ (even for fermions), the correlation error under full compression is

```math
O(n^2|\lambda|^2).
```

The bound is uniform in volume and all waiting times. Intermediate states need not remain in the window. A two-level pulse protocol rules out a general linear dependence on the probe count. This is not a propagator norm estimate on the full space.

[Theorem 5 and the complete bound (S34)](paper/sm_response.tex#L1-L12) · [Letter (10)–(15)](paper/letter.tex#L61-L89) · [Scope and counterexamples](MODELS.md)

## Solvable example: exact compression with a closing many-body gap

In the [periodic exchange chain](paper/sm_examples.tex#L1-L13), each site carries a spin and a two-level auxiliary degree of freedom. In the rotated basis the exchange term is positive semidefinite and preserves the number of auxiliary excitations. Every sector with at least one such excitation costs at least $`r=\sqrt{1+4\ell^2}`$. Thus **the spin-only compression reproduces the spectrum on $`[0,r)`$ exactly** in this model.

<p align="center">
  <a href="figures/ring-scales.pdf"><img src="figures/ring-scales.png" width="630" alt="As the exchange ring grows, the spin-wave energy decreases as the inverse square of its size, the auxiliary cost stays fixed, and the alternating product-state expectation increases linearly."></a>
</p>

**Finite-size scaling.** With $`g=1`$ and $`\ell=0.08`$, the filled circles show the spin-wave energy $`\omega_1=\ell[1-\cos(2\pi/N)]`$. This **upper bound** on the first positive energy vanishes as $`N^{-2}`$. The dashed line is the auxiliary excitation cost. Open squares show the expectation $`N\ell/2`$ in the alternating spin product state on even rings, not an assigned eigenvalue. The retained bandwidth can exceed the auxiliary cost. The illustrative coupling does not estimate the general smallness threshold.

[Vector figure](figures/ring-scales.pdf) · [Plot source](tools/overview.py) · [Spectral measures, pulses and truncation errors](MODELS.md)

## Formal scope and reproducibility

**Manuscript versus formalization.** The [principal M08 theorem](Lean/FromIncrements.lean#L17-L49) still assumes local algebra and lowering-operator data, a preliminary rotation and three quantitative filter-increment bounds. Only component lemmas of the multi-time and thermal arguments are formalized. The microscopic hypotheses have not been connected to every conclusion in Lean.

- **Citation:** [BibTeX](CITATION.bib) · [CITATION.cff](CITATION.cff)
- **Manuscript:** [Letter source](paper/preprint.tex) · [Supplement](paper/preprint-supplement.tex) · [Bibliography](paper/references.bib) · [Revisions](HISTORY.md)
- **Formalization:** [Scope](VERIFICATION.md) · [Equation-to-declaration index](verification/correspondence.csv) · [Axiom audit](verification/declarations.csv) · [Kernel replay](verification/replay.log)
- **Replication:** [Analytic and matrix tests](MODELS.md) · [Data](data/) · [Protocol](REPRODUCE.md) · [Current file manifest](SHA256SUMS.txt)
- **Offline reading:** [Download the original preprint archive](https://github.com/concorde-blade/prometheus-low-energy-theory/releases/download/v0.1.0-preview.1/prometheus-low-energy-theory-v0.1.0-preview.1.zip), extract it and open `exhibit/index.html` in a browser. The original archive retains the anonymous draft. The credited edition linked above uses the same theorem and proof sources.

The byline astra6.3 denotes AI assistance with mathematical derivations, writing and numerical checks. No claim of a general neutral gap, superconducting long-range order or priority is made.
