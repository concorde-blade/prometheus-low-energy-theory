# Exact Low-Energy Effective Theory without a Many-Body Spectral Gap

[中文](README.md) · [Letter, 4 pages](paper/main.pdf) · [Supplement, 15 pages](paper/supplement.pdf) · [Theorems and proofs](THEORY.en.md) · [Reproduction](REPRODUCE.md)

**P03 · R2–M08** · Research preprint, not peer reviewed. [Partial Lean 4 formalization](VERIFICATION.md).

**Abstract.** For weakly coupled quantum lattice systems with a uniform on-site excitation gap, we construct **one quasi-local unitary** that preserves all levels and multiplicities in a prescribed low-energy window and bounds the dressed excitation cost on the full Hilbert space. The on-site ground spaces may be degenerate. We assume neither a uniform many-body gap above the interacting ground space nor spectral separation at the cutoff.

## Main theorem: exact inclusion and an all-state energy bound

**(1) Model.** Let $`H=H_0+\lambda T`$ and $`H_0=\sum_i h_i`$, with $`gQ_i\le h_i\le g_*Q_i`$ and $`0<g\le g_*<\infty`$. Let $`P_i=1-Q_i`$ be the nonzero on-site kernel projections and $`P=\prod_i P_i`$. Write $`K=H-E_0`$ for the energy above the ground state and $`\ell=|\lambda|`$.

Consider [finite graphs of polynomial volume growth](paper/sm_setup.tex#L1-L7) with uniformly bounded site dimensions and finite-range interactions of bounded strength per site. For fermions the Hamiltonian terms are even and the symmetries preserve the grading. At sufficiently small $`\ell`$, each system admits a state-independent quasi-local unitary $`\mathcal{U}`$ preserving common on-site unitary symmetries of the terms. Set $`a=g-A\ell>0`$. The constants $`A,C`$ are independent of volume and many-body level spacings.

**(2) Exact low-energy inclusion.** The rotation maps the entire spectral subspace strictly below the cutoff into the retained space:

```math
(1-P)\mathcal{U}\,\mathbf{1}_{[0,a)}(K)=0.
```

**(3) All-state quadratic-form bound.** The following inequality holds on arbitrary vectors, including superpositions of different energies:

```math
K\ge (1-C\ell)\mathcal{U}^{\ast}H_0\mathcal{U}.
```

**(4) Equality of spectral projections.** Let $`\iota`$ include the retained space into the full Hilbert space, and define the full compression $`K_P=\iota^{\ast}\mathcal{U}K\mathcal{U}^{\ast}\iota`$. For every Borel set $`I\subseteq[0,a)`$,

```math
\mathcal{U}\,\mathbf{1}_I(K)\mathcal{U}^{\ast}
=\iota\,\mathbf{1}_I(K_P)\iota^{\ast}.
```

Equation (4) follows from (2): the compression neither loses eigenstates nor introduces spurious levels in the window. Equation (3) alone does not imply (2). The threshold is excluded, and the compressed Hamiltonian is not truncated at any finite perturbative order.

[Letter (1)–(4)](paper/letter.tex#L7-L24) · [Supplement (S1)–(S3)](paper/sm_setup.tex#L1-L21) · [Construction and estimates](THEORY.en.md) · [Conditional Lean result](Lean/FromIncrements.lean#L17-L83)

## Solvable example: exact compression with a closing many-body gap

In the [periodic exchange chain](paper/sm_examples.tex#L1-L13), each site carries a spin and a two-level auxiliary degree of freedom. In the rotated basis the exchange term is positive semidefinite and preserves the number of auxiliary excitations. Every sector with at least one such excitation costs at least $`r=\sqrt{1+4\ell^2}`$. Thus **the spin-only compression reproduces the spectrum on $`[0,r)`$ exactly** in this model.

<p align="center">
  <a href="figures/ring-scales.pdf"><img src="figures/ring-scales.png" width="630" alt="As the exchange ring grows, the spin-wave energy decreases as the inverse square of its size, the auxiliary cost stays fixed, and the alternating product-state expectation increases linearly."></a>
</p>

**Finite-size scaling.** With $`g=1`$ and $`\ell=0.08`$, the filled circles show the spin-wave energy $`\omega_1=\ell[1-\cos(2\pi/N)]`$. This **upper bound** on the first positive energy vanishes as $`N^{-2}`$. The dashed line is the auxiliary excitation cost. Open squares show the expectation $`N\ell/2`$ in the alternating spin product state on even rings, not an assigned eigenvalue. The retained bandwidth can exceed the auxiliary cost. The illustrative coupling does not estimate the general smallness threshold.

[Vector figure](figures/ring-scales.pdf) · [Plot source](tools/overview.py) · [Spectral measures, pulses and truncation errors](MODELS.md)

## Multi-time correlations and low-temperature free energy

**Multi-time correlations.** Restrict the initial and final states to an interior window with fixed positive margin and use the specified first-order gauge. For $`n`$ local contractions of uniformly bounded support commuting with $`P`$ (even for fermions), the correlation error under full compression is $`O(n^2\ell^2)`$, uniformly in volume and all waiting times. A two-level pulse protocol excludes a general linear dependence on the probe count. [Letter (10)–(15)](paper/letter.tex#L61-L89) · [Counterexamples and scope](MODELS.md)

**Full thermal trace.** Choose the higher fixed order of the preliminary rotation in [(S46)](paper/sm_thermal.tex#L1-L7). For $`\beta\ge1`$ in fixed units, the two-sided partition-function comparison bounds the difference between the full and compressed free energies $`F`$ and $`F_P`$:

```math
0\le \frac{F_P-F}{|\Lambda|}\le \frac{C}{\beta}e^{-\beta(g-C\ell)}.
```

This full-trace estimate does not establish the corresponding fixed-number result or equality of local Gibbs states. [Proof of (S3)](paper/sm_thermal.tex)

## Formal scope and reproducibility

**Manuscript versus formalization.** The [principal M08 theorem](Lean/FromIncrements.lean#L17-L49) still assumes local algebra and lowering-operator data, a preliminary rotation and three quantitative filter-increment bounds. Only component lemmas of the multi-time and thermal arguments are formalized. The microscopic hypotheses have not been connected to every conclusion in Lean.

- **Manuscript:** [Letter source](paper/main.tex) · [Supplement](paper/supplement.tex) · [BibTeX](paper/references.bib) · [Revisions](HISTORY.md)
- **Formalization:** [Scope](VERIFICATION.md) · [Equation-to-declaration index](verification/correspondence.csv) · [Axiom audit](verification/declarations.csv) · [Kernel replay](verification/replay.log)
- **Replication:** [Analytic and matrix tests](MODELS.md) · [Data](data/) · [Protocol](REPRODUCE.md) · [Current file manifest](SHA256SUMS.txt)
- **Offline reading:** [Download the original preprint archive](https://github.com/concorde-blade/prometheus-low-energy-theory/releases/download/v0.1.0-preview.1/prometheus-low-energy-theory-v0.1.0-preview.1.zip), extract it and open `exhibit/index.html` in a browser. The archive is independent of revisions to this page.

The manuscript discloses the use of AI tools in mathematical derivations, writing and numerical checks. No claim of a general neutral gap, superconducting long-range order or priority is made.
