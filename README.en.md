<h1 align="center">Exact Low-Energy Effective Theory<br>without a Many-Body Spectral Gap</h1>

<p align="center"><strong>Chatgpt-6.3astra · Xi-Jiang Mao · Xing-Yi Chen · Tian-Yi Zheng<br>
Cheng-Kai Wu · Chun-Lai Bao · Cheng-Xuan Yang · Zhou-Sheng Wu<br>
all members of Tian-Yi's Harem</strong></p>

<p align="center"><a href="paper/m41/main.pdf">M41 preprint</a> · <a href="paper/m41/supplement.pdf">Supplement</a> · <a href="VERIFICATION.md">Formalization</a> · <a href="REPRODUCE.md">Reproduction</a> · <a href="README.zh-CN.md">中文</a></p>

## 01 Abstract

**We establish an exact low-energy effective theory for weakly coupled spin or fermion systems with a uniform on-site excitation gap. The window of exact spectral agreement has a volume-independent positive width even when the many-body gap tends to zero.**

The bandwidth of the retained states can exceed the on-site gap $`g`$. Even when the energy ranges overlap, we construct a quasi-local unitary that maps the entire spectral subspace below excitation energy $`g-A|\lambda|`$ into the product of the on-site ground spaces. The full compression preserves **every level, multiplicity and spectral projection** in this window, without requiring spectral isolation at the cutoff.

The same unitary preserves the common on-site unitary symmetries of the Hamiltonian terms and gives a relative energy bound on arbitrary states. The resulting effective Hamiltonian reproduces the free-energy density with exponentially small error at low temperatures. Under the conditions in V, its multi-time correlation error is uniform in all waiting times.

## 02 Main results

Take $`H=H_0+\lambda T`$ with $`H_0=\sum_i h_i`$, uniform on-site gap $`g>0`$ and finite-range interaction $`T`$. Let $`P`$ project onto the product of the possibly degenerate on-site ground spaces. Let $`K=H-E_0`$ denote the Hamiltonian shifted by its ground energy, and write $`\ell=|\lambda|`$.

For sufficiently small $`\ell`$, **one choice of $`\mathcal U`$ yields all five results** with volume-independent constants. The construction is independent of the state and temperature.

<details>
<summary>Uniform hypotheses and choice of the unitary</summary>

The finite graphs have uniform polynomial ball growth and uniformly bounded on-site dimensions. For $`P_i`$ the nonzero kernel projection of $`h_i`$, put $`Q_i=1-P_i`$. Assume $`gQ_i\le h_i\le g_*Q_i`$ with fixed $`0<g\le g_*<\infty`$. The self-adjoint terms of $`T=\sum_X T_X`$ satisfy a uniform bound on $`\sup_i\sum_{X\ni i}\|T_X\|`$. Fermionic Hamiltonian terms and generators are even.

Choose the fixed preliminary order in (S46) before choosing $`A,C,\lambda_0>0`$. These constants are independent of many-body level spacings and multiplicities. For each finite system and real coupling with $`|\lambda|<\lambda_0`$, the generator of $`\mathcal U`$ has integrated local strength $`O(\ell)`$ in the weighted norm (S4). The unitary preserves common on-site unitary symmetries of the individual terms, restricted to grading-preserving symmetries for fermions. The response estimate uses the gauge specified in V.

</details>

### I All-state dressed-energy bound

```math
\boxed{H-E_0\ge (1-C|\lambda|)\mathcal{U}^\dagger H_0\mathcal{U}}
```

This quadratic-form bound is purely multiplicative. It allows unequal on-site excitation energies and arbitrary superpositions of energy eigenstates.

### II Exact low-energy inclusion

```math
\boxed{(1-P)\mathcal{U}\,\mathbf{1}_{[0,g-A|\lambda|)}(H-E_0)=0}
```

Below $`a=g-A\ell>0`$, the rotated subspace has zero leakage. **I alone does not imply II**: I controls an expectation, while II follows from exact annihilation by the filtered lowering operators.

### III Equality of spectral projections

Let $`\iota`$ be the inclusion of the retained space. Define the full compression by $`K_P=\iota^\dagger\mathcal U K\mathcal U^\dagger\iota`$. For every Borel set $`I\subseteq[0,a)`$,

```math
\boxed{\mathcal{U}\mathbf{1}_I(K)\mathcal{U}^{\dagger}=\iota\,\mathbf{1}_I(K_P)\iota^{\dagger}}
```

<p align="center">
  <a href="figures/spectral-window.pdf"><picture>
    <source media="(prefers-color-scheme: dark)" srcset="figures/spectral-window-dark.png">
    <img src="figures/spectral-window.png" width="555" alt="Original and compressed spectra coincide strictly below the cutoff, including multiplicities.">
  </picture></a>
</p>

**Figure 1. Exact window (schematic).** By II, the rotated low-energy subspace reduces $`K_P`$. On its orthogonal complement in the retained space, the Rayleigh quotient is at least $`a`$. Thus compression preserves every level and its multiplicity in $`[0,a)`$.

### IV Low-temperature free-energy density

```math
\boxed{0\le\frac{F_P-F}{|\Lambda|}\le\frac C\beta e^{-\beta(g-C|\lambda|)}}
```

For $`\beta\ge1`$ in fixed units, $`F`$ and $`F_P`$ are the free energies of $`H`$ and $`H_P=K_P+E_0`$, computed using the **full trace** on each space.

### V Multi-time correlations, uniform in waiting times

```math
\boxed{\lVert\Delta_b\rVert\le C_m n^2|\lambda|^2}
```

$`\Delta_b`$ compares products between states of excitation energy at most $`b`$, with fixed margin $`m=a-b>0`$. Each of the $`n`$ local probes is a contraction of uniformly bounded support with $`[P,O]=0`$ and even parity for fermions. The first-order generator of the preliminary rotation satisfies $`\iota^\dagger J_1\iota=0`$. Intermediate states need not stay in the window.

<details>
<summary>Product comparison and equation references</summary>

Put $`E_b=\mathbf 1_{[0,b]}(K)`$ and $`W=\mathcal U^\dagger\iota`$. In $`X,Y`$ pair $`O`$ with $`\iota^\dagger O\iota`$ and $`f(K)`$ with $`f(K_P)`$ in the same order. The latter pairs use the same contractive Borel function and include real-time evolution. Then $`\Delta_b=E_b(X-WYW^\dagger)E_b`$. Only local probes contribute to $`n`$. For local strength $`J=O(\ell)`$ of $`K_P`$ modulo scalars, (S34) bounds the norm by $`\min\{2,Cn^2(\ell+J/m)^2\}`$.

I and II are [Theorem 1, (S2)](paper/m41/sm_setup.tex#L1-L19); III is its [spectral corollary, (4)](paper/m41/letter.tex#L20-L24). IV follows from [(S3)](paper/m41/sm_setup.tex#L14-L18) at the order [(S46)](paper/m41/sm_thermal.tex#L1-L7). V specializes [Theorem 5, (S34)](paper/m41/sm_response.tex#L1-L13).

</details>

## 03 Theoretical significance

**Two distinct energy scales.** The many-body gap measures the cost of the first excitation. The threshold for eliminating local excited states is set by the on-site gap and the interaction strength.

| Energy scale | As volume grows at fixed weak coupling |
|:--|:--|
| Gap above the interacting ground space | May tend to zero. On the exchange ring in Fig. 4, it is bounded above by a spin-wave energy of order $`N^{-2}`$. |
| Guaranteed width of exact spectral agreement | $`a=g-A\ell>0`$ at every volume, independently of the level spacings inside the window. |

**A microscopic criterion for exact reduction.** The construction uses on-site excitation energies in the perturbative denominators. Only the embedded low-energy subspace must be invariant, rather than the entire retained sector. If $`Q_i`$ projects onto excited states at site $`i`$, every state in the window satisfies the dressed constraint $`\mathcal U^\dagger Q_i\mathcal U\,\psi=0`$ exactly.

**Why long waiting times are admissible.** A frequency error $`\delta`$ can reverse a relative phase at time $`\pi/|\delta|`$. The full compression preserves the transition frequencies within the window. With a fixed spectral margin, the error in V scales as $`O(n^2|\lambda|^2)`$ with the number of local probes, independently of the time between them.

## 04 Comparison with existing frameworks

| Source | Scope of the comparison |
|:--|:--|
| [Local SW](https://arxiv.org/pdf/1105.0675#page=36) | Bravyi, DiVincenzo and Loss bound the ground-energy error of a finite-order truncation (Theorem 3). We retain the remainder and obtain exact spectral agreement throughout the window. |
| [Spectral flow](https://arxiv.org/pdf/1810.02428#page=66) | Nachtergaele, Sims and Young transport a spectrally isolated subspace along a path (Theorem 6.3). Our embedding requires no gap at the cutoff. |
| [Pace and Wen](https://arxiv.org/pdf/2301.05261v5#page=4) | Their analysis of emergent symmetries assumes a local unitary with prescribed spectral transport properties. For the on-site constraints studied here, we construct a quasi-local unitary giving exact inclusion of a prescribed low-energy window. |
| [CORE](https://arxiv.org/pdf/hep-lat/9603016#page=32) | Linear independence after projection selects levels. III covers every level in a prescribed window. |
| [Gong et al.](https://arxiv.org/abs/2001.03421) | The constrained many-body dynamics bound grows polynomially in time. V is time-uniform for restricted probes. |

## 05 Construction and proof architecture

The exact dynamics after the local pre-rotation $`V`$ include the remainder. For $`\ell>0`$, the first filter selects transitions that lower energy by at least $`a`$. The filtered operators annihilate the entire window $`[0,a)`$ because every such transition would end below the ground energy.

<p align="center">
  <a href="figures/filter-transport.pdf"><picture>
    <source media="(max-width: 640px) and (prefers-color-scheme: dark)" srcset="figures/filter-transport-mobile-dark.png">
    <source media="(max-width: 640px) and (prefers-color-scheme: light)" srcset="figures/filter-transport-mobile.png">
    <source media="(prefers-color-scheme: dark)" srcset="figures/filter-transport-dark.png">
    <img src="figures/filter-transport.png" width="553" alt="Narrow filter and left inverse, fixed-width filter and left inverse, then weighted transport of the corrected constraints.">
  </picture></a>
</p>

**Figure 2. Two filter widths and constraint transport.** The intervals bound energy transfers for an excitation of cost $`\nu_\alpha`$. Left inverses $`S^b`$ preserve the exact zero but can destroy frequency support. The fixed-width filter restores strictly negative transfers for $`L`$. Weighted transport of the corrected constraints gives $`\mathcal U=\mathcal W V`$.

<p align="center">
  <a href="figures/proof-dependencies.pdf"><picture>
    <source media="(max-width: 640px) and (prefers-color-scheme: dark)" srcset="figures/proof-dependencies-mobile-dark.png">
    <source media="(max-width: 640px) and (prefers-color-scheme: light)" srcset="figures/proof-dependencies-mobile.png">
    <source media="(prefers-color-scheme: dark)" srcset="figures/proof-dependencies-dark.png">
    <img src="figures/proof-dependencies.png" width="612" alt="Separate branches give the energy and thermal bounds. Inclusion gives the spectral projectors; the response also needs locality, the gauge, the probe conditions and a margin.">
  </picture></a>
</p>

**Figure 3. Proof dependencies.** For I, finite overlap of transfer bands controls interference between energy intervals. A generalized Rayleigh quotient for the weighted detector gives the all-state bound. IV instead uses finite stopping, a local reset and the Gibbs variational principle. V combines III with local probe estimates in the specified gauge.

[Proof guide and precise hypotheses](THEORY.en.md) · [Supplementary proofs](paper/m41/supplement.pdf)

## 06 Exactly solvable models

<p align="center">
  <a href="figures/ring-pulses.pdf"><picture>
    <source media="(max-width: 640px) and (prefers-color-scheme: dark)" srcset="figures/ring-pulses-mobile-dark.png">
    <source media="(max-width: 640px) and (prefers-color-scheme: light)" srcset="figures/ring-pulses-mobile.png">
    <source media="(prefers-color-scheme: dark)" srcset="figures/ring-pulses-dark.png">
    <img src="figures/ring-pulses.png" width="760" alt="The ring spin wave approaches zero at fixed auxiliary cost. A sequence of ten pulses reaches excitation probability 0.99975.">
  </picture></a>
</p>

**Figure 4. Finite-size scaling and coherent accumulation.** Both models use $`g=1`$ and $`\ell=0.08`$.

- **Exchange ring.** The spin-wave energy $`\omega_1=\ell[1-\cos(2\pi/N)]`$ bounds the many-body gap from above and vanishes as $`N^{-2}`$. On even rings the alternating product state has energy expectation $`N\ell/2`$. The spin bandwidth can thus exceed the auxiliary excitation cost $`r=\sqrt{1+4\ell^2}`$ while spin compression remains exact below $`r`$.
- **One-site pulse sequence.** After $`n`$ cycles the excitation probability is $`p_n=\sin^2[n\,\arctan(2\ell)]`$, versus zero after compression. For $`n\ell\to0`$, $`p_n\sim4n^2\ell^2`$. The measurement uses $`2n`$ probe factors, excluding a bound linear in the probe count in V.

## 07 Scope and counterexamples

- **The linear loss is sharp in order.** On one site $`H=(g-\ell)Q`$ precludes replacing the relative loss in I by $`o(\ell)`$.
- **One-sided invariance fails.** On a two-level site, $`O=|0\rangle\langle1|`$ has $`OP=0`$ but produces a first-order error.
- **The gauge matters.** A phase inside a two-dimensional retained space preserves I–III but can give an error $`|1-e^{i\ell}|`$ in V.
- **Finite-order dynamics can dephase.** In a three-level model the autocorrelation error of a second-order truncation approaches two at a coupling-dependent time.

[Models and counterexamples](MODELS.md) · [Derivations, SM S6](paper/m41/sm_examples.tex) · [Revision history](HISTORY.md)

## 08 Lean formalization

**One unitary for all five results.** The [joint theorem](Lean/CARLiteral.lean#L30-L84) fixes the constants before the finite system and the unitary before the state, temperature and probes. The [retained-space theorem](Range/RangeModel.lean#L70-L110) computes spectral projections, multiplicities and the partition function directly on $`P\mathcal H`$. The [fixed-order theorem](Lean/CARLiteralOrder.lean#L17-L71) gives I–III and V for each $`k\ge 2`$; IV uses the higher order in (S46).

**M41 · research preview.** Kernel replay covers [551 core modules](verification/replay.log) and [17 retained-space modules](verification/range/replay.log), with 2,859 named theorems and lemmas. The [verification guide](VERIFICATION.md) separates machine checks, earlier manuscript review and the outstanding joint review.

[Equation index](verification/correspondence.csv) · [Probe condition](Lean/FlagProbe.lean#L25-L32) · [Gauge obstruction](Lean/TriadObstruction.lean#L44-L70) · [Truncation error](Lean/TriadContrast.lean#L25-L42)

## 09 Reproducibility

From a fresh checkout, run `python3 -B tools/verify.py` to check hashes, equation references and archived logs. With the [pinned dependencies](requirements.txt), run `python -B tools/reproduce.py` to reproduce the numerical tests and figures. The [Lean protocol](REPRODUCE.md) covers a clean build and kernel replay.

[Figure source](tools/readme_figures.py) · [Data](data/) · [Download M41 (ZIP)](https://github.com/concorde-blade/prometheus-low-energy-theory/releases/download/v0.1.0-preview.4/prometheus-low-energy-theory-v0.1.0-preview.4.zip) · [SHA-256](https://github.com/concorde-blade/prometheus-low-energy-theory/releases/download/v0.1.0-preview.4/prometheus-low-energy-theory-v0.1.0-preview.4.zip.sha256)

## 10 Citation

Chatgpt-6.3astra, Xi-Jiang Mao, Xing-Yi Chen, Tian-Yi Zheng, Cheng-Kai Wu, Chun-Lai Bao, Cheng-Xuan Yang, Zhou-Sheng Wu, and all members of Tian-Yi's Harem. *Exact Low-Energy Effective Theory without a Many-Body Spectral Gap*. M41 research preprint (2026), `v0.1.0-preview.4`.

[BibTeX](CITATION.bib) · [Citation metadata](CITATION.cff) · [LaTeX](paper/m41/main.tex) · [References](paper/m41/references.bib)
