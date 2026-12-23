# Hypotheses, statements and proof dependencies

[Overview](README.md) · [中文](THEORY.md) · [Manuscript](paper/m41/main.pdf) · [Supplement](paper/m41/supplement.pdf) · [Formalization scope](VERIFICATION.md)

This document describes the mathematical claims of the R2–M41 manuscript. For the corresponding M41 statements and their exact hypotheses, see the [Lean verification guide](VERIFICATION.md).

## 1. Uniform finite-volume hypotheses

Consider finite graphs with $`|B_r(i)|\le C_0(1+r)^d`$ for $`d\ge1`$, with site dimensions bounded by $`D_*`$. Let $`P_i`$ project onto the nonzero kernel of a positive on-site operator $`h_i`$, with $`Q_i=1-P_i`$ and $`gQ_i\le h_i\le g_*Q_i`$ for fixed $`0<g\le g_*<\infty`$. The self-adjoint interaction terms have bounded range and $`\sup_i\sum_{X\ni i}\|T_X\|\le J_*`$. In graded local algebras, Hamiltonian terms and generators are even.

For real $`\lambda`$, set $`H_0=\sum_i h_i`$, $`H=H_0+\lambda\sum_X T_X`$, $`K=H-E_0`$, $`E_0=\min\mathrm{spec}\,H`$, $`P=\prod_i P_i`$ and $`\ell=|\lambda|`$. Constants can depend on the preceding uniform bounds and fixed construction parameters, but not on volume, multiplicities or positive many-body level spacings. Uniformity in finite volume is not an existence theorem for infinite-volume dynamics.

## 2. Theorem 1: dressed-energy bound and spectral inclusion

[Equations (S1)–(S3)](paper/m41/sm_setup.tex#L1-L21) assert the existence of $`A,C,\ell_0>0`$ such that, for $`0\le\ell<\ell_0`$, each finite system admits one quasi-local unitary $`\mathcal{U}`$, independent of the state and temperature. For $`a=g-A\ell>0`$,

```math
(1-P)\mathcal{U}\,\mathbf{1}_{[0,a)}(K)=0.
```

```math
K\ge (1-C\ell)\mathcal{U}^{\ast}H_0\mathcal{U}.
```

The second statement is a quadratic-form inequality for arbitrary vectors, including superpositions of different energies. It does not imply the first. Quasi-locality means an integrated generator norm of order $`O(\ell)`$ with the stretched-exponential weight in [(S4)](paper/m41/sm_setup.tex#L23-L28). The manuscript also requires covariance under common on-site symmetries of the individual terms (grading-preserving in the fermionic case). The [M41 construction](Lean/IntegratedNet.lean#L34-L44) uses component-supported generators with a summable cost.

Let $`\iota:P\mathcal{H}\hookrightarrow\mathcal{H}`$ be the inclusion and $`K_P=\iota^{\ast}\mathcal{U} K\mathcal{U}^{\ast}\iota`$. For any Borel set $`I\subseteq[0,a)`$, [Eq. (4)](paper/m41/letter.tex#L20-L24) gives

```math
\mathcal{U}\,\mathbf{1}_I(K)\mathcal{U}^{\ast}=\iota\,\mathbf{1}_I(K_P)\iota^{\ast}.
```

The included spectral subspace reduces the compression; every vector in its orthogonal complement within the retained space has Rayleigh quotient at least $`a`$. The same argument applies within each preserved symmetry sector. Neither invariance of the entire retained space nor equality at the threshold follows. The [projector identity](Lean/CARUniform.lean#L54) sandwiches the compressed projector between two copies of $`P`$. The [functional calculus](Lean/FullWindows.lean#L14-L22) also admits an extension by the threshold on the complement.

## 3. Analytic dependencies

1. [Finite-order preliminary rotation, (S18)–(S19)](paper/m41/sm_filters.tex#L2-L32): $`VHV^{\ast}=H_0+D+E`$, $`[D_X,P_X]=0`$, with respective local strengths $`O(\ell)`$ and $`O(\ell^{k+1})`$. The exact dynamics retains $`E`$.
2. [Two filter widths, (S20)–(S28)](paper/m41/sm_filters.tex#L34): the narrow filter annihilates the prescribed low-energy subspace on the right. Left inversion preserves this property, though not necessarily the transfer band. A second, fixed-width filter restores strictly negative transfers.
3. [Weighted constraint transport, (S7)–(S17)](paper/m41/sm_transport.tex): the column metric is $`M_i=h_i+gP_i`$. The cluster projection is weighted by on-site excitation energies, not by uniform site counts. Transport and finite-stage remainder estimates enter the common rotation.
4. [All-state comparison, (S29)–(S33)](paper/m41/sm_energy.tex): finite overlap controls interference between energy intervals. A weighted detector and a generalized Rayleigh quotient supply the relative bound. Cutoff norm estimates alone do not suffice; see [counterexamples](MODELS.md).

## 4. Theorem 5: multi-time comparison

In [(S34)–(S42)](paper/m41/sm_response.tex), take $`0\le b<a`$, $`m=a-b`$, $`E_b=\mathbf{1}_{[0,b]}(K)`$ and $`W=\mathcal{U}^{\ast}\iota`$. Pair factors in the same order in products $`X,Y`$: spectral operations $`f(K),f(K_P)`$ for a common contraction-valued Borel function, or local contractions $`O,\iota^{\ast} O\iota`$ of bounded support satisfying $`[P,O]=0`$ and even parity for fermions. A finite auxiliary register is allowed. For $`n`$ local factors and interaction strength $`J`$ of $`K_P`$ modulo scalars, set $`\varepsilon_m=\ell+J/m`$. Then

```math
\Delta_b=E_b(X-WYW^{\ast})E_b,
```

```math
\lVert\Delta_b\rVert\le\min\{2,Cn^2\varepsilon_m^2\}.
```

For fixed positive $`m`$, $`J=O(\ell)`$ yields an error of order $`n^2\ell^2`$, uniform in waiting times but not vanishing uniformly over unbounded operation counts. This uses the specified first-order gauge $`\iota^{\ast}J_1\iota=0`$. It is not a full-space propagator norm estimate and does not hold for every spectral embedding.

## 5. Thermal conclusion of Theorem 1: full traces

Let $`H_P=K_P+E_0`$, $`Z=\mathrm{Tr}\,e^{-\beta H}`$ and $`Z_P=\mathrm{Tr}_{P\mathcal{H}}\,e^{-\beta H_P}`$. Define the on-site excitation weights and the two products

```math
w_i=\frac{\mathrm{Tr}_{Q_i}\,e^{-\beta h_i}}{\mathrm{rank}\,P_i},
```

```math
D_{\pm}=\prod_i (1+w_i e^{\pm C\beta\ell}).
```

The trace in the numerator is over the range of $`Q_i`$ at site $`i`$. For $`\beta\ge1`$ in fixed units, with the higher preliminary order specified in [(S46)](paper/m41/sm_thermal.tex#L1-L7), [Eq. (S3)](paper/m41/sm_setup.tex#L14-L18) gives

```math
D_{-}\le\frac{Z}{Z_P}\le D_{+}.
```

Writing $`F=-\beta^{-1}\log Z`$ and $`F_P=-\beta^{-1}\log Z_P`$, one obtains

```math
0\le\frac{F_P-F}{|\Lambda|}\le\frac{C}{\beta}e^{-\beta(g-C\ell)}.
```

[The thermal argument](paper/m41/sm_thermal.tex) is independent of the sharp generalized quotient in the all-state estimate. The comparison concerns full traces, not fixed-number traces or equality of local Gibbs states.

## All-energy counting and the direction of the comparison

Let $`N_X(b)`$ denote the rank of the spectral projection of $`X`$ on $`(-\infty,b]`$. For every real $`b`$, the [retained-space theorem](Range/RangeModel.lean#L74-L90) gives $`N_K(b)\le N_{H_0}(b/(1-C\ell))`$, also in the specified common symmetry sectors. This scaled upper bound over the full spectrum is distinct from exact spectral agreement with the compressed Hamiltonian in the strict low-energy window.

[A one-site example](Range/RangeSharp.lean#L37-L46) shows why the rescaling is necessary. Separately, [SM S4](paper/m41/sm_energy.tex#L37-L45) uses splitting of the degenerate kernel to exclude a general reverse energy comparison and relates the result to the local annihilation hypothesis of Nachtergaele, Sims and Young.
