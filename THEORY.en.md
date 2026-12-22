# Hypotheses, statements and proof dependencies

[中文](THEORY.md) · [Manuscript](paper/main.pdf) · [Supplement](paper/supplement.pdf) · [Formalization scope](VERIFICATION.md)

This document describes the mathematical claims of the R2–M08 manuscript. It does not identify them with the conditional propositions verified in Lean.

## 1. Uniform finite-volume hypotheses

Consider finite graphs with $`|B_r(i)|\le C_0(1+r)^d`$ and site dimensions bounded by $`D_*`$. Let $`P_i`$ project onto the nonzero kernel of a positive on-site operator $`h_i`$, with $`Q_i=1-P_i`$ and $`gQ_i\le h_i\le g_*Q_i`$ for fixed $`0<g\le g_*`$. The self-adjoint interaction terms have bounded range and $`\sup_i\sum_{X\ni i}\|T_X\|\le J_*`$. In graded local algebras, Hamiltonian terms and generators are even.

Set $`H_0=\sum_i h_i`$, $`H=H_0+\lambda\sum_X T_X`$, $`K=H-E_0`$, $`E_0=\min\operatorname{spec}H`$, $`P=\prod_i P_i`$ and $`\ell=|\lambda|`$. Constants can depend on the preceding uniform bounds and fixed construction parameters, but not on volume, multiplicities or positive many-body level spacings. Uniformity in finite volume is not an existence theorem for infinite-volume dynamics.

## 2. Common rotation and spectral inclusion

[Equations (S1)–(S3)](paper/sm_setup.tex#L1-L21) assert the existence of $`A,C,\ell_0>0`$ such that, for $`0\le\ell<\ell_0`$, each finite system admits one quasi-local unitary $`\mathcal U`$, independent of the state and temperature. For $`a=g-A\ell>0`$,

$$
(1-P)\mathcal U\,\mathbf1_{[0,a)}(K)=0,\qquad
\langle\psi,K\psi\rangle\ge(1-C\ell)\langle\mathcal U\psi,H_0\mathcal U\psi\rangle \quad(\psi\in\mathcal H).
$$

Quasi-locality refers to the integrated interaction norm (S4) with stretched-exponential weight. The manuscript also requires covariance under common on-site symmetries of the individual terms. Not all these properties have been constructed from the microscopic data in M08.

Let $`\iota:P\mathcal H\hookrightarrow\mathcal H`$ be the inclusion and $`K_P=\iota^*\mathcal U K\mathcal U^*\iota`$. For Borel $`I\subset[0,a)`$, the rotated spectral projection equals $`\iota\,\mathbf1_I(K_P)\iota^*`$. Indeed, the included spectral subspace reduces the compression; every vector in its orthogonal complement within the retained space has Rayleigh quotient at least $`a`$. Neither invariance of the entire retained space nor equality at the threshold follows. In Lean the complement is assigned the value $`a`$, not zero, to avoid artificial zero eigenvalues.

## 3. Analytic dependencies

1. [Finite-order preliminary rotation, (S18)–(S19)](paper/sm_filters.tex#L2-L15): $`VHV^*=H_0+D+E`$, $`[D_X,P_X]=0`$, with respective local strengths $`O(\ell)`$ and $`O(\ell^{k+1})`$. The exact dynamics retains $`E`$.
2. [Two filter widths, (S20)–(S28)](paper/sm_filters.tex#L16): the narrow filter annihilates the prescribed low-energy subspace on the right. Left inversion preserves this property, though not necessarily the transfer band. A second, fixed-width filter restores strictly negative transfers.
3. [Weighted constraint transport, (S7)–(S17)](paper/sm_transport.tex): the column metric is $`M_i=h_i+gP_i`$. The cluster projection is weighted by on-site excitation energies, not by uniform site counts. Transport and finite-stage remainder estimates enter the common rotation.
4. [All-state comparison, (S29)–(S33)](paper/sm_energy.tex): finite overlap controls interference between energy intervals. A weighted detector and a generalized Rayleigh quotient supply the relative bound. Cutoff norm estimates alone do not suffice; see [counterexamples](MODELS.md).

## 4. Multi-time comparison

In [(S34)–(S42)](paper/sm_response.tex), take $`0\le b<a`$, $`m=a-b`$, $`E_b=\mathbf1_{[0,b]}(K)`$ and $`W=\mathcal U^*\iota`$. Pair factors in the same order in products $`X,Y`$: spectral operations $`f(K),f(K_P)`$ for a common contraction-valued Borel function, or local contractions $`O,\iota^* O\iota`$ of bounded support satisfying $`[P,O]=0`$ and even parity for fermions. A finite auxiliary register is allowed. For $`n`$ local factors and interaction strength $`J`$ of $`K_P`$ modulo scalars, the manuscript gives

$$
\|E_b(X-WYW^*)E_b\|\le\min\{2,Cn^2(\ell+J/m)^2\}.
$$

For fixed positive $`m`$, $`J=O(\ell)`$ yields an error of order $`n^2\ell^2`$, uniform in waiting times but not vanishing uniformly over unbounded operation counts. This uses the specified first-order gauge $`\iota^*J_1\iota=0`$. It is not a full-space propagator norm estimate and does not hold for every spectral embedding.

## 5. Full thermal trace

Set $`H_P=K_P+E_0`$, $`Z=\operatorname{Tr}e^{-\beta H}`$, $`Z_P=\operatorname{Tr}_{P\mathcal H}e^{-\beta H_P}`$ and $`w_i=(\operatorname{rank} P_i)^{-1}\operatorname{Tr}_{Q_i}e^{-\beta h_i}`$. With the higher preliminary order specified in [(S46)](paper/sm_thermal.tex#L1-L7), for $`\beta\ge1`$ in fixed units, (S3) states

$$
\prod_i (1+w_i e^{-C\beta\ell})\le Z/Z_P\le\prod_i (1+w_i e^{C\beta\ell}).
$$

Thus the excess compressed free-energy density is between zero and $`C\beta^{-1}e^{-\beta(g-C\ell)}`$. This comparison concerns full traces, not fixed-number traces or equality of local Gibbs states. The argument is independent of the sharp generalized quotient bound.
