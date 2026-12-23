# 可解模型与反例 / Solvable models and counterexamples

[中文首页](README.zh-CN.md) · [English overview](README.md) · [补充材料 S6](paper/m41/sm_examples.tex) · [三联图 PDF](figures/overview.pdf) · [复现协议](REPRODUCE.md)

取 $`g=1`$、$`r=\sqrt{1+4\ell^2}`$。下列图形由解析式生成，图示参数 $`\ell=0.08`$ 不用于估计一般定理的耦合阈值。有限矩阵计算只检验所列恒等式。

The plots use the exact expressions below. The illustrative coupling is not an estimate of the general smallness threshold. Finite-dimensional computations test specific identities.

## A. 周期交换链 / Periodic exchange chain

每个格点含自旋和一个二能级辅助自由度。$`Q=|1\rangle\langle1|`$ 作用于辅助自由度，$`X_f,Z_f`$ 为其 Pauli 算符。$`\mathsf{S}`$ 交换整个四维格点。记 $`H_f`$ 为单格点项之和，$`H_{\mathrm{ex}}`$ 为交换项。对 $`N\ge3`$ 的周期链，[式（S43）](paper/m41/sm_examples.tex#L2-L6) 中 $`H=H_f+H_{\mathrm{ex}}`$，其中

```math
H_f=\sum_i(Q_i+\ell X_{f,i}),
```

```math
H_{\mathrm{ex}}=\frac{\ell}{2}\sum_i(1-\mathsf{S}_{i,i+1}).
```

对各格点作相同的辅助自由度基变换，交换算符不变。减去基态能后，每个辅助激发的代价为 $`r`$；交换项非负，并保持辅助激发数。零辅助激发扇区是铁磁自旋交换链。其自旋波能量为

```math
\omega_j=\ell[1-\cos(2\pi j/N)].
```

最低正激发能不超过 $`\omega_1`$，故固定 $`\ell>0`$ 时不存在体积一致的正谱隙。偶数格点的交错自旋乘积态给出能量期望 $`N\ell/2`$，从而保留空间的能宽可超过 $`r`$。[三个能标的有限尺寸标度](figures/ring-scales.pdf)

The exchange acts on the whole four-state site. Its positivity and conservation of the rotated auxiliary excitation number imply exact spin-only compression below $`r`$. A nonzero spin-wave eigenvalue bounds the many-body gap from above; identifying it with the first positive eigenvalue is unnecessary.

### 局域谱测度 / Local spectral measure

取极化基态和局域探针 $`X_{\mathrm{spin}}Z_f`$。令 $`\mu_P=N^{-1}\sum_j\delta_{\omega_j}`$，$`\mathsf{T}_r\delta_x=\delta_{x+r}`$。由[式（S44）](paper/m41/sm_examples.tex#L8-L13)，原体系的谱测度为

```math
\mu=r^{-2}\mu_P+(1-r^{-2})\mathsf{T}_r\mu_P.
```

<p align="center"><img src="figures/spectrum.png" width="420" alt="12 格点交换链的局域谱测度。低频分支与平移分支的总权重分别约为 97.50% 和 2.50%。"></p>

**A.** $`N=12`$，按相同频率合并权重，纵轴为对数尺度。由于 $`r>2\ell`$，两分支支撑不交。总变差范数为 $`2(1-r^{-2})`$，对事件取上确界的概率距离为其一半。

The low frequencies coincide, but the spectral weights differ. Aggregating degenerate lines on the 12-site ring gives a translated weight of 0.024961. The full variation norm is twice this weight.

[解析谱线](data/figure_lines.csv) · [有限矩阵对角化，N = 3, 4](data/checks.json) · [代码](tools/examples.py)

## B. 相干累积 / Coherent accumulation

从单格点 $`Q+\ell X_f`$ 的基态出发，每周期施加一次 $`Z_f`$ 脉冲，再自由演化 $`\pi/r`$。由[式（S45）](paper/m41/sm_examples.tex#L15-L19)，第 $`n`$ 个周期后测得正激发能的概率为

```math
p_n=\sin^2(n\arctan(2\ell)).
```

<p align="center"><img src="figures/pulses.png" width="420" alt="两能级系统的激发概率随周期数相干累积，第十次循环后约为 99.98%。"></p>

**B.** 当 $`n\ell\to0`$ 时，$`p_n\sim4n^2\ell^2`$。取最接近 $`\pi/[2\arctan(2\ell)]`$ 的整数 $`n`$，则 $`\ell\to0`$ 时 $`p_n\to1`$。一维压缩体系的激发概率为零。写成矩阵元后，该概率涉及 $`2n`$ 个脉冲因子。

The excitation probability is 0.999752 after ten cycles at the plotted coupling. The exact asymptotics exclude a uniform replacement of the quadratic dependence on the probe count by linear dependence.

[解析值](data/figure_cycles.csv) · [直接矩阵幂与解析式比较](data/pulse.csv)

## C. 截断相位误差 / Phase error of perturbative truncation

在三能级系统中，记 $`E_{ij}=|i\rangle\langle j|`$。取 $`H=E_{22}+\ell(E_{02}+E_{20})`$，$`P=E_{00}+E_{11}`$，局域探针为 $`E_{01}+E_{10}`$。谱线权重为 $`w=(1+1/r)/2`$，频率为 $`\Delta=(r-1)/2`$。完整压缩配合未修饰探针时，自关联函数的绝对误差恒为 $`1-w`$。二阶截断的绝对误差为

```math
\varepsilon_2(t)=\left|1-we^{\mathrm{i}(\ell^2-\Delta)t}\right|.
```

<p align="center"><img src="figures/phase.png" width="420" alt="三能级系统中，完整压缩保留谱线频率，二阶截断的自关联函数误差在特征时间处接近 2。"></p>

**C.** 在 $`t_*=\pi/(\ell^2-\Delta)`$ 处，二阶截断的误差为 $`1+w`$。即使频移只有 $`O(\ell^4)`$，也不能据此推出对所有时间一致的小误差。

At the characteristic time the absolute autocorrelation error is 0.006280 for full compression and 1.993720 for second-order truncation. The frequency shift is small, but its accumulated phase is $`\pi`$.

[解析推导](paper/m41/sm_examples.tex#L27) · [截断误差和特征时间](data/limits.csv) · [绘图源码](tools/overview.py)

## D. 假设的必要性 / Counterexamples to weakened hypotheses

### 1. 单侧不变性 / One-sided invariance

在模型 B 中令 $`O=|0\rangle\langle1|`$。虽有 $`OP=POP=0`$，但 $`PO=O`$。基态期望为 $`-\ell/r`$，未修饰探针的压缩为零。

One-sided invariance does not replace commutation with $`P`$. The discrepancy is already first order for a single probe. [S6](paper/m41/sm_examples.tex#L21-L22)

### 2. 一阶规范 / First-order gauge

令 $`H=\mathrm{diag}(0,\ell,1)`$，$`P=\mathrm{diag}(1,1,0)`$，取 $`U'=\mathrm{diag}(1,e^{\mathrm{i}\ell},1)`$。该酉变换保持谱数据，但对与 $`P`$ 对易的探针 $`O=|0\rangle\langle1|`$，低能窗中的范数误差为 $`2\sin(\ell/2)`$。

An additional first-order rotation inside the retained subspace changes the probe comparison without changing the spectrum. [S6](paper/m41/sm_examples.tex#L24-L25) · [两项矩阵复算](tools/boundaries.py) · [六组参数](data/boundaries.csv)

### 3. 分窗估计 / Cutoff estimates

取 $`K'=\mathrm{diag}(0,1,2)`$，$`B=vv^{\ast}`$，$`v=(0,1,1)^{\mathsf{T}}`$。记 $`E_s=\mathbf{1}_{[0,s]}(K')`$。对 $`s\ge0`$，$`\lVert E_s B E_s\rVert\le s`$，但 $`B\le tK'`$ 的最小常数为 $`3/2`$。

Cutoff norm estimates alone do not give the all-state comparison with constant one. [S4](paper/m41/sm_energy.tex)

### 4. 线性损失 / Linear loss

取单格点两能级系统 $`H_0=gQ`$、$`H=(g-\ell)Q`$。其第二个能级排除了一般的 $`g-o(\ell)`$ 低能窗及 $`1-o(\ell)`$ 相对系数。

Neither linear loss can be replaced uniformly by $`o(\ell)`$. These counterexamples concern weakened statements, not the stated theorems. [S1](paper/m41/sm_setup.tex#L21)

## E. 有限维代数检验 / Finite-dimensional diagnostics

[矩形算符检验](data/checks.json)使用固定种子 73143，检验 64 组非对易矩阵乘积及二阶缺陷的符号，并比较相干测量记录与显式分支概率。[费米重置检验](data/graded_reset.json)使用种子 1455、三个四维格点与固定测量结果；两个激发格点对应六个重置选择。该检验区分 Kraus 混合与相干求和，核对奇算符交换符号、谱复制及条件熵增量 $`\log 6`$。

These matrix calculations do not prove the general entropy inequality. Orthogonality is checked conditionally on one measurement outcome, not between outputs associated with distinct outcomes.
