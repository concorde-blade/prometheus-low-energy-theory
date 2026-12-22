# 可解模型、反例与有限维检验 / Solvable models and finite-dimensional checks

[研究稿](paper/main.pdf) · [补充材料 S6](paper/sm_examples.tex) · [参数图版](exhibit/index.html) · [复现方法](REPRODUCE.md)

下列模型均以 $`g=1`$ 为能量单位。图 1 取 $`\ell=0.08`$，不预设该值小于一般存在性定理中的 $`\ell_0`$。图中曲线由解析式给出，有限矩阵计算用于检验具体恒等式。  
All energies are in units of $`g=1`$. The plotted value $`\ell=0.08`$ is not assumed to satisfy the general smallness condition. The curves are analytic; matrix calculations test specific identities.

## A. 周期交换链的局域谱测度 / Local spectral measure

每个格点含自旋与二能级辅助自由度。$`Q=|1\rangle\langle1|`$，$`X_f,Z_f`$ 为辅助自由度的 Pauli 算符，$`\mathsf S`$ 交换整个四维格点。对 $`N\ge3`$ 的周期链，(S43)–(S44) 给出

$$
H=\sum_i(Q_i+\ell X_{f,i})+\frac{\ell}{2}\sum_i(1-\mathsf S_{i,i+1}),\quad
r=\sqrt{1+4\ell^2},\qquad \omega_j=\ell[1-\cos(2\pi j/N)].
$$

取极化基态和探针 $`X_{\rm spin}Z_f`$。记 $`\mu_P=N^{-1}\sum_j\delta_{\omega_j}`$，则 $`\mu=r^{-2}\mu_P+(1-r^{-2})\mathsf T_r\mu_P`$，其中 $`\mathsf T_r\delta_x=\delta_{x+r}`$。由于 $`r>2\ell`$，两部分支撑不交。总变差范数 $`\sup_{|f|\le1}|\int f\,d(\mu-\mu_P)|=2(1-r^{-2})`$；按事件取上确界的概率距离为其一半。最低正激发能不超过 $`\omega_1`$，因而在固定正耦合下不存在与体积无关的多体谱隙下界。

For the polarized ground state and the local spin flip multiplied by $`Z_f`$, the spectral measure consists of a spin-wave branch and a translated copy. The exchange acts on the entire four-state site. The shifted weight is $`1-r^{-2}`$; the full variation norm is twice that value. The nonzero spin-wave energy $`\omega_1`$ supplies a size-dependent upper bound on the first positive energy, not an equality assumption.

[解析谱线，N = 12](data/figure_lines.csv) · [有限矩阵对角化，N = 3, 4](data/checks.json) · [代码](tools/examples.py)

## B. 周期操作下的相干累积 / Coherent accumulation

对单格点 $`Q+\ell X_f`$ 的基态重复施加 $`Z_f`$ 脉冲及持续时间 $`\pi/r`$ 的自由演化。第 $`n`$ 次循环后测得正激发能的概率为

$$
p_n=\sin^2\!\big(n\arctan(2\ell)\big).
$$

当 $`n\ell\to0`$ 时 $`p_n\sim4n^2\ell^2`$，当 $`n`$ 取最接近 $`\pi/[2\arctan(2\ell)]`$ 的整数时，$`\ell\to0`$ 可使 $`p_n\to1`$。一维压缩体系的激发概率为零。概率作为矩阵元表示涉及 $`2n`$ 个脉冲因子。  
Equation (S45) establishes quadratic accumulation in the small-$`n\ell`$ regime and order-one transfer on the scale $`n\sim\ell^{-1}`$. The reduced excitation probability vanishes. The probability written as a matrix element contains $`2n`$ pulse factors.

[解析值](data/figure_cycles.csv) · [直接矩阵幂与解析式比较](data/pulse.csv)

## C. 有限阶截断的相位误差 / Phase error of perturbative truncation

设 $`H=|2\rangle\langle2|+\ell(|0\rangle\langle2|+|2\rangle\langle0|)`$，$`P`$ 投影至前两个基矢张成的子空间。探针为 $`|0\rangle\langle1|+|1\rangle\langle0|`$。精确谱线权重为 $`w=(1+1/r)/2`$，频率为 $`\Delta=(r-1)/2`$。完整压缩采用未修饰探针时的误差恒为 $`1-w`$。二阶截断的误差为

$$
|1-we^{\mathrm i(\ell^2-\Delta)t}|,\qquad t_*=\frac{\pi(r+1)^2}{4\ell^4}.
$$

在 $`t=t_*`$ 时误差为 $`1+w`$。因此谱线频率误差即便为 $`O(\ell^4)`$，也不足以推出对时间一致的小误差。  
At $`t=t_*`$ the second-order approximation incurs an absolute autocorrelation error $`1+w`$, whereas the error for the full compression is $`1-w`$. A small frequency error does not imply a uniform-in-time approximation.

[截断误差和特征时间](data/limits.csv) · [图 1 源码](tools/overview.py)

## D. 假设不可直接弱化的情形 / Counterexamples to weakened hypotheses

| 条件 / Condition | 最小构造与结论 / Construction and consequence |
|---|---|
| 单侧不变性 / One-sided invariance | 单格点取 $`O=\lvert0\rangle\langle1\rvert`$。虽有 $`OP=POP=0`$，但 $`PO=O`$。基态期望为 $`-\ell/r`$，裸压缩为零。The error is first order, not quadratic. |
| 一阶规范 / First-order gauge | 三能级 $`H=\operatorname{diag}(0,\ell,1)`$，取 $`U'=\operatorname{diag}(1,e^{\mathrm i\ell},1)`$。该酉算符保持谱数据，但对保留空间内的非对角矩阵元引入 $`2\sin(\ell/2)`$ 的误差。Spectral equivalence does not fix the probe comparison. |
| 截断范数界 / Cutoff estimates | $`K'=\operatorname{diag}(0,1,2)`$，$`B=0\oplus\left(\begin{smallmatrix}1&1\\1&1\end{smallmatrix}\right)`$。对每个非负截止能量 $`s`$，截断范数不超过 $`s`$，而 $`B\le tK'`$ 的最小常数为 $`3/2`$。Cutoff control alone does not imply the relative bound with constant one. |
| 线性损失 / Linear loss | $`H=(g-\ell)Q`$。第二能级排除一般的 $`g-o(\ell)`$ 窗及 $`1-o(\ell)`$ 相对系数。The claimed first-order scale cannot be uniformly improved. |

前两项由[独立矩阵计算](tools/boundaries.py)复算，见[六组参数](data/boundaries.csv)。后两项见[能量估计末段](paper/sm_energy.tex)与[主定理后的讨论](paper/sm_setup.tex)。这些反例针对放宽后的命题，不反驳保留所列假设的稿件命题。

## E. 代数检验 / Algebraic diagnostics

[矩形算符检验](data/checks.json)使用固定种子 73143，检验 64 组非对易矩阵乘积及二阶缺陷的符号，并比较相干测量记录与显式分支概率。[费米重置检验](data/graded_reset.json)使用种子 1455、三个四维格点与固定测量结果；两个激发格点对应六个重置选择。该检验区分 Kraus 混合与相干求和，核对奇算符交换符号、谱复制及条件熵增量 $`\log 6`$。它不证明一般熵不等式。  
The rectangular-map and graded-reset tests are finite-dimensional diagnostics. In particular, the orthogonality check is conditional on one measurement outcome; no orthogonality of outputs for distinct outcomes is assumed.
