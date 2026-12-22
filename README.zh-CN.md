<h1 align="center">无多体谱隙假设下的精确低能有效理论</h1>

<p align="center"><strong>astra6.3 (AI) · XijiangMao</strong></p>

<p align="center"><a href="paper/preprint.pdf">预印本</a> · <a href="paper/preprint-supplement.pdf">补充证明</a> · <a href="VERIFICATION.md">形式化</a> · <a href="REPRODUCE.md">复现协议</a> · <a href="README.md">English</a></p>

## 01 摘要

多体系统保留空间的能宽可以超过单个局域激发的代价。对于弱耦合自旋或费米系统，本文构造**同一个准局域酉变换**，将整个低能谱子空间精确嵌入保留空间，并对**任意态**建立修饰能量下界。由此得到的完整压缩精确保留窗内谱，并给出低温自由能密度的指数误差界及对等待时间一致的多时响应误差界。

## 02 主要结果

设 $`H=H_0+\lambda T`$，其中 $`H_0=\sum_i h_i`$ 具有一致的单格点激发隙 $`g>0`$，$`T`$ 为有限程相互作用。以 $`P`$ 表示到各单格点基态空间张量积的正交投影，允许局域基态简并。记 $`K=H-E_0`$ 为相对于基态能量的哈密顿量，$`\ell=|\lambda|`$。

当 $`\ell`$ 充分小时，同一个 $`\mathcal U`$ 给出下述 I–V，常数均与体积无关。**不假设相互作用系统具有一致的多体谱隙**，也不要求截断能量与谱分离。

<details>
<summary>一致性假设、量词顺序与酉变换的选取</summary>

有限图族的球体积至多按多项式增长，格点维数一致有界。设 $`P_i`$ 为到 $`h_i`$ 的非零核空间的正交投影，$`Q_i=1-P_i`$。要求 $`gQ_i\le h_i\le g_*Q_i`$，其中 $`0<g\le g_*<\infty`$。$`T=\sum_X T_X`$ 的各项自伴，$`\sup_i\sum_{X\ni i}\|T_X\|`$ 一致有界。费米情形要求哈密顿量各项和生成元为偶算符。

先按式（S46）选定预旋转阶数，再取 $`A,C,\lambda_0>0`$，与多体能级间距和简并度无关。对每个有限系统及满足 $`|\lambda|<\lambda_0`$ 的实耦合参数，构造一个不依赖输入态和温度的 $`\mathcal U`$。生成元在式（S4）加权局域范数下的积分为 $`O(\ell)`$。酉变换保持各项共有的格点酉对称性，费米情形限于保分级的对称性。多时比较使用 V 中指定的一阶规范。

</details>

### I 全谱修饰能量下界

```math
\boxed{H-E_0\ge (1-C|\lambda|)\mathcal{U}^\dagger H_0\mathcal{U}}
```

该二次型下界只有乘性修正，适用于能量本征态的任意叠加，允许各格点的激发能不同。

### II 严格低能谱嵌入

```math
\boxed{(1-P)\mathcal{U}\,\mathbf{1}_{[0,g-A|\lambda|)}(H-E_0)=0}
```

严格低于 $`a=g-A\ell>0`$ 的谱子空间经旋转后完全落在保留空间内。**I 不能单独推出 II**：I 控制能量期望值，II 则来自滤波后的降能算符在窗内恒为零这一性质。

### III 精确低能谱投影对应

记 $`\iota`$ 为保留空间到全空间的自然嵌入，$`K_P=\iota^\dagger\mathcal U K\mathcal U^\dagger\iota`$ 为完整压缩。对任意 Borel 集 $`I\subseteq[0,a)`$，有

```math
\boxed{\mathcal{U}\mathbf{1}_I(K)\mathcal{U}^{\dagger}=\iota\,\mathbf{1}_I(K_P)\iota^{\dagger}}
```

<p align="center">
  <a href="figures/spectral-window.pdf"><picture>
    <source media="(prefers-color-scheme: dark)" srcset="figures/spectral-window-dark.png">
    <img src="figures/spectral-window.png" width="555" alt="严格低于阈值的能级在压缩前后逐一对应，重数相同。">
  </picture></a>
</p>

**图 1　精确低能窗（示意）。** 由 II，旋转后的低能谱子空间约化 $`K_P`$。保留空间中与该子空间正交的非零向量，其 Rayleigh 商至少为 $`a`$。因此压缩精确保留 $`[0,a)`$ 内的全部能级及其重数。

### IV 低温自由能密度的指数估计

```math
\boxed{0\le\frac{F_P-F}{|\Lambda|}\le\frac C\beta e^{-\beta(g-C|\lambda|)}}
```

固定单位制下取 $`\beta\ge1`$。$`F`$ 和 $`F_P`$ 分别为 $`H`$ 和 $`H_P=K_P+E_0`$ 的自由能，配分函数均在各自空间上取**全迹**。

### V 多时关联函数对等待时间一致的误差界

```math
\boxed{\lVert\Delta_b\rVert\le C_m n^2|\lambda|^2}
```

$`\Delta_b`$ 比较初末态激发能不超过 $`b`$ 的算符乘积矩阵元，固定谱裕量 $`m=a-b>0`$。$`n`$ 个局域探针均为支撑大小一致有界的收缩算符，要求 $`[P,O]=0`$，费米情形还须为偶算符。预旋转的一阶生成元满足 $`\iota^\dagger J_1\iota=0`$。中间态不必始终停留在低能窗内。

<details>
<summary>乘积比较的精确定义与论文式号</summary>

置 $`E_b=\mathbf 1_{[0,b]}(K)`$，$`W=\mathcal U^\dagger\iota`$。按同一次序排列乘积 $`X,Y`$ 的因子，将 $`O`$ 与 $`\iota^\dagger O\iota`$、$`f(K)`$ 与 $`f(K_P)`$ 分别配对。后一类使用同一个取值为收缩算符的 Borel 函数，包括实时间演化。定义 $`\Delta_b=E_b(X-WYW^\dagger)E_b`$。$`n`$ 只计局域探针数。以 $`J=O(\ell)`$ 表示 $`K_P`$ 扣除标量项后的局域强度，式（S34）给出的范数上界为 $`\min\{2,Cn^2(\ell+J/m)^2\}`$。

I、II 对应[定理 1 式（S2）](paper/sm_setup.tex#L1-L19)，III 是其[谱推论（4）](paper/letter.tex#L20-L24)。按[式（S46）](paper/sm_thermal.tex#L1-L7)选取阶数后，由[式（S3）](paper/sm_setup.tex#L14-L18)得到 IV。V 是[定理 5 式（S34）](paper/sm_response.tex#L1-L13)在固定裕量下的结论。

</details>

## 03 理论意义

**局域激发能决定微扰尺度。** 微扰分母取决于单格点激发能，而非多体能级间距。保留空间内的激发谱可以无隙，只有嵌入其中的低能谱子空间需要保持不变。

**全时间比较需要保留完整压缩。** 跃迁频率若有偏差 $`\delta`$，相位在时间 $`\pi/|\delta|`$ 可反向。引入窗内光滑截断后，谱操作满足精确的交织恒等式。等待时间不进入误差常数，局域探针造成的误差仍可相干累积。

## 04 与已有理论框架的比较

| 来源 | 原有结果与本文的区别 |
|:--|:--|
| [局域 SW](https://arxiv.org/pdf/1105.0675#page=36) | 原文定理 3 控制有限阶截断的基态能量误差。本文保留 Schrieffer–Wolff 变换的余项。 |
| [谱流](https://arxiv.org/pdf/1810.02428#page=66) | 原文定理 6.3 沿参数路径输运隔离谱子空间。II 不要求低能窗上沿与谱分离。 |
| [CORE](https://arxiv.org/pdf/hep-lat/9603016#page=32) | 依据投影后的线性无关性选择能级。III 覆盖预先指定的低能窗内全部能级。 |
| [Gong 等](https://arxiv.org/abs/2001.03421) | 原文的多体约束动力学误差界随时间按多项式增长。V 限制探针类别，对所有等待时间一致。 |

## 05 构造与证明结构

局域预旋转 $`V`$ 后，余项仍参与精确演化。当 $`\ell>0`$ 时，第一重滤波只保留降能至少为 $`a`$ 的跃迁。从 $`[0,a)`$ 出发，这类跃迁的终态能量将低于基态能量，故滤波后的算符在整个窗内严格为零。

<p align="center">
  <a href="figures/filter-transport.pdf"><picture>
    <source media="(max-width: 640px) and (prefers-color-scheme: dark)" srcset="figures/filter-transport-mobile-dark.png">
    <source media="(max-width: 640px) and (prefers-color-scheme: light)" srcset="figures/filter-transport-mobile.png">
    <source media="(prefers-color-scheme: dark)" srcset="figures/filter-transport-dark.png">
    <img src="figures/filter-transport.png" width="553" alt="先后施加窄带滤波与固定宽度滤波，每次滤波后作左逆校正，再对修正后的约束作加权输运。">
  </picture></a>
</p>

**图 2　双频宽滤波与约束输运。** 区间标示激发代价为 $`\nu_\alpha`$ 时允许的能量转移范围。左逆 $`S^b`$ 保持窗内严格消去性质，但不必保持频率支撑。固定宽度滤波使 $`L`$ 重新具有严格为负的能量转移。对校正后的约束作加权输运，得到 $`\mathcal U=\mathcal W V`$。

<p align="center">
  <a href="figures/proof-dependencies.pdf"><picture>
    <source media="(max-width: 640px) and (prefers-color-scheme: dark)" srcset="figures/proof-dependencies-mobile-dark.png">
    <source media="(max-width: 640px) and (prefers-color-scheme: light)" srcset="figures/proof-dependencies-mobile.png">
    <source media="(prefers-color-scheme: dark)" srcset="figures/proof-dependencies-dark.png">
    <img src="figures/proof-dependencies.png" width="612" alt="能量下界与热力学估计分支独立。精确嵌入推出谱投影对应；响应估计另需局域性、规范、探针条件与谱裕量。">
  </picture></a>
</p>

**图 3　证明依赖关系。** 在 I 中，转移频带的有限重叠控制跨能区间的干涉，再以加权探测算符的广义 Rayleigh 商建立任意态相对界。IV 另用有限步停止估计、局域重置与 Gibbs 变分原理。V 将 III 与指定规范下的局域探针估计结合。

[精确假设与证明导读](THEORY.md) · [补充证明](paper/preprint-supplement.pdf)

## 06 精确可解模型

<p align="center">
  <a href="figures/ring-pulses.pdf"><picture>
    <source media="(max-width: 640px) and (prefers-color-scheme: dark)" srcset="figures/ring-pulses-mobile-dark.png">
    <source media="(max-width: 640px) and (prefers-color-scheme: light)" srcset="figures/ring-pulses-mobile.png">
    <source media="(prefers-color-scheme: dark)" srcset="figures/ring-pulses-dark.png">
    <img src="figures/ring-pulses.png" width="760" alt="交换链自旋波能量趋零而辅助激发代价不变。单格点模型中十个脉冲周期后的激发概率约为 0.99975。">
  </picture></a>
</p>

**图 4　有限尺寸标度与相干累积。** 两个模型均取 $`g=1`$、$`\ell=0.08`$。

- **周期交换链。** 自旋波能量 $`\omega_1=\ell[1-\cos(2\pi/N)]`$ 给出多体谱隙的上界，按 $`N^{-2}`$ 趋零。偶数格点上，交错乘积态的能量期望为 $`N\ell/2`$。因此自旋能宽可超过辅助激发代价 $`r=\sqrt{1+4\ell^2}`$，而纯自旋压缩在 $`r`$ 以下仍然精确。
- **单格点脉冲序列。** 经过 $`n`$ 个周期，激发概率为 $`p_n=\sin^2[n\,\arctan(2\ell)]`$，压缩模型中为零。当 $`n\ell\to0`$ 时，$`p_n\sim4n^2\ell^2`$。概率测量的矩阵元含 $`2n`$ 个探针因子，排除了将 V 中的二次依赖一般地改为线性依赖。

## 07 适用范围与反例

- **相对损失的一阶量级一般不可改进。** 单格点 $`H=(g-\ell)Q`$ 已排除将 I 中的相对损失改为 $`o(\ell)`$。
- **单侧不变性不充分。** 两能级系统中，$`O=|0\rangle\langle1|`$ 满足 $`OP=0`$，却可产生一阶误差。
- **一阶规范不可任意更换。** 在二维保留空间内引入相对相位，I–III 仍成立，但 V 的误差可达 $`|1-e^{i\ell}|`$。
- **有限阶截断可能产生相位偏差。** 三能级模型的二阶截断在随耦合参数选取的时间上，自关联函数误差可趋于 2。

[模型与反例](MODELS.md) · [补充材料 S6 推导](paper/sm_examples.tex) · [修订记录](HISTORY.md)

## 08 Lean 形式化

**M08 快照。** I–III 的 Lean 证明采用实值谱演算，以局域代数、降能算符、预旋转分解及三类滤波增量估计为前提。IV 和 V 已形式化部分引理。

[条件定理](Lean/FromIncrements.lean#L17-L83) · [待证条件与审查状态](VERIFICATION.md) · [公式与声明对照](verification/correspondence.csv)

## 09 可复现性

在全新副本中运行 `python3 -B tools/verify.py`，核对文件校验值、公式定位和归档日志。安装[锁定的依赖](requirements.txt)后，运行 `python -B tools/reproduce.py` 复算数值检验并生成图件。Lean 干净构建与内核回放见[复现协议](REPRODUCE.md)。

[绘图源码](tools/readme_figures.py) · [数据](data/) · [首版匿名离线阅读包](https://github.com/concorde-blade/prometheus-low-energy-theory/releases/download/v0.1.0-preview.1/prometheus-low-energy-theory-v0.1.0-preview.1.zip)

## 10 引用

astra6.3 (AI) · XijiangMao. *Exact Low-Energy Effective Theory without a Many-Body Spectral Gap*. 预印本，R2（2026）。

[BibTeX](CITATION.bib) · [引用元数据](CITATION.cff) · [LaTeX](paper/preprint.tex) · [参考文献](paper/references.bib)
