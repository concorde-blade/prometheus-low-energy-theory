<h1 align="center">无多体谱隙假设下的精确低能有效理论</h1>

<p align="center"><strong>Chatgpt-6.3astra · Xi-Jiang Mao · Xing-Yi Chen · Tian-Yi Zheng<br>
Cheng-Kai Wu · Chun-Lai Bao · Cheng-Xuan Yang · Zhou-Sheng Wu<br>
all members of Tian-Yi's Harem</strong></p>

<p align="center"><a href="paper/m41/main.pdf">M41 预印本</a> · <a href="paper/m41/supplement.pdf">补充证明</a> · <a href="VERIFICATION.md">形式化</a> · <a href="REPRODUCE.md">复现协议</a> · <a href="README.md">English</a></p>

## 01 摘要

**我们为具有一致单格点激发隙的弱耦合自旋或费米系统建立了精确低能有效理论。即使多体谱隙随系统体积增大而趋于零，精确约化的能量窗口仍具有与体积无关的正宽度。**

保留空间的能宽可以超过单格点激发隙 $`g`$。即使保留态与局域激发态的能量范围发生重叠，我们仍能构造一个准局域酉变换，将激发能严格低于 $`g-A|\lambda|`$ 的整个谱子空间映入各单格点基态空间的张量积。完整压缩精确保留窗内的**全部能级、重数与谱投影**，无须在截断处假设谱隙。

同一个酉变换保持哈密顿量各项共有的格点酉对称性，并给出对任意态成立的相对能量下界。由此得到的有效哈密顿量，其自由能密度误差在低温下指数衰减。在第 V 项的条件下，多时关联函数误差界与等待时间无关。

## 02 主要结果

设 $`H=H_0+\lambda T`$，其中 $`H_0=\sum_i h_i`$ 具有一致的单格点激发隙 $`g>0`$，$`T`$ 为有限程相互作用。以 $`P`$ 表示到各单格点基态空间张量积的正交投影，允许局域基态简并。记 $`K=H-E_0`$ 为相对于基态能量的哈密顿量，$`\ell=|\lambda|`$。

当 $`\ell`$ 充分小时，**同一个 $`\mathcal U`$ 同时给出以下五项结论**。常数均与体积无关，酉变换的选取与输入态和温度无关。

<details>
<summary>一致性假设、量词顺序与酉变换的选取</summary>

有限图族的球体积至多按多项式增长，格点维数一致有界。设 $`P_i`$ 为到 $`h_i`$ 的非零核空间的正交投影，$`Q_i=1-P_i`$。要求 $`gQ_i\le h_i\le g_*Q_i`$，其中 $`0<g\le g_*<\infty`$。$`T=\sum_X T_X`$ 的各项自伴，$`\sup_i\sum_{X\ni i}\|T_X\|`$ 一致有界。费米情形要求哈密顿量各项和生成元为偶算符。

先按式（S46）选定预旋转阶数，再取 $`A,C,\lambda_0>0`$，与多体能级间距和简并度无关。对每个有限系统及满足 $`|\lambda|<\lambda_0`$ 的实耦合参数，$`\mathcal U`$ 的生成元在式（S4）加权局域范数下的积分为 $`O(\ell)`$。酉变换保持各项共有的格点酉对称性，费米情形限于保分级的对称性。多时比较使用 V 中指定的一阶规范。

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

I、II 对应[定理 1 式（S2）](paper/m41/sm_setup.tex#L1-L19)，III 是其[谱推论（4）](paper/m41/letter.tex#L20-L24)。按[式（S46）](paper/m41/sm_thermal.tex#L1-L7)选取阶数后，由[式（S3）](paper/m41/sm_setup.tex#L14-L18)得到 IV。V 是[定理 5 式（S34）](paper/m41/sm_response.tex#L1-L13)在固定裕量下的结论。

</details>

## 03 理论意义

**多体谱隙与精确约化阈值是两个不同的能量尺度。** 前者衡量产生最低激发的代价。后者由单格点激发隙和相互作用强度控制，决定了在哪个能量范围内可以严格消去局域高能自由度。

| 能量尺度 | 固定弱耦合，增大系统体积 |
|:--|:--|
| 相互作用系统的多体谱隙 | 可以趋于零。图 4 的周期交换链中，谱隙以自旋波能量为上界，后者按 $`N^{-2}`$ 趋零。 |
| 精确谱对应的保证窗口宽度 | 在任意体积下均为 $`a=g-A\ell>0`$，与窗内能级间距无关。 |

**精确低能有效理论的微观充分条件。** 构造中的微扰分母由单格点激发能决定。我们直接嵌入整个低能谱子空间，无须使整个保留空间成为不变子空间。记 $`Q_i`$ 为格点 $`i`$ 的激发态投影，则窗内任意态在每个格点都严格满足修饰后的约束 $`\mathcal U^\dagger Q_i\mathcal U\,\psi=0`$。

**等待时间为何不进入误差界。** 跃迁频率若有偏差 $`\delta`$，相对相位在时间 $`\pi/|\delta|`$ 即可反向。完整压缩精确保留窗内跃迁频率。在固定正谱裕量下，V 中的误差界随局域探针数 $`n`$ 按 $`O(n^2|\lambda|^2)`$ 增长，与探针之间的等待时间无关。

## 04 与已有理论框架的比较

| 来源 | 原有结果与本文的区别 |
|:--|:--|
| [局域 SW](https://arxiv.org/pdf/1105.0675#page=36) | Bravyi、DiVincenzo 与 Loss 的定理 3 控制有限阶截断的基态能量误差。本文保留变换余项，得到整个低能窗内的精确谱对应。 |
| [谱流](https://arxiv.org/pdf/1810.02428#page=66) | Nachtergaele、Sims 与 Young 的定理 6.3 沿参数路径输运与其余谱隔离的子空间。本文的嵌入无须在截断处假设谱隙。 |
| [Pace 与 Wen](https://arxiv.org/pdf/2301.05261v5#page=4) | 其涌现对称性分析假设存在具有特定谱输运性质的局域酉变换。对本文研究的单格点约束，我们从微观假设构造准局域酉变换，实现指定低能窗的严格嵌入。 |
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

[精确假设与证明导读](THEORY.md) · [补充证明](paper/m41/supplement.pdf)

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

[模型与反例](MODELS.md) · [补充材料 S6 推导](paper/m41/sm_examples.tex) · [修订记录](HISTORY.md)

## 08 Lean 形式化

**同一个酉变换同时给出五项结论。** [联合定理](Lean/CARLiteral.lean#L30-L84)在指定有限系统前选定常数，在给定态、温度和探针前构造酉变换。[保留子空间上的定理](Range/RangeModel.lean#L70-L110)直接以 $`P\mathcal H`$ 为有效希尔伯特空间，在该空间上计算谱投影、重数和配分函数。[固定阶版本](Lean/CARLiteralOrder.lean#L17-L71)对每个 $`k\ge 2`$ 给出 I–III 和 V；IV 另需式（S46）的阶数。

**M41 · 研究预发布版。** 内核回放覆盖 [551 个主体模块](verification/replay.log)和 [17 个保留子空间模块](verification/range/replay.log)，共 2,859 条具名定理与引理。[核验说明](VERIFICATION.md)列出机器核验、既往论文审查与尚待完成的同版独立复核。

[公式与声明对照](verification/correspondence.csv) · [探针条件](Lean/FlagProbe.lean#L25-L32) · [规范反例](Lean/TriadObstruction.lean#L44-L70) · [截断误差](Lean/TriadContrast.lean#L25-L42)

## 09 可复现性

在全新副本中运行 `python3 -B tools/verify.py`，核对文件校验值、公式定位和归档日志。安装[锁定的依赖](requirements.txt)后，运行 `python -B tools/reproduce.py` 复算数值检验并生成图件。Lean 干净构建与内核回放见[复现协议](REPRODUCE.md)。

[绘图源码](tools/readme_figures.py) · [数据](data/) · [下载 M41 完整资料包（ZIP）](https://github.com/concorde-blade/prometheus-low-energy-theory/releases/download/v0.1.0-preview.4/prometheus-low-energy-theory-v0.1.0-preview.4.zip) · [SHA-256](https://github.com/concorde-blade/prometheus-low-energy-theory/releases/download/v0.1.0-preview.4/prometheus-low-energy-theory-v0.1.0-preview.4.zip.sha256)

## 10 引用

Chatgpt-6.3astra, Xi-Jiang Mao, Xing-Yi Chen, Tian-Yi Zheng, Cheng-Kai Wu, Chun-Lai Bao, Cheng-Xuan Yang, Zhou-Sheng Wu, and all members of Tian-Yi's Harem. *Exact Low-Energy Effective Theory without a Many-Body Spectral Gap*. M41 研究预印本（2026），版本 `v0.1.0-preview.4`。

[BibTeX](CITATION.bib) · [引用元数据](CITATION.cff) · [LaTeX](paper/m41/main.tex) · [参考文献](paper/m41/references.bib)
