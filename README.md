# 无多体谱隙假设下的精确低能有效理论

*Exact Low-Energy Effective Theory without a Many-Body Spectral Gap*

[English](README.en.md) · [研究稿，4 页](paper/main.pdf) · [补充材料，15 页](paper/supplement.pdf) · [命题与证明范围](THEORY.md) · [形式化对照表](VERIFICATION.md) · [复现方法](REPRODUCE.md) · [完整离线资料包](https://github.com/concorde-blade/prometheus-low-energy-theory/releases/download/v0.1.0-preview.1/prometheus-low-energy-theory-v0.1.0-preview.1.zip)

**P03 · R2–M08 · 研究预印本，部分形式化。** 本版本未经同行评审。Lean 核验覆盖带明示前提的命题及辅助引理，尚未从原始模型假设推出全文结论。数学推导、写作及数值检验使用了人工智能辅助工具，详见文末声明。

## 摘要

本文研究有限量子格点系统在弱耦合下的低能压缩。各格点具有一致的局域激发隙，局域基态子空间允许简并。研究稿给出同一个准局域酉变换的构造，用于实现给定低能窗内的精确谱嵌入，并在全希尔伯特空间上建立修饰激发能的二次型下界。构造不假设相互作用体系具有体积一致的多体谱隙，也不要求截断能量与谱分离。进一步讨论完整压缩哈密顿量下的多时关联函数比较及全空间配分函数之比。

## 模型与主要命题

考虑度量球体积至多按多项式增长的有限图族，格点希尔伯特空间维数一致有界。令

$$
H=H_0+\lambda T,\qquad H_0=\sum_i h_i,\qquad g Q_i\le h_i\le g_* Q_i,\qquad P_i=1-Q_i\ne0 .
$$

其中 $`0<g\le g_*<\infty`$，相互作用 $`T=\sum_X T_X`$ 为有限程且逐点相互作用范数一致有界。费米情形要求哈密顿量各项为偶算符。记 $`P=\prod_i P_i`$，$`K=H-\min\operatorname{spec}H`$，$`\ell=|\lambda|`$。

研究稿的主命题为：当 $`\ell`$ 充分小时，存在与体积无关的常数 $`A,C>0`$ 和每个有限系统上的准局域酉算符 $`\mathcal U`$，使得对 $`a=g-A\ell>0`$，

$$
(1-P)\mathcal U\,\mathbf 1_{[0,a)}(K)=0,\qquad
K\ge (1-C\ell)\mathcal U^* H_0\mathcal U .
$$

前式是谱子空间包含关系，后式对任意向量成立。二者不等价。定义 $`K_P`$ 为 $`P\mathcal U K\mathcal U^*P`$ 在 $`P\mathcal H`$ 上的限制；这里不对 $`K_P`$ 作有限阶截断。

| 研究内容 | 文稿定位 | M08 的形式化范围 |
|---|---|---|
| 精确低能嵌入、二次型比较及低能谱投影恒等式 | 正文 (1)–(4)，补充材料 (S1)–(S2) | [带附加假设的定理](Lean/FromIncrements.lean#L17-L83)。保留局域代数、预旋转及三类滤波增量假设 |
| 约束输运、双频宽滤波及能量降低算符估计 | 正文 (5)–(9)，(S4)–(S33) | [加权输运](Lean/HilbertTransport.lean)、[有限球分解](Lean/ShellReduction.lean)和[探测算符估计](Lean/DetectorQuotient.lean#L70)等。部分动力学估计尚待形式化 |
| 多时关联函数与能量测量记录 | 正文 (10)–(15)，(S34)–(S42) | [算符乘积估计](Lean/Words.lean#L172)依赖单因子估计；尚未完成从微观模型的推导 |
| 全空间配分函数之比及低温自由能密度 | (S3)，(S46)–(S50) | [重置映射相关引理](Lean/Reset.lean)；不构成完整热力学证明 |

**尚待形式化的主要步骤。** [顶层声明第 17–49 行](Lean/FromIncrements.lean#L17-L49)仍要求给定局域算符代数及降能矩阵元、预旋转的局域相互作用分解，以及 `refSize`、`diffSize`、`propSize` 三类相邻球截断差的定量上界。费米分级、对称性及体积一致常数从原始模型的完整推导仍需核验。617 条具名定理和引理是源代码声明数，不是独立物理命题数。

## 可解模型与适用边界

[![A：局域谱测度。B：周期脉冲下的激发概率。C：完整压缩与二阶截断的自关联函数误差。](figures/overview.png)](figures/overview.pdf)

**图 1.** 取能量单位 $`g=1`$，$`\ell=0.08`$。A：含 12 个四维格点的周期交换链，按简并频率合并谱权重，纵轴为对数尺度。B：单格点两能级系统中重复施加脉冲及自由演化的激发概率。C：三能级系统的自关联函数绝对误差，$`t_*=\pi/(\ell^2-\Delta)`$。三图分别由解析表达式生成；参数选择不构成一般小耦合阈值的估计。

[模型、归一化及反例](MODELS.md) · [矢量图](figures/overview.pdf) · [离线参数图版](exhibit/index.html) · [数值数据](data/) · [修订记录](HISTORY.md)

## 版本及可复现性

- [LaTeX 正文](paper/main.tex) · [补充证明](paper/supplement.tex) · [BibTeX](paper/references.bib)
- [Lean 工程](Lean/) · [逐声明公理依赖](verification/declarations.csv) · [公式索引](verification/correspondence.csv) · [内核回放记录](verification/replay.log)
- [复现流程](REPRODUCE.md) · [依赖锁定](Lean/lake-manifest.json) · [文件校验清单](SHA256SUMS.txt)

本版本不主张中性激发具有统一正隙，不涉及超导长程序的证明，也不作优先权声明。请以版本标签、公式编号和相应 Lean 声明的显式前提为引用及复核依据。
