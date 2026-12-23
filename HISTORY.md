# 研究稿修订与形式化范围 / Revision history and scope

[中文首页](README.zh-CN.md) · [English overview](README.md) · [形式化范围](VERIFICATION.md) · [首版归档](https://github.com/concorde-blade/prometheus-low-energy-theory/releases/tag/v0.1.0-preview.1)

## v0.1.0-preview.3 · M41 and the retained Hilbert space

The [M41 text](paper/m41/main.pdf) and [supplement](paper/m41/supplement.pdf) develop the local generator, finite-mesh filtering, detector estimate and reset argument. The [joint statement](Lean/CARLiteral.lean#L30-L84) fixes the order and the first-order gauge. The separate [range construction](Range/RangeModel.lean#L70-L110) formulates the results on the retained Hilbert space itself. It does not enter the core proof as an assumption.

The reading revision adds a [comparison with relative form bounds](paper/m41/sm_energy.tex#L37-L45) and a single-site obstruction to a reverse inequality. This explanatory addition postdates the formal checks. It leaves the 17 main and 50 supplemental equation numbers unchanged. The [index](verification/correspondence.csv) uses the revised PDF pagination. The previously credited paper and the first two releases are unchanged.

M41 以同一酉变换给出五项结论，另有 17 个模块将压缩写在保留子空间上。此次阅读修订在正文和 S4 增补相对形式界的比较与反向界反例，未改动 Lean 源。新增说明不属于此前机器核验范围。公式对照表按本次匿名 PDF 分页。早期署名版及两个预发布标签均保留。

## v0.1.0-preview.2 · Lean M33

The [joint graded theorem](Lean/CARUniform.lean#L17-L61) now derives the all-state, spectral, full-trace and response conclusions for a single unitary from the stated finite-system inputs. [A second theorem](Lean/CAROrderUniform.lean#L17-L61) separates the order required for the nonthermal conclusions. The mathematical text and equation numbers of the public R2–M08 reading edition are retained. The [index](verification/correspondence.csv) identifies alternative formal arguments.

[分级体系联合定理](Lean/CARUniform.lean#L17-L61)从明示的有限系统输入出发，对同一酉变换给出任意态能量、低能谱、全空间热迹和响应结论。[固定阶版本](Lean/CAROrderUniform.lean#L17-L61)单列非热结论所需的阶数。公开阅读版的数学正文与公式编号不变。

The release audit adds [ROne.mem_ball](Lean/BallLayers.lean#L14) and [RTwo.mem_cell](Lean/FiberClusters.lean#L124), both already present in the source. Including these same-line `@[simp]` declarations raises the explicit axiom-print inventory from 2,457 to 2,459. The 482-module source digest is unchanged.

公开核验补入两条已存在的 `@[simp]` 引理；逐条打印公理依赖的声明由 2,457 条改为 2,459 条，项目源文件集合摘要不变。

## R2–M08 · Reading edition / 署名阅读版

**R2–M08 · 署名阅读版。** [正文](paper/preprint.pdf)和[补充材料](paper/preprint-supplement.pdf)署名为 astra6.3 (AI) · XijiangMao。署名版与[原匿名稿](paper/main.pdf)共用定理、证明和参考文献源文件。英文首页与中文对照版使用相同的五个结论标签和四幅图。图 1–3 为示意，图 4 来自补充材料 S6 的解析式。更新不改变原始归档、公式编号和形式化范围。

**Reading edition.** The English overview and its Chinese counterpart present five consequences of one construction. I–V are navigation labels, not new theorem numbers. Figures 1–3 are schematics; Figure 4 uses the exact models in SM S6. The former English URL remains a mirror of the default page. The credited PDFs and anonymous originals share their mathematical sources. The archive, equation numbers and M08 verification scope are unchanged.

## 研究稿的关键修订 / Manuscript revisions

1. **局域探针。** [摘要](paper/abstract.tex)和 [S5](paper/sm_response.tex#L1-L11) 明确要求探针为与 $`P`$ 对易的收缩算符；费米情形还须为偶算符。单侧不变性不足以推出二阶误差。
2. **一阶规范。** [正文](paper/letter.tex#L61-L70)固定 $`\mathcal{U}=\mathcal{W}V`$ 及 $`\iota^{\ast}J_1\iota=0`$。[三能级相位反例](paper/sm_examples.tex#L24-L25)表明，多时比较不对任意谱嵌入成立。
3. **传播估计。** [S3](paper/sm_filters.tex#L44) 展开复合传播中支撑直径的增长及加权求和。仅由局域代数归属不能推出动力学衰减。
4. **分级重置。** [S7](paper/sm_thermal.tex#L24-L56) 区分固定测量结果内的 Kraus 算符、条件输出谱与不同结果的混合。奇算符次序的符号在双侧作用中消去；不假定不同结果的输出正交。
5. **广义 Rayleigh 商。** [S4](paper/sm_energy.tex#L26) 将最优相对常数限定为非负并单列 $`B=0`$ 的情形，排除在零维正谱子空间上取极值的歧义。
6. **模型参数。** [正文图 1](paper/letter.tex#L90-L96) 区分示例参数和一般存在性阈值，不由 $`\ell=0.08`$ 推断 $`\ell_0`$。

The revised manuscript specifies the commuting contraction and first-order gauge conditions, expands the composition of propagation estimates and the graded reset argument, treats the zero-detector case separately, and distinguishes the illustrative coupling from a proven threshold. Two explicit counterexamples are documented in [S6](paper/sm_examples.tex). This revision record does not certify the complete argument.

## 形式化里程碑 / Formalization milestones

| 快照 | 新增的主要论证 / Principal addition |
|---|---|
| M01–M02 | 簇投影、指数共轭单步与局域尾估计 / Cluster projection, exponential conjugation and local tails |
| M03–M04 | 加权列输运、共同酉路径与局域有限步估计 / Weighted column transport, a common unitary path and local stopping |
| M05–M06 | 频带重叠、探测算符的全空间界、严格低能窗与同一酉算符下的相对界 / Band overlap, all-state detector bound and a common rotation |
| M07 | 由有限维自伴算符构造最低能量与谱分解、证明低能压缩不引入伪本征值 / Spectral realization and absence of spectral pollution below the threshold |
| M08 | 有限球截断、相邻球之差的分层表示与局域相互作用估计 / Finite-ball reduction and interaction estimates. Quantitative increments remain hypotheses. |
| M09–M11 | 有限阶局域预旋转及一阶规范 / Local normal form and first-order gauge |
| M12–M15 | 静态传播、网格滤波与相邻球增量 / Static propagation, mesh filters and adjacent-ball estimates |
| M16–M18 | 单格点二次型、自旋表示及对称性 / One-site form bounds, spin representation and symmetries |
| M19–M24 | 寄存器、混合算符乘积、测量记录与驱动 / Registers, mixed products, measurement records and drives |
| M25–M28 | 全迹热估计、重置熵与双侧分区函数比 / Thermal estimates, reset entropy and two-sided partition-function comparison |
| M29–M30 | 断开分量、扇区重数、两能级脉冲与单侧探针反例 / Disconnected components, sector multiplicities, two-level pulses and one-sided probes |
| M31–M32 | 分级局域代数、物理空间约化与联合定理 / Graded local algebras, descent to the physical space and the joint theorem |
| M33 | 任意固定阶的非热结论与两组三态反例 / Nonthermal conclusions at each fixed order and two three-level counterexamples |
| M34–M37 | 交换环、降能列、共同停止与局域层差 / Exchange ring, lowering rows, common stopping and local increments |
| M38–M41 | 有序积分、开窗端点、半轴生成与任意次序重置 / Ordered integrals, strict upper endpoint, half-line generation and arbitrary reset order |
| Range | 保留空间的谱投影、全迹与缩放计数 / Spectral projections, full traces and rescaled counting on the retained-space formulation |

[Preview 1](https://github.com/concorde-blade/prometheus-low-energy-theory/releases/tag/v0.1.0-preview.1) preserves the original M08 project. [Preview 2](https://github.com/concorde-blade/prometheus-low-energy-theory/releases/tag/v0.1.0-preview.2) preserves M33. The current tree provides M41 and the range add-on.
