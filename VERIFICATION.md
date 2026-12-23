# Lean 4 verification · M33 / 形式化核验

[English overview](README.md) · [中文首页](README.zh-CN.md) · [Equation index](verification/correspondence.csv) · [Declaration catalogue](verification/declarations.csv) · [Reproduction](REPRODUCE.md)

## Joint theorem / 联合定理

Start with [RTwo.CAR.uniform_graded](Lean/CARUniform.lean#L17-L61). Its eight constants are quantified **before** the finite system. Once the model and coupling are fixed, the theorem supplies a ground energy and **one unitary**. The vector, spectral set, sector, temperature and response experiment are quantified inside the conclusions. No gap of the interacting many-body Hamiltonian appears in the hypotheses.

[分级体系联合定理](Lean/CARUniform.lean#L17-L61)在有限系统之前选定八个常数。指定模型和耦合后，定理给出基态能量及**同一个酉变换**。向量、谱集、扇区、温度与响应实验均在结论中量化。前提不含相互作用多体哈密顿量的谱隙。

| Result | Lean statement | Scope / 适用范围 |
|---|---|---|
| I · Energy / 能量 | [All vectors](Lean/CARUniform.lean#L52) | Quadratic forms, including energy superpositions / 含跨能量叠加态 |
| II · Embedding / 嵌入 | [Zero leakage](Lean/CARUniform.lean#L53) | Strict upper endpoint, not inferred from I / 上端点严格开，不由 I 单独推出 |
| III · Spectrum / 谱对应 | [Projectors](Lean/CARUniform.lean#L54-L56) · [Sectors](Lean/SectorExact.lean#L14-L22) | Subsets below the cutoff; sector projectors in the generated symmetry algebra / 阈值以下的谱集；扇区投影属于对称性生成的代数 |
| IV · Thermodynamics / 热力学 | [Ratio](Lean/AbsorbRatio.lean#L15-L19) · [Density](Lean/SpinActivity.lean#L44-L49) | Full traces, $`\beta\ge 1`$; density for nonempty systems / 全空间热迹，密度要求系统非空 |
| V · Response / 响应 | [Response predicate](Lean/FullWindows.lean#L38-L45) · [Word bound](Lean/UniformWords.lean#L34-L46) | Valid probes and a strict spectral margin; quantitative dependence on the margin / 探针须合规，误差显含正谱裕量 |

The two model interfaces and the order of construction are distinct:

- **Spins.** [RTwo.Spin.uniform_graph](Lean/UniformGraph.lean#L17-L58) uses product coordinates, one-site form bounds and self-adjoint finite-range blocks. The [geometry](Lean/IslandMetric.lean#L10-L28) permits disconnected finite systems with the prescribed ball growth.
- **Graded systems.** [Inputs](Lean/CARUniform.lean#L19-L33) include the product dimension, local unital star-algebra maps, parity projections and [graded commutation](Lean/CARWords.lean#L13-L24). Perturbations are even and have bounded per-site interaction strength. This interface takes a representation as input; it does not construct a Fock representation from generators. The [generator estimate](Lean/NetGeneration.lean#L14-L26) controls a finite list of rotations and a summable sequence of local layers at each volume.
- **Construction order.** [RTwo.CAR.uniform_order](Lean/CAROrderUniform.lean#L17-L61) takes an arbitrary fixed integer $`k\ge 2`$ before choosing the constants. [The factorization](Lean/CAROrderRaw.lean#L48-L61) specifies the physical first turn at nonzero coupling and bounds the final rotation at order $`|\lambda|^k`$. For the joint conclusion including IV, [the order is chosen as a function of the growth exponent](Lean/CARUniform.lean#L62-L63). The fixed-order theorem makes no thermal assertion. The two theorems do not require identical witnesses across different orders.

自旋版本采用乘积坐标、单站二次型界及有限程自伴相互作用。分级版本要求总维数为各站维数之积，并给定局域保幺星代数映射、奇偶投影及分级对易关系；它不从生成元另行构造 Fock 表示。两者均允许满足球增长条件的非连通有限系统。固定阶版本先给定 $`k\ge 2`$，再选择常数，给出 I–III 和 V；含 IV 的联合结论按增长指数另选较高阶数。不同阶数之间不要求选出相同的酉变换。扇区谱等式不蕴含固定电荷热迹界。

## Response hypotheses and counterexamples / 响应条件与反例

[Valid probes](Lean/ProbeWord.lean#L23-L29) are local contractions commuting with the retained projection. The graded algebra restricts them to even operators. [Mixed experiments](Lean/MixedExperiments.lean#L14-L25) use commuting embeddings of system and register, with finite-dimensional spaces in the indicated universes. The [word estimate](Lean/UniformWords.lean#L34-L46) depends on the support bound, the number of probes and the spectral margin, not on the waiting times. The same theorem also specifies [records](Lean/AllRecords.lean#L30-L35) and [drives](Lean/AllDrives.lean#L45-L50) through separate predicates.

局域探针须为与保留投影对易的收缩算符，分级情形还须为偶算符。辅助寄存器与系统在联合空间的表示对易。误差依赖支撑大小、探针数和谱裕量，不依赖等待时间。下列反例分别检验不同的条件。

| Test | Formal consequence / 形式化结论 |
|---|---|
| [One-sided invariance](Lean/FlagProbe.lean#L25-L32) · [limit](Lean/FlagProbe.lean#L61) | The low-block probe vanishes but the physical expectation has linear coefficient −1. / 单侧不变性不能替代双向对易。 |
| [First-order gauge](Lean/FirstGauge.lean#L30-L37) · [phase rotation](Lean/TriadObstruction.lean#L20-L28) · [slope](Lean/TriadObstruction.lean#L70) | A change of gauge preserves the Hamiltonian, the embedding and the compressed partition function but gives a probe error with right slope 1. / 换规可把探针误差提高到一阶。 |
| [Full compression vs. truncation](Lean/TriadContrast.lean#L25-L42) | An order-four Hamiltonian discrepancy can yield a correlation error tending to 2 at coupling-dependent times. / 四阶哈密顿量误差不保证长时间相关函数一致逼近。 |
| [Coherent pulse train](Lean/FlagComparison.lean#L36-L47) | For positive pulse counts with $`n\ell\to0`$, the normalized error tends to 4 as $`\ell\downarrow0`$; another sequence reaches unit error. / 二次累积可达到饱和。 |

## Manuscript correspondence / 论文对应

[The index](verification/correspondence.csv) uses equations (1)–(17) and (S1)–(S50) of the **public R2–M08 reading edition**. The [credited letter](paper/preprint.pdf) and [supplement](paper/preprint-supplement.pdf) retain the mathematics and numbering of the [anonymous letter](paper/main.pdf) and [supplement](paper/supplement.pdf). **M33 identifies the Lean project**, not a new edition of those PDFs.

`model` identifies hypotheses. `result` points to a formal conclusion, sometimes through a predicate and an elimination lemma. `component` identifies related steps only. `alternative` marks a different argument, such as mesh filters in place of the continuous Fourier calculation or a divided-difference bound in place of the integral cutoff proof. `example` distinguishes models with explicit Lean links from the ring calculation, which is not formalized here.

正文与附录仍为公开的 R2–M08 阅读版；M33 为形式化工程版本。索引中 `model`、`result`、`component`、`alternative`、`example` 分别标记模型前提、对应结论、组成引理、替代论证和算例。部分推导采用有限网格滤波或差商估计，不逐行复现连续积分论证。周期链的数值与解析检验不计作本版 Lean 证明。索引用于逐项复核，不构成自然语言与形式命题等价的认证。论文与形式化工程的同版独立终审尚未完成。

**Review boundary.** Kernel replay checks the formal declarations under their typed hypotheses. A source pointer is not a proof of equivalence to prose. A joint independent review of the complete manuscript and the matching formalization remains outstanding.

## Evidence / 核验记录

- **482 project modules.** [Clean build](verification/build.log) · [kernel replay](verification/replay.log) · [locked revisions](verification/versions.txt) · [Lake manifest](Lean/lake-manifest.json). The build started without project objects, using pinned dependencies. The replay covers the project, not upstream libraries.
- **2,459 named theorem and lemma declarations.** [Driver](verification/Audit.lean) · [output](verification/signatures.log) · [source locations and axiom sets](verification/declarations.csv). Each printed dependency set is contained in `propext`, `Classical.choice`, `Quot.sound`. These are not counts of independent physical theorems.
- **Inventory correction.** The previous scan missed [ROne.mem_ball](Lean/BallLayers.lean#L14) and [RTwo.mem_cell](Lean/FiberClusters.lean#L124) because `@[simp]` precedes `theorem` on the same line. Both were already in the replayed modules. The release driver includes both; the 482 project modules are unchanged.
- **Provenance.** [Snapshot and source digest](verification/snapshot.json) · [archive checksums](SHA256SUMS.txt) · [fresh-build protocol](REPRODUCE.md). The source digest covers `Lean/`, not the separate audit driver.

从空项目构建目录复编，依赖按锁定版本预载。内核回放覆盖 482 个项目模块，不含上游库。逐条打印公理依赖时补入原扫描遗漏的两条同一行带属性的引理，索引由 2,457 条修正为 2,459 条。三项标准公理的依赖集合不等同于物理前提清单；声明数不等同于独立物理定理数。
