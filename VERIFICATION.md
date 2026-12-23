# Lean 4 verification · M41 / 形式化核验

[English overview](README.md) · [中文首页](README.zh-CN.md) · [Equation index](verification/correspondence.csv) · [Declaration catalogue](verification/declarations.csv) · [Reproduction](REPRODUCE.md)

## Joint theorem / 联合定理

Start with [RTwo.CAR.uniform_integrated](Lean/CARLiteral.lean#L30-L84). Its eight constants are quantified **before** the finite system. Once the model and coupling are fixed, the theorem supplies a ground energy and **one unitary**. The vector, spectral set, sector, temperature and response experiment are quantified inside the conclusions. No gap of the interacting many-body Hamiltonian appears in the hypotheses.

[分级体系联合定理](Lean/CARLiteral.lean#L30-L84)在有限系统之前选定八个常数。指定模型和耦合后，定理给出基态能量及**同一个酉变换**。向量、谱集、扇区、温度与响应实验均在结论中量化。前提不含相互作用多体哈密顿量的谱隙。

| Result | Lean statement | Scope / 适用范围 |
|---|---|---|
| I · Energy / 能量 | [All vectors](Lean/CARLiteral.lean#L75) | Quadratic forms, including energy superpositions / 含跨能量叠加态 |
| II · Embedding / 嵌入 | [Zero leakage](Lean/CARLiteral.lean#L76) | Strict upper endpoint, not inferred from I / 上端点严格开，不由 I 单独推出 |
| III · Spectrum / 谱对应 | [Projectors](Lean/CARLiteral.lean#L77-L79) · [Sectors](Lean/SectorExact.lean#L14-L22) | Subsets below the cutoff; sector projectors in the generated symmetry algebra / 阈值以下的谱集；扇区投影属于对称性生成的代数 |
| IV · Thermodynamics / 热力学 | [Ratio](Lean/AbsorbRatio.lean#L15-L19) · [Density](Lean/SpinActivity.lean#L44-L49) | Full traces, $`\beta\ge 1`$; density for nonempty systems / 全空间热迹，密度要求系统非空 |
| V · Response / 响应 | [Response predicate](Lean/FullWindows.lean#L38-L45) · [Word bound](Lean/UniformWords.lean#L34-L46) | Valid probes and a strict spectral margin; quantitative dependence on the margin / 探针须合规，误差显含正谱裕量 |

The two model interfaces and the order of construction are distinct:

- **Spins.** [RTwo.Spin.uniform_graph](Lean/UniformGraph.lean#L17-L58) uses product coordinates, one-site form bounds and self-adjoint finite-range blocks. The [geometry](Lean/IslandMetric.lean#L10-L28) permits disconnected finite systems with the prescribed ball growth.
- **Graded systems.** [Inputs](Lean/CARLiteral.lean#L30-L52) include the product dimension, local unital star-algebra maps, parity projections and [graded commutation](Lean/CARWords.lean#L13-L24). Perturbations are even and have bounded per-site interaction strength. This interface takes a representation as input; it does not construct a Fock representation from generators. The [generator estimate](Lean/IntegratedNet.lean#L34-L44) controls the integrated local norm on the half-line and the limits of regional evolutions in both directions.
- **Construction order.** [RTwo.CAR.uniform_integrated_order](Lean/CARLiteralOrder.lean#L17-L71) takes an arbitrary fixed integer $`k\ge 2`$ before choosing the constants. [The factorization](Lean/CARLiteralOrder.lean#L49-L57) specifies the physical first turn at nonzero coupling and bounds the final rotation at order $`|\lambda|^k`$. For the joint conclusion including IV, the input order satisfies $`k\ge\max(3,p+1)`$ with [the degree $`p`$ fixed by growth](Lean/HeatDegree.lean#L12). The fixed-order theorem makes no thermal assertion. The two theorems do not require identical witnesses across different orders.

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

## Compression on the retained space / 保留子空间上的压缩

The [range formulation](Range/RangeModel.lean#L70-L110) identifies the retained space with the kernel of the bare Hamiltonian and computes the compressed operators on that space. It proves the projector and rank equalities inside the strict window, the rescaled counting bound for all energies, and full-trace inequalities for the actual compressed exponential. [Padding the complement by zero](Range/RangeSharp.lean#L28-L35) would add spurious weight to the partition function. [Removing the energy rescaling](Range/RangeSharp.lean#L37-L46) already fails on one site.

[固定阶版本](Range/RangeOrder.lean#L15-L119)只含非热结论。保留空间的配分函数不能以全空间零延拓后的指数迹代替。两条恢复定理的类型与主体入口在对齐宇宙参数后相同，见[环境输出](verification/range/environment.log#L1-L2)。外接证明依赖主体，主体不依赖外接证明。

## Manuscript review and formal scope / 论文审查与形式化范围

- **Earlier manuscripts.** Separate model-based reviews of the earlier manuscripts examined the construction and searched for counterexamples. The R1 review supported the main finite-volume results under their stated hypotheses. It identified the two response pitfalls above. The [current statement](paper/m41/letter.tex#L61-L69) specifies both commutation and the first-order gauge; [SM S6](paper/m41/sm_examples.tex#L21-L25) gives both examples. R1 review did not examine the M41 code.
- **M41.** A single model examined 63 segments, followed by author responses. No independent sign-off on correspondence between the complete current manuscript and its Lean formulation is recorded. These reviews are not journal peer review.
- **Reading revision.** The [relative-form comparison and reverse-bound example](paper/m41/sm_energy.tex#L37-L45) were added after the formal run. They are mathematical discussion, not additional claims checked by that run.

早期稿已有模型独立复推和反例检验。R1 的结论支持其明示假设下的主要定理，指出了放宽探针条件和任意更换一阶规范的风险；它没有审核 M41 代码。M41 的 63 份分段意见来自同一模型，已有逐项作者回应。当前全文与 Lean 命题是否逐项对应，尚未取得独立终审认可。S4 新增的文献对照与反向界反例晚于本次形式化核验。

The [bilingual index](verification/correspondence.csv) links 67 numbered equations to 374 declaration references. `model`, `result`, `component`, `alternative` and `example` distinguish hypotheses, formal conclusions, proof ingredients, alternative routes and model calculations. For example, the [shifted denominator](Lean/Rayleigh.lean#L83) is an alternative implementation of the extremal argument. The [exchange ring](Lean/RingComplex.lean#L36) is now included. The index is a navigation aid rather than a proof of translation.

## Rebuild and evidence / 构建与核验记录

| Layer | Kernel replay | Explicit declarations | Inputs |
|---|---|---|---|
| Core / 主体 | [551 modules](verification/replay.log) | [2,752 named proofs](verification/declarations.csv) · [axiom output](verification/signatures.log) | [Source digest](verification/snapshot.json) · [lockfile](Lean/lake-manifest.json) · [revisions](verification/dependencies.csv) |
| Retained space / 保留空间 | [17 modules](verification/range/replay.log) | [107 proofs and 22 definitions or abbreviations](verification/range/inventory.csv) · [signatures](verification/range/signatures.log) | [Source digests](Range/sources.sha256) |

The [core build](verification/build.log) started without project objects and used pinned upstream dependencies and caches. The [add-on](verification/range/build.csv) was built against that core. The source inventory includes `ROne.mem_ball` and `RTwo.mem_cell`. The recorded axiom sets are contained in `propext`, `Classical.choice`, `Quot.sound`. These sets do not replace the model hypotheses in the theorem statements.

The [export catalogue](verification/export/logic.csv) covers 6,957 project logical declarations. Columns H through RL give dependency distances from [seven named roots](verification/export/roots.csv); an empty field means unreachable. The [readback](verification/export/readback.log) compared the export to the original environment, including 55,889 constants in total. [Eight generated runtime implementations](verification/export/runtime.csv) have no incoming logical references. [Five checker runs](verification/export/checkers.csv) accepted the same proof stream. [Substitution controls](verification/export/substitutions.csv) distinguish type rejection from the separate [identity check](verification/export/identity.csv). Binary checkers and the full export stream are not part of this distribution.

主体在锁定上游依赖及缓存下从空项目构建。外接模块另行构建并逐模块回放。共 2,859 条具名证明，连同定义、自动生成的逻辑项等共 6,957 项。五种检查程序配置处理的是同一证明流；它们不代表五名独立审稿人。导出核对和替换试验为归档记录；公开复现脚本执行的是源码构建、公理检查与项目内核回放。详见[复现协议](REPRODUCE.md)。
