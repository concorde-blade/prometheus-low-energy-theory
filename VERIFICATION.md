# 形式化命题与证据范围 / Formal verification scope

[中文首页](README.zh-CN.md) · [English overview](README.md) · [公式逐项索引](verification/correspondence.csv) · [Lean 声明索引](verification/declarations.csv) · [顶层声明](Lean/FromIncrements.lean#L17-L83) · [复核命令](REPRODUCE.md)

**核验单位为带类型及明示前提的 Lean 声明。** 通过内核回放并不证明手稿的所有物理假设足以实例化这些声明。该版本尚未完成对同版手稿与形式化工程的联合独立审查。

**The unit of verification is a Lean declaration with its explicit hypotheses.** Kernel replay does not establish that the microscopic hypotheses of the manuscript instantiate these declarations. Independent final review of the complete manuscript and formalization together remains outstanding.

## 1. 归档对象 / Archived evidence

[冻结清单](verification/snapshot.json)及[公式索引](verification/correspondence.csv)仍指向[原匿名稿](paper/main.pdf)和[原补充材料](paper/supplement.pdf)。[署名版正文](paper/preprint.tex)和[补充材料](paper/preprint-supplement.tex)共用相同的数学源文件，公式编号与页码一致。署名更新未引入新的形式化结论。

The snapshot and equation index refer to the original anonymous documents. The credited edition uses the same mathematical inputs, equation numbering and page references. It adds no new verification claim.

- **构建与回放 / Build and replay.** 92 个项目模块。[构建记录](verification/build.log) · [内核回放](verification/replay.log)
- **声明 / Declarations.** 617 条具名 `theorem` 或 `lemma`，含辅助及私有引理；不计结构体、定义和自动生成声明。这不是独立物理命题数。
- **公理依赖 / Axiom dependencies.** 每条声明的打印结果为 `propext`、`Classical.choice`、`Quot.sound` 的子集。[审计输入](verification/Audit.lean) · [审计输出](verification/signatures.log)
- **固定依赖 / Pinned dependencies.** [Lean 4.37.1](Lean/lean-toolchain) · [Mathlib 58f6e1abecd1](verification/versions.txt) · [完整依赖锁](Lean/lake-manifest.json)
- **源文件集合摘要 / Source digest.** SHA-256 前缀 `c18f298675d7`。[完整摘要及计算方法](verification/snapshot.json#L4-L5)

本次归档从空的项目构建目录复编，使用预先取得的固定版本依赖；没有复用项目的 `.olean`。发布前另在隔离副本中复编，检查逐声明公理依赖并回放全部 92 个项目模块。未回放上游依赖，未采用另一种定理证明器交叉验证。所列公理是内核依赖，不是数学命题的全部前提。

The archival build and a separate prepublication rebuild used empty project build directories and previously obtained, revision-checked dependencies. Both covered the 92 project modules, not the transitive dependencies. The axiom lists are not lists of mathematical hypotheses. No second independent proof assistant is implied.

## 2. 顶层形式化命题 / Principal conditional result

[RTwo.from_increments](Lean/FromIncrements.lean#L17-L83) 取有限维复 Hilbert 空间上自伴算符 `A`，给定的预旋转酉算符 `V` 及下列数据。代码中的 `A` 对应手稿的总哈密顿量，而非截断参数；`W` 是末级酉旋转，对应补充材料中的 $`\mathcal{W}`$，不同于多时比较中的等距嵌入 $`W`$。

- **[17–25](Lean/FromIncrements.lean#L17-L25)** — 正小耦合条件、统一参数、局域网、球增长、联合谱分解及格点能级范围。Positive small coupling, uniform data, local net, volume growth and joint site resolution.
- **[26–34](Lean/FromIncrements.lean#L26-L34)** — 降能算符的局域性、重数、框架恒等式、能量关系及滤波支撑。Local lowering rows, multiplicities, frame identity, energy relations and filter support.
- **[35–42](Lean/FromIncrements.lean#L35-L42)** — `D` 与 `L` 的局域性、局部核对易关系、`cost` 及 `rot`。Reference and rotated interactions, local kernel commutation, contact norm and rotated-Hamiltonian identity.
- **[43–49](Lean/FromIncrements.lean#L43-L49)** — `refSize`、`diffSize`、`propSize`：参考滤波、双路径之差和固定频宽传播的相邻球增量界。Adjacent-ball differences for the reference, the difference of two paths and fixed-width propagation.

[结论第 50–83 行](Lean/FromIncrements.lean#L50-L83) 对同一组输入构造两组左逆、约束列与末级旋转，令 $`U=WV`$。第 73–76 行给出实际基态能量及任意向量二次型下界；第 77–83 行给出低能子空间包含、本征空间对应、阈值下实值谱函数及闭区间谱投影恒等式。取包含所有格点的列表对应文稿的全保留投影。零耦合另见 [RTwo.zero_coupling](Lean/Unperturbed.lean#L49)，其前提包括共同零态的存在。

The conclusion constructs two left inverses, the constraint column and a final rotation. The same $`U=WV`$ enters the all-vector form comparison and the exact low-window conclusions. The spectral calculus in this signature is real-valued. A list containing all sites gives the retained projection of the manuscript. The zero-coupling case is separate and assumes a common zero state.

## 3. 证明依赖与尚待形式化的环节 / Dependencies and outstanding steps

[加权输运 / Weighted transport](Lean/HilbertTransport.lean) · [有限球归约 / Ball reduction](Lean/ShellReduction.lean) · [谱投影 / Spectral projections](Lean/WindowProjection.lean)

- **微观实现 / Microscopic realization.** 局域矩阵单位、张量积或分级代数的构造、共同对称性及其体积一致性仍需从原始模型推出。The local input data, graded realization and symmetry conditions are not all derived from the microscopic assumptions.
- **动力学 / Dynamics.** [有限球分解](Lean/ShellReduction.lean)将给定的相邻球之差组织为局域层；不证明连续时间传播估计或 Gevrey 滤波的定量衰减。The telescoping identities do not establish the quantitative increments.
- **探测算符 / Detector.** [RTwo.detector_sharp](Lean/DetectorQuotient.lean#L70) 以平方估计和能量失配估计为条件，用正平移后的广义 Rayleigh 商处理严格违例。该实现与手稿中限制在正谱子空间的极值论证不同。The shifted quotient avoids assuming a maximizing vector of the singular unshifted problem.
- **多时响应 / Multi-time response.** [Reduction.operational](Lean/Words.lean#L172) 给出受假设约束的乘积估计，不提供局域单因子误差、规范选择或全部辅助寄存器物理实现。The physical one-factor hypotheses remain to be established.
- **热迹 / Thermal comparison.** [Reset](Lean/Reset.lean) 覆盖若干代数及标量不等式，包括插入论证所用的加权指数不等式；不含完整 CAR 表示、信道熵论证和 Gibbs 变分步骤。These lemmas are not the complete partition-function comparison.

## 4. 公式索引说明 / Equation index

[correspondence.csv](verification/correspondence.csv) 收录正文 (1)–(17) 和补充材料 (S1)–(S50)，位置由 LaTeX 标签与编译页码确定。`hypotheses` 为定义或前提；`conditional` 表示相应结果有带前提的形式化版本；`component` 表示仅有相关引理；`open` 表示本快照没有对应的完整推导；`example` 为解析示例及数值检验。`open` 指形式化尚缺，不是错误裁决。

The mapping links equation labels and PDF pages to relevant declarations. Status values distinguish hypotheses, conditional results, component lemmas, outstanding formalizations and examples. A link is a correspondence for review, not a machine-checked equivalence between natural language and Lean.
