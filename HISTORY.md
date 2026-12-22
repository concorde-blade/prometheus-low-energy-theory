# 研究稿修订与形式化范围 / Revision history and scope

[中文首页](README.zh-CN.md) · [English overview](README.md) · [形式化范围](VERIFICATION.md) · [归档版本](https://github.com/concorde-blade/prometheus-low-energy-theory/releases/tag/v0.1.0-preview.1)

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

本版本只分发 M08 的源代码，并非上述各阶段的累加包。后续形式化结果必须以新的固定版本及相应证明范围说明另行发布。  
Only M08 source files are distributed here. Earlier milestones describe the development of this snapshot, not additional independent verifications.
