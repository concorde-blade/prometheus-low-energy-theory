# 复现协议 / Reproduction protocol

[中文首页](README.zh-CN.md) · [English overview](README.md) · [形式化范围](VERIFICATION.md) · [原始预印本归档](https://github.com/concorde-blade/prometheus-low-energy-theory/releases/tag/v0.1.0-preview.1)

**Lean M33 · 论文 R2–M08。** 本次更新保留署名阅读版及其公式编号。请在同一版本的仓库或下载包根目录运行，使用随附清单。复算输出写入 `work/`，不覆盖归档记录。

**Lean M33 · paper R2–M08.** Run from the root of one checkout or release archive, with its own manifest. This release updates the Lean project and the equation index, not the mathematical text of the public reading edition. Generated files go to `work/`.

## 1. 文件一致性 / Integrity and recorded evidence

`python3 -B tools/verify.py`

Python 3.11 及以上，限标准库。按 [SHA256SUMS.txt](SHA256SUMS.txt) 校验文件，核对 Lean 源文件集合摘要、声明位置、公理清单、记录中的模块覆盖和公式索引。此命令解析已有记录，不执行 Lean。

Python 3.11+; no third-party modules. This checks hashes, declaration locations, archived axiom and replay inventories and the equation index. It does **not** invoke Lean. File hashes establish integrity relative to this manifest, not authorship.

## 2. 数值检验 / Numerical replication

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip \
  install \
  -r requirements.txt
python -B \
  tools/reproduce.py
```

基准环境为 CPython 3.13.7，直接依赖版本见 [requirements.txt](requirements.txt)。不使用 Python 的 `-O` 模式。脚本执行矩阵对角化、非对易乘积恒等式、双能级脉冲、辅助寄存器、费米重置及两项反例检验。`work/results/` 内生成图版和七份数据，按相对容差 $`2\times10^{-8}`$、绝对容差 $`2\times10^{-10}`$ 比较数值字段；各脚本另设解析残差判据。环境版本字段不作数值比较。

The reference interpreter is CPython 3.13.7. Do not use optimized Python: assertions form part of the diagnostics. The direct dependencies are pinned. Seven CSV/JSON outputs are compared using relative tolerance `2e-8` and absolute tolerance `2e-10`, in addition to the internal residual checks. Numerical backends and fonts may change floating-point roundoff or figure bytes. No finite calculation certifies a volume-uniform estimate.

- [examples.py](tools/examples.py) — （S40）–（S45），矩阵对角化、相干测量记录与相位误差。Direct diagonalization, coherent records and phase error; seed 73143.
- [graded_reset.py](tools/graded_reset.py) — （S49），条件谱、分级符号与 Kraus 混合。Conditional spectrum, graded signs and Kraus mixture; seed 1455.
- [boundaries.py](tools/boundaries.py) — S6，探针对易条件与一阶规范的反例。Counterexamples for one-sided invariance and a change of gauge.
- [overview.py](tools/overview.py) — 解析图形。单独运行下列命令生成[交换链能标图](figures/ring-scales.pdf)、[三联图](figures/overview.pdf)及其分图。Run this command for the finite-size scaling plot, the three-panel figure and the individual panels.

`python -B tools/overview.py`

### 首页四图 / Overview figures

`python -B tools/readme_figures.py`

[绘图源码 / Source](tools/readme_figures.py) · [图 1 / Window](figures/spectral-window.pdf) · [图 2 / Filters](figures/filter-transport.pdf) · [图 3 / Dependencies](figures/proof-dependencies.pdf) · [图 4 / Models](figures/ring-pulses.pdf)

图 1–3 为谱对应、滤波构造和证明依赖关系的示意图，不是数值谱。图 4a 按式（S43）的解析色散关系计算，[表中](figures/ring-scales.csv)列出首个非零动量的自旋波能量、辅助激发代价和交错乘积态能量期望。图 4b 读取[脉冲概率](data/figure_cycles.csv)，逐点核对式（S45）。两例均取单位局域隙和 0.08 的正耦合。所有输出写到 `work/results/`。

Figures 1–3 are schematics, not numerical spectra. Figure 4a uses the exchange ring of (S43) with even sizes 4 through 256 in powers of two. Figure 4b checks all 21 archived pulse probabilities against (S45). Both use unit on-site gap and positive coupling 0.08. The script writes four vector PDFs, monochrome light/dark PNGs, narrow layouts for Figures 2–4 and a ring table under `work/results/`. The full reproduction command also checks the ring table against the archived values. The first anonymous archive predates these overview figures.

离线图版：[下载 M33 资料包](https://github.com/concorde-blade/prometheus-low-energy-theory/releases/download/v0.1.0-preview.2/prometheus-low-energy-theory-v0.1.0-preview.2.zip)，解压后用浏览器打开 `exhibit/index.html`。公式全部在本机计算，无外部脚本。

For interactive plots, extract the archive and open `exhibit/index.html` locally. No server or network is required.

## 3. 论文 / Manuscript

`bash tools/build_paper.sh`

需要 Bash、pdfLaTeX、BibTeX、REVTeX 4.2、AMS 宏包及 `standalone` 文档类。输出位于 `work/paper/`。两版均引用相同的 LaTeX 正文、证明、图和参考文献；只有署名和 PDF 元数据不同。

- **署名版 / Credited edition:** [preprint.pdf](paper/preprint.pdf) · [preprint-supplement.pdf](paper/preprint-supplement.pdf)
- **原匿名稿 / Anonymous archive:** [main.pdf](paper/main.pdf) · [supplement.pdf](paper/supplement.pdf)
- **独立公式图 / Stand-alone Eq. (3):** [LaTeX](figures/dressed-energy.tex) · [PDF](figures/dressed-energy.pdf) · [PNG](figures/dressed-energy.png)

The script runs pdfLaTeX and BibTeX for each entry point under `work/paper/`. Both editions have a four-page letter and a fifteen-page supplement. The overview now uses native math throughout. For separate reuse the script also compiles Eq. (3) with `standalone`; `pdftocairo`, if available, produces the PNG. Fonts, timestamps and tool versions can affect binary hashes.

## 4. 形式化复编与内核回放 / Lean rebuild and kernel replay

环境要求：Python 3.11+、Git 及可用的 `lean`、`lake`、`leanchecker`，匹配 [lean-toolchain](Lean/lean-toolchain)。在新的仓库副本内选择下列一种方式。

Use a fresh copy of the repository, Git, Python 3.11+ and the specified Lean toolchain. Choose one of the two methods.

**在线取得依赖 / Public dependency retrieval**

`python3 -B tools/audit_lean.py --fetch`

该选项在 `work/lean-replay/` 调用 `lake exe cache get` 获取公开依赖和缓存，依赖网络及相应缓存可用性。不运行 `lake update`。

This option requires network access to the public dependencies and compatible Mathlib cache. It does not update the lockfile intentionally; the script checks the actual dependency revisions and the staged input hashes.

**预载依赖 / Preloaded dependencies**

将与 [lake-manifest.json](Lean/lake-manifest.json) 一致的依赖检出目录及依赖编译缓存置于 `work/lean-replay/.lake/packages/`。保留依赖的 Git 元数据，不带入本工程的 `.lake/build/`。

Preload the exact Git checkouts and dependency caches in `work/lean-replay/.lake/packages/`. Preserve the Git metadata for revision checks. Do not copy the project build directory.

`python3 -B tools/audit_lean.py`

该方式已在预载依赖副本上执行。脚本要求空项目构建目录，依次执行 `lake --no-cache build Checks`、`lake env lean -DwarningAsError=true Audit.lean` 和 `lake env leanchecker --verbose`（附全部模块列表）。输出位于 `work/lean-replay/`。复跑请另用新副本。

The script checks that every project module is newly built, compares printed axiom sets against the index and checks the complete project replay list. Upstream libraries are not replayed. See [verification scope](VERIFICATION.md) for the precise model inputs and manuscript correspondence.

The source digest covers the 482 modules and the three build inputs under `Lean/`. The audit driver is separate. Its index includes two same-line `@[simp]` theorem declarations omitted by the previous scanner; see [snapshot metadata](verification/snapshot.json). This correction changes neither the project modules nor the theorem statements.

`Lean/` 的源集合摘要覆盖 482 个模块和 3 个构建输入。核验驱动单独计入清单。公开索引补录了两条与 `@[simp]` 同行的定理声明；这不改变任何项目模块或定理陈述。
