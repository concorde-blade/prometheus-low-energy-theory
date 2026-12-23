# 复现协议 / Reproduction protocol

[中文首页](README.zh-CN.md) · [English overview](README.md) · [形式化范围](VERIFICATION.md) · [原始预印本归档](https://github.com/concorde-blade/prometheus-low-energy-theory/releases/tag/v0.1.0-preview.1)

**M41 · research preview.** Run from the root of a fresh checkout or extracted release. The numerical and formal scripts write to `work/`; leave archived evidence intact. 以同一预发布版的源码、依赖锁和清单为准。请勿混用不同版本的构建产物。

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

离线图版：[下载 M41 资料包](https://github.com/concorde-blade/prometheus-low-energy-theory/releases/download/v0.1.0-preview.3/prometheus-low-energy-theory-v0.1.0-preview.3.zip)，解压后用浏览器打开 `exhibit/index.html`。公式全部在本机计算，无外部脚本。

For interactive plots, extract the archive and open `exhibit/index.html` locally. No server or network is required.

## 3. 论文 / Manuscript

`bash tools/build_paper.sh`

需要 Bash、pdfLaTeX、BibTeX、REVTeX 4.2、AMS 宏包及 `standalone`。本次匿名阅读版为[正文](paper/m41/main.pdf) 4 页及[补充材料](paper/m41/supplement.pdf) 18 页。排印入口为 [main.tex](paper/m41/main.tex) 和 [supplement.tex](paper/m41/supplement.tex)，输出在 `work/paper/m41/`。

The script builds the current M41 reading revision (4 + 18 pages) under `work/paper/m41/`. It also rebuilds the older [credited R2 paper](paper/preprint.pdf), its [supplement](paper/preprint-supplement.pdf), the earlier anonymous edition, and the [stand-alone energy inequality](figures/dressed-energy.tex) under `work/paper/`. The two editions have different supplemental pagination. Fonts and toolchain versions can change PDF bytes.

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

两种方式均先在 `work/lean-replay/` 编译 551 个主体模块，执行 [Audit.lean](verification/Audit.lean) 与 [ReplayRoots.lean](verification/ReplayRoots.lean)，再以 [build_range.py](tools/build_range.py) 在 `work/range-replay/` 构建 17 个外接模块并检查公理、入口类型与回放记录。需要开启 Python 断言。每次从新副本开始，不复用本项目的编译对象。

Both options use `lake --no-cache build Checks`, followed by the axiom driver and `lake env lean -j2 -DwarningAsError=true ReplayRoots.lean`. The range driver compiles the additional modules against that build, tests type recovery and replays them. Keep Python assertions enabled. Use a fresh checkout for each run. The exact dependency revisions and Lean version are checked. Upstream libraries are not replayed.

The [snapshot digest](verification/snapshot.json) hashes the concatenated lowercase SHA-256 digests of the 551 modules and three build inputs, sorted by file name. The [range manifest](Range/sources.sha256) lists the 17 additional modules in build order. The entry points and private work directories of the original build were adapted to this public layout; the mathematical source files are unchanged. `tools/verify.py` checks the archived export summaries; it does not regenerate the original proof stream or invoke the five checker configurations.
