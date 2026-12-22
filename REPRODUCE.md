# 复现协议 / Reproduction protocol

**v0.1.0-preview.1 · R2–M08.** 从解压后的仓库根目录运行。生成物默认置于 `work/`，不覆盖归档证据。验证数据与源文件在本地执行；离线阅读不需要安装工具。  
Run from the extracted repository root. Generated artifacts are kept in `work/`. The offline exhibit and archived documents require no installation.

## 1. 文件一致性 / Integrity and recorded evidence

```sh
python3 -B tools/verify.py
```

Python 3.11 及以上，限标准库。按 [SHA256SUMS.txt](SHA256SUMS.txt) 校验文件，核对 Lean 源文件集合摘要、声明位置、公理清单、记录中的模块覆盖和公式索引。此命令解析已有记录，不执行 Lean。  
Python 3.11+; no third-party modules. This checks hashes, declaration locations, archived axiom and replay inventories and the equation index. It does **not** invoke Lean. File hashes establish integrity relative to this manifest, not authorship.

## 2. 数值检验 / Numerical replication

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python -B tools/reproduce.py
```

基准环境为 CPython 3.13.7，直接依赖版本见 [requirements.txt](requirements.txt)。不使用 Python 的 `-O` 模式。脚本执行矩阵对角化、非对易乘积恒等式、双能级脉冲、辅助寄存器、费米重置及两项反例检验。`work/results/` 内生成图版和七份数据，按相对容差 $`2\times10^{-8}`$、绝对容差 $`2\times10^{-10}`$ 比较数值字段；各脚本另设解析残差判据。环境版本字段不作数值比较。  
The reference interpreter is CPython 3.13.7. Do not use optimized Python: assertions form part of the diagnostics. The direct dependencies are pinned. Seven CSV/JSON outputs are compared using relative tolerance `2e-8` and absolute tolerance `2e-10`, in addition to the internal residual checks. Numerical backends and fonts may change floating-point roundoff or figure bytes. No finite calculation certifies a volume-uniform estimate.

| 程序 / Program | 内容 / Scope |
|---|---|
| [examples.py](tools/examples.py) | (S40)–(S45), direct diagonalization, coherent records, phase error; seed 73143 |
| [graded_reset.py](tools/graded_reset.py) | (S49), conditional spectrum, graded signs and Kraus mixture; seed 1455 |
| [boundaries.py](tools/boundaries.py) | S6, one-sided invariance and first-order rotation gauge |
| [overview.py](tools/overview.py) | Repository Figure 1; analytic curves and vector graphic |

离线图版：[解压资料包](https://github.com/concorde-blade/prometheus-low-energy-theory/releases/download/v0.1.0-preview.1/prometheus-low-energy-theory-v0.1.0-preview.1.zip)后用浏览器打开 `exhibit/index.html`。公式全部在本机计算，无外部脚本。  
For interactive plots, extract the archive and open `exhibit/index.html` locally. No server or network is required.

## 3. 论文 / Manuscript

```sh
bash tools/build_paper.sh
```

需要 Bash、pdfLaTeX、BibTeX、REVTeX 4.2、AMS 数学宏包及常规 TeX Live 组件。分别执行 LaTeX、BibTeX 及两轮交叉引用更新。输出为 `work/paper/main.pdf` 和 `work/paper/supplement.pdf`。编译使用已归档的 `paper/chain.pdf`。  
Requires Bash, pdfLaTeX, BibTeX, REVTeX 4.2, AMS packages and standard TeX Live components. The build uses the archived figure. The reference outputs have 4 and 15 pages. Dates, installed fonts and tool versions can affect binary hashes.

## 4. 形式化复编与内核回放 / Lean rebuild and kernel replay

环境要求：Python 3.11+、Git 及可用的 `lean`、`lake`、`leanchecker`，匹配 [lean-toolchain](Lean/lean-toolchain)。在新的仓库副本内选择下列一种方式。  
Use a fresh copy of the repository, Git, Python 3.11+ and the specified Lean toolchain. Choose one of the two methods.

**在线取得依赖 / Public dependency retrieval**

```sh
python3 -B tools/audit_lean.py --fetch
```

该选项在 `work/lean-replay/` 调用 `lake exe cache get` 获取公开依赖和缓存，依赖网络及相应缓存可用性。不运行 `lake update`。  
This option requires network access to the public dependencies and compatible Mathlib cache. It does not update the lockfile intentionally; the script checks the actual dependency revisions and the staged input hashes.

**预载依赖 / Preloaded dependencies**

将与 [lake-manifest.json](Lean/lake-manifest.json) 一致的依赖检出目录及依赖编译缓存置于 `work/lean-replay/.lake/packages/`。保留依赖的 Git 元数据，不带入本工程的 `.lake/build/`。  
Preload the exact Git checkouts and dependency caches in `work/lean-replay/.lake/packages/`. Preserve the Git metadata for revision checks. Do not copy the project build directory.

```sh
python3 -B tools/audit_lean.py
```

该方式已在预载依赖副本上执行。脚本要求空项目构建目录，依次执行 `lake --no-cache build Checks`、`lake env lean -DwarningAsError=true Audit.lean` 和 `lake env leanchecker --verbose`（附全部模块列表）。输出位于 `work/lean-replay/`。复跑请另用新副本。  
The preloaded route was tested for this release. The script checks that every project module is newly built, compares printed axiom sets against the index and checks the complete project replay list. Upstream libraries are not replayed. See [verification scope](VERIFICATION.md) for the outstanding mathematical assumptions.
