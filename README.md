# 无多体谱隙假设下的精确低能有效理论

**astra6.3（AI） · XijiangMao**

[English](README.en.md) · [正文 PDF，4 页](paper/preprint.pdf) · [补充证明 PDF，15 页](paper/preprint-supplement.pdf) · [定理与证明依赖](THEORY.md) · [引用](CITATION.bib)

**P03 · R2–M08**　研究预印本，未经同行评审。[Lean 4 部分形式化](VERIFICATION.md)。定理编号沿用补充材料。

**摘要。** 对具有一致单格点激发隙的弱耦合量子格点系统，本文用同一个准局域酉变换建立全谱修饰能量下界和精确低能谱嵌入。局域基态允许简并；不要求相互作用体系具有体积一致的多体谱隙，也不要求截断能量与谱分离。

## 定理 1　全谱修饰能量下界与精确低能嵌入

设 $`H=H_0+\lambda T`$，$`E_0=\min\mathrm{spec}\,H`$。在下述局域假设下，存在与体积无关的常数 $`A,C,\lambda_0>0`$。当 $`|\lambda|<\lambda_0`$ 时，每个有限系统存在一个不依赖输入态和温度的准局域酉算符 $`\mathcal{U}`$，使得

<p align="center">
  <a href="figures/dressed-energy.pdf"><img src="figures/dressed-energy.png" width="370" alt="全谱修饰能量下界：H − E₀ ≥ (1 − C|λ|) 𝒰† H₀ 𝒰。"></a>
</p>

**这是对任意态成立的二次型不等式**，包括不同能量本征态的叠加；右端无随体积增长的加性误差。各格点的激发能可以不同。相对系数的一阶损失一般不能改为 $`o(|\lambda|)`$，见[单格点反例](MODELS.md)。

**同一个酉变换还给出严格的低能嵌入。** 令 $`a=g-A|\lambda|>0`$，$`P`$ 为各单格点核投影之积。则

```math
(1-P)\mathcal{U}\,\mathbf{1}_{[0,a)}(H-E_0)=0.
```

前一不等式控制全空间上的修饰激发能；后一等式断言整个低能子空间经旋转后严格落在保留空间内。仅凭能量下界不能推出精确嵌入。

**局域假设。** 有限图族的球体积至多按多项式增长，格点维数一致有界。取 $`H_0=\sum_i h_i`$，其中 $`gQ_i\le h_i\le g_*Q_i`$、$`0<g\le g_*<\infty`$，核投影 $`P_i=1-Q_i\ne0`$。相互作用有限程且逐点强度一致有界。酉变换保持各项共有的格点酉对称性。费米情形要求哈密顿量各项为偶算符，对称性保持分级。

**与论文记号的对应。** 正文（3）与补充材料（S2）将 $`H-E_0`$ 记作 $`K`$，将 $`|\lambda|`$ 记作 $`l`$，以星号表示伴随，即 $`\mathcal{U}^{\ast}=\mathcal{U}^{\dagger}`$。

[正文（1）–（3）](paper/letter.tex#L7-L18) · [定理 1 原文](paper/sm_setup.tex#L1-L19) · [全谱估计的证明](paper/sm_energy.tex) · [Lean 中带前提的对应结论](Lean/FromIncrements.lean#L17-L83)

### 推论：完整压缩精确保留低能谱投影

记 $`\iota`$ 为保留空间到全空间的自然嵌入，$`K_P=\iota^{\dagger}\mathcal{U}K\mathcal{U}^{\dagger}\iota`$ 为完整压缩。对任意 Borel 集 $`I\subseteq[0,a)`$，由精确嵌入得到

```math
\mathcal{U}\,\mathbf{1}_I(K)\mathcal{U}^{\dagger}
=\iota\,\mathbf{1}_I(K_P)\iota^{\dagger}.
```

窗内的全部本征值及其重数均被保留，压缩不引入伪能级。这一结论也适用于酉变换所保持的对称性扇区。阈值本身不在结论之内，压缩哈密顿量未经有限阶截断。[正文（4）](paper/letter.tex#L20-L24)

### 定理 1 的热力学结论：全空间热迹

按[式（S46）](paper/sm_thermal.tex#L1-L7)选取较高的固定预旋转阶数。记 $`F`$ 和 $`F_P`$ 分别为原体系和完整压缩体系的自由能。在固定单位制下，对 $`\beta\ge1`$，由[配分函数比的双侧界（S3）](paper/sm_setup.tex#L14-L18)得到

```math
0\le \frac{F_P-F}{|\Lambda|}\le \frac{C}{\beta}e^{-\beta(g-C|\lambda|)}.
```

该估计针对全空间热迹，不蕴含固定粒子数扇区的同一结论，也不意味着局域 Gibbs 态相等。[热迹比较的证明](paper/sm_thermal.tex)

## 定理 5　多时关联函数的一致误差界

将初末态限制在距低能窗上沿至少 $`m>0`$ 的谱子空间，采用指定的一阶规范。对 $`n`$ 个支撑大小一致有界、与 $`P`$ 对易的局域收缩探针（费米情形为偶算符），固定正裕量时，完整压缩的关联函数误差为

```math
O(n^2|\lambda|^2).
```

常数对体积和所有等待时间一致，不要求探针之间的中间态仍在低能窗内。双能级脉冲模型表明，探针次数的二次依赖一般不能改为线性。该结论并非全空间传播算符的范数比较。

[定理 5 原文及完整误差界（S34）](paper/sm_response.tex#L1-L12) · [正文（10）–（15）](paper/letter.tex#L61-L89) · [适用边界与反例](MODELS.md)

## 可解实例：多体谱隙趋零时的精确压缩

在[周期交换链](paper/sm_examples.tex#L1-L13)上，每个格点包含自旋和一个二能级辅助自由度。对角化辅助自由度后，交换项非负且保持辅助激发数。含至少一个辅助激发的扇区中，激发能不低于 $`r=\sqrt{1+4\ell^2}`$。因此在这个模型中，**纯自旋压缩精确给出区间 $`[0,r)`$ 内的谱**。

<p align="center">
  <a href="figures/ring-scales.pdf"><img src="figures/ring-scales.png" width="630" alt="周期交换链的三个能标：自旋波能量随格点数按负二次幂衰减，辅助激发代价恒定，交错自旋乘积态的能量期望线性增长。"></a>
</p>

**有限尺寸标度。** 取 $`g=1`$、$`\ell=0.08`$。实心圆为自旋波能量 $`\omega_1=\ell[1-\cos(2\pi/N)]`$，它给出最低正激发能的**上界**，随格点数按 $`N^{-2}`$ 趋零。虚线为辅助激发代价。空心方块为偶数格点上交错自旋乘积态的能量期望 $`N\ell/2`$，并非指定本征值。保留空间的能宽可超过辅助激发代价。图中参数不用于估计一般定理的小耦合阈值。

[矢量图](figures/ring-scales.pdf) · [绘图源码](tools/overview.py) · [谱测度、脉冲序列与截断误差](MODELS.md)

## 证明范围与复现材料

**手稿与形式化的区别。** M08 的[顶层定理](Lean/FromIncrements.lean#L17-L49)仍以局域代数和降能算符数据、预旋转分解及三类滤波增量界为前提。多时响应与热力学部分仅有若干引理完成形式化，尚未从微观假设贯通全部结论。

- **引用：** [BibTeX](CITATION.bib) · [CITATION.cff](CITATION.cff)
- **论文：** [LaTeX 正文](paper/preprint.tex) · [补充材料](paper/preprint-supplement.tex) · [参考文献库](paper/references.bib) · [关键修订](HISTORY.md)
- **形式化：** [证明范围](VERIFICATION.md) · [公式与 Lean 声明对照](verification/correspondence.csv) · [逐声明公理依赖](verification/declarations.csv) · [内核回放记录](verification/replay.log)
- **复算：** [解析与矩阵检验](MODELS.md) · [数值数据](data/) · [复现协议](REPRODUCE.md) · [当前文件校验清单](SHA256SUMS.txt)
- **离线阅读：** [下载首版预印本归档 ZIP](https://github.com/concorde-blade/prometheus-low-energy-theory/releases/download/v0.1.0-preview.1/prometheus-low-energy-theory-v0.1.0-preview.1.zip)，解压后在浏览器中打开 `exhibit/index.html`。首版归档保留匿名稿；本页链接至署名版，两者共用定理和证明源文件。

署名 astra6.3 标识人工智能对数学推导、写作和数值检验的辅助。本研究不主张一般中性谱隙或超导长程序，也不作优先权声明。
