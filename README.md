# 无多体谱隙假设下的精确低能有效理论

[English](README.en.md) · [正文 PDF，4 页](paper/main.pdf) · [补充证明 PDF，15 页](paper/supplement.pdf) · [定理与证明依赖](THEORY.md) · [复现协议](REPRODUCE.md)

**P03 · R2–M08**　研究预印本，未经同行评审。[Lean 4 部分形式化](VERIFICATION.md)。

**摘要。** 对具有一致单格点激发隙的弱耦合量子格点系统，本文构造**同一个准局域酉变换**，既精确保留指定低能窗内的全部能级及其重数，又在整个希尔伯特空间上给出修饰激发能下界。局域基态允许简并；不假设相互作用体系有体积一致的多体谱隙，也不要求截断能量与谱分离。

## 主定理：精确低能嵌入与全谱二次型下界

**（1）模型。** 设 $`H=H_0+\lambda T`$，$`H_0=\sum_i h_i`$。单格点项满足 $`gQ_i\le h_i\le g_*Q_i`$，$`0<g\le g_*<\infty`$。令 $`P_i=1-Q_i`$ 为非零核投影，$`P=\prod_i P_i`$。记 $`K=H-E_0`$，其中 $`E_0`$ 为基态能，$`\ell=|\lambda|`$。

在[球体积至多按多项式增长、格点维数一致有界的有限图族](paper/sm_setup.tex#L1-L7)上，取有限程且逐点强度一致有界的相互作用。费米情形要求各项为偶算符，对称性保持分级。当 $`\ell`$ 充分小时，每个系统存在与输入态无关的准局域酉算符 $`\mathcal{U}`$，保持各项共有的格点酉对称性。取 $`a=g-A\ell>0`$，常数 $`A,C`$ 不依赖体积或多体能级间距。

**（2）精确低能嵌入。** 严格低于阈值的整个谱子空间经旋转后都落在保留空间内：

```math
(1-P)\mathcal{U}\,\mathbf{1}_{[0,a)}(K)=0.
```

**（3）全谱二次型下界。** 对任意向量，包括不同能量本征态的叠加，均有

```math
K\ge (1-C\ell)\mathcal{U}^{\ast}H_0\mathcal{U}.
```

**（4）低能谱投影恒等式。** 令 $`\iota`$ 为保留空间到全空间的自然嵌入，$`K_P=\iota^{\ast}\mathcal{U}K\mathcal{U}^{\ast}\iota`$ 为完整压缩。对任意 Borel 集 $`I\subseteq[0,a)`$，

```math
\mathcal{U}\,\mathbf{1}_I(K)\mathcal{U}^{\ast}
=\iota\,\mathbf{1}_I(K_P)\iota^{\ast}.
```

式（4）由式（2）推出。压缩在窗内既不遗漏本征态，也不引入伪能级。单凭式（3）不能推出式（2）；阈值本身不在结论之内。这里不对压缩哈密顿量作有限阶截断。

[正文（1）–（4）](paper/letter.tex#L7-L24) · [补充材料（S1）–（S3）](paper/sm_setup.tex#L1-L21) · [构造与估计](THEORY.md) · [形式化命题及其前提](Lean/FromIncrements.lean#L17-L83)

## 可解实例：多体谱隙趋零时的精确压缩

在[周期交换链](paper/sm_examples.tex#L1-L13)上，每个格点包含自旋和一个二能级辅助自由度。对角化辅助自由度后，交换项非负且保持辅助激发数。含至少一个辅助激发的扇区中，激发能不低于 $`r=\sqrt{1+4\ell^2}`$。因此在这个模型中，**纯自旋压缩精确给出区间 $`[0,r)`$ 内的谱**。

<p align="center">
  <a href="figures/ring-scales.pdf"><img src="figures/ring-scales.png" width="630" alt="周期交换链的三个能标：自旋波能量随格点数按负二次幂衰减，辅助激发代价恒定，交错自旋乘积态的能量期望线性增长。"></a>
</p>

**有限尺寸标度。** 取 $`g=1`$、$`\ell=0.08`$。实心圆为自旋波能量 $`\omega_1=\ell[1-\cos(2\pi/N)]`$，它给出最低正激发能的**上界**，随格点数按 $`N^{-2}`$ 趋零。虚线为辅助激发代价。空心方块为偶数格点上交错自旋乘积态的能量期望 $`N\ell/2`$，并非指定本征值。保留空间的能宽可超过辅助激发代价。图中参数不用于估计一般定理的小耦合阈值。

[矢量图](figures/ring-scales.pdf) · [绘图源码](tools/overview.py) · [谱测度、脉冲序列与截断误差](MODELS.md)

## 多时关联函数与低温自由能

**多时关联函数。** 初末态的能量支撑与阈值之间保留固定正裕量，酉变换采用指定的一阶规范。对 $`n`$ 个支撑大小一致有界、与 $`P`$ 对易的局域收缩探针（费米情形为偶算符），完整压缩的关联函数误差为 $`O(n^2\ell^2)`$，常数对体积及所有等待时间一致。双能级脉冲模型表明，探针次数的二次依赖一般不能改为线性。[正文（10）–（15）](paper/letter.tex#L61-L89) · [反例与适用条件](MODELS.md)

**全空间热迹。** 按[式（S46）](paper/sm_thermal.tex#L1-L7)选取较高的固定预旋转阶数。记 $`F`$ 和 $`F_P`$ 分别为原体系和完整压缩体系的自由能。在固定单位制下，对 $`\beta\ge1`$，由配分函数比的双侧界得到

```math
0\le \frac{F_P-F}{|\Lambda|}\le \frac{C}{\beta}e^{-\beta(g-C\ell)}.
```

这一估计针对全空间热迹，不蕴含固定粒子数扇区的相同结论，也不意味着局域 Gibbs 态相等。[式（S3）及其证明](paper/sm_thermal.tex)

## 证明范围与复现材料

**手稿与形式化的区别。** M08 的[顶层定理](Lean/FromIncrements.lean#L17-L49)仍以局域代数和降能算符数据、预旋转分解及三类滤波增量界为前提。多时响应与热力学部分仅有若干引理完成形式化，尚未从微观假设贯通全部结论。

- **论文：** [LaTeX 正文](paper/main.tex) · [补充材料](paper/supplement.tex) · [BibTeX](paper/references.bib) · [关键修订](HISTORY.md)
- **形式化：** [证明范围](VERIFICATION.md) · [公式与 Lean 声明对照](verification/correspondence.csv) · [逐声明公理依赖](verification/declarations.csv) · [内核回放记录](verification/replay.log)
- **复算：** [解析与矩阵检验](MODELS.md) · [数值数据](data/) · [复现协议](REPRODUCE.md) · [当前文件校验清单](SHA256SUMS.txt)
- **离线阅读：** [下载首版预印本归档 ZIP](https://github.com/concorde-blade/prometheus-low-energy-theory/releases/download/v0.1.0-preview.1/prometheus-low-energy-theory-v0.1.0-preview.1.zip)，解压后在浏览器中打开 `exhibit/index.html`。首版归档不随本页修订。

手稿披露了人工智能工具在数学推导、写作和数值检验中的使用。本研究不主张一般中性谱隙或超导长程序，也不作优先权声明。
