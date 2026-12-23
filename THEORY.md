# 模型假设、主要命题与证明依赖

[中文首页](README.zh-CN.md) · [English](THEORY.en.md) · [正文](paper/m41/main.pdf) · [补充材料](paper/m41/supplement.pdf) · [形式化范围](VERIFICATION.md)

本文档陈述 R2–M41 研究稿的数学内容。公式编号沿用正文与补充材料。M41 的对应命题与精确假设见 [Lean 形式化说明](VERIFICATION.md)。

## 1. 有限体积与一致性

在有限图族上，设 $`|B_r(i)|\le C_0(1+r)^d`$，$`d\ge1`$，格点维数不超过 $`D_*`$。各格点的半正定自伴算符 $`h_i`$ 具有非零核投影 $`P_i`$。记 $`Q_i=1-P_i`$，有 $`gQ_i\le h_i\le g_*Q_i`$，其中 $`0<g\le g_*<\infty`$。令 $`T_X=T_X^{\ast}`$，支撑直径一致有界，并满足 $`\sup_i\sum_{X\ni i}\|T_X\|\le J_*`$。费米情形采用分级局域代数，哈密顿量项与酉演化生成元均为偶算符。

对实耦合常数 $`\lambda`$，设 $`H_0=\sum_i h_i`$，$`H=H_0+\lambda T`$，$`T=\sum_X T_X`$，$`K=H-E_0`$，$`E_0=\min\mathrm{spec}\,H`$，$`P=\prod_iP_i`$，$`\ell=|\lambda|`$。一致常数可依赖上述局域参数及固定构造参数，不依赖格点数、相互作用体系的谱重数及正能级间距。有限体积的一致估计不等同于无穷体积动力学的存在性定理。

## 2. 定理 1：全谱修饰能量下界与严格低能窗

[补充材料 (S1)–(S3)](paper/m41/sm_setup.tex#L1-L21) 的主命题给出 $`A,C,\ell_0>0`$，使得对 $`0\le\ell<\ell_0`$，每个系统存在一个不依赖输入态和温度的准局域酉变换 $`\mathcal{U}`$。令 $`a=g-A\ell>0`$，则

```math
(1-P)\mathcal{U}\,\mathbf{1}_{[0,a)}(K)=0.
```

```math
K\ge (1-C\ell)\mathcal{U}^{\ast}H_0\mathcal{U}.
```

第二式是对任意向量成立的二次型不等式，包括不同能量的叠加态。它不能单独推出第一式。准局域性指生成相互作用在 [(S4)](paper/m41/sm_setup.tex#L23-L28) 的加权范数下，时间积分为 $`O(\ell)`$。权重为 $`\exp(\mu\mathrm{diam}(X)^\xi)`$。酉变换保持各项共有的格点酉对称性；费米情形限于保分级的对称性。[M41 构造](Lean/IntegratedNet.lean#L34-L44)采用支撑在实际连通分量内的生成元，逐层代价可求和。

记 $`\iota:P\mathcal{H}\hookrightarrow\mathcal{H}`$，$`K_P=\iota^{\ast}\mathcal{U} K\mathcal{U}^{\ast}\iota`$。对任意 Borel 集 $`I\subseteq[0,a)`$，

```math
\mathcal{U}\,\mathbf{1}_I(K)\mathcal{U}^{\ast}=\iota\,\mathbf{1}_I(K_P)\iota^{\ast}.
```

[正文（4）](paper/m41/letter.tex#L20-L24) 由精确嵌入推出：旋转后的低能子空间约化 $`K_P`$，其在保留空间内的正交补上的 Rayleigh 商至少为 $`a`$。在变换所保持的对称性扇区内也可分别应用同一论证。不要求整个 $`P\mathcal{H}`$ 对旋转后哈密顿量不变，也不保证阈值 $`a`$ 处的本征空间对应。Lean 的[投影等式](Lean/CARUniform.lean#L54)在压缩谱投影两侧乘以 $`P`$；[谱演算](Lean/FullWindows.lean#L14-L22)也给出用阈值延拓至正交补的表述。

## 3. 证明中的独立估计

1. **有限阶预旋转** [(S18)–(S19)](paper/m41/sm_filters.tex#L2-L32)。构造 $`VHV^{\ast}=H_0+D+E`$，使 $`[D_X,P_X]=0`$，局域范数分别为 $`O(\ell)`$ 与 $`O(\ell^{k+1})`$。余项 $`E`$ 不从完整演化中删去。
2. **双频宽滤波** [(S20)–(S28)](paper/m41/sm_filters.tex#L34)。宽度 $`A\ell`$ 的滤波给出低能子空间上的严格右消去。参考列的左逆修正保持该性质；固定频宽的第二次滤波恢复严格负的能量转移频带。两次左乘逆矩阵本身不必保持频带。
3. **加权约束输运** [(S7)–(S17)](paper/m41/sm_transport.tex)。列空间度量为 $`M_i=h_i+gP_i`$。当各格点的激发能不等时，簇平均采用与局域能量成比例的权重。相应的约束输运与有限步余项估计用于构造共同酉变换。
4. **全空间二次型估计** [(S29)–(S33)](paper/m41/sm_energy.tex)。由能量转移频带的有限重叠性控制跨能窗叠加，再以加权探测算符和广义 Rayleigh 商建立相对界。仅有各截断子空间上的算符范数界并不足够，见[反例](MODELS.md)。

## 4. 定理 5：多时关联函数

[补充材料 (S34)–(S42)](paper/m41/sm_response.tex) 取 $`0\le b<a`$、$`m=a-b`$、$`E_b=\mathbf{1}_{[0,b]}(K)`$、$`W=\mathcal{U}^{\ast}\iota`$。按相同次序构造乘积 $`X,Y`$，因子为谱函数对 $`f(K),f(K_P)`$ 或局域探针对 $`O,\iota^{\ast}O\iota`$。谱函数为收缩值 Borel 函数；探针为支撑大小一致有界、满足 $`[P,O]=0`$ 的收缩算符，费米情形还须为偶算符。允许有限维辅助寄存器。令 $`n`$ 为局域探针数，$`J`$ 为移除标量项后 $`K_P`$ 的局域相互作用强度。令 $`\varepsilon_m=\ell+J/m`$，则

```math
\Delta_b=E_b(X-WYW^{\ast})E_b,
```

```math
\lVert\Delta_b\rVert\le\min\{2,Cn^2\varepsilon_m^2\}.
```

固定正裕量 $`m`$ 时，$`J=O(\ell)`$ 给出 $`O(n^2\ell^2)`$。常数对等待时间一致，但误差不对任意 $`n`$ 一致趋零。该估计使用指定的一阶规范 $`\iota^{\ast}J_1\iota=0`$，不适用于任意谱嵌入，也不是全空间传播算符的范数估计。

## 5. 定理 1 的热力学结论：全空间热迹

令 $`H_P=K_P+E_0`$，记 $`Z=\mathrm{Tr}\,e^{-\beta H}`$，$`Z_P=\mathrm{Tr}_{P\mathcal{H}}\,e^{-\beta H_P}`$。定义单格点激发权重与两组乘积：

```math
w_i=\frac{\mathrm{Tr}_{Q_i}\,e^{-\beta h_i}}{\mathrm{rank}\,P_i},
```

```math
D_{\pm}=\prod_i (1+w_i e^{\pm C\beta\ell}).
```

分子中的单格点迹限制在 $`Q_i`$ 的像空间。在固定单位制下取 $`\beta\ge1`$，预旋转阶数按 [(S46)](paper/m41/sm_thermal.tex#L1-L7) 选取。[式（S3）](paper/m41/sm_setup.tex#L14-L18) 给出

```math
D_{-}\le\frac{Z}{Z_P}\le D_{+}.
```

由 $`F=-\beta^{-1}\log Z`$ 与 $`F_P=-\beta^{-1}\log Z_P`$ 可得

```math
0\le\frac{F_P-F}{|\Lambda|}\le\frac{C}{\beta}e^{-\beta(g-C\ell)}.
```

[热迹比较的证明](paper/m41/sm_thermal.tex)不依赖全空间二次型估计中的最优广义商。此处比较全空间热迹，不涉及固定粒子数迹，也不推出局域 Gibbs 态相等。

## 全谱计数与单向比较

令 $`N_X(b)`$ 为算符 $`X`$ 在闭半轴 $`(-\infty,b]`$ 上的谱投影秩。对任意实阈值 $`b`$，[保留子空间定理](Range/RangeModel.lean#L74-L90)给出 $`N_K(b)\le N_{H_0}(b/(1-C\ell))`$。同一不等式也适用于定理指定的共同对称性扇区。这里的全谱结论是缩放后的上界；严格低能窗内则有有效哈密顿量的逐谱集等式。

[单站例子](Range/RangeSharp.lean#L37-L46)说明不能普遍删去缩放。[补充材料 S4](paper/m41/sm_energy.tex#L37-L45)另以简并核劈裂说明，为何一般不能反向控制能量，并与 Nachtergaele、Sims 和 Young 的局域消去条件作比较。
