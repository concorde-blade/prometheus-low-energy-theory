# 模型假设、主要命题与证明依赖

[English](THEORY.en.md) · [正文](paper/main.pdf) · [补充材料](paper/supplement.pdf) · [形式化范围](VERIFICATION.md)

本文档陈述 R2–M08 研究稿的数学内容。以下命题的量词取自手稿；它们并非均已由 Lean 从微观假设导出。公式编号沿用正文与补充材料。

## 1. 有限体积与一致性

在有限图族上，设 $`|B_r(i)|\le C_0(1+r)^d`$，格点维数不超过 $`D_*`$。各格点的半正定自伴算符 $`h_i`$ 具有非零核投影 $`P_i`$。记 $`Q_i=1-P_i`$，有 $`gQ_i\le h_i\le g_*Q_i`$。令 $`T_X=T_X^*`$，支撑直径一致有界，并满足 $`\sup_i\sum_{X\ni i}\|T_X\|\le J_*`$。费米情形采用分级局域代数，哈密顿量项与酉演化生成元均为偶算符。

设 $`H_0=\sum_i h_i`$，$`H=H_0+\lambda T`$，$`T=\sum_X T_X`$，$`K=H-E_0`$，$`E_0=\min\operatorname{spec}H`$，$`P=\prod_iP_i`$，$`\ell=|\lambda|`$。一致常数可依赖上述局域参数及固定构造参数，不依赖格点数、相互作用体系的谱重数及正能级间距。有限体积的一致估计不等同于无穷体积动力学的存在性定理。

## 2. 共同酉变换与严格低能窗

[补充材料 (S1)–(S3)](paper/sm_setup.tex#L1-L21) 的主命题给出 $`A,C,\ell_0>0`$，使得对 $`0\le\ell<\ell_0`$，每个系统存在一个不依赖输入态和温度的准局域酉变换 $`\mathcal U`$。令 $`a=g-A\ell>0`$，则

$$
(1-P)\mathcal U\,\mathbf1_{[0,a)}(K)=0,\qquad
\langle\psi,K\psi\rangle\ge(1-C\ell)\langle\mathcal U\psi,H_0\mathcal U\psi\rangle\quad(\psi\in\mathcal H).
$$

准局域性以生成相互作用的时间积分范数表述，采用 (S4) 的拉伸指数权重 $`\exp(\mu\operatorname{diam}(X)^\xi)`$。研究稿还要求保持各项共有的格点酉对称性。M08 并未从原始假设完整构造所有这些数据。

记 $`\iota:P\mathcal H\hookrightarrow\mathcal H`$，$`K_P=\iota^*\mathcal U K\mathcal U^*\iota`$。对任意 Borel 集 $`I\subset[0,a)`$，

$$
\mathcal U\,\mathbf1_I(K)\mathcal U^*=\iota\,\mathbf1_I(K_P)\iota^* .
$$

该等式由精确嵌入推出：旋转后的低能子空间约化 $`K_P`$，其在保留空间内的正交补上的 Rayleigh 商至少为 $`a`$。不要求整个 $`P\mathcal H`$ 对旋转后哈密顿量不变，也不保证阈值 $`a`$ 处的本征空间对应。Lean 中将压缩算符在正交补上以 $`a`$ 而非 $`0`$ 延拓，以免引入零本征值。

## 3. 证明中的独立估计

1. **有限阶预旋转** [(S18)–(S19)](paper/sm_filters.tex#L2-L15)。构造 $`VHV^*=H_0+D+E`$，使 $`[D_X,P_X]=0`$，局域范数分别为 $`O(\ell)`$ 与 $`O(\ell^{k+1})`$。余项 $`E`$ 不从完整演化中删去。
2. **双频宽滤波** [(S20)–(S28)](paper/sm_filters.tex#L16)。宽度 $`A\ell`$ 的滤波给出低能子空间上的严格右消去。参考列的左逆修正保持该性质；固定频宽的第二次滤波恢复严格负的能量转移频带。两次左乘逆矩阵本身不必保持频带。
3. **加权约束输运** [(S7)–(S17)](paper/sm_transport.tex)。列空间度量为 $`M_i=h_i+gP_i`$。当各格点的激发能不等时，簇平均采用与局域能量成比例的权重。相应的约束输运与有限步余项估计用于构造共同酉变换。
4. **全空间二次型估计** [(S29)–(S33)](paper/sm_energy.tex)。由能量转移频带的有限重叠性控制跨能窗叠加，再以加权探测算符和广义 Rayleigh 商建立相对界。仅有各截断子空间上的算符范数界并不足够，见[反例](MODELS.md)。

## 4. 多时关联函数

[补充材料 (S34)–(S42)](paper/sm_response.tex) 取 $`0\le b<a`$、$`m=a-b`$、$`E_b=\mathbf1_{[0,b]}(K)`$、$`W=\mathcal U^*\iota`$。按相同次序构造乘积 $`X,Y`$，因子为谱函数对 $`f(K),f(K_P)`$ 或局域探针对 $`O,\iota^*O\iota`$。谱函数为收缩值 Borel 函数；探针为支撑大小一致有界、满足 $`[P,O]=0`$ 的收缩算符，费米情形还须为偶算符。允许有限维辅助寄存器。令 $`n`$ 为局域探针数，$`J`$ 为移除标量项后 $`K_P`$ 的局域相互作用强度。手稿给出的估计为

$$
\|E_b(X-WYW^*)E_b\|\le\min\{2,Cn^2(\ell+J/m)^2\}.
$$

固定正裕量 $`m`$ 时，$`J=O(\ell)`$ 给出 $`O(n^2\ell^2)`$。常数对等待时间一致，但误差不对任意 $`n`$ 一致趋零。该估计使用指定的一阶规范 $`\iota^*J_1\iota=0`$，不适用于任意谱嵌入，也不是全空间传播算符的范数估计。

## 5. 全空间热迹

设 $`H_P=K_P+E_0`$，$`Z=\operatorname{Tr}e^{-\beta H}`$，$`Z_P=\operatorname{Tr}_{P\mathcal H}e^{-\beta H_P}`$，$`w_i=(\operatorname{rank}P_i)^{-1}\operatorname{Tr}_{Q_i}e^{-\beta h_i}`$。在固定单位制下，$`\beta\ge1`$。采用 [(S46)](paper/sm_thermal.tex#L1-L7) 要求的预旋转阶数，研究稿的 (S3) 为

$$
\prod_i(1+w_i e^{-C\beta\ell})\le Z/Z_P\le\prod_i(1+w_i e^{C\beta\ell}).
$$

因此，若 $`F=-\beta^{-1}\log Z`$ 且 $`F_P=-\beta^{-1}\log Z_P`$，则 $`0\le (F_P-F)/|\Lambda|\le C\beta^{-1}e^{-\beta(g-C\ell)}`$。该结论仅比较全空间热迹，不蕴含固定粒子数迹的对应结论或局域 Gibbs 态的等同。其证明不以最优广义商估计为前提。
