# 从两个方程到四个极限

本文档给出 [Feng 与 Wang 的主结果](https://arxiv.org/html/2506.14309v2#S1.SS3) 在 Lean 工程中的证明路径。下文省略 `KacLandau` 命名空间。输入、用法和构建命令见 [README](README.md)。

## 一条读代码的路径

先看 [`paper` 与 `Article.bounded_tests`](KacLandau/Article.lean)。这两个入口将证明拆成以下几步。

1. [`SmoothSolution.reference`](KacLandau/StrongTrace.lean) 从给定的正时间 Schwartz 解和弱初始迹得到所需的时间正则性。
2. [`CbFamily.master`](KacLandau/BoundedTests.lean) 或 [`integrated_family_iff`](KacLandau/IntegratedSystem.lean) 把两种粒子方程表述接到同一个紧支撑测试问题。
3. [`MasterFamily.selected`](KacLandau/MasterExistence.lean) 用唯一性把给定解与碰撞近似的极限对应起来。从这里起只用构造出的极限所具有的性质。
4. [`Reference.pair_estimate`](KacLandau/PairEstimate.lean) 推出两粒子碰撞比值所需的边缘恒等式、零集性质和时空平方可积性。这些在中间层打包为 `PairEstimate`。
5. [`uniform_of_selected`](KacLandau/UniformResults.lean) 对任意时刻序列 $t_N\in[0,T]$ 先建立联合概率律之间的相邻性，再推出各项极限。`UniformChaos.at_time` 负责取固定时刻。

若只关心固定时间的论证，[Main.lean](KacLandau/Main.lean) 还有一个较低层的入口 `contiguous_and_chaotic`，其输入是已取得强初始迹的 `Reference` 和 `MasterFamily`。

## 方程与归一化因子

[Kernel.lean](KacLandau/Kernel.lean) 在三维欧氏空间中定义

$$
a(z)=|z|^\gamma(|z|^2 I-z\otimes z),\qquad b(z)=-2|z|^\gamma z.
$$

两者在零处取零。非线性算子 [`landau`](KacLandau/Landau.lean) 是

$$
\nabla\cdot((a*f)\nabla f-(b*f)f).
$$

粒子配置 $x=(v_1,\dots,v_N)$。令 $D_{ij}=\nabla_i-\nabla_j$。[`landauMaster`](KacLandau/Master.lean) 作用于测试函数，使用有序粒子对求和，

$$
L_N\varphi=\frac1{2N}\sum_{i,j}
   \left(a(v_i-v_j):D_{ij}^2\varphi+
         2b(v_i-v_j)\cdot D_{ij}\varphi\right).
$$

[`pairOp`](KacLandau/Coordinates.lean) 内部的因子 2 给出了正文弱式中的 $1/N$ 漂移系数。对角项为零。

[`master_eq`](KacLandau/Master.lean) 将这个算子写成各相对速度平面旋转的二阶角导数之和。代码既对粒子对又对坐标轴对作有序求和。一次碰撞保留一对粒子的中心速度，旋转相对速度，因而两粒子的增量符号相反，大小为相对速度增量的一半。这个因子出现在 [`jet`](KacLandau/Coordinates.lean) 的一阶和二阶项。

## 粒子解的构造和唯一性的使用

[Rotation.lean](KacLandau/Rotation.lean) 和 [Collision.lean](KacLandau/Collision.lean) 证明碰撞可逆、保 Lebesgue 测度且保总能量。令 $r_m=1/(m+1)$，用正负 $r_m$ 两个旋转形成二阶中心差分，并把频率截为 $\min(m+1,|v_i-v_j|^\gamma)$。[Schedule.lean](KacLandau/Schedule.lean) 选择时间步长，使单步算子是正的、保常数的平均。[Reversible.lean](KacLandau/Reversible.lean) 用对偶性联系测试函数的后向演化和密度的前向演化。

要取极限，需要对差商提供同一个可积上界。[AngularDomain.lean](KacLandau/AngularDomain.lean) 的 `OrbitBound` 保留角加速度中的 $|z|$ 与二阶项中的 $|z|^2$。在 $\gamma=-3$ 时最坏的局部因子是 $|z|^{-2}$，它在三维球内可积。对紧支撑测试和 Schwartz 乘积密度分别用 [AngularFormula.lean](KacLandau/AngularFormula.lean) 和 [ProductBounds.lean](KacLandau/ProductBounds.lean) 验证这个条件。[Consistency.lean](KacLandau/Consistency.lean) 中 `Domain.valid` 给出对所有 $[0,1]$ 值测试一致的单步误差估计。

固定粒子数后，近似密度的上界 $M^N$ 与单位质量给出 $L^2$ 界。[WeakLimit.lean](KacLandau/WeakLimit.lean) 用同一个超滤子和 Hilbert 空间的 Riesz 表示获得弱极限。[Exhaust.lean](KacLandau/Exhaust.lean) 用能量次水平集截断，防止质量逃逸到无穷远。[Forward.lean](KacLandau/Forward.lean)、[WeakEquation.lean](KacLandau/WeakEquation.lean) 和 [SystemLimit.lean](KacLandau/SystemLimit.lean) 证明弱方程、置换对称性、能量和对偶恒等式。

这里有两个检验测试类的步骤。

* [IntegratedWeak.lean](KacLandau/IntegratedWeak.lean) 用积分恒等式和有界密度的弱连续性恢复紧支撑 $C^2$ 测试的时间导数。[TimeCap.lean](KacLandau/TimeCap.lean) 将本质上界推广到弱连续代表的每个观测时刻。
* [ShellCut.lean](KacLandau/ShellCut.lean) 对总能量的光滑截断 $\chi$ 证明 $L_N(\chi\varphi)=\chi L_N\varphi$。若 $F$ 解正文弱方程而 $G$ 是同初值的紧支撑测试解，则两解对于 $\chi$ 的积分相同。[Blend.lean](KacLandau/Blend.lean) 利用这一点把 $\chi G+(1-\chi)F$ 构造成概率密度。[BoundedTests.lean](KacLandau/BoundedTests.lean) 证明它解正文弱方程。唯一性给出与 $F$ 相等，再让截断覆盖所有配置。

不使用唯一性也可以保留近似极限本身。[`exists_selected`](KacLandau/MasterExistence.lean) 和 `Article.exists_family` 正是沿这条路径构造解族。

## 从弱初始迹到二阶耗散估计

[Schwartz.lean](KacLandau/Schwartz.lean) 通过连续线性映射和 Schwartz 半范数取得空间导数、混合导数和正时间紧区间上的快速衰减。原点处不假设这些半范数有界。

**矩与初始迹。** 设 $s=\max(6,2\gamma+8)$。[MomentCut.lean](KacLandau/MomentCut.lean) 和 [CollisionMoment.lean](KacLandau/CollisionMoment.lean) 构造随速度平方增长的截断测试，并对一对速度对称化。[MomentODE.lean](KacLandau/MomentODE.lean) 和 [WeakTrace.lean](KacLandau/WeakTrace.lean) 先在正时间之间估计，再利用能量恒等式和弱初始迹把起点移至零。由此得到任一有限区间内的 $s$ 阶矩界。

[TraceEnergy.lean](KacLandau/TraceEnergy.lean) 对 $R(t)=\int f_t^2$ 建立含有加权梯度项的微分不等式。[TraceCalculus.lean](KacLandau/TraceCalculus.lean) 选取趋向零的时刻，使时间乘以耗散量任意小。对这些时刻，用带权的 $f_t$ 作测试，得到 [TraceDistance.lean](KacLandau/TraceDistance.lean) 中的加权平方距离控制。再借助统一上界和能量尾界，[StrongTrace.lean](KacLandau/StrongTrace.lean) 给出 $f_t\to f_0$ 的 $L^1$ 强连续性。

**系数和权重。** [SmoothKernel.lean](KacLandau/SmoothKernel.lean) 与 [KernelLimit.lean](KacLandau/KernelLimit.lean) 先在 $(|z|^2+\varepsilon)^{\gamma/2}$ 上分部积分，再传到奇异核。散度 $\bar c=\operatorname{div}(b*f)$ 由卷积导数定义。[Charge.lean](KacLandau/Charge.lean) 对正则化散度取界，因而在库仑端点无需把集中于零的项当作普通函数。[Elliptic.lean](KacLandau/Elliptic.lean) 从质量、能量和密度上界推导 $\bar a(v)\geq c\langle v\rangle^\gamma I$。[Coefficients.lean](KacLandau/Coefficients.lean) 汇总系数控制。

令 $d=\max(0,\gamma+2)$，$\theta=2d-\gamma$。[Orders.lean](KacLandau/Orders.lean)、[Window.lean](KacLandau/Window.lean) 和 [Weights.lean](KacLandau/Weights.lean) 给出

$$
W=\frac{\langle v\rangle^\theta}{1+\delta\langle v\rangle^8},
\quad U=W\langle v\rangle^\gamma,\quad Z=W\langle v\rangle^d .
$$

关键比较是 $W\leq\langle v\rangle^{\max(-\gamma,2\gamma+6)}$ 及 $Z^2\leq U\langle v\rangle^s$。这解释了初值的两种权重如何进入证明。

**Fisher 耗散。** 取 $g=f+\varepsilon$、$p=\nabla f/g$、$H=\nabla p$。[FisherCalc.lean](KacLandau/FisherCalc.lean) 和 [FisherIdentity.lean](KacLandau/FisherIdentity.lean) 计算正则化泛函的导数。[Divergence.lean](KacLandau/Divergence.lean)、[Absorb.lean](KacLandau/Absorb.lean) 和 [Production.lean](KacLandau/Production.lean) 估计余项。[`uniform_fisher`](KacLandau/Uniform.lean) 给出与两个正则化参数无关的 $D>0$、$C>0$，使

$$
\frac{d}{dt}\underbrace{\int Wg|p|^2}_{I(t)}
 +D\underbrace{\int\left(Ug|H|^2+Ug|p|^4+Zg|p|^2\right)}_{J(t)}\le C.
$$


这里不能直接把 $I(0)$ 视为正时间极限。[Tangent.lean](KacLandau/Tangent.lean) 的凸性估计和 [Horizon.lean](KacLandau/Horizon.lean) 的初始平方距离界给出

$$
 I(t)\ge I_0\quad\Longrightarrow\quad (I(t)-I_0)^2\le A t J(t),
$$

其中 $I_0$ 是初始加权 Fisher 信息，$A$ 可依赖于正则化参数。若 $I(t)-I_0-Ct$ 在某个时刻为正，它在更早时刻也为正，其倒数的导数至少为 $D/(At)$，与 $t\downarrow0$ 相矛盾。这是 [`riccati_trace`](KacLandau/Riccati.lean) 的论证。[Integrate.lean](KacLandau/Integrate.lean) 得到 $\int_0^T J(t)\,dt\le (I_0+CT)/D$，[FullWeight.lean](KacLandau/FullWeight.lean) 去掉权重截断。

初值的三种写法在 [Initial.lean](KacLandau/Initial.lean)、[RootFisher.lean](KacLandau/RootFisher.lean) 和 [ClassicalFisher.lean](KacLandau/ClassicalFisher.lean) 相接。平方根版本用 [WeakPair.lean](KacLandau/WeakPair.lean) 对两个 $L^2$ 函数的平移配对求导，利用光滑紧支撑函数在 $L^2$ 中的稠密性证明弱分部积分。[WeakSquare.lean](KacLandau/WeakSquare.lean) 再推出平方的分布导数。若 $q=\nabla\sqrt{f_0}$，即可取 $p_0=2q/\sqrt{f_0}$ 于正集，在零集取零。

## 两粒子误差及库仑奇性

令 $R(v,w)$ 为 [`raw`](KacLandau/PairOperator.lean)，即不含 $1/(2N)$ 的单对算子作用于 $f(v)f(w)$。[MarginalIdentity.lean](KacLandau/MarginalIdentity.lean) 从非线性方程证明

$$
\int R(v,w)\,dw=\partial_t f(v).
$$

[ZeroSet.lean](KacLandau/ZeroSet.lean) 用角方向上的最小值原理证明当 $f(v)=0$ 时 $R(v,w)\ge0$，再用该边缘恒等式及正时间非负解在零点的时间导数为零，得到恢复比值所需的几乎处处等式。

记 $Q=R/(f(v)f(w))$。核心估计为

$$
  \int_0^T\iint f_t(v)f_t(w)|Q_t(v,w)|^2\,dv\,dw\,dt <\infty .
$$

库仑端点漂移的平方可能产生 $|v-w|^{-4}$。[PairGap.lean](KacLandau/PairGap.lean) 利用下面的恒等式消去两个奇异幂次，其中 $e=g|p|^2$，下标表示在相应速度处取值。

$$
g_vg_w|p_v-p_w|^2
=|\nabla f_v-\nabla f_w|^2-(f_v-f_w)(e_v-e_w).
$$

由 [Segments.lean](KacLandau/Segments.lean) 的线段积分，两项都可用 $|v-w|^2$ 乘以耗散密度的线段平均控制。于是近对角线只剩三维局部可积的 $|v-w|^{-2}$。[SegmentIntegral.lean](KacLandau/SegmentIntegral.lean) 用平移不变性对线段平均积分，[CostBound.lean](KacLandau/CostBound.lean) 合并远近两部分。[CostLimit.lean](KacLandau/CostLimit.lean) 与 [PairEstimate.lean](KacLandau/PairEstimate.lean) 将非负正则化积分的统一上界传给真实比值。

## 从乘积误差到相邻性

这一部分借鉴 Toan T. Nguyen 的 [Tensorization Defect in Meanfield Regimes，§2](https://arxiv.org/html/2612.18937v1#S2)。在这里，相邻性指任意一列 $[0,1]$ 值可测测试函数，在参考乘积律下期望趋零时，在粒子联合律下期望也趋零。测试函数可同时依赖全部 $N$ 个粒子。

在 $f_t$ 的概率测度下令

$$
 u(v)=\frac{\partial_t f(v)}{f(v)}, \qquad
 V(v,w)=\tfrac12\left(u(v)+u(w)-Q(v,w)\right).
$$

[Centering.lean](KacLandau/Centering.lean) 从 $Q$ 的单变量投影得到 $u$ 的均值为零、$V$ 对每个变量分别中心化，以及可积控制量 $B(t)=1+49\iint |Q|^2 f_tf_t$。[Defect.lean](KacLandau/Defect.lean) 把乘积密度的演化误差写成

$$
(\partial_t-L_N) f_t^{\otimes N}=
 f_t^{\otimes N}\left(\frac1N\sum_{i\ne j}V(v_i,v_j)+\frac1N\sum_i u(v_i)\right).
$$

后一项来自对角项的排除。

[DualBridge.lean](KacLandau/DualBridge.lean) 与 [Contiguity.lean](KacLandau/Contiguity.lean) 将此式与后向测试配对。[Symmetrize.lean](KacLandau/Symmetrize.lean) 引入独立副本，[Signs.lean](KacLandau/Signs.lean) 控制随机符号的线性和二次项。[PairAverage.lean](KacLandau/PairAverage.lean) 处理可积核的二元平均，[CubeTransfer.lean](KacLandau/CubeTransfer.lean) 把估计转回原概率空间。对标量配对 $E_N$ 和每个正整数 $p$，在几乎所有时刻得到

$$
 |E_N'|\le64B,\qquad
 |E_N'|\le16p\left(B(E_N+4^{-p})+r_N\right),
 \qquad r_N\to0 .
$$

[Propagation.lean](KacLandau/Propagation.lean) 先固定 $p$，将 $\log(E_N+4^{-p})$ 的估计在短时间区间上积分，先令 $N\to\infty$ 再令 $p\to\infty$。分割时间区间把期望趋零从终点传到起点。对应的终点是乘积律测试期望，起点由对偶性等于所需的粒子律期望。

[UniformDual.lean](KacLandau/UniformDual.lean) 中的终止时刻允许随 $N$ 变化。延拓后的配对可在 $t_N$ 有一个折点。这样直接得到对任意 $t_N\in[0,T]$ 的相邻性。

## 收敛结论和额外检验

* [Strong.lean](KacLandau/Strong.lean) 将粒子分成不交的 $k$ 元组。乘积律下的组平均有消失的方差。利用相邻性和粒子律的置换对称性，再选取两密度大小关系的指示函数，[UniformStrong.lean](KacLandau/UniformStrong.lean) 得到边缘的 $L^1$ 收敛。有界测试下的弱收敛直接随之成立。
* [Coupling.lean](KacLandau/Coupling.lean) 将两律重叠部分放在对角线上，剩余部分按等质量耦合。[UniformTransport.lean](KacLandau/UniformTransport.lean) 用二阶矩相等和参考律的统一四阶矩界控制代价。这给出 $W_2$ 收敛。
* [LogMoment.lean](KacLandau/LogMoment.lean) 和 [Entropy.lean](KacLandau/Entropy.lean) 控制乘积律下的平均对数密度偏差。[LogTail.lean](KacLandau/LogTail.lean) 用密度上界和高斯参考函数控制截断误差。[UniformEntropy.lean](KacLandau/UniformEntropy.lean) 用相邻性转移截断测试，得到粒子律下的绝对偏差收敛，进而得到归一化熵收敛。
* [UniformResults.lean](KacLandau/UniformResults.lean) 用 `uniform_of_along` 把任意时刻序列上的收敛化为 `TendstoUniformlyOn`。

最后，[Gaussian.lean](KacLandau/Gaussian.lean) 在真实 Schwartz 空间中构造归一化高斯密度。[Maxwell.lean](KacLandau/Maxwell.lean) 用对数梯度 $-v$ 与 $a(z)z=0$ 验证非线性方程，[Stationary.lean](KacLandau/Stationary.lean) 用旋转不变性验证 $C_b^2$ 粒子弱方程。

当 $\gamma=0$ 时，旋转的线性使固定次数单项式张成的空间在生成元下封闭。依次参看 [PolynomialOrbit.lean](KacLandau/PolynomialOrbit.lean)、[ClosedMoments.lean](KacLandau/ClosedMoments.lean)、[ShellApprox.lean](KacLandau/ShellApprox.lean) 和 [PolynomialUnique.lean](KacLandau/PolynomialUnique.lean)。能量截断后的有限维矩方程唯一，紧集上的 Stone–Weierstrass 定理将矩相等推广为测度相等。[Example.lean](KacLandau/Example.lean) 把这些结果接入主定理。
