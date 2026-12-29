# Landau 方程的 Kac 纲领 · Lean 4

Xuanrui Feng 和 Zhenfu Wang，[Kac’s Program for the Landau Equation](https://doi.org/10.1007/s00205-026-02230-3)，*Archive for Rational Mechanics and Analysis* **250**，文章 72（2026）。

本工程用 Lean 4 和 Mathlib 证明期刊版 §1.3（第 8–10 页）的全部主要结论。定理编号与 [arXiv:2506.14309v2](https://arxiv.org/html/2506.14309v2#S1.SS3) 一致。覆盖三维空间中所有 $-3\leq\gamma\leq1$ 的相互作用势，包括库仑势 $\gamma=-3$。

**从 [Article.lean](KacLandau/Article.lean) 开始读。** `KacLandau.paper` 展开了输入假设。它返回 [`UniformChaos`](KacLandau/UniformResults.lean)，给出每个有限区间 $[0,T]$ 上关于时间的一致收敛。若只看论文逐条陈述，可用下表中的定理。下表省略命名空间 `KacLandau`。

| 论文 | Lean 定理 | 结论 |
| --- | --- | --- |
| Theorem 1.1 | `Article.theorem_1_1` | 固定 $k\geq1$ 和 $t\in[0,T]$，以 $\varphi^{\otimes k}$ 为测试函数的弱混沌传播 |
| Corollary 1.3 | `Article.corollary_1_3` | $W_2(F_{N,k}(t),f_t^{\otimes k})\to0$ |
| Theorem 1.4 | `Article.theorem_1_4` 的 `.1` | $H(F_N(t))/N\to H(f_t)$ |
| Theorem 1.4 | `Article.theorem_1_4` 的 `.2` | $\int \lvert F_{N,k}(t)-f_t^{\otimes k}\rvert\to0$ |

以上四项可由 `Article.main_results` 同时取得。`Article.uniform` 和 `Article.bounded_tests` 还给出一致版本。对 `u : UniformChaos T F f`，用 `u.at_time ht` 取任意时刻，包括两个端点。`u.test` 允许随 $N,t$ 变化的一致有界测试函数。`u.information` 另给出

$$
\sup_{0\le t\le T}\int
\left|\frac{\log F_N(t,x)}{N}-H(f_t)\right|\,dF_N(t,x)\longrightarrow0 .
$$

这是每粒子对数密度的平均绝对偏差。它与 Fisher 信息混沌是不同的命题。

## 最短使用方法

在锁定的 Lean 工程中导入 [KacLandau.lean](KacLandau.lean)。下面的示例展示如何取出一致 $L^1$ 收敛。

```lean
import KacLandau

open KacLandau Filter MeasureTheory Set

example {γ T M : ℝ} {f : Curve} {a : ScalarField} {F : Ensemble}
    (h : SmoothSolution γ M f a) (sys : CbFamily γ T (f 0) F)
    (hi : FiniteFisher γ (f 0)) (hm : HighMoment γ (f 0)) (hp : 0 < T)
    (k : ℕ) (hk : 1 ≤ k) :
    TendstoUniformlyOn (fun n t => ∫ x : Config k,
      |(F n t).marginal (f t) k x - (f t).tensor k x|)
      (fun _ => 0) atTop (Icc 0 T) :=
  (Article.bounded_tests h hi hm hp sys).strong k hk
```

[Statements.lean](audit/Statements.lean) 展开了四种逐时和一致收敛的类型，并检查主定理的公理依赖。[Standalone.lean](Standalone.lean) 把全部证明和接口检查合并成单个文件，只导入外部 Mathlib 模块。它可以独立检查，正常开发时请编辑 `KacLandau/` 下的模块。

## 输入与论文的对应

* [`PDF`](KacLandau/Density.lean) 是可测、非负、可积、质量为 1 的实值密度。`P.prob` 是由它定义的概率测度。初值就是 `f 0`，粒子初值为 `(f 0).tensor n`。
* [`SmoothSolution`](KacLandau/WeakTrace.lean) 给定正时间的 Landau 解，满足 [式 (1.2) 的散度形式](KacLandau/Landau.lean)。时间导数取值于 Mathlib 的 [Schwartz 空间](KacLandau/Schwartz.lean)，在正半轴连续。初始迹只要求对所有 $C_c^\infty$ 函数弱收敛。解和初值有本质上界。`paper` 允许两者上界不同。
* 采用论文 [§1.1 的式 (1.3)](https://arxiv.org/html/2506.14309v2#S1.SS1)，对每个非负时刻取 $\int |v|^2 f_t(v)\,dv=3$。证明用到质量和能量。零动量和非线性解的唯一性可以省去。`M ≥ 1` 是上界的便利选取，`paper` 会自动取最大值。
* [`CbFamily`](KacLandau/BoundedTests.lean) 对每个正粒子数给定唯一有界弱解。空间测试类是式 (1.4) 前的 $C_b^2$，含函数和前两阶导数有界。测试积分在闭区间连续，在内部满足微分恒等式。唯一性只需时间和空间几乎处处成立。`paper` 和 `Article.bounded_tests` 使用这一入口。
* 对照论文附录的积分表达，编号定理用 [`IntegratedFamily`](KacLandau/IntegratedSystem.lean)，空间测试为 $C_c^2$。[`integrated_family_iff`](KacLandau/IntegratedSystem.lean) 连接紧支撑测试的积分与微分形式。[`UniqueCb.compact`](KacLandau/BoundedTests.lean) 证明正文测试类的唯一性足以推出紧支撑版本，使用能量截断和拼接。
* [`HighMoment`](KacLandau/Moment.lean) 要求存在实数 $m>\max(6,2\gamma+8)$，使 $\int\langle v\rangle^m f_0(v)\,dv<\infty$。这里 `br m v` 等于 $(1+|v|^2)^{m/2}$。
* [`FiniteFisher`](KacLandau/Initial.lean) 采用弱对数梯度 $p$ 的定义。$\partial_i f_0=f_0p_i$ 以紧支撑 $C^1$ 测试，且 $\int\langle v\rangle^{\max(-\gamma,2\gamma+6)}|p|^2 f_0\,dv<\infty$。这允许密度有零点。另有 [`Article.sqrt_version`](KacLandau/RootFisher.lean) 接受 $\sqrt{f_0}$ 的加权平方可积弱梯度，以及 [`Article.classical_fisher`](KacLandau/ClassicalFisher.lean) 对 $C^1$ 初值直接接受 $\nabla\log f_0$ 的积分。后者的额外正则性仅用于该接口。
* [`Article.coulomb`](KacLandau/RootFisher.lean) 专门写出库仑端点，此时 Fisher 权重为 $\langle v\rangle^3$，矩阶要求为 $m>6$。

## 如何解读结论

速度空间为 `EuclideanSpace ℝ (Fin 3)`，配置空间为 `Fin n → Velocity`。边缘密度 [`PDF.marginal`](KacLandau/Marginal.lean) 在 $k\le N$ 时对后 $N-k$ 个速度积分，`PDF.mp_marginal` 证明它给出前 $k$ 个坐标的推前测度。为了使序列对所有自然数都有定义，$N<k$ 时取 $f_t^{\otimes k}$。这只影响有限前缀。主方程的输入只量化正粒子数。

[运输代价](KacLandau/Space.lean) 是 $\sum_{i=1}^k |x_i-y_i|^2$，即三维速度拼成的欧氏向量的平方距离。`wasserstein₂` 取耦合代价下确界的平方根。[Admissible.lean](KacLandau/Admissible.lean) 证明所有相关耦合的代价可积且不超过 $12k$，并证明耦合存在、通常的下确界公式成立以及 $H(P)=\int P\log P$ 的被积函数可积。

## 证明范围

主定理沿用 [原文 §1.3](https://arxiv.org/html/2506.14309v2#S1.SS3) 给定解的前提。工程没有把一般非线性 Landau 初值问题的全局适定性当作已证明结论。原文 1.2 是文献综述性质的评注。一般 $\gamma$ 下，指定粒子解的唯一性也是输入。以下情形在工程内另行证明。

* [`Article.exists_family`](KacLandau/Article.lean) 在不给定粒子解且不假设其唯一性的情况下，构造一族满足紧支撑积分弱方程和全部一致收敛结论的粒子律。
* [`MaxwellMolecules.well_posed`](KacLandau/Example.lean) 对 $\gamma=0$ 的乘积初值证明粒子弱解存在且唯一。`MaxwellMolecules.uniform` 在此情形对给定弱解无需唯一性假设。
* [`Equilibrium.solution`](KacLandau/Maxwell.lean) 和 [`Equilibrium.particle`](KacLandau/Stationary.lean) 给出整个参数区间的 Maxwell 平衡解和乘积平衡解。[`Equilibrium.example_all`](KacLandau/Example.lean) 在 $\gamma=0$ 直接调用 `paper`，仅以 $T>0$ 为输入。

证明路线见 [ProofMap.md](ProofMap.md)。概率部分借鉴 Toan T. Nguyen 的 [Tensorization Defect in Meanfield Regimes，§2](https://arxiv.org/html/2612.18937v1#S2)，利用乘积律的误差与相邻性（contiguity）取得极限。所需估计及概率论证都在本工程中证明。工程没有逐段重写原文的层级方程证明、随机微分方程构造或所有附录。

## 构建和复核

使用 [lean-toolchain](lean-toolchain) 中的 Lean 4.34.0-rc2 和 [lake-manifest.json](lake-manifest.json) 的精确提交。Lean 提交为 `6a10ac8c22beadecabdbb0919c2b50214762f91d`，Mathlib 提交为 `369aeb92f434826041d430d3b015d6ab0006bf72`。其余八个包见 [dependency-lock.json](dependency-lock.json)。

仅核对随仓库提交的源码与历史记录时，在包含 `lean-toolchain` 的目录运行

```sh
python3 verify.py --check-report --standalone
```

这一步只需 Python 3.9 或更高版本。它核对源码、导入关系、报告和日志，检查单文件可从模块逐字节重建。要让 Lean 重新检查全部证明，请在配有 elan、Git 和 Python 的新环境中运行

```sh
lake exe cache get
lake build KacLandau
python3 verify.py --standalone
```

只检查单文件时，在依赖就绪后可运行

```sh
lake env lean -j2 --tstack=16384 -DautoImplicit=false -DwarningAsError=true Standalone.lean
```

[verify.py](verify.py) 默认建立独立编译目录，校验工具链和依赖提交，按导入图编译全部本地模块。它在新进程检查公开定理，再用 [Replay.lean](audit/Replay.lean) 将本地声明重新提交给 Lean 内核。`--standalone` 还会核对合并文件与模块源码完全对应，并在不导入本地编译产物的情况下检查该文件。修改模块或接口检查后先运行 `python3 verify.py --export-only` 重新生成单文件。

默认使用两个并发编译进程。若中途停止，在验证命令末尾加上 `--resume` 和日志第一行给出的构建目录，脚本就会核对依赖、源码和产物哈希，再继续编译。

### 检查记录

原始源码包记录的 `lake --no-cache build KacLandau` 构建通过。另在一个独立源码副本中，使用相同的外部依赖，从空的构建目录重新编译全部本地模块。两套产物的内核回放记录逐字节一致。[公开接口输出](audit/statements.log) 和 [单文件检查输出](audit/standalone.log) 也逐字节一致，可用来核对 Lean 实际打印的假设与结论。

[内核回放](audit/kernel.log) 覆盖 152 个本地模块和 3,127 个不同声明。验证器还单独复核了 5 个同名定理的重复证明。对 [33 个公开定理](audit/roots.txt) 和全部本地声明分别追溯依赖，使用的公理都只有 `propext`、`Classical.choice` 和 `Quot.sound`。工程没有自定义公理或未完成的证明。

[完整记录](audit/verification.json) 包含工具链、依赖、编译参数、源码哈希和日志哈希。[输入记录](audit/inputs.json) 另存论文源文件的哈希。验证系统为 macOS ARM64，本文没有报告 Linux 容器验收。
