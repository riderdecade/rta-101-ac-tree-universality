# 单调 AC 树自动机的普适性

[English](README.md) · [论文](paper/paper.pdf) · [Lean 主定理](RTA101/Decision.lean) · [网格覆盖证明](docs/grid-cover.md) · [复现验证](docs/verification.md)

**普适性可判定。** 给定一个有限的单调 AC 树自动机，可以判定其签名上的**每个有限基项**能否重写到**至少一个终态**。这个结论覆盖 [Hitoshi Ohsaki 提出的 RTALooP 第 101 题](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/101.html)中全部三类规则，包括 AC 符号下的成对重标记。

[Lean 4 判定器](RTA101/Decision.lean)只接收一个自动机。正确性定理没有额外前提。

```lean
theorem decideUniversal_correct (A : SourceAutomaton) :
    decideUniversal A = true ↔
      ∀ t : GroundTerm A.signature, AcceptsModuloAC A t
```

## 原题

签名由有限个元数固定的符号组成，可以指定任意多个二元符号满足结合律与交换律（AC）。状态集 $`Q`$ 与签名不交。规则可作用于任意子项，重写前后都可以使用指定的 AC 等式。

```math
f(q_1,\ldots,q_n)\to q,\qquad
f(q_1,\ldots,q_n)\to f(p_1,\ldots,p_n),\qquad
q\to p.
```

输入基项不含状态。只要存在一条有限重写路径到达 $`F\subseteq Q`$ 中的某个状态，该项就被接受。不同基项可以沿不同路径到达不同终态。详见 [Lean 原始语义](RTA101/SourceSyntax.lean)和[展开重写量词后的定理](RTA101/Decision.lean)。

原题还有另一问，给定**两个**自动机，能否判定一个语言包含于另一个语言。[Ohsaki、Talbot、Tison 和 Roos 在 2005 年的定理 5](https://doi.org/10.1007/11591191_24)证明该问题不可判定。[Hendrix、Ohsaki 和 Viswanathan 在 2006 年的第 4 节](https://vmahesh.cs.illinois.edu/papers/rta06.pdf#page=7)使用根符号与精确输出集合处理不允许重标记的 regular AC 情形，并讨论了成对重标记带来的困难。

## 为什么可以判定

记 $`O(t)`$ 为基项 $`t`$ 能到达的所有状态。寻找拒绝项只需要这个集合的**上界**。记录 $`(f,S)`$ 表示存在一个以 $`f`$ 为根的基项，满足 $`O(t)\subseteq S`$。若 $`S\cap F=\varnothing`$，该项一定被拒绝。

1. **计算根节点。** 普通符号用有限图处理有序状态元组。遇到 AC 根符号，只展平根部连续使用同一符号的区域。余下的每个子项作为一个原子，由 Petri 网中的令牌表示。成对重标记会消耗两个令牌，再产生两个令牌。
2. **处理任意多个原子。** 允许从 $`S`$ 外的任意状态出发，反向运行这张网。所有至少含两个原子的合法输入构成有限个线性集的并。只要有一个输入不在反向可达集中，它就同时避开了所有界外状态。
3. **交替搜索两种证据。** 一路逐个寻找反向不可达的输入，另一路枚举可重复的有限变迁词方案。网格覆盖定理保证，当一个线性集被全部覆盖时，一定能找到这样的方案。二进制自动机负责检查一个固定方案能否覆盖所有自然数系数。
4. **迭代至稳定。** 最多只有 $`|\Sigma|2^{|Q|}`$ 条不同记录。无法再加入新记录时，检查是否存在与终态集不交的上界，即可回答原题。

[论文](paper/paper.pdf)给出完整归约，并说明如何应用 [Leroux 2013 年的子可达集展平引理](https://doi.org/10.1109/LICS.2013.7)。[网格覆盖证明](docs/grid-cover.md)从良拟序的有限覆盖性质出发，直接证明这里需要的单个线性集情形。

| 证明环节 | Lean 入口 |
| --- | --- |
| 根符号、输出上界与拒绝项 | [`SourceFlagTrue`](RTA101/FlagSemantics.lean) |
| 有限网格覆盖与 VAS 变迁词方案 | [`gridCover`、`linearSubsetFlat_proved`](RTA101/GridCover.lean) |
| 固定方案的算术判定 | [`fixedSchemeTest_correct`](RTA101/ArithmeticDecision.lean) |
| 双路搜索与终止性 | [`stopTrial_exists`](RTA101/TwoSearches.lean) |
| 原题的肯定与否定答案 | [`decideUniversal_correct`、`decideUniversal_false_iff`](RTA101/Decision.lean) |

## 删去一条规则，答案怎样变化

在仓库根目录使用 Python 3.10 或更高版本运行，程序只依赖标准库。

```sh
python -m solver examples/relabel.json
```

```json
{"universal": true, "rounds": 3}
```

这里唯一的终态是 $`p`$。叶子能归约到 $`p`$，两个这样的子项又可以沿 $`f(p,p)\to f(q,r)\to s\to p`$ 归约。对输入树做结构归纳即可证明普适性。只删掉这条链中的第一步，最小的双叶树就被拒绝。

```sh
python -m solver examples/without-relabel.json
```

```json
{"universal": false, "rounds": 2, "witness": ["f", ["a"], ["a"]], "outputs": []}
```

详见[两个例子的 Lean 证明](RTA101/RelabelExample.lean)、[JSON 输入格式](docs/input.md)和[实现说明](docs/algorithm.md)。Python 程序是独立实现，会返回具体反例。一般情形下搜索可能需要大量时间和内存。

## 复现验证

安装 Git、Python 和由 elan 管理的 Lean 后，在仓库根目录运行

```sh
python scripts/verify.py --cache
```

脚本运行 Python 测试，使用固定版本的 Lean 和 Mathlib 构建项目，打印主定理依赖的公理，并在空的 Lean 内核环境中重放证明。分步命令见[验证说明](docs/verification.md)。

## 许可与引用

代码及仓库说明采用 [Apache-2.0](LICENSE)，[论文源码](paper/paper.tex)与 PDF 采用 [CC BY 4.0](paper/PAPER_LICENSE.md)。另见[软件引用信息](CITATION.cff)和[贡献指南](CONTRIBUTING.md)。
