# 单调 AC 树自动机的普适性判定

[English](README.md) · [论文](paper/paper.pdf) · [算法与代码对应关系](docs/algorithm.md) · [验证范围](docs/verification.md)

**结论是可判定。** [Hitoshi Ohsaki 于 2002 年 7 月提出的 RTALooP 第 101 题](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/101.html)询问，给定一个有限自动机，签名上的**每个**有限基项能否在指定的结合律与交换律下重写到**至少一个**终态。这里保留了原题全部三类规则。若答案为否，程序会输出一个被拒绝的具体基项。

仓库提供基于已发表向量加法系统（VAS）定理的数学证明、可运行的 Python 判定程序和 Lean 4 形式化。**最强的 Lean 定理仍有两个显式前提**，分别是一般 VAS 展平引理和固定方案算术检查器的正确性。论文是一份解答稿，尚未经过同行评审，也未确立首发优先权。

## 直接运行

在仓库根目录使用 Python 3.10 或更高版本即可，程序只依赖标准库。

```sh
python -m solver examples/relabel.json
python -m solver examples/without-relabel.json
python -m solver examples/regroup.json --term examples/four.term.json
```

第一条命令判定四状态自动机普适。常量 $`a`$ 可到达 $`p`$，任意两个已到达 $`p`$ 的子项可沿 $`f(p,p)\to f(q,r)\to s\to p`$ 继续归约。对二叉树做结构归纳即可。

```json
{"universal": true, "rounds": 3}
```

第二条命令仅删除重标记规则，程序给出被拒绝的 $`f(a,a)`$。

```json
{"universal": false, "rounds": 2, "witness": ["f", ["a"], ["a"]], "outputs": []}
```

第三条命令检查一个具体的四叶项。按输入的左括号顺序归约会卡住，用结合律重新配对即可到达终态。

```json
{"accepted": true, "outputs": ["p"]}
```

详见[输入格式及更多例子](docs/input.md)。一般情形下时间和内存开销可能极大。若运行被中断，无法据此判定普适性。

## 之前的结果与这里的贡献

签名有限，每个符号有固定元数，可指定任意多个二元符号满足结合律与交换律。有限状态集 $`Q`$ 与签名不交。规则允许出现在任意子项中，重写前后都可以使用指定的 AC 等式。

```math
f(q_1,\ldots,q_n)\to q,\qquad
f(q_1,\ldots,q_n)\to f(p_1,\ldots,p_n),\qquad
q\to p.
```

[Ohsaki、Talbot、Tison 和 Roos 在 2005 年的定理 5](https://doi.org/10.1007/11591191_24)证明了两个此类自动机之间的语言包含问题不可判定。原题还单独询问一个自动机的普适性。[Hendrix、Ohsaki 和 Viswanathan 在 2006 年的第 4 节](https://vmahesh.cs.illinois.edu/papers/rta06.pdf#page=7)使用根符号与精确输出集合处理不允许重标记的 regular AC 情形，并讨论了加入成对重标记后的困难。

这里的关键是，证明存在拒绝项只需要可达状态集的**上界**。记录 $`(f,S)`$ 表示存在一个根符号为 $`f`$ 的基项，其所有可达状态都属于 $`S`$。不需要同时保证 $`S`$ 中每个状态都确实能到达。

1. 普通符号处在有限图中计算有序状态元组。AC 符号处只展平根部连续的同符号区域，把每个原子的出现记作一个令牌。成对重标记完整保留为消耗两个、产生两个令牌的 Petri 网变迁。
2. 从一个新起点选择 $`Q\setminus S`$ 中任意一个状态，反向运行这张网。所有至少含两个原子的合法输入构成有限个线性集的并 $`X`$。当且仅当 $`X`$ 有一点不在反向可达集中时，存在满足上界的输入。这个输入必须同时避开所有界外状态。
3. 若一个线性集完全包含于可达集，[Leroux 2013 年的引理 XI.1](https://hal.science/hal-00780462v2/document#page=10)保证存在有限个可重复的变迁词，按固定顺序重复就能覆盖该集合。程序交替枚举漏点和覆盖方案，用有限自动机检查所有自然数系数。[Guttenberg、Raskin 和 Esparza 2023 年的第 1 节](https://doi.org/10.4230/LIPIcs.CONCUR.2023.6)也明确列出了所用包含方向的可判定性。
4. 反复添加可实现的上界，直到有限表不再变化。若某条记录的状态上界与终态集不交，它就提供拒绝项。若稳定后没有这样的记录，则所有基项都被接受。

[论文](paper/paper.pdf)给出双向模拟、正确性和终止证明。[实现说明](docs/algorithm.md)进一步解释剪枝、Petri 网与 VAS 词的对应关系及二进制算术检查。

## 复现验证

```sh
python -m unittest discover -s tests -v
python scripts/verify.py --cache
```

第二条命令还需要 Git 和由 elan 管理的 Lean。它会获取固定版本的 Mathlib 缓存，运行 `lake build`，再单独执行[内核审计](RTA101/Audit.lean)。已有依赖时可以省略 `--cache`。

| 定理 | 验证范围 |
| --- | --- |
| [`universalBySearch_correct`](RTA101/TwoSearches.lean) | 在 `LinearSubsetFlat` 和 `SchemeTestCorrect check` 两个显式前提下，双路搜索与有限饱和判定原题 |
| [`universalViaLinearVAS_correct`](RTA101/LinearContainmentReduction.lean) | 将问题归约到单个线性集是否包含于 VAS 可达集，要求提供正确的通用判定器 |
| [`nonuniversality_iff_search`](RTA101/NonuniversalitySearch.lean) | 无条件证明存在拒绝项当且仅当某次有限试验发现拒绝 |
| [`withRelabel_universal` 和 `withoutRelabel_rejects`](RTA101/RelabelExample.lean) | 在原始重写语义下无条件验证前两条命令对应的正反例 |

Python 程序单独实现了完整算法。Lean 尚未验证 Python 源码，也没有从有限测试推断普适性的统一搜索上限。具体证明义务见[验证说明](docs/verification.md)。

## 引用与许可

代码和仓库说明使用 [Apache-2.0](LICENSE)。[论文与 LaTeX 源码](paper/PAPER_LICENSE.md)使用 CC BY 4.0。软件引用信息见 [CITATION.cff](CITATION.cff)，复核与贡献方式见 [CONTRIBUTING.md](CONTRIBUTING.md)。
