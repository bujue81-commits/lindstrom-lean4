# 文献与库版本

- Per Lindström, “On Extensions of Elementary Logic”, *Theoria* 35(1), 1–11，1969 年 4 月。出版社页面核对了题名、卷页与日期。下面列出的具体证明步骤依据可读的教材与论文正文。[出版记录](https://doi.org/10.1111/j.1755-2567.1969.tb00356.x)
- Open Logic Project, *Model Theory*，核对的 PDF 标识为 rev 17052d6。第 1.6 节讨论部分同构，定理 1.16 从可数 back-and-forth 得到同构。第 4 章定义 4.4 比较句子的模型类，引理 4.8 从有限秩不变性推出可定义性，定理 4.9 陈述最大性。该章定义 4.6 对可满足句子集表述 LS。本项目通过活动谓词合并层约束，使用句子级 LS。[教材正文](https://builds.openlogicproject.org/content/model-theory/model-theory.pdf)
- Johan van Benthem、Balder ten Cate、Jouko Väänänen, “Lindström Theorems for Fragments of First-Order Logic”, *Logical Methods in Computer Science* 5(3:3), 2009。引理 2.1 用不交重命名与符号解释相等的理论抽取有限支撑。论文该段使用一元和二元关系词汇；本项目在显式双副本词汇中对每个有限元数构造协议句。[论文正文](https://arxiv.org/pdf/0905.3668) · [期刊页面](https://lmcs.episciences.org/895)
- 同一论文的引理 2.2 以内部分层的部分同构投影定义有限性，定理 2.5 加入有效句法与有效性的递归可枚举性。本库的纯关系版本使用完整 FO，允许任意有限元数，分层公式使用了三元图谓词。有效归约所需的是有限**有效性**的非递归可枚举性。[引理 2.2 和定理 2.5](https://arxiv.org/pdf/0905.3668#page=4)
- Dominik Kirst、Dominique Larchey-Wendling, “Trakhtenbrot’s Theorem in Coq”。论文以二元 PCP 为起点给出 Coq 中的形式化。本库通过有限初始段算术和原始递归计算证书，连接 Mathlib 的停机补集结果与固定关系词汇中的一阶有限模型。[论文正文](https://pmc.ncbi.nlm.nih.gov/articles/PMC7324044/)
- Mathlib 的 `ModelTheory.Encoding` 给出一阶公式的列表编码。固定版本将一般公式的 `Primcodable` 实例与句法运算的可计算性列为待办。本库在固定归约词汇上提供独立的数值编码与解码，利用 Mathlib 对 `Nat.Partrec.Code` 构造子的原始递归性来生成归约代码。[固定版本的一阶句法编码](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Encoding.lean)
- J. Barwise、S. Feferman 编，*Model-Theoretic Logics*，1985。列为抽象模型论背景资料。
- Mathlib 固定提交 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。使用 Syntax、Semantics、LanguageMap、Satisfiability、Skolem、ElementaryMaps、Substructures、PartialEquiv 等模块。有限秩类型由本库的 Profile 表达。Mathlib 的完全类型、可满足性和向下 LS 各有独立接口。[固定版本源码](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory)
- FormalizedFormalLogic/Foundation 是另一 Lean 数理逻辑库。此次只核对项目入口，交付物依赖 Mathlib。这里没有对其他仓库是否存在完整 Lindström 形式化作穷尽性判断。[Foundation](https://github.com/FormalizedFormalLogic/Foundation)
