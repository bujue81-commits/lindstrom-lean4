# Lindström 定理 · Lean 4

本库证明任意 Mathlib 一阶语言上的 Lindström 第一定理，包含独立的纯关系版本。对每个抽象句子，结论给出同一语言的 Mathlib 一阶句子，在指定载体 universe 中的**所有非空结构**上具有相同真值。关系的元数可以为零，语言符号的集合可以不可数。

| 定理 | 除共同正则性与 FO 嵌入之外的假设 | 结论 |
| --- | --- | --- |
| `Lindstrom.Native.lindstrom_of_countable_compactness` | 语义有限出现、可数紧致性、句子级 LS | 一般语言上的 `A.LE_FO` |
| `Lindstrom.Native.lindstrom_first_theorem` | 全紧致性、句子级 LS | 一般语言上的 `A.LE_FO` |
| `Lindstrom.Native.lindstrom_sentence` | 同上一行 | 对原语言 L 的任意非空 Mathlib 结构量化 |
| `Lindstrom.lindstrom_of_countable_compactness` | 语义有限出现、可数紧致性、句子级 LS | `A.LE_FO` |
| `Lindstrom.lindstrom_first_theorem` | 全紧致性、句子级 LS | `A.LE_FO` |
| `Lindstrom.lindstrom_sentence` | 同上一行 | 直接对 `M : Type w`、`[Nonempty M]`、`[(lang R).Structure M]` 量化 |

共同正则性包括结构同构不变性、沿逐元数单射翻译句子并与 reduct 相容、否定与合取封闭，以及对非空一元谓词论域的相对化。原生混合语言的相对化使用新谓词，且要求其论域在原语言的函数解释下封闭，含零元函数。双射重命名是单射翻译的特例。将结论与假设 `A.FO_LE` 合并，即得双向表达力等价。

## 第二定理

[`Native.lindstrom_second_theorem`](Lindstrom/NativeSecondTheorem.lean) 覆盖具备所述有效呈示的一般 Mathlib 语言，包含个体常元及任意有限元数函数。它要求辅助词汇上的递归可枚举有效性、可计算布尔运算和对含一元标记的算术一阶句子的统一可计算嵌入。`guardNat` 在代码层面生成相对化，投影算术只在纯关系 reduct 中解释。[`Native.lindstrom_second_sentence`](Lindstrom/NativeSecondTheorem.lean) 直接量化指定载体 universe 中的全部非空结构。

`projective_finiteness_of_not_fo` 已证明纯关系语言上的关键引理。具有有限语义支撑的抽象句子若无法用一阶句子定义，可以构造一个辅助抽象句子，其指定一元谓词的论域在任何模型中都非空且有限，并且每个正有限大小都能实现。该引理使用句子级 Löwenheim–Skolem 性质。

`finite_model_halts_iff` 在固定的有限纯关系词汇中给出真正的 Mathlib 一阶句子，证明它有有限模型当且仅当给定程序停机。`trakhtenbrot_finite_validity` 推出该输入族的有限有效性非递归可枚举。`lindstrom_second_theorem` 用这个结果闭合有限有效性障碍，从抽象逻辑的句子级 LS、有限出现性质和有效呈示推出一阶可定义性。结论适用于指定载体 universe 内的所有非空结构。

新版 `lindstrom_second_theorem_of_effective_fo` 从固定输入词汇上的统一一阶嵌入和抽象句子代码的可计算一元相对化，推出所用输入族的有效翻译。`Codec.readNat_surjective` 覆盖固定词汇上的全部 Mathlib 一阶句子，`primrec_reductionCode` 证明停机归约的输入代码可由原始递归函数生成。详见 [证明说明](PROOF.md#第二定理的投影有限性和有效归约)。

## 双向刻画

`Lindstrom.Native.lindstrom_iff_compactness` 将原生 B 版写成双向定理。对满足共同正则性并扩张 FO 的逻辑，全紧致性与句子级 LS 同时成立，当且仅当它与 FO 表达力相同。`lindstrom_iff_countable_compactness` 给出 A 版的双向形式，左侧同时要求语义有限出现。两个双向定理取载体 universe 为 `max u v w`，因为反向使用了该层级的 FO 实例。

`Logic.le_fo_iff_elementarily_invariant` 给出另一个判别条件。在全紧致、对否定和合取封闭且包含 FO 的抽象逻辑中，一阶可定义性等价于对一阶初等等价不变。它与正向主定理使用同一个 `LE_FO`。

## 潜在同构刻画

在正则的一阶逻辑扩张中，全紧致性与潜在同构不变性共同刻画一阶表达力。若已给出有限语义支撑，正向只需可数紧致性。证明无需 Löwenheim–Skolem 性质。潜在同构由一个非空的双向扩张部分同构系统见证，系统可选为仅含有限部分同构。

[纯关系版](Lindstrom/PotentialIsoCharacterization.lean)允许任意有限元数，包括零元。[原生版](Lindstrom/NativePotentialIso.lean)在函数图的关系化结构上判定潜在同构，并在原 Mathlib 语言中给出一阶句子，覆盖常元和函数。两个版本的语义等价都适用于指定载体 universe 内的所有非空模型。双向刻画使用相应 Mathlib 一阶实例的载体 universe。

[三变量版](Lindstrom/ThreeVariableMain.lean)将出发点降为 FO³。它在至多二元的关系词汇上证明紧致性与潜在同构不变性恰好刻画一阶表达力，也覆盖零元关系。所有辅助词汇同样至多二元。所得句子属于原 Mathlib 语言。[论文定理 2.4](https://arxiv.org/pdf/0905.3668#page=6)

[`ThreeVariable.lindstrom_iff_compactness_and_ls`](Lindstrom/ThreeVariableLowenheimSkolem.lean)证明全紧致性与**句子级** Löwenheim–Skolem 性质也给出双向刻画。证明将数字层合并成一个活动谓词，把两侧对原句真值相反以及系统的双向扩张条件写成一个可满足的抽象句子，再对它应用句子级 LS。所得一阶句子适用于指定载体 universe 内的所有非空模型。[论文定理 2.3](https://arxiv.org/pdf/0905.3668#page=6)

[`lindstrom_variable_iff_compactness_and_pebbles`](Lindstrom/PebbleCharacterization.lean) 刻画 k ≥ 3 时 FOᵏ 的表达力。对至多二元的关系词汇，FOᵏ 的正则扩张恰好在满足紧致性与 k 石子潜在同构不变性时，具有 FOᵏ 的表达力。输出句只使用 k 个变量名，经编译成 Mathlib 一阶句子后仍对指定载体 universe 内的所有非空结构保真。[论文定理 2.11](https://arxiv.org/pdf/0905.3668#page=10)

[`BoundedArity.lindstrom_variable_iff_compactness_and_pebbles`](Lindstrom/BoundedArity.lean) 将刻画推广到任意 `2 ≤ m < k` 的至多 `m` 元关系词汇，包括至多三元词汇上的 FO⁴。关系保持公式逐个绑定配对码的端点，在取出端点后回收原变量名，因此 `n` 元关系只需要 `n + 1` 个名字。[`BoundedArity.lindstrom_iff_compactness_and_potentialIso`](Lindstrom/BoundedArity.lean) 给出相同范围内紧致性与潜在同构不变性对完整 FO 表达力的刻画。正向适用于任意固定载体 universe，反向使用 Mathlib 紧致性的载体 universe `max u w`。[论文中的元数推广](https://arxiv.org/pdf/0905.3668#page=6)

[`BoundedArity.lindstrom_iff_compactness_and_ls`](Lindstrom/BoundedArityLowenheimSkolem.lean) 在同一元数范围内，用紧致性与**句子级**可数模型性质刻画正则 FOᵏ 扩张何时能用完整 FO 表达。若抽象句子无法一阶定义，证明会把编码模型的各层合并到一个活动谓词，构造一条可满足且所有模型均不可数的抽象句子。在给定有限语义支撑时，正向只用辅助词汇上的可数紧致性。[`BoundedArity.lindstrom_sentence_of_ls`](Lindstrom/BoundedArityLowenheimSkolem.lean) 显式量化指定载体 universe 内的所有非空 Mathlib 结构。[论文定理 2.3 与元数推广](https://arxiv.org/pdf/0905.3668#page=6)

[`lindstrom_sentence_iff_pebbleInvariant`](Lindstrom/PebbleInvariantFragment.lean) 给出逐句刻画。在同一词汇范围内，紧致正则扩张中的某个抽象句子恰好在自身具有 k 石子潜在同构不变性时，有 FOᵏ 等价句。证明验证了不变片段的全部闭包条件，相对化时显式处理空标记论域。[论文推论 2.12](https://arxiv.org/pdf/0905.3668#page=10)

[`OneVariable.sentence_iff_onePebbleInvariant`](Lindstrom/OneVariable.lean) 给出任意纯关系词汇上的逐句刻画，允许同一词汇中的符号元数无统一上界。在扩张与 reduct 相容、布尔封闭，且双副本词汇满足紧致性并包含 FO¹ 的条件下，一条抽象句子具有 FO¹ 等价句，当且仅当它在一石子等价下不变。等价适用于指定载体 universe 内的所有非空结构。[`OneVariable.lindstrom_iff_compactness_and_pebbles`](Lindstrom/OneVariable.lean) 将它用于给定任意元数上界的整类词汇。

[`Monadic.lindstrom_iff_compactness_and_theory_ls`](Lindstrom/MonadicMain.lean) 处理可数、至多一元的关系词汇，包含零元关系。正则 FO² 扩张在此范围内恰好在满足紧致性，且每个可满足的**可数理论**都有可数模型时，可以逐句用完整 FO 表达。证明用一元标记比较两侧各类型的实现次数，最终语义等价覆盖指定载体 universe 内的全部非空模型。[论文定理 2.6](https://arxiv.org/pdf/0905.3668#page=7)

[`Monadic.lindstrom_iff_compactness_and_potentialIso`](Lindstrom/MonadicCharacterization.lean) 用紧致性与潜在同构不变性刻画正则 FO² 扩张的一阶表达力。[`Monadic.lindstrom_variable_iff_compactness_and_pebbles_of_pos`](Lindstrom/MonadicCharacterization.lean) 对每个 k ≥ 1 用紧致性与 k 石子不变性刻画 FOᵏ 表达力。两者允许符号 universe 内任意基数的至多一元关系词汇，包含零元关系，逐句等价覆盖指定载体 universe 中的所有非空结构。正向可选任意固定载体 universe，反向使用 Mathlib 紧致性的载体 universe `max u w`。[论文中的一元词汇版本](https://arxiv.org/pdf/0905.3668#page=6)

[`Monadic.potentiallyIsomorphic_iff_fibers`](Lindstrom/MonadicFiberCriterion.lean) 给出潜在同构的精确判准。两侧须在零元关系上同真同假，并且每个一元类型在两侧的实现次数要么相同且有限，要么都无限。

[`Monadic.pebbleEquivalent_iff_min_card`](Lindstrom/MonadicPebbles.lean) 给出有限石子的精确判准。两侧须在零元关系上真值一致，并且每个一元类型的实现数截断到 `k` 后相等。判准允许任意基数的一元词汇和载体，两载体也可位于不同 universe。对同一载体 universe 中的模型，所有有限 `k` 的判准同时成立恰好得到潜在同构。[论文中的一元类型计数](https://arxiv.org/pdf/0905.3668#page=7)

## 可数理论的 Löwenheim–Skolem 性质

`Lindstrom.Native.fo_countable_agreement` 给定一个模型与一个可数句子族，构造可数模型并保持指定句子的两种真值。词汇可以不可数。对可数 FO 理论，`fo_theory_countable_model` 接受 Mathlib 的 `IsSatisfiable`，`fo_finitely_satisfiable_countable_model` 接受 `IsFinitelySatisfiable`，均返回可数的 Mathlib 捆绑模型。

原生 Lindström 的 A 版前提下，句子级 LS 等价于可数理论级 LS。B 版的全紧致性提供所需的有限出现和可数紧致性。`fo_unrestricted_countable_theory_fails` 则给出一个可满足的不可数 FO 理论，所有模型都不可数。

## 有限步 EF 游戏与有限结构刻画句

`EF.wins_iff_profile` 把 Duplicator 的有限步获胜条件与递归语义类型相等联系起来。`EF.ResponsePlan` 给出包含应答与余下策略的数据类型。`EF.spoils_iff_not_wins` 刻画 Spoiler 获胜。在有限纯关系词汇中，`EF.wins_iff_rank_agreement` 将获胜条件等价为对相应量词秩的 FO 公式一致。

有 m 个元素的结构在 m+1 轮获胜时，对手与它同构，对手的载体允许任意基数。`EF.finite_structure_sentence` 在有限纯关系词汇中给出刻画该同构类的 FO 句子，量词秩至多 m+1。`EF.empty_structure_sentence_exact_rank` 证明空词汇中的最优秩正好是 m+1。

### 含函数的有限词汇

`GraphSymbol.native_finite_structure_sentence` 将同构刻画句推广到任意有限 Mathlib 词汇。对 m 元非空结构，输出原语言中量词秩至多 m+1 的句子。测试模型是同一词汇上的任意非空结构。该证明使用函数图同构与原结构同构的对应，以及保持量词秩的图公式解码。

`GraphSymbol.graph_wins_iff_decoded_rank_agreement` 的原生公式范围是图公式的解码像。允许任意嵌套项时，`NativeRankZero.infinitely_many_rankZeroTypes` 给出反例。即使词汇只有一个常元与一个一元函数，有限结构的原生零量词秩类型也有无限多个。

### 量词秩与项深度的联合界

固定有限原生词汇、可用变量数、最大项深度 d 和最大量词秩 n 后，`NativeProfile.profile_finite` 证明候选类型有限，`finite_bounded_theories` 证明实际由非空结构实现的有界句子理论也有限。`NativeProfile.characteristic_bounds` 给出仍满足两个界的特征公式，而 `profile_eq_iff_bounded_agreement` 把等类型精确刻画为对该片段全部公式真值一致。对所有 d、n 的等类型恰好是一阶初等等价。

项深度从变量的零开始。每次函数应用增加一层，个体常元的深度为一。量词只影响量词秩。纯关系类型与原生联合界类型共用同一套递归构造。

### 用生成元减少量词

若有限结构由 k 个元素生成，`NativeProfile.finite_generated_structure_sentence` 给出量词秩至多 k+1 的同构刻画句。接口接受 Mathlib 的子结构闭包条件。若每个元素都有深度至多 d 的生成项，`generated_structure_sentence` 还保证刻画句的项深度至多 d+1。

当有限非空结构由常元生成时，量词秩一已经足够。量词秩零的句子沿原生语言嵌入保持真值，所以无法区分有限结构与它的一点真扩张。`NativeRankZero.chain_isomorphism_sentence_rank_one` 将两条结论应用到有限链，得到最优量词秩一。

`GeneratorRankSharpness.cycles_isolating_sentence_exact_rank` 表明生成元上界在固定的单一元函数词汇中已经是最优的。取 k 个二循环的并，最少生成元数为 k，刻画它的最小量词秩为 k+1，并且可用项深度至多二的句子达到这个秩。下界对任意项深度成立。

## 可执行的有限模型比较器

`Lindstrom.FiniteCompare.compareSentence` 输入完整的词汇符号列表、两侧载体的元素列表、可判定的元素相等与关系解释，以及项深度界 d 和量词秩界 n。返回 `none` 当且仅当两侧对该片段内的所有句子真值一致。返回 `some φ` 时，φ 是左侧真、右侧假的原语言 Mathlib 句子，且满足两个输入界。对应定理为 `compareSentence_none_iff` 和 `compareSentence_some_correct`。

可运行示例包含无量词函数项判别、需要三层量词的基数判别、空载体边界及零元关系。比较器按轮次枚举可能的选点和应答，面向有限模型的精确验证，当前使用直接搜索。

```sh
lake env lean Lindstrom/FiniteCompareExamples.lean
```

## 构建与审计

安装 elan、Git，进入包含本文件的目录。工具链固定为 Lean **4.36.0**，Mathlib 固定为 **fc4f59e577feb1a4956671bc04ac18aaaf8cd842**。Lake 读取随附的 manifest 获取依赖。首次构建可以先获取本库用到的 Mathlib 二进制缓存。

```sh
lake exe cache get Mathlib.ModelTheory.Skolem Mathlib.ModelTheory.Satisfiability Mathlib.ModelTheory.PartialEquiv Mathlib.ModelTheory.ElementaryMaps Mathlib.ModelTheory.Semantics Mathlib.ModelTheory.Complexity Mathlib.Data.Fintype.Powerset Mathlib.Data.Set.Finite.Range
lake build
lake env lean Lindstrom/Audit.lean
```

```lean
import Lindstrom

#check @Lindstrom.Native.lindstrom_sentence
#print axioms Lindstrom.Native.lindstrom_first_theorem
```

编译结果、公理列表和主定理的展开签名见 [构建记录](verification/build.txt) 与 [审计记录](verification/axioms.txt)。[证明与依赖图](PROOF.md) 解释内部编码。[状态与范围](STATUS.md) 记录原生主定理、纯关系主定理和各辅助版本的范围。[参考资料](REFERENCES.md) 列出所用文献版本。

## 个体常元与函数

`Native.Logic` 的抽象句子族直接索引于 Mathlib `Language`。主定理接受 `φ : A.Sentence L`，覆盖任意多个个体常元以及任意有限元数函数。`ParameterLogic.lindstrom_with_constants` 还保留了独立的有限参数句法接口，`GraphSymbol.lindstrom_on_graphs` 给出图解释推论，双向 FO 翻译均已验证。

## Universe 与结构

`AbstractLogic.{u,w,s}` 的两个字段是句子族与满足关系。关系符号属于 `Type u`，元数属于 ℕ，抽象句子属于 `Type s`，模型载体属于 `Type w`。`World` 包含非空性见证。每个 Mathlib 的非空纯关系结构都能由 `World.pack` 包装；`World.realize_pack` 证明包装保持 FO 真值。紧致性与 LS 的输入模型、输出模型都在同一载体 universe 中。

主定理按这些 universe 参数成立。在载体取 `Type (max u w)` 时，本库为任意词汇证明 FO 实例的全部前提。这个约定使 Mathlib 紧致性给出的模型可以提升到目标 universe，并允许任意大的载体层级。每次实例化的 FO 见证同时适用于该层级的所有非空模型；跨多个抽象满足关系实例使用同一个见证属于额外的一致性问题。

`Native.Logic.{u,v,w,s}` 分别用 `u` 和 `v` 表示函数、关系符号的 universe，用 `w` 和 `s` 表示模型载体和抽象句子的 universe。内部编码仅增加低 universe 的标签符号，两份原语言符号保留原层级。主定理在这四个参数上多态。FO 实例在载体取 `Type (max u v w)` 时满足各项假设。










## 一元有限模型与表达能力差异

`Monadic.small_representative` 对任意非空结构给出同一载体宇宙内的有限代表，保持所有 k 变量句子的真值。`Monadic.finite_model` 给出可满足句子的有限模型。纯关系语言元数至多为 1，一元符号数 r 有限，零元符号可以无限。精确最坏上界在 k = 0 时为 1，在 k > 0 时为 k · 2^r。`Monadic.sharp` 用带等号的单个句子达到上界，最优性声明中载体与语言符号处于同一宇宙。

`BoundedArity.strict_gap_iff` 统一了 2 ≤ m < k 时的判据。在已有正则性、紧致性和包含 k 变量片段的假设下，逻辑可由 FO 表达且严格强于 k 变量片段，当且仅当它满足句子级可数模型性质，并能区分一对 k 卵石等价结构。此结果不涉及 FO³ 有效第二定理。
