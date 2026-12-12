# 完成状态

## 交付范围

| 语言和句子 | 已证明的结论 | 边界 |
| --- | --- | --- |
| 任意 Mathlib 语言，原生且独立的抽象满足关系 | `Native.lindstrom_of_countable_compactness` 和 `Native.lindstrom_first_theorem`，结论为 `Native.Logic.LE_FO`；`Native.lindstrom_sentence` 展开到任意非空 Mathlib 结构 | 常元和函数都可以不可数。原生相对化适用于由新谓词选出的非空且对原函数封闭的子域 |
| 纯关系语言，独立的抽象满足关系 | A、B 两版 Lindström 第一定理，结论为 `LE_FO`；`lindstrom_sentence` 展开到任意非空 Mathlib 结构 | 关系符号集可以不可数，元数为任意自然数，含零元关系 |
| 纯关系语言加 k 个个体常元 | `ParameterLogic.lindstrom_with_constants` 对独立的有限参数句法给出 `(lang R)[[Fin k]].Sentence` | k 为任意自然数。参数表达式允许沿词汇嵌入翻译、合取、FO 公式嵌入，并能把有限参数元组存在封闭为基础逻辑的句子。这四项都在 FO 参数逻辑实例中验证 |
| 一般 Mathlib 语言，抽象句子在函数图词汇上解释 | `GraphSymbol.lindstrom_on_graphs` 和 `contains_on_graphs` 给出两个表达力方向，目标 FO 句子属于原语言 | 可以有任意多个常元和任意有限元数函数。抽象输入属于 `A.Sentence (GraphSymbol L)`；所有原语言非空结构均可用于语义等价 |

原生一般语言的常元和函数推广已闭合。有限参数接口仍按有限元组索引。各定理的语义覆盖指定载体 universe 的全部非空结构。

## 第二定理

| 模块 | 已通过 Lean 编译的结果 |
| --- | --- |
| RankedEncoding、RankedModels | 单句层编码正确性，任意正有限大小的索引见证，无限索引产生双向扩张系统 |
| ProjectiveFiniteness | 从非 FO 可定义性得到投影有限性，使用有限语义支撑与句子级 LS |
| FiniteValidity | 受限 FO 翻译及语义、任意有限模型的投影扩张、有限有效性与受限语义后承的等价 |
| EffectiveReduction | Mathlib `REPred` 下的可计算归约、显式接受有限有效性障碍的 FO 上界、原始递归的有界停机检查器及其正确性、从停机编码正确性得到该障碍的传递引理 |
| FiniteArithmetic | 固定有限关系词汇、一阶截断算术公理、有限模型的 `Fin n` 坐标及加法、乘法、配对和数词正确性 |
| BoundedProgram、FiniteTrace | 从 Mathlib 原始递归证明提取程序、有限计算证书、局部校验的一阶定义及其双向正确性 |
| Trakhtenbrot | 程序停机与固定词汇的一阶有限可满足性等价、固定输入族的有限有效性非递归可枚举、`lindstrom_second_theorem` |
| ArithmeticCode、CodedNumerals | 固定输入词汇上所有 Mathlib 有界公式的编码与解码、句子代码的满射、原始递归数词生成及其语义 |
| CodedSecondTheorem | 原始递归地生成归约代码、停机补集到整个一阶代码域上有限有效性的多对一归约、由统一有效 FO 嵌入及可计算相对化推出 `lindstrom_second_theorem_of_effective_fo` |
| NativeProjectiveFiniteness | 在混合词汇中编码层索引，保留两侧的原生函数，从非一阶可定义性推出原生投影有限性 |
| GuardedArithmeticCode、NativeFiniteValidity | 带一元标记的完整一阶编码、原始递归量词相对化及其正确性、保持原语言解释的有限输入扩张 |
| NativeSecondTheorem | 混合词汇上由可计算代码嵌入和递归可枚举有效性推出一阶可定义性，含直接量化 Mathlib 结构的声明 |

`Native.lindstrom_second_theorem` 的输入直接属于原语言，可含任意有限元数函数和关系，包括零元函数。它要求由自然数满射呈示辅助词汇 `WithArithmetic (RankedCode L)` 中的抽象句子，有效性递归可枚举，否定和合取可计算，并给出含一元标记的算术一阶代码的可计算嵌入。量词相对化由 `guardNat` 实现。结论量化指定载体 universe 内的所有非空模型。纯关系版 `lindstrom_second_theorem_of_effective_fo` 保留原有的有效句法接口。以 FO³ 为出发点的有效第二定理和任意 Mathlib 词汇的通用 `Primcodable` 实例仍待形式化。

## 模块与验证

下表中的 Lean 声明均已通过编译。证明依赖图、为何可在包含所有基数的语义目标中使用可数结构，以及两侧论域非空的处理，见 [证明说明](PROOF.md)。

| 模块 | 已验证的实质性结果 | 直接用途 |
| --- | --- | --- |
| AbstractLogic、FirstOrderInstance | 独立满足关系、全模型表达力比较、两种紧致性、重命名、FO 模型包装、FO 紧致性和布尔封闭 | 确定定理前提与 universe |
| FiniteOccurrence | `finiteOccurrence_of_compact`、零元也适用的 `realize_agree` | B 版调用 A 版 |
| LowenheimSkolem | `fo_countableModelProperty`，覆盖不可数词汇与有限载体 | FO 满足句子级 LS |
| Relativization | `realize_guard`、`fo_relativization` | FO 满足相对化，处理辅助模型的两侧论域 |
| SemanticTypes、CharacteristicFormula、QuantifierRank | 候选类型有限、特征公式正确、秩上界、等类型等价于秩有界 FO 不可区分 | 从不可定义性抽出任意高秩的反例 |
| FiniteReduct | `rank_counterexamples`、`holds_of_support_iso` | 保持原语言 φ 的类型与语义 |
| BackAndForth、GraphSystem | 指定系统的单调链、图到 Mathlib 部分同构、可数系统得到同构 | 处理 θ 的可数模型 |
| FiniteLevels、FiniteModels | 元组图良好，匹配元组可向两侧扩张，分层见证模型解码正确 | 编码理论有限可满足 |
| FormulaBuilder、Encoding、InternalModels | FO 公式构造及语义、单层扩张的刻画、抽象句子相对化、活动层合并、可数解码 | 避免对无限理论使用句子级 LS |
| Main | `encoding_finitely_satisfiable`、`active_model`、A/B 主定理、非捆绑形式 `lindstrom_sentence` | 纯关系定理闭合 |
| Constants、Relationalization、GraphTranslation | 有限参数常元定理、函数值的项级翻译、FO 句子的双向图翻译、图解释上的 Lindström 推论 | 见上方范围表 |
| NativeLogic、NativeSupport | 原生语言框架、原生全紧致性推出有限出现、通过有限图词汇提取反例、支撑同构不变性 | 连接原生句法与有限型 |
| NativeRelativization、NativeEncoding、NativeWitness | 有限封闭条件的 FO 定义、修复和受限图语义、原生编码的有限层见证 | 处理全部常元与函数 |
| NativeMain、NativeFirstOrder | 原生 A/B 主定理、原生编码理论的有限可满足性、FO 的全部假设 | 原生一般语言闭合 |
| Characterization | 表达力比较下的紧致性、句子级 LS 与语义有限出现的传递，A/B 双向刻画，严格扩张的二选一后果 | 原生最大性 |
| PotentialIsomorphism、PotentialIsoCharacterization | 有限部分同构系统、FO 公式保持、可数潜在同构等价于同构、纯关系词汇的紧致性与潜在同构双向刻画 | 用双向扩张不变性判别一阶表达力 |
| NativePotentialIso | 常元及函数图的潜在同构、原生 FO 句子的保持、有限支撑扩张以及原生语言双向刻画 | 将判别推广到任意 Mathlib 一阶语言，FO 等价句仍在原语言中 |
| VariableFragment、VariableSupport | 固定变量名的句法和绑定语义、到 Mathlib 的保真翻译、从 FO² 与紧致性抽取至多二元词汇的有限支撑 | 建立有限变量片段的真实嵌入 |
| RelationExpressions、ThreeVariableBackAndForth、ThreeVariablePartialIso | 三变量关系复合语义、成对编码的扩张和保结构、部分同构和无限层解码 | 在至多二元词汇中用 FO³ 表达核心编码 |
| ThreeVariableWitness、ThreeVariableMain | 有限层见证、编码理论有限可满足性、潜在同构解码、从 FO³ 出发的双向刻画 | 支持论文定理 2.4 所用的三变量假设 |
| ThreeVariableLowenheimSkolem | 活动层合并保真、单句可定义性、可数活动系统解码矛盾、FO³ 加紧致性与句子级 LS 的双向刻画 | 形式化论文定理 2.3 对应的句子级版本 |
| PebbleBackAndForth、FinitePebbleSystem、PebbleProfiles | 命名石子的双向更新、与限制封闭有限部分同构系统的等价、FOᵏ 公式保持、有限轮特征公式及反例 | 有限变量的可复用模型论工具 |
| PebbleUltraproduct、RelationalSentenceSupport、PebbleCharacterization | 有限轮见证的超积、到有限词汇的保真限制、句子级有限变量保持定理、FOᵏ 的双向 Lindström 刻画 | 形式化论文定理 2.11，主定理覆盖 k ≥ 3 |
| TuplePreservation、BoundedArity | 逐个绑定元组端点的关系保持句、编码理论有限可满足性、潜在同构与石子刻画 | 关系元数至多 `m` 且 `2 ≤ m < k`，含至多三元词汇上的 FO⁴ |
| BoundedArityLowenheimSkolem | 活动标记下保持编码句、由非一阶可定义性构造单句不可数阻碍、句子级 LS 刻画 | `2 ≤ m < k` 的纯关系词汇，全体非空模型上的逐句等价 |
| VariableFragmentInstance | FOᵏ 的语义实例、重命名、布尔封闭、原变量数下的相对化、紧致性及石子不变性 | 在审计中用 FOᵏ 本身验证主定理的全部前提 |
| PebbleRelativization、PebbleInvariantFragment | 石子系统对 reduct 和非空标记论域的限制，不变片段的布尔闭包、相对化、扩张与紧致性，逐句保持双向推论 | 形式化论文推论 2.12，覆盖 k ≥ 3 的至多二元关系词汇 |
| MonadicTypes、MonadicEncoding、MonadicWitness | 有限秩等价给出一元类型的截断计数相等、FO² 标记句的语义、有限层见证 | 仅使用零元和一元的编码词汇 |
| MonadicDecoding、MonadicMain | 编码模型的类型纤维双射、支撑 reduct 同构、从 FO² 出发的双向刻画 | 形式化论文定理 2.6，在可数的一元词汇上使用可数理论 LS |
| FiniteColorMatching、MonadicPotentialIso、MonadicFiberCriterion | 保持类型的有限部分双射可以双向扩张；潜在同构等价于零元关系同真同假且每个一元类型有限等势或两侧均无限 | 任意基数的载体和至多一元的关系词汇 |
| MonadicPebbles | 有限位置覆盖、截断一元类型计数的石子判准、所有有限石子等价推出潜在同构 | `k` 可为零，词汇和载体可无限，潜在同构推论采用相同载体 universe |
| MonadicCharacterization | 紧致性和潜在同构不变性刻画 FO；紧致性和 k 石子不变性刻画 FOᵏ | 任意基数的至多一元关系词汇，石子版本取 k ≥ 1 |
| OneVariable | 一轮游戏决定一石子等价，有限对角支撑，一变量逐句保持定理与逻辑级刻画 | 逐句版允许元数无统一上界的纯关系词汇，逻辑级刻画适用于任意指定的元数上界 |
| ElementaryInvariance | 有限 FO 后承、初等等价不变性与 `LE_FO` 的等价 | 用另一项语义性质判别可定义性 |
| CountableTheories | 保留可数句子族的真值，Mathlib 可满足或有限可满足的可数理论有可数模型，互异常元反例 | 确定理论级 LS 的基数边界 |
| EFGame、FiniteModelsEF、EFRankBound | 双方获胜条件、应答策略、有限秩公式等价、有限结构的同构刻画句及空词汇最优秩 | 纯关系语言上的可复用有限步模型论 |
| NativeFiniteModels、NativeRankZero | 函数图同构与原生同构、保持量词秩的解码、混合词汇有限结构刻画句、零秩无限类型反例 | 区分函数图的有限秩方法与原生的任意嵌套项 |
| TermDepth、NativeProfiles | 固定项深度时的项有限性、联合有界语义类型、保持两项界的特征公式、实际有界理论的有限性和初等等价判别 | 原生函数词汇的有限型基础 |
| GeneratedStructure、GeneratedRank | 由生成元数量与项深度控制刻画句，Mathlib 生成闭包接口，秩零不能刻画有限非空结构，常元生成链的秩一最优性 | 将有限结构的量词秩界从载体大小改为生成元数量 |
| GeneratorRankSharpness | 二循环族的最少生成元数，秩至多 k 的原生公式保持，最优秩 k+1 且项深度至多二的刻画句 | 固定的一元函数词汇，覆盖任意深度的项 |
| ExecutableAtoms、FiniteCompare、FiniteCompareExamples | 可执行的项、原子和应答枚举，有限模型比较的充要正确性，实际输出 Mathlib 区分句 | 原生有限模型，允许函数、常元、零元关系和空载体 |

**FO 实例。** 全紧致性和有限出现性在纯关系载体 universe 为 `max u w`、原生载体 universe 为 `max u v w` 时成立。为处理句子级 LS，先将支撑以外的同元数符号映到一个备用符号，得到可数词汇中的 FO 句子。对有限模型直接返回原模型，对无限模型调用 Mathlib 的向下 LS 定理。将小模型沿符号映射取 reduct 得到原语言的可数非空模型。所用符号映射允许合并未使用的符号，调用的是已经证明的 FO 翻译相容性。Audit 中另有一项实例检查，把 FO 的所有前提直接传给 B 版主定理。

三变量刻画使用 `VariableLE 3 2`，并在符号 universe 内允许任意至多二元词汇，包括零元关系。两种刻画的正向都涵盖任意给定的载体 universe，双向使用 Mathlib FO 紧致性的载体 universe `max u w`。涉及 LS 的版本要求可满足的抽象句子有可数模型。

FOᵏ 双向刻画同样覆盖至多二元的纯关系词汇及零元关系，正向适用于任意给定的载体 universe，反向使用 `max u w`。其中句子级石子保持定理适用于任意有限元数的关系符号和任意 k。

`BoundedArity` 的两项逻辑级刻画覆盖任意有限元数上界 `m` 与 `2 ≤ m < k`，包括零元关系。正向在指定载体 universe 内的所有非空模型上给出等价句，反向使用 `max u w`。有限支撑给定时，构造只要求辅助词汇上的可数紧致性。Audit 使用具体的 `VariableLogic 4` 实例检查 `m = 3`、`k = 4` 的情况。

`BoundedArityLowenheimSkolem` 在相同范围内验证紧致性与句子级可数模型性质的刻画。给定有限支撑时，紧致性条件为辅助词汇上的可数紧致性。双向版及紧致性下可数模型性质与潜在同构不变性的等价使用 `max u w`。Audit 将三元词汇上的 FO⁴ 嵌入和 FO 的模型论性质代入主定理。

逐句保持推论适用于任意给定载体 universe。它把紧致性作为原逻辑的性质，石子不变性只施加于待翻译的抽象句子。

一元词汇的理论 LS 版本允许任意可数个零元和一元关系符号。LS 施加在可数词汇中的可数理论上。潜在同构和石子版本允许符号 universe 内任意基数的至多一元词汇。各版本的正向覆盖给定载体 universe 的全部非空模型，反向使用 Mathlib FO 紧致性的载体 universe `max u w`。

一变量逐句定理要求双副本词汇上的紧致性与 FO¹ 嵌入，以及扩张和布尔闭包。证明使用对角支撑与一轮石子型。逐句定理和有界元数逻辑级刻画的正向适用于任意给定载体 universe。逻辑级刻画的反向使用 `max u w`。

## 可复现性

工具链锁在 `lean-toolchain`，Mathlib 与传递依赖锁在 `lake-manifest.json`。开发时复用了本机现有的 Mathlib 缓存。另在独立工作目录按 manifest 的提交检出各依赖，使用 Mathlib 二进制缓存，并从空的本项目构建目录重新编译。压缩包只包含本库源码、配置、说明和验证输出。

实际运行了 `lake build` 和 `lake env lean Lindstrom/Audit.lean`。干净构建通过 2,454 项任务。379 条声明的审计只出现 `propext`、`Classical.choice`、`Quot.sound`。审计覆盖第一和第二定理、一元石子计数判准，以及有界关系元数上的句子级 LS、潜在同构与石子刻画。Audit 验证了空词汇中二元素与三元素结构二石子等价、三石子不等价的实例。[完整构建输出](verification/build.txt) · [公理审计原始输出](verification/axioms.txt)










## 一元有限模型与表达能力差异

`Monadic.small_representative` 对任意非空结构给出同一载体宇宙内的有限代表，保持所有 k 变量句子的真值。`Monadic.finite_model` 给出可满足句子的有限模型。纯关系语言元数至多为 1，一元符号数 r 有限，零元符号可以无限。精确最坏上界在 k = 0 时为 1，在 k > 0 时为 k · 2^r。`Monadic.sharp` 用带等号的单个句子达到上界，最优性声明中载体与语言符号处于同一宇宙。

`BoundedArity.strict_gap_iff` 统一了 2 ≤ m < k 时的判据。在已有正则性、紧致性和包含 k 变量片段的假设下，逻辑可由 FO 表达且严格强于 k 变量片段，当且仅当它满足句子级可数模型性质，并能区分一对 k 卵石等价结构。此结果不涉及 FO³ 有效第二定理。
