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

`Native.lindstrom_second_theorem` 的输入直接属于原语言，可含任意有限元数函数和关系，包括零元函数。它要求由自然数满射呈示辅助词汇 `WithArithmetic (RankedCode L)` 中的抽象句子，有效性递归可枚举，否定和合取可计算，并给出含一元标记的算术一阶代码的可计算嵌入。量词相对化由 `guardNat` 实现。结论量化指定载体 universe 内的所有非空模型。纯关系版 `lindstrom_second_theorem_of_effective_fo` 保留原有的有效句法接口。三变量片段与任意 Mathlib 词汇的通用 `Primcodable` 实例留作后续。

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
| ElementaryInvariance | 有限 FO 后承、初等等价不变性与 `LE_FO` 的等价 | 用另一项语义性质判别可定义性 |
| CountableTheories | 保留可数句子族的真值，Mathlib 可满足或有限可满足的可数理论有可数模型，互异常元反例 | 确定理论级 LS 的基数边界 |
| EFGame、FiniteModelsEF、EFRankBound | 双方获胜条件、应答策略、有限秩公式等价、有限结构的同构刻画句及空词汇最优秩 | 纯关系语言上的可复用有限步模型论 |
| NativeFiniteModels、NativeRankZero | 函数图同构与原生同构、保持量词秩的解码、混合词汇有限结构刻画句、零秩无限类型反例 | 区分函数图的有限秩方法与原生的任意嵌套项 |
| TermDepth、NativeProfiles | 固定项深度时的项有限性、联合有界语义类型、保持两项界的特征公式、实际有界理论的有限性和初等等价判别 | 原生函数词汇的有限型基础 |
| GeneratedStructure、GeneratedRank | 由生成元数量与项深度控制刻画句，Mathlib 生成闭包接口，秩零不能刻画有限非空结构，常元生成链的秩一最优性 | 将有限结构的量词秩界从载体大小改为生成元数量 |
| GeneratorRankSharpness | 二循环族的最少生成元数，秩至多 k 的原生公式保持，最优秩 k+1 且项深度至多二的刻画句 | 固定的一元函数词汇，覆盖任意深度的项 |
| ExecutableAtoms、FiniteCompare、FiniteCompareExamples | 可执行的项、原子和应答枚举，有限模型比较的充要正确性，实际输出 Mathlib 区分句 | 原生有限模型，允许函数、常元、零元关系和空载体 |

**FO 实例。** 全紧致性和有限出现性在纯关系载体 universe 为 `max u w`、原生载体 universe 为 `max u v w` 时成立。为处理句子级 LS，先将支撑以外的同元数符号映到一个备用符号，得到可数词汇中的 FO 句子。对有限模型直接返回原模型，对无限模型调用 Mathlib 的向下 LS 定理。将小模型沿符号映射取 reduct 得到原语言的可数非空模型。所用符号映射允许合并未使用的符号，调用的是已经证明的 FO 翻译相容性。Audit 中另有一项实例检查，把 FO 的所有前提直接传给 B 版主定理。

## 可复现性

工具链锁在 `lean-toolchain`，Mathlib 与传递依赖锁在 `lake-manifest.json`。开发时复用了本机现有的 Mathlib 缓存。另在独立工作目录按 manifest 的提交检出各依赖，使用 Mathlib 二进制缓存，并从空的本项目构建目录重新编译。压缩包只包含本库源码、配置、说明和验证输出。

实际运行了 `lake build` 和 `lake env lean Lindstrom/Audit.lean`。干净构建通过 2,344 项任务。227 条声明的审计只出现 `propext`、`Classical.choice`、`Quot.sound`。审计覆盖第一、第二定理的纯关系和原生混合语言版本、停机多对一归约及代码级的一元相对化。[完整构建输出](verification/build.txt) · [公理审计原始输出](verification/axioms.txt)









