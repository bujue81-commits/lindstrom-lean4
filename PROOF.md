# 证明对应与定理依赖

## 语义目标

给定 `R : ℕ → Type u` 和 `φ : A.Sentence R`，目标是存在 `ψ : (lang R).Sentence` 使每个非空模型的两种满足关系等价。`AbstractLogic.LE_FO` 在选择 ψ 之后才量化模型。整个反证从这一存在命题的否定开始。可数性只出现在反证最后构造的一个辅助模型上。

## 证明链

1. **紧致性产生有限支撑。** 在 `Copies R` 中，两个逐元数注入产生 φ 的左右翻译。对每个关系符号，`agreeSentence` 对一个完整参数元组全称量化；零元时没有量词。全部对应关系相等会使两个 reduct 相等，因而与“左真右假”不相容。全紧致性抽出有限不可满足子族。把同一载体上的任意两组关系解释合成一个双副本结构，交换两组解释即可得到真值等价的两个方向。实现为 `finiteOccurrence_of_compact`。A 版直接接受这种同载体语义支撑。
2. **有限秩类型。** 在 k 个位置上，原子测试包括每对位置的相等性，以及每个 m 元关系和每个从 Fin m 到 Fin k 的参数安排。第零层记录满足的原子测试。后一层记录原子信息与可实现的单元素扩张类型集合。有限词汇下这两个幂集构造保持有限性。`profileFinite` 证明候选类型有限，其中允许不一致类型。`realize_characteristic` 给出满足特征公式当且仅当类型相等。`profile_eq_iff_agree` 进一步识别它与全部量词秩至多 n 的 FO 公式的一致性。
3. **抽取反例。** 固定有限支撑 F，在它的 reduct 中，对所有出现于 φ 正例的 n 阶类型作特征句的有限析取。若同类型保持真值，将此句沿包含映射翻译回原语言即得 FO 定义。因此 `rank_counterexamples` 对每个 n 给出一对原语言模型，其支撑 reduct 同类型，而 φ 真值相反。φ 始终在原词汇解释。
4. **有限层见证。** 已匹配的元组给出二元图。相等原子保证单值和单射，关系原子保证所有被匹配元组的关系真值一致。`tupleGraph_good` 的论证同时涵盖空元组和零元关系。`match_extension` 利用扩张类型集合相等选取匹配元素；对称使用给出另一方向。在深度 d 的第 k 层保留 d−k 秩信息，直到最后一层。`level_forth` 与 `level_back` 给出包含原图的新图。
5. **真正的一阶编码。** `Aux R` 有左右论域谓词、每个原关系的左右副本、三元图谓词，以及由 `Option ℕ` 标号的层谓词。左右副本允许两侧的零元关系具有不同真值。图代码直接作为层谓词的元素。`Clause` 的每个构造都产生 Mathlib 公式与其语义证明。`good` 遍历有限的 F，`inc` 表示图包含，`extend` 要求向目标层扩张。其正确性分别见 `eval_good`、`eval_inc`、`eval_extend` 与 `eval_step`。相对化的两份 φ 与两论域非空的条件合并为 `opposes_describes`。
6. **可数理论的有限可满足性。** `Constraint` 以一个索引表示两侧真值相反且初层非空，以其余自然数索引表示相邻层约束。每个索引都由 `constraint_describes` 对应到抽象句子。对有限索引集，取其中后继层号的最大值 d。见证模型的载体是不交并，包含左右原模型、所有二元图代码和用于第二定理编码的 `Fin (d+1)`。见证载体允许无限。原模型到解码两侧的同构分别为 `Witness.leftIso` 与 `Witness.rightIso`。`encoding_finitely_satisfiable` 和 `encoding_theory` 给出实际的抽象句子族，并证明每个有限子族有共同模型。
7. **从层理论到一个句子。** 可数紧致性产生满足所有层约束的 W。在同一载体上把预留谓词 `level none` 的解释改为各标准层之并，得到 `activate W`。两个论域、图与关系副本仍解释出相同的两侧结构。活动图的任一成员属于某一标准层，其后继层提供所需扩张。`activate_step` 与 `active_model` 完成此转换。活动集非空、向自身的扩张和两侧对 φ 的分歧现在可以合为一个抽象句子 θ。主证明只对 θ 使用一次句子级 LS。
8. **同构矛盾。** 在 θ 的可数模型中，解码每个活动图为 Mathlib 的 `PartialEquiv`。`countable_back_and_forth` 在指定系统中构造单调链，使用 Mathlib 的可数共尾序列和 `DirectLimit.partialEquivLimit`。链覆盖左右两侧，故得到 `Language.Equiv`。有限载体也适用。`active_iso` 给出支撑 reduct 的同构；`holds_of_support_iso` 沿此双射搬运整个原语言的解释，再对同一载体上的两种解释应用支撑性质。两侧必须对 φ 同真同假，矛盾。

## 第二定理的投影有限性和有效归约

1. **统一层索引。** `rankedClause_correct` 证明一个 Mathlib 一阶句子刻画局部层条件。一个一元谓词指定索引域，一个二元关系把代码指派给索引，另一个二元关系比较索引。条件要求一个有代码的最小索引，非末端索引有无中间点的后继，并要求沿每个这样的后继双向扩张图。比较关系只需满足代码中明列的局部条件。对深度 d，`Witness.ranked_system` 用 `Fin (d+1)` 的严格顺序实现这些条件。两侧的原始关系解释和零元关系均沿用既有见证。
2. **排除无限投影。** 最小索引的前缀有限，有限前缀在无中间点的后继处仍然有限。若整个索引域无限，每个有限前缀都还能扩张。因此 `RankedSystem.active_of_infinite` 证明位于有限前缀处的图组成非空双向扩张系统。`no_infinite_index` 把这批图标记到活动谓词，使用第一定理已有的单句描述、句子级 LS 和可数 back-and-forth 得出矛盾。`projective_finiteness_of_not_fo` 合并两条论证，给出恰好所有正有限大小的投影。
3. **拼接有限输入。** `guardedInput` 在和词汇中嵌入输入 FO 句子并将量词限制到投影。`insertInputIso` 证明任意同大小有限输入结构都能在该投影上实现，包括任意解释的零元关系。于是 `finiteValid_iff_guarded_consequence` 把输入的有限有效性刻画为固定投影句对相对化输入的语义后承。
4. **有效归约。** `finiteValidity_re_of_projective` 使用可计算的合取、否定和受限输入翻译，加上一个固定的投影句代码，得到到抽象有效性的可计算归约。
5. **有限算术。** `realize_axioms` 用一个 FO 句子给出严格全序、加法和乘法图的递推公理。有限模型的顺序与某个 `Fin n` 同构。`add_iff` 和 `mul_iff` 表明这些关系恰好是初始段上的自然数运算图。`pair_iff` 进一步定义 Mathlib 的自然数配对函数。`eval_numeral` 刻画指定自然数在初始段中的位置。固定词汇中的第四个关系保存计算记录，在纯算术公理中任意解释。
6. **计算规则。** `Program.of_primrec` 从 Mathlib 的原始递归证明取得一个有限程序表达式。`Evaluation.exists_bound` 为每次求值找到一个容纳整个计算证书的有限初始段。用三元关系保存程序标签、输入和输出。由 `eval_checksClause`，它在有限模型中满足各个局部计算规则，当且仅当相应的 Mathlib 一阶校验句成立。`Evaluation.of_checks` 对程序结构归纳，对原始递归的递推参数再作自然数归纳，证明校验图中每条记录都给出真实证书。`graph_canonical` 用有界证书解释标准有限模型中的计算关系。
7. **停机与有限模型。** `boundedHaltCheck` 使用 Mathlib 的 `Code.evaln`，其原始递归性已证明。`finite_model_computation_iff` 把指定的输入输出查询转换为一阶有限可满足性。`finite_model_halts_iff` 专门化到停机检查器，将程序停机等价于对应句子有有限模型。取该句的否定，并调用 Mathlib 的停机补集定理，得到 `trakhtenbrot_finite_validity`。
8. **统一的输入编码。** `ArithmeticCode` 用 de Bruijn 索引编码固定输入词汇的 Mathlib 有界公式。`Codec.read_write` 证明结构解码与编码复合为恒等，`Codec.readNat_surjective` 把该结论专门化到所有闭句。`primrec_numeral` 构造原始递归的数词代码。停机归约的算术公理、计算校验公式和查询的其余成分只需固定代码，随输入变化的部分由数词代码生成。`computationCode_realize_iff` 证明生成的代码在有限模型上的正确性；`halting_complement_reduces_to_finite_validity` 给出 Mathlib `ManyOneReducible` 的实例。
9. **表达力上界。** `lindstrom_second_theorem_of_effective_fo` 只要求固定输入词汇的全体一阶代码有统一的可计算嵌入，并要求对抽象句子代码做可计算一元相对化。`EffectiveFOOperations.translate_correct` 证明这两项运算复合后满足相对化语义。可计算归约只在投影句成立的模型中使用这一等价，此时投影论域已知非空。这样得到的 Mathlib 一阶等价句覆盖指定载体 universe 内的全部非空结构。

```mermaid
flowchart TD
  rank[各秩分歧模型] --> ranked[单句层编码和正有限索引见证]
  ranked --> proj[投影定义有限性]
  prefix[无限索引中的有限前缀] --> active[活动图与单句 LS]
  active --> proj
  proj --> red[有限有效性到抽象有效性的可计算归约]
  finite[有限算术的自然数坐标] --> encoding[停机有限模型编码]
  cert[有界原始递归计算证书] --> encoding
  halt[Mathlib 停机补集非 r.e.] --> obstruction[固定输入族有限有效性非 r.e.]
  codec[统一 FO 编码与原始递归代码生成] --> obstruction
  encoding --> obstruction
  red --> second[给定有效呈示下的第二定理]
  obstruction --> second
  presentation[统一 FO 嵌入与可计算相对化] --> second
```

## 第二定理的原生含函数版本

1. **原生投影有限性。** `RankedCode L` 在两份带函数的原语言和原生部分同构编码上扩张三个层索引谓词。`ranked_clause_describes` 使用已验证的函数图到原生项等式的译码，让同一套有限层条件在原生语言中由一阶句子表达。`NativeWitness.ranked_system` 以各秩的分歧模型实现有限层，函数图的真值通过 `NativeWitness.good_transfer` 沿部分匹配转移。无限层域产生活动系统后，`Native.active_split_impossible` 复用第一定理的原生修复与单句 LS，保持相对化句的有限支撑并把两侧变成可取 reduct 的函数闭子域。
2. **在纯关系 reduct 上解释算术。** `Native.UnaryDomain` 是一元谓词所选的子集。`Native.arithmeticWorld` 只读取算术关系与该标记，所以即使原语言的常元不落在投影域，算术句仍有明确的限制语义。`Native.insertArithmetic_world` 复用纯关系扩张，将任意同基数的有限算术结构放进该域。`Native.insertArithmetic_reduct` 证明扩张的原生 reduct 等于原模型。`Native.finiteValid_iff_nativeGuarded` 得到对原生辅助模型的后承等价。
3. **先相对化一阶代码，再嵌入。** `MarkedCodec.read_write` 覆盖四个算术关系和一个一元标记上的所有一阶句子。`MarkedCodec.primrec_guardNat` 给出原始递归代码变换。`MarkedCodec.readNat_guardNat` 对所有输入代码证明解码等于 Mathlib 一阶量词相对化。原生有效呈示只需提供这一固定扩张词汇的统一一阶代码嵌入。
4. **归约与全模型结论。** `Native.finiteValidity_re_of_projective` 用已知的停机有限模型编码与原生投影句把有限有效性归约到抽象有效性。若存在非一阶可定义的原生句子，有限有效性将是递归可枚举的，矛盾。`Native.lindstrom_second_sentence` 输出原语言的 `L.Sentence`，直接量化指定载体 universe 中的所有非空 `L.Structure`。

```mermaid
flowchart TD
  rank[原生各秩分歧模型] --> proj[原生投影定义有限性]
  fix[函数闭域修复与单句 LS] --> proj
  guard[一阶数值编码上的原始递归相对化] --> red[到原生抽象有效性的可计算归约]
  proj --> red
  arith[保留原生 reduct 的纯关系算术扩张] --> red
  red --> result[原生第二定理]
  halt[停机补集到有限有效性的多对一归约] --> result
```

## 第一定理依赖图

```mermaid
flowchart TD
  copied[双副本句子与全紧致性] --> support[有限语义支撑]
  finite[原子测试与有限类型] --> char[特征公式正确性]
  char --> counter[每一秩的分歧模型]
  finite --> match[元组图与有限步扩张]
  counter --> fsat[编码理论有限可满足]
  match --> fsat
  syntax[FO 编码与抽象相对化] --> fsat
  fsat --> compact[可数紧致性]
  compact --> active[活动谓词与单句 θ]
  active --> ls[句子级 LS]
  ls --> iso[可数支撑 reduct 同构]
  chain[部分同构链取极限] --> iso
  iso --> A[可数紧致性版 LE_FO]
  support --> B[全紧致性版 LE_FO]
  A --> B
  B --> graph[图解释下常元与函数的表达力上界]
  graph --> constants[有限个体常元定理]
  closure[参数存在封闭与单点标记] --> constants
```

## 含常元和函数的翻译

`GraphSymbol L` 为每个 n 元函数引入一个 n+1 元关系，首项为函数值。常元对应一元单点谓词。在 `graphWorld L M` 中，所有图都直接由 M 的函数解释产生。`decode` 把图原子还原成一条项等式，`sentence_decode` 证明语义正确。`value` 反向为子项取值引入存在见证，`encode` 递归处理绑定变量，`sentence_encode` 对每个原语言的 FO 句子证明翻译正确。两个方向的语义等价均适用于任意非空原语言结构。这里先在全部关系结构上应用纯关系定理，再专门化到合法函数图，因而无需把图总性当作抽象逻辑额外的紧致性假设。

## 独立的有限常元句法

`ParameterLogic` 在一份纯关系结构及 k 个指定元素上解释参数表达式，满足关系由调用者独立提供。取 Mathlib 原语言 `(lang R)[[Fin k]]` 的图词汇。在此词汇中给第 i 个指定元素加上第 i 个常元图谓词的原子约束，与原参数表达式的扩张合取，然后存在封闭整个参数元组。纯关系主定理给出封闭句的 FO 定义。任意原语言结构的每个常元图恰为单点集，因而所有见证参数都等于该结构中各常元的解释。把所得 FO 句解码回原语言即得 `lindstrom_with_constants`。多个常元可以解释为同一个元素。


## 原生含函数词汇

`Native.Logic` 的满足关系直接解释原语言 L 的抽象句子。下面的步骤复用有限类型和内部编码，并保留该满足关系。

1. **有限支撑。** `Native.finiteOccurrence_of_compact` 在 L 的两份副本中要求每个原关系真值相同、每个原函数取值相同。函数取值相等也可由其图关系对所有参数一致表示。全紧致性抽取有限支撑。A 版可直接使用有限出现前提。
2. **有限秩反例。** F 是原句 φ 的语义支撑，以有限个图符号索引。对 F 的关系图 reduct 使用现有特征公式，沿包含映射翻译后再把图原子解码成原语言项等式。因此可定义性反证仍产生同一原语言中的真正 FO 句子。实现为 `Native.rank_counterexamples`。
3. **原生相对化与有限封闭。** 对 φ 选取在新一元谓词扩张中的相对化句 ψ。取 E 为 ψ 在扩张语言中的有限支撑与 F 的自然像之并。内部语言有 L 的两份副本，以及两论域、层次和图代码的关系符号。相对化句在对应副本上解释。编码只要求 E 中的函数保持各自论域封闭。零元情形的闭包要求恰是常元属于对应论域。
4. **紧致性与句子级 LS。** 在有限深度见证中，两份原生函数分别取值于对应论域。边端点具备正确的域标签，于是读取它们的原生函数图即可复用有限层保持关系的证明。层理论的有限可满足性见 `Native.encoding_theory`。激活所有标准层时，两侧标记 reduct 相等。把活动图的非空性、扩张和两侧 ψ 分歧合并成一个句子后，才使用句子级 LS。
5. **使相对化合法并导出矛盾。** 在可数模型里，每侧保留 E 中的函数，并令其余函数统一取该侧任一指定元素。修复保持 ψ 真值，并使每侧对全部原语言函数封闭。对已修复的两侧做相对化，得到对 φ 真值相反的原语言模型。活跃图给出 F 上的图 reduct 同构，F 中各函数的图在修复中保持。将此同构搬运到整个原语言并应用 F 的语义支撑，两侧必须对 φ 真值相同。对应 `repair_agree`、`repair_closed`、`graph_side_iso` 和 `Native.holds_of_support_iso`。

```mermaid
flowchart TD
  support[原生有限支撑 F 与相对化句的有限支撑] --> closure[有限的函数封闭条件 E]
  profile[有限函数图词汇上的等秩反例] --> theory[原生编码理论有限可满足]
  closure --> theory
  theory --> active[可数紧致性与活动谓词]
  active --> ls[一个句子的可数模型]
  ls --> repair[修复未受支撑约束的函数并对两侧相对化]
  ls --> iso[支撑图 reduct 的同构]
  repair --> def[原生句子的一阶可定义性]
  iso --> def
```

## 反向传递与初等等价

`Logic.AtMost` 在同一结构上逐句比较两个独立的抽象满足关系。向表达力较强的逻辑翻译理论时，对像中的每个有限子理论，为其中每句选一个原句。这样得到原理论的有限子集。原理论有限可满足时，译后有限子理论也可满足，因而可以应用目标逻辑的紧致性。模型再沿逐句语义等价满足整个原理论。翻译允许多条原句对应同一句。句子级 LS 与语义有限出现则可直接沿一对等价句传递。将这些结论应用于 FO 实例得到 `properties_of_le_fo`。与原生 A、B 版主定理合并后，分别得到 `lindstrom_iff_countable_compactness` 与 `lindstrom_iff_compactness`。

`finite_fo_consequence` 证明，如果 FO 理论蕴涵某个抽象句子，则已有一个有限合取蕴涵它。把理论逐句嵌入抽象逻辑，并加入目标句的否定，再对不可满足的结果应用全紧致性。应用该引理时，令 T 为抽象句 φ 的所有 FO 后承。若某模型满足 T 而 φ 在该模型中为假，由初等等价不变性，该模型的完整 FO 理论蕴涵 φ 的否定。于是有限合取 δ 已经蕴涵 φ 的否定，且 δ 在该模型中成立。但 δ 的否定属于 T，产生矛盾。因此 T 蕴涵 φ。再次应用有限后承引理，得到与 φ 等价的 FO 句子。反向直接使用 Mathlib 的 `elementarilyEquivalent_iff`。

```mermaid
flowchart TD
  fof[FO 的紧致性与句子级 LS] --> inherit[沿逐句等价传递性质]
  native[原生 A/B 主定理] --> equiv[双向最大性刻画]
  inherit --> equiv
  finite[全紧致性给出的有限 FO 后承] --> invariant[初等等价不变性判别]
```

## 潜在同构刻画

1. `PartialIsoSystem.finite_part` 把系统中的任意图限制到有限子图。扩张时先在原系统中找到含新匹配的图，再把这一对元素添加到当前有限图。
2. `PartialIsoSystem.realize_bounded` 对 Mathlib 公式归纳。原子公式使用图的保等与保关系性质。量词步骤使用双向扩张。由此得到 FO 句子的潜在同构不变性。
3. `Encoding.active_potentiallyIsomorphic` 从紧致性构造的活动层直接读出部分同构系统，载体可任意大。`holds_of_support_potentiallyIsomorphic` 将有限支撑之外的关系都解释为空，再利用语义支撑恢复原句真值，与编码中两侧真值不同矛盾。
4. `AbstractLogic.LE_FO.compactness` 将有限可满足的抽象理论逐句翻译到 FO 并应用 Mathlib 紧致性。反向的潜在同构不变性由第 2 步传递。双向结果见 `lindstrom_iff_compactness_and_potentialIso`。
5. 原生版在函数图与原关系上定义 `Native.Model.PotentiallyIsomorphic`。从支撑上的系统选出一对已匹配元素，并将系统限制到含这一对的图。支撑外的函数在两侧分别以这对元素为常值。保等性质因此同时保证新函数图得到保持。再使用 `Native.repairedSide_holds_iff` 恢复原句真值。双向结果见 `Native.lindstrom_iff_compactness_and_potentialIso`。

### 从三变量片段出发

1. `VariableFormula` 用 `Fin k` 固定变量名集合。量词可以重新绑定同一名称，`realize_compile` 证明编译到 Mathlib 的公式后保留满足关系。`finiteSupport_of_compact_variableLE` 表明逐符号比较两份解释只需与元数相同数量的变量，所以在至多二元词汇上，FO² 已足以抽取有限支撑。
2. `RelationExpression.realize_formula` 验证用第三个变量表达二元关系的复合。部分映射通过二元成员关系连接到元素对代码，每个元素对代码还有两条二元端点关系。于是 `PairEncoding.graph_step` 和 `graph_partialIso` 可以从三变量句子解出扩张和保结构性质。
3. `ThreeVariable.Witness` 将任意有限深度的匹配结构编码成模型。有限子理论只需其最大层号对应的深度，因此 `encoding_finitely_satisfiable` 可直接用有限秩反例。可数紧致性得到所有数字层，`models_potentiallyIsomorphic` 将这些层一起解为双向扩张系统。
4. `ThreeVariable.lindstrom_of_compactness_and_potentialIso` 以潜在同构不变性消除两侧真值不同的可能。反向将理论翻译到 FO，并传回 FO 的紧致性及潜在同构不变性。正则性使用项目的扩张相容、布尔封闭和相对化接口。紧致性及潜在同构不变性只要求在至多二元词汇上成立。
5. 句子级 LS 路线复用第 3 步的模型。`ThreeVariable.activate_models_fixed` 验证把编号层的并解释为活动谓词时，原有的固定条件仍成立。`activate_coverage` 将逐层扩张变成活动系统内的扩张。`activeSplit_describes` 将固定条件、活动系统和两侧的真值相反合成一个抽象句子。
6. `ThreeVariable.activeSplit_not_countable` 将这个句子的任意可数模型解码成有限支撑 reduct 上的同构。有限支撑与同构不变性迫使两侧对原句有相同真值，给出矛盾。反向把抽象句子逐个翻译后使用 Mathlib FO 的可数模型性质。双向声明是 `ThreeVariable.lindstrom_iff_compactness_and_ls`。

### FOᵏ 的石子不变性刻画

1. `PebbleSystem.realize` 对公式归纳。遇到量词时，用更新相同名字的石子移动保持归纳假设。`World.pebbleEquivalent_iff_finite_system` 证明这与论文使用的限制封闭有限部分同构系统等价。若部分图少于 k 对匹配，为每对保留一个名字后，至少有一个名字可以移动。
2. `PebbleProfile.realize_characteristic` 刻画原子类型以及移动每个石子后可实现的较低阶类型。在固定有限词汇中，这些特征公式只有有限多个候选类型。若没有 FOᵏ 等价句，`finite_round_counterexamples` 对每个轮数给出一对仍能匹配、却对目标句真值相反的结构。
3. `PebbleUltraproduct.pebbleEquivalent` 将反例序列取沿自然数的超积。响应策略在每个坐标实现该坐标能满足的最强有限要求，故对每个固定轮数最终都正确。Łoś 定理将原子关系和目标一阶句的真值传入超积。两个超积潜在 k 石子同构，仍对目标句真值相反。
4. `RelationalSentenceSupport.sentence_on_reduct` 将任意 Mathlib 关系句限制到实际出现的有限词汇。回到原词汇时，给遗漏符号统一赋空关系以传递不变性，将所得 FOᵏ 句按包含映射带回原词汇。这样得到适用于任意关系词汇的句子级保持定理 `fo_definable_by_pebbles`。
5. 对 k ≥ 3，FOᵏ 包含 FO³。任意潜在同构能应对 k 个石子的移动，所以已验证的 FO³ 定理先给出一阶等价句，再由第 4 步将它化为 FOᵏ。反向用 Mathlib 紧致性与 `PebbleSystem.realize`。`VariableLogic k` 验证有限变量句法自身满足全部前提。

### 逐句的石子保持推论

`AbstractLogic.PebbleFragment` 在目标元数范围内收录石子不变的句子。布尔封闭直接传递，语言扩张由 `World.PebbleEquivalent.reduct` 处理。紧致性通过将有限子理论看作原逻辑中的句子族传递。FOᵏ 句子的保持性保证该片段包含 FOᵏ。

对于一元相对化，`World.PebbleEquivalent.nonempty_domain_iff` 保证两侧标记论域同时为空或同时非空。非空时，`World.PebbleEquivalent.relativize` 把原系统限制到这两个子结构。空时，相对化句与一个只用一个名字的非空测试相合，因此两侧均为假。于是 `lindstrom_sentence_iff_pebbleInvariant` 可以将定理 2.11 用到上述片段，再把等价句对应回原逻辑。

### 有界关系元数上的 FOᵏ

1. `PairEncoding.tuplePullbackFormula` 从 `n` 个配对码和一个空闲变量名开始。它在空闲名字上量化一个端点，再用该配对码原有的名字量化下一个端点。`realize_tuplePullbackFormula` 对剩余坐标归纳，证明最终关系原子正好读取端点元组。
2. `PairEncoding.commonMapFormula` 通过同一个空闲名字检查配对码是否属于同一映射。端点存在性由 `memberEndpointsClause` 保证，唯一性沿用三变量端点句。这样 `realize_tuplePreservationClause` 把 `n + 1` 个变量足够的句子与关系保持条件对应起来。零元关系的保持条件比较双方的零元真值。
3. `BoundedArity.witness_fixed` 在已有的有限深度见证上实现这些句子。它在支持中的每个符号上调用 `witness_preserves`，后者把配对码解出的端点送回原结构。扩张、覆盖与初始层的句子只需要三个变量，可沿名称嵌入搬入 FOᵏ。
4. `BoundedArity.encoding_finitely_satisfiable` 按给定有限子理论的最大层深度选择反例。可数紧致性给出全模型后，`models_potentiallyIsomorphic` 从关系保持与等式保持解出部分同构，并复用 `potentiallyIsomorphic_of_graphs` 组合双向扩张。全紧致性在此前抽取原句有限支撑。
5. 若抽象逻辑在潜在同构下不变，解出的系统足以推出一阶可定义性。若它在 `k` 石子下不变，`fo_definable_by_pebbles` 进一步给出 `VariableFormula.Sentence R k`。两个双向刻画的反向都复用 Mathlib 紧致性和相应不变性定理。`BoundedArity.lindstrom_variable_sentence` 将结论直接写在 Mathlib 的任意非空模型上。

```mermaid
flowchart TD
  realize_tuplePullbackFormula --> realize_tuplePreservationClause
  realize_memberEndpointsClause --> witness_fixed
  realize_tuplePreservationClause --> witness_fixed
  realize_tuplePreservationClause --> models_potentiallyIsomorphic
  witness_fixed --> encoding_finitely_satisfiable
  encoding_finitely_satisfiable --> encoding_model
  potentiallyIsomorphic_of_graphs --> models_potentiallyIsomorphic
  encoding_model --> sentence_of_countable_compactness
  models_potentiallyIsomorphic --> sentence_of_countable_compactness
  sentence_of_countable_compactness --> boundedFO[有界元数的 FO 刻画]
  boundedFO --> boundedPebbles[有界元数的 FOᵏ 刻画]
  fo_definable_by_pebbles --> boundedPebbles
```

### 有界关系元数上的句子级 Löwenheim–Skolem

1. `BoundedArity.active_model` 调用可数紧致性取得全部编号层。将保留的活动谓词解释为各编号层的并。`BoundedArity.fixedClauses_unchanged` 证明固定编码句经变量改名后也只使用解释未变的符号，包括全部高元关系保持句。`activate_models_fixed` 因而把这些句子传给活动模型。
2. 原编号层的双向覆盖推出活动谓词非空且在两个方向上都可扩张。`BoundedArity.activeSplit_describes` 将这一条件、固定编码条件与两侧对原句真值相反的要求合并为单条抽象句子。
3. `BoundedArity.active_potentiallyIsomorphic` 将每层都取为同一个活动谓词，用通用层解码定理得到支持 reduct 的潜在同构。若整个模型可数，两侧子域也可数，双向扩张系统给出真正的 Mathlib 同构。`ThreeVariable.opposite_sides_not_countable` 由有限语义支撑和同构不变性推出矛盾。
4. `BoundedArity.uncountable_sentence_of_not_fo` 汇总上述步骤，从原句不可一阶定义得到一条可满足且所有模型都不可数的辅助句子。句子级 LS 直接否定这种情形。全紧致性先抽取有限支撑，反向则把 Mathlib 紧致性与句子级 LS 沿等价句传回来。

```mermaid
flowchart TD
  encoding_model --> active_model
  fixedClauses_unchanged --> active_model
  models_potentiallyIsomorphic_of_levels --> active_potentiallyIsomorphic
  active_potentiallyIsomorphic --> activeSplit_not_countable
  opposite_sides_not_countable --> activeSplit_not_countable
  active_model --> uncountable_sentence_of_not_fo
  activeSplit_describes --> uncountable_sentence_of_not_fo
  activeSplit_not_countable --> uncountable_sentence_of_not_fo
  uncountable_sentence_of_not_fo --> boundedLS[句子级 LS 刻画]
```

### 任意关系词汇上的 FO¹

1. `OneVariable.pebbleEquivalent_iff_diagrams` 证明两结构一石子等价恰好在它们实现相同的单元素原子图时成立。一轮移动替换当前赋值的唯一值，因此 `OneVariable.pebbleEquivalent_of_one_round` 将一轮等价提升到完整双向扩张系统。
2. 对每个关系符号 R，只需比较两份解释在全相等参数元组上的取值。`OneVariable.diagonalAgreement` 用一个变量表达这个比较，零元关系的情形比较空元组的真值。所有对角比较同时成立时，双副本 reduct 有相同的单元素原子图。
3. `finiteSupportOn_of_agreement` 对指定的可比较元组复用有限出现性的紧致性证明。应用到对角元组后，`OneVariable.finiteSupportOn_of_onePebbleInvariant` 得到有限支撑。取到支撑 reduct，并把遗漏的关系解释为空，可保持抽象句子的真值。
4. 在支撑词汇中，一轮的一石子型只有有限多个。`PebbleProfile.sentence_of_profile_invariant` 生成一个 FO¹ 句子，`OneVariable.sentence_iff_onePebbleInvariant` 将它沿词汇嵌入翻译回原语言。反向由石子系统保持 FO¹ 真值直接得到。

```mermaid
flowchart TD
  realize_diagonalAgreement --> finiteSupportOn_of_onePebbleInvariant
  finiteSupportOn_of_agreement --> finiteSupportOn_of_onePebbleInvariant
  finiteSupportOn_of_onePebbleInvariant --> sentence_iff_onePebbleInvariant
  pebbleEquivalent_of_one_round --> sentence_iff_onePebbleInvariant
  sentence_of_profile_invariant --> sentence_iff_onePebbleInvariant
  sentence_iff_onePebbleInvariant --> monadicPositive[至多一元词汇上的 FOᵏ 刻画 k ≥ 1]
```

### 一元词汇上的 FO²

1. 从 FO² 和全紧致性抽出有限语义支撑。给定任意深度的反例，`Monadic.has_tuple_iff` 将有限秩等价转换为每个支撑一元类型的截断计数相等。`paired_enumerations` 在两侧选出等长的初始枚举。枚举长度低于深度界时，它覆盖该侧的整个类型。
2. `Monadic.Requirement.realize_sentence` 用两变量句子表达标记的类型、唯一性、分离、覆盖和两侧同步。`Monadic.Enumerations.realizes` 验证初始枚举满足给定深度内的所有标记条件，`encoding_finitely_satisfiable` 由此得到原理论的有限可满足性。额外的零元协议句保证两侧每个受支撑的零元关系真值相同。
3. 可数紧致性和理论级 LS 给出整个可数编码理论的可数模型。若某个类型的某一编号未占用，`Monadic.equivOccupied` 把该侧类型纤维与已占用编号建立双射，同步条件保证两侧使用同一编号集合。若所有编号均占用，两侧纤维都是可数无限。`Monadic.sides_isomorphic` 合并这些双射，得到支撑 reduct 的 Mathlib 同构，与两侧对原句真值相反矛盾。
4. `Monadic.lindstrom_iff_compactness_and_theory_ls` 的反向复用 Mathlib 紧致性和已验证的 FO 可数理论模型定理。模型性质的输入是可数词汇中的可数理论，正向主定理覆盖指定载体 universe 内的所有非空结构。

### 一元潜在同构和石子不变性

1. `Monadic.encoding_theory` 复用两变量标记理论和有限可满足性证明。全紧致性提供原句的有限语义支撑，可数紧致性随后用于标记理论。
2. `Monadic.finite_fiber_of_missing` 证明若某编号缺失，每个实现都对应一个更早的编号。`Monadic.fiber_cases` 由两侧标记同步得到每个类型的有限等势或两侧均无限。这个结论适用于紧致性取得的任意编码模型。
3. `FiniteColorMatching.forth` 与 `back` 证明保持一元类型的有限部分双射可以从任意一侧扩张。目标纤维无限时总有未匹配点，目标纤维有限时则用相等的有限基数。配合零元协议，`Monadic.sides_potentiallyIsomorphic` 在支撑 reduct 上构造双向扩张系统。`Monadic.lindstrom_of_compactness_and_potentialIso` 以此推翻两侧对原句真值相反的编码。
4. `Monadic.potentiallyIsomorphic_iff_fibers` 独立给出上述结构判准的逆向。若一侧某类型的实现集有限，有限次扩张可以将其全部覆盖；另一侧任意该类型的点都能继续匹配，因此先前的有限映射已覆盖另一侧的所有实现。
5. 对 k ≥ 2，FOᵏ 包含编码所需的 FO²，潜在同构又蕴含 k 石子等价。`Monadic.lindstrom_variable_of_compactness_and_pebbles` 先得完整 FO 等价句，再用 `fo_definable_by_pebbles` 取得真正的 `VariableFormula.Sentence R k`。
6. `Monadic.lindstrom_variable_iff_compactness_and_pebbles_of_pos` 对 k = 1 调用上述对角支撑证明，对 k ≥ 2 调用一元潜在同构路线。

```mermaid
flowchart TD
  finiteSupport_of_compact_variableLE --> monadicFO[紧致性与潜在同构刻画 FO]
  encoding_theory --> monadicFO
  fiber_cases --> sides_potentiallyIsomorphic
  FiniteColorMatching --> potentiallyIsomorphic_of_fibers
  potentiallyIsomorphic_of_fibers --> sides_potentiallyIsomorphic
  potentiallyIsomorphic_of_fibers --> potentiallyIsomorphic_iff_fibers
  cover_finset --> potentiallyIsomorphic_iff_fibers
  sides_potentiallyIsomorphic --> monadicFO
  monadicFO --> monadicPebbles[紧致性与石子不变性刻画 FOᵏ]
  fo_definable_by_pebbles --> monadicPebbles
```

### 一元词汇的有限石子计数判准

1. `FinitePebbleSystem.cover_finset` 证明可用单个位置覆盖至多 `k` 个元素。对同一一元类型的 `n ≤ k` 个互异元素应用该引理，部分同构将其送到另一侧的 `n` 个同类型互异元素。空位置已经保持所有零元关系。
2. 反向使用所有至多 `k` 对的有限部分同构。添加某一类型的新元素时，若该类型在两侧的实现数相同且小于 `k`，有限部分双射会在目标侧留下空位。若两侧该类型都至少出现 `k` 次，已有位置的配对数少于 `k`，目标侧也有未配对的同类型元素。交换两侧便得到另一方向的扩张。
3. `truncatedCountsAgree_iff_min_card` 把每个有限大小的嵌入判据化为截断后的扩展自然数基数相等。`potentiallyIsomorphic_iff_all_pebbles` 取所有有限 `k` 得到每个类型两侧有限等势或两侧均无限，然后调用已有的潜在同构判准。

## 可数理论与词汇的基数

对指定的可数 FO 句子族，取每个句子的有限语义支撑并求并集。由 `Set.countable_iUnion`，这个符号集可数。原词汇的其他符号按种类与元数映到备用符号。这样得到可数词汇的结构和逐句翻译。调用 Mathlib 的向下 Löwenheim–Skolem 后，将所得可数模型沿原语言到压缩词汇的映射取 reduct。逐句真值等价来自原模型上的语义支撑、压缩词汇中的初等等价和 reduct 翻译。该构造统一了句子级 FO 实例与 `fo_countable_agreement`。后者保留指定句子族的真假。

对任意满足 `LE_FO` 的抽象逻辑，可数理论的翻译像仍可数。FO 的可数理论级 LS 于是沿等价句传回原逻辑。将此结论与原生 Lindström 定理组合，可由句子级 LS 得出可数理论级 LS。反向只需考虑单句理论。

无基数限制的版本由 Mathlib 的 `distinctConstantsTheory` 反驳。取无其他符号的语言，并为每个自然数的子集加一个常元，要求这些常元两两不同。自然数的幂集自己就是一个模型。任何模型都接收来自该幂集的单射，Cantor 定理推出它不可数。Lean 还通过可数理论级 LS 证明此理论不可数。

## 有限步 EF 游戏与最优量词秩

`EF.Wins` 从已有匹配元组出发。当前位置必须给出关系部分同构，此后任一侧任意选点都要有保持剩余轮获胜的应答。`EF.ResponsePlan` 把每个可选点的应答与后续策略一起封装，`nonempty_responsePlan_iff` 证明存在这种数据等价于获胜。`EF.Spoils` 的递归给出反方向的获胜条件。其正确性依赖有限轮数归纳，允许一侧无点可选。

元组图是部分同构当且仅当两侧原子类型相等。后继轮两侧都可应答，当且仅当各自所有单点扩张产生的前一阶类型集合相等。因此游戏获胜与原有的递归类型相等。`wins_iff_rank_agreement` 再用特征公式定理得到有限纯关系词汇上的量词秩判别。零元关系也参与原子测试。

设左侧有 m 个元素。从左侧把全部元素各选一次，耗尽 m 轮后仍保留一轮应答。此时部分映射的定义域已经覆盖左侧。对任意右侧元素，剩余一轮给出匹配的左侧元素，而该左侧元素已经有像。函数性要求其旧像等于这次选取的右侧元素，因此原部分映射已满射。`equiv_of_wins_card_succ` 将它提升为 Mathlib 的 `Language.Equiv`。在有限纯关系词汇中，m+1 阶特征句因而刻画整个有限结构的同构类。

在空词汇中，唯一的原子测试来自相等性。应答已有元素时沿配对取旧像，应答新元素时取尚未出现的元素。对 m 元和 m+1 元结构，m 轮内总能这样应答。因此两者满足相同的秩至多 m 的句子，而一个刻画 m 元同构类的句子必须区分它们。与上界结合，最小可能量词秩为 m+1。

## 原生含函数词汇的有限结构与秩零反例

从原结构同构出发，函数值与相等性都被保留，因而得到函数图同构。反过来，对一个 n 元原函数，把原函数值和 n 个参数组成 n+1 元组。图同构保留其真值，所以同构后的首元素必等于新结构中同一函数对映射后参数的值。n=0 时这就给出常元保存。`equivToGraph` 和 `equivFromGraph` 形式化这两个方向。

原词汇有限时，函数图词汇也是有限的。对有限原结构的函数图应用 `EF.finite_structure_sentence`，然后把图原子解码成原语言项等式。解码逐句保持语义，并且每个原子仍为秩零。布尔运算和量词保持原有语法结构，所以整个句子的量词秩不变。所得原语言句子在同一词汇上的任意非空结构中成立，当且仅当它们同构。

`NativeRankZero.chain m` 的载体是 Fin (m+1)。常元指向 0，一元函数将 i 送到 min(m,i+1)。因此 k 次迭代后的值为 min(m,k)。闭原子句 `stabilization k` 声称第 k 次和第 k+1 次迭代的值相同，它在链 m 中成立当且仅当 m≤k。选取不同的截止点 k 即可区分任意两条不同长度的链，故秩零类型形成无限族。所有这些函数图词汇符号的元数都大于零，空元组的原子测试无法区分它们。这说明图游戏的有限秩等价对应图公式的解码像。原生词汇即使有限，若允许任意嵌套项，固定量词秩也不足以保证语义类型有限。

## 联合限制项深度与量词秩

变量的项深度是零。函数应用的项深度是最大参数深度加一。空参数族的最大值取零，因此常元的深度是一。固定有限变量集合及有限函数词汇后，对深度归纳。深度至多零的项只能是变量。深度至多 d+1 的非变量项由一个函数符号和一个同元数的深度至多 d 的项元组确定。函数符号类型和每个参数类型都有限，故总的项类型有限。

原生原子测试由两项等式或关系符号及其项参数组成。固定项深度后，原子测试有限。对这一测试族应用共用的 `AtomicBasis.Profile` 与 `AtomicBasis.characteristic`。特征公式用有限合取、否定和单个存在量词逐层构造。有限合取与否定保持项深度上界，存在量词不增加项深度且只增加一层量词秩。因此特征公式仍处在两个指定界内。

等类型保持有界公式的证明直接对公式归纳。原子测试由有界项覆盖，蕴涵用归纳假设，量词使用单点扩张类型相等。反向使用任一侧的有界特征公式。每个类型因而至多决定一个实际有界句子理论。`finite_bounded_theories` 把这一事实写成由非空模型得到的理论的集合有限。`elementarilyEquivalent_iff_all_profiles` 对任何给定的一阶句子使用它自己的两项语法界，得到与 Mathlib 初等等价的对应。

## 用生成元控制同构刻画句

固定 k 个生成元的元组。在显式有界版本中，假设每个元素 a 都可由该元组上的项 tₐ 命名，且这些项的深度至多 d。若另一结构与原结构在空元组上的联合界类型相同，就连续匹配 k 个指定生成元，剩下一轮。令映射把 a 送到 tₐ 在对方匹配元组上的值。保持原子等式给出单射，保持关系测试给出关系保存和反映。函数保存使用项 f(tₐ₁, …, tₐₙ)，所以项深度最多再增加一层。零元函数也适用这一步。

剩余一轮负责满射。对方任选元素 b，匹配得到原结构的元素 a。a 已经由某个旧项 tₐ 命名。将该项的变量索引提升到扩张元组后，保持等式 tₐ=a 就迫使 b 成为 a 的像。这给出 `equiv_of_named_profile`。把空元组的联合界特征公式用作刻画句，得到量词秩 k+1 和项深度 d+1 的上界。

对 Mathlib 的生成闭包假设，`Substructure.mem_closure_iff_exists_term` 为每个元素提供一个生成项。将这些项的变量重标为生成元下标，再取有限载体上所选项深度的最大值即可应用显式有界版本。该证明得到 `finite_generated_structure_sentence`。

量词秩零的原生句子是 Mathlib 的无量词公式，因此由原生嵌入保持与反映真值。任何非空有限结构可在 Option 载体上加一个点而得到真扩张，原结构通过 some 嵌入。基数不同意味着两者没有同构，因此刻画有限结构的句子至少需要一个量词。常元生成的有限链中，每个元素可由常元的一定次数迭代命名，k=0 的上界正好可达。

### 二循环族给出精确的生成元秩下界

在只有一个一元函数的词汇上取载体 Fin k × Bool。函数保持第一个坐标并翻转第二个坐标，所以每个索引给出一个二循环。所有原生项都是从某个变量出发迭代该函数，其值的第一个坐标必为某个生成元的索引。于是任何生成整个载体的元组都必须覆盖全部 k 个索引。每个索引选第二坐标为 false 的点则足以生成整个结构，且只需深度一的项。

比较 k 个循环与 k+1 个循环时，在索引集合上使用已有的空词汇 EF 策略。应答时先按该策略选索引，再复制对方点的第二坐标。对任意原生项，求值后的索引仍来自其起始变量，第二坐标只由该变量的第二坐标和迭代次数决定。因此该配对同时保持所有原生原子等式，含任意深度的项。对原生公式归纳即可把索引策略提升为秩至多 k 的真值一致性。

由于两结构的载体基数分别是 2k 和 2(k+1)，二者没有同构，任何刻画 k 个二循环的句子都需要至少 k+1 的量词秩。将此下界和生成元定理合并，就得到量词秩恰为 k+1 且项深度至多二的刻画句。Lean 的结论允许 k=0；非空范围取 k≥1。

## 可执行比较器的正确性

`ExecutableAtoms` 枚举指定深度内的项与原子。每个后继深度添加符号列表中的函数应用，参数来自前一深度所有项的有限元组。列表可以包含重复项。`mem_tuples`、`mem_terms` 与 `mem_atoms` 逐层证明覆盖性。词汇列表和载体列表分别携带完整性证明。

比较器先测试全部有界原子。发现真值不同时返回原子或其否定，使返回公式左真右假。若原子一致，则按剩余量词秩递归搜索。对某个左侧选点，若每个右侧应答都被递归区分，取这些区分公式的合取，再加一个存在量词。这个句子在左侧由该选点实现，在右侧没有见证。当失败的选点发生在右侧时，交换两侧使用同一构造，最后取否定以恢复左真右假的方向。空应答列表使用空合取，因而不需要单独假设两侧非空。

若两侧所有选点都存在应答，则当前原子类型及两侧扩张类型集合相等，恰好给出后继阶类型相等。每次递归只增加一个量词，否定与合取保持两种上界中需要保持的部分。返回值中的证据经 Lean 擦除，运算只需列表、决策过程和句法构造。存在的输出公式满足真实的 Mathlib 满足关系。示例在两条短链上得到区分式 f(c)=f(f(c))，并在无符号词汇下验证两元结构和三元结构需要秩三才被比较器区分。

## Finite representatives and exact size

For positive k, enumerate up to k distinct elements in each unary profile fiber. Take the range of the resulting dependent sum and restrict the original relations. A shorter enumeration exhausts its fiber, so every threshold up to k is preserved in either direction. The sum of lengths is bounded by k times the size of the powerset of the unary vocabulary. For zero variables a singleton carrying the old nullary truths suffices.

For each profile, existentially close a diagram requiring k pairwise distinct witnesses with exactly that profile. Conjoin these closed formulas, reusing the same names. Every model admits an injection from the product of the names and the profiles, since distinct profiles have disjoint fibers. The product itself realizes the sentence by interpreting each unary predicate by membership. For k = 0 nonemptiness supplies the lower bound.

```mermaid
graph TD
  paired_enumerations --> small_representative
  pebbleEquivalent_iff_truncatedCounts --> small_representative
  small_representative --> finite_model
  realize_diagram --> richness_sentence --> sharp
  lindstrom_iff_compactness_and_ls --> strict_gap_iff
  lindstrom_iff_compactness_and_pebbles --> strict_gap_iff
```

Under compactness, the first characterization identifies FO containment with the countable model property. Negating the second identifies failure of k-variable containment with a separating pair. Their conjunction gives the gap criterion, including m = 2 and k = 3.
