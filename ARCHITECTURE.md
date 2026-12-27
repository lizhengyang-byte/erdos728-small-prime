# ARCHITECTURE — erdos728-small-prime

Lean 4 (`leanprover/lean4:v4.36.0`) + Mathlib v4.36.0，Mathlib 为唯一外部依赖。
根命名空间 `Erdos728`。本项目从空目录独立构建，没有导入、复制或改写
`pickhardt/erdos-728` 的任何 Lean 文件，也没有引入该仓库的 `Carry.lean` 谓词、
`q > 2k` domination lemma 或 iterated geometric lifting bound。

## 1. 模块 DAG

```
Basic
  └─ Problem (仅定义：factorialDivides, erdos728Triple,
              erdos728UnboundedTriples, erdos728Statement)
       ├─ Reduction (Lemma 9；二项式整除 ↔ 逐素数 multiplicity 比较)
       │    └─ Valuation (Kummer/residue exceedance；小素数湮灭 Lemma 11)
       │         ├─ Counting (Lemma 5 区间模 q 计数)
       │         │    └─ SmallPrimeCounting (Lemma 12 筛法式推进转移；路线标志)
       │         │         └─ GoodN (Prop 13 的 GoodN 组合)
       │         ├─ PrimeBounds (theta/pi 的 Chebyshev 型界)
       │         │    └─ ModulusBound (Lemma 10: log modulus ≤ k/(8C))
       │         ├─ DigitCount (Lemma 7/8 的数字向量计数)
       │         ├─ Parameters (C, η, ε0, xval, yval, zval, lam, Jval, modulus)
       │         ├─ Asymptotics (指数/对数最终估计工具)
       │         └─ Bounds (逆立方式和、低权重剩余类、与 modulus 互素)
       │              └─ GoodN ── Thresholds (eventually_goodThresholds,
       │                                   eventually_exists_goodN)
       │                    └─ BadA (Lemma 14/15/16；四项总界；
       │                             eventually_exists_nonbad_a)
       │                         └─ Assembly (erdos728Main)
       └─ CheckAxioms (#print axioms Erdos728.erdos728Main)
```

根文件 `Erdos728SmallPrime.lean` 一次性导入上述全部模块。最终依赖闭包仅含
Mathlib 与库内模块。

## 2. 验证门禁（本机实际运行结果）

- `lake build`：Build completed successfully（全部 4106 jobs）。
- `grep -RInE '\b(sorry|admit|axiom|unsafe|implemented_by|native_decide)\b' --include='*.lean' .`：
  无输出。
- `lake env lean CheckAxioms.lean`：
  `'Erdos728.erdos728Main' depends on axioms: [propext, Classical.choice, Quot.sound]`。
- `GOAL_STATE.md` 记录最后成功编译点；不再存在停止条件报告。

## 3. 关键引理与已有高次幂进位补偿路线对照

| 本库声明 | 数学内容 / 论文位置 | 高次幂补偿路线中的对应物 | 是否复用 |
|---|---|---|---|
| `Problem.factorialDivides` | 阶乘整除谓词 | 同名型谓词 | 否（重定义） |
| `Reduction.factorialDivides_iff_binomialDivides` | Lemma 9：阶乘整除 ↔ 二项式整除 | Reduction 桥接 | 否，直接由 Mathlib `Nat.choose_mul_factorial_mul_factorial` 证明 |
| `Reduction.binomialDivides_iff_forall_prime_multiplicity_le` | 二项式整除 ↔ 所有素数 multiplicity 不等式 | 素数赋值比较 | 否 |
| `Valuation.multiplicity_choose_eq_residueExceedCount` | Lemma 3：Kummer 的累计 residue exceedance 形式 | Kummer/进位计数 | 否，使用 Mathlib `multiplicity_choose` |
| `Valuation.digitExceedCount_le_multiplicity_choose` | Corollary 4：数字 exceedance 下界 | 低位进位控制 | 否 |
| `Valuation.multiplicity_choose_eq_zero_of_pow_dvd_add_one` | Lemma 11：小素数湮灭 | 无同名核心引理 | 否；small-prime 核心 |
| `Counting.card_filter_Ico_mod_le` | Lemma 5：区间剩余类计数 | Counting 工具 | 否 |
| `SmallPrimeCounting.progressionTransfer_sieve` | Lemma 12：筛法式推进转移 | 参考库无对应物（路线标志） | 否；仅用 Lemma 5 与互素乘除 |
| `DigitCount.card_vecExceedLeOne_le` / `card_vecExceedLeOne_le_exp` | Lemma 7：few-exceedance | 高次幂补偿中的 carry-rich 计数方向相反 | 否 |
| `DigitCount.lowWeight_count_le` / `card_residue_lowWeight_le` | Lemma 8：低权重数字向量计数 | 参考库无对应物 | 否 |
| `PrimeBounds.theta_le`, `pi_le` | Lemma 6：Chebyshev 型界 | Chebyshev | 自行证明的弱常数版本 |
| `ModulusBound.log_modulus_le_eighth` | Lemma 10：模数大小估计 | 无同名对照 | 否 |
| `GoodN.exists_goodN_of_thresholds` | Prop 13：选择 Good `N` | 无同名对照 | 否 |
| `BadA.medium_bad_card_le` / `large_bad_card_le` | Lemma 14、15：medium 与 large 坏点估计 | 无 Carry/domination/lifting 体系 | 否 |
| `BadA.bad_card_le_four_terms` | Prop 16：四项坏点总界 | 参考库对应结论走不同证明机制 | 否 |
| `BadA.eventually_exists_nonbad_a` | 四项各 `< |I|/8` 得存在非坏 `a` | 无对应物 | 否 |
| `Assembly.erdos728Main` | 最终定理（`Problem.erdos728Statement`） | 最终定理 | 仅数学结论相同，证明独立 |

**不同路线标志**：`SmallPrimeCounting.progressionTransfer_sieve` 与
`BadA.bad_card_le_four_terms` 共同构成小素数筛法计数核心；其机制是先以小素数模数
`M` 强制 `ν_p(C(N,k)) = 0`，再对 medium / large 素数分别计数坏中心值 `a`。这些
声明在 `pickhardt/erdos-728` 中无对应名称或引理体系，证明过程也不调用该仓库的
任何定理名称。

## 4. 非平凡设计选择与数学等价改写

1. **Mathlib 版本适配**：v4.36 中 `padicValNat` 已弃用，统一采用根命名空间
   `Nat.multiplicity`、`multiplicity_choose`（Kummer）以及 `Nat.factorization`。
   这与 `padicValNat_choose` 数学等价，但避免依赖弃用接口。
2. **不使用 `Carry` 谓词**：`Valuation` 只定义
   `residueExceedCount p N r J = #{j∈[1,J] : N % p^j < r % p^j}` 与
   `digitExceedCount`，并用 `pow_le_add_mod_iff` 将 Kummer 条件改写为 residue
   比较；没有建立任何名为 `Carry` 的谓词系统。
3. **Lemma 11 的窗口处理**：论文写 `p^λ > k`，但 `p^λ ∣ N+1` 不自动给出
   `N < p^λ`。实现先证对每个 `j≥1` 有 `k % p^j ≤ N % p^j`，再在足够大的截断
   `J`（`N < p^J`）上调用累计 Kummer 恒等式；`k > N` 的退化情形用
   `Nat.choose_eq_zero_of_lt` 与 `multiplicity_zero_right` 处理。
4. **数值阈值的保守替换**：论文 medium-prime 使用 `exp(-J/8)`；本实现
   `GCond2`/`medium_bad_card_le` 使用略强的低权重阈值 `3J/20`，相应指数为
   `exp(-3J/20)`。`DigitCount` 的低权重计数也以 `3J/20` 表述。该替换只影响常数，
   并由 `Jval_ge_medium`、`Jval_le_medium` 与
   `eventually_sum_medium_phi_le` 吸收，最终渐近结论不变。
5. **素数分布界**：`PrimeBounds` 自证 `theta n ≤ n log 4` 与较粗的
   `pi n ≤ 10 n / log n`（`n≥4`），用于 `log_modulus_le_eighth`；常数比论文宽，
   但 `k/(8C)` 的最终结论仍成立。
6. **最终参数映射**：由题设 `C₁<C₂` 取 `C=(C₁+C₂)/2`，`η=ε/2+1/4`；
   最终三元组取 `b=N-a`、`n=N-k`，于是 `a+b=N`、`a+b-n=k`。`a` 取自
   `goodInterval η N`，`N` 由 `eventually_exists_goodN` 给出；`Assembly` 证明
   `a,b` 的双侧中心性、`n` 的正性、阶乘整除性及两条对数间隙不等式，并令 `k`
   任意大使 `n` 无界。
7. **定义改名**：问题陈述定义命名为 `erdos728Statement`，最终证明定理命名为
   `erdos728Main`，避免命题与证明同名；`CheckAxioms.lean` 审计后者。

## 5. 复现

```bash
lake build
grep -RInE '\b(sorry|admit|axiom|unsafe|implemented_by|native_decide)\b' --include='*.lean' .
lake env lean CheckAxioms.lean
```

工具链与依赖版本见 `lean-toolchain`、`lakefile.toml`、`lake-manifest.json`。
