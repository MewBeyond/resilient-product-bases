# Resilient Product Bases in Finite Groups

[![Lean 4.24.0](https://img.shields.io/badge/Lean-4.24.0-blue.svg)](lean/README.md)
[![Paper PDF](https://img.shields.io/badge/Paper-21%20pages%20A4-brightgreen.svg)](paper/main.pdf)
[![Unconditional](https://img.shields.io/badge/Status-100%25%20Unconditional%20%26%20Self--Contained-blueviolet.svg)](lean/Conventions.lean)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

[Paper (PDF)](paper/main.pdf) · [Paper Overview](paper/README.md) · [LaTeX Source](paper/main.tex) · [Lean 4 Verification](lean/README.md) · [Public Lean Statements](lean/Conventions.lean) · [Verification Log](lean/verify.log) · [Third-Party Notices](THIRD_PARTY_NOTICES.md)

---

## 简介 / Overview

本仓库**完全无条件且零任何外部数学假设或经典黑盒输入**（100% 直接由 Lean 4.24.0 与 Mathlib v4.24.0 独立证出），研究任意有限群 $`G`$ 中随机乘积基 $`SS = G`$ 在对抗点删除（及点不交打包）下的全标记失效联合分布、精确收敛速率与相变结构。核心成果包括：有界均值下双评分向量的全幂集总变差精确阶 $`O(xp)`$ 与无界均值下任意溢出预算的定量界 $`O((s+1)^2 xp)`$（三类抽样均证出匹配下界与符号反转例）、彻底解决 **Yadin (2007) 公开单集合阈值问题**（给出精确隐式鞍点中心化包络与等中心化子规模群族分离）、完整刻画两处删除相变阈值 $`\alpha_1 \approx 3.25889`$ 与 $`\alpha_2 \approx 21.9052`$（含 $`10^{-9}`$ 精度有理认证界与相关性 $`2/3`$ 二元正态象限值），以及全部固定共轭类规模 $`j \ge 2`$ 的精确临界共轭对协方差上限 $`\arcsin(2/(2j-1))/(2\pi)`$。

This repository establishes **100% unconditional, self-contained** sharp quantitative laws for random product bases $`SS = G`$ under adversarial vertex deletions (and vertex-disjoint packings) in arbitrary finite groups $`G`$ of order $`n \to \infty`$. It resolves Yadin's 2007 open one-set coverage threshold across all finite groups, determines the exact centering displacement envelope, proves sharp $`O(xp)`$ total-variation and universal survival error rates across all three sampling schemes, characterizes the exact Poisson and independent-product regimes, locates both deletion-allowance phase transitions $`\alpha_1, \alpha_2`$, and pins the exact critical conjugate-pair covariance ceiling for every fixed conjugacy class size $`j \ge 2`$. It contains a 21-page zero-warning preprint and a standalone 26,823-line Lean 4.24.0 formalization verified at trust level zero (`--trust=0 -DwarningAsError=true`) with full kernel replay and **zero external mathematical assumptions**.

---

## 统一范围与零外部假设 / Scope and Zero External Assumptions

> All results are unconditional. Let $`G`$ range over arbitrary finite groups of order $`n\to\infty`$ and put $`L=\log n`$. Fix $`0<c<C<\infty`$ and $`A>0`$. Take $`S`$ by independent inclusion with probability $`p`$, as a uniform $`m`$-subset, or as the set of distinct outcomes of $`m`$ independent uniform draws. In the last two schemes set $`p=m/n`$. Assume $`0<p<1`$, $`cL\le x=np^2\le CL`$ and an integer $`1\le h\le AL`$. Products use exactly two elements of $`S`$, possibly equal. A deletion removes a distinct element with all its occurrences. Use either the minimum number of deletions destroying a target or the maximum number of vertex-disjoint representations. A label fails when its score is less than $`h`$.
>
> For bounded expected failure count $`\Lambda`$ in the reference model, the joint labelled law of both score vectors capped at $`h`$ has total variation error $`O(xp)`$ uniformly. For arbitrary $`\Lambda`$ the survival formula has absolute error $`O(xp)`$ uniformly. Both orders are sharp in each scheme. Real window targets $`X`$ use $`p=\sqrt{X/n}`$ for independent inclusion and $`m=\lfloor\sqrt{nX}\rfloor`$ otherwise, unless another rounding is specified.

* **100% self-contained in Lean 4.24.0 + Mathlib v4.24.0**: Every probabilistic, analytic, combinatorial, and group-theoretic ingredient (biased Harris association, Poisson splitting & covariance convexity, stopped inclusion–exclusion, Stirling/local normal limits, bivariate correlated quadrant integral, explicit binary 2-cocycle groups, and affine/semidirect/lamp group families) is proved directly inside the Lean kernel with **zero** conjectural or external classical theorem parameters.

---

## 主要结果 / Main Results

For each $`g \in G`$, put $`c_g = |C_G(g)|`$, $`t_g = n/c_g`$, $`r_g = |\{u \in G : u^2 = g\}|`$, and $`a_g = 1 - 1/(2 t_g)`$. Draw independent Poisson variables on singletons $`\{g\}`$ of mean $`p r_g + (c_g - r_g)p^2/2`$ and on unordered pairs of distinct conjugates $`\{g, g'\}`$ of mean $`c_g p^2`$; let $`Z_g`$ be the incident sum, with

```math
\mu_g = a_g x + r_g\left(p - \frac{p^2}{2}\right), \qquad
f_g = \Psi_h(\mu_g) = e^{-\mu_g}\sum_{i=0}^{h-1} \frac{\mu_g^i}{i!}, \qquad
\Lambda = \sum_{g \in G} f_g.
```

* **Theorem 1 (Quantitative labelled comparison, criteria & uniform overflow survival)** — Writing $`xp = x^{3/2}/\sqrt{n}`$, $`\Gamma = (\min(h, \tau_g), \min(h, \pi_g))_{g \in G}`$, and $`\Gamma_* = (\min(h, Z_g), \min(h, Z_g))_{g \in G}`$:
  * Uniformly for bounded $`\Lambda \le M`$ across all three sampling schemes:

```math
d_{\mathrm{TV}}(P, \mathcal{Q}) \le d_{\mathrm{TV}}\big(\mathcal{L}(\Gamma), \mathcal{L}(\Gamma_*)\big) \ll_{c, C, A} xp(\Lambda + \Lambda^2),
```

    so deletion and packing failure sets coincide simultaneously at every level $`1, \dots, h`$ outside probability $`O(xp)`$.
  * Exact characterizations for bounded $`\Lambda`$ (holding even against arbitrary pairwise-independent fits and refitted Poisson means):

```math
d_{\mathrm{TV}}(P, \mathcal{B}) = o(1) \iff \max_{t_g \ge 2} \min(f_g, 1 - f_g) = o(1), \qquad
d_{\mathrm{TV}}\big(\mathcal{L}(|\mathcal{D}|), \mathrm{Pois}(\Lambda)\big) = o(1) \iff \max_g f_g = o(1).
```

  * With **no bound on $`\Lambda`$**, for every label subset $`U \subseteq G`$ and overflow budget $`s \ge 0`$, the truncated observation $`R_{U, s}^\sigma`$ has total variation error $`O_{c,C,A}((s+1)^2 xp)`$; at $`s = 0, U = G`$ this yields the sharp universal survival law

```math
\mathbb{P}(\mathcal{D} = \varnothing) = \prod_{\text{conjugacy classes } B} \mathbb{P}\big(\forall g \in B,\ Z_g \ge h\big) + O_{c, C, A}(xp),
```

    with matching signed lower-bound witnesses in all three schemes (overestimated for coin/iid draws and underestimated for uniform subsets at limiting mean $`10^{-24}`$).

* **Theorem 2 (Resolution of Yadin's one-set question, sharp saddle envelope & centralizer separation)** — At $`h = 1`$, let $`y = 2\Theta(G)L`$ solve $`\sum_g e^{-a_g y} = 1`$ and $`b`$ solve $`\Lambda(b) = 1`$.
  * For every sequence of finite groups of order $`n \to \infty`$, $`m = \lceil(1+\varepsilon)\sqrt{2\Theta(G)n\log n}\rceil`$ iid uniform draws cover $`G`$ with probability $`\to 1`$ while $`\lfloor(1-\varepsilon)\sqrt{2\Theta(G)n\log n}\rfloor`$ cover with probability $`\to 0`$ (resolving Yadin, arXiv:0712.3019, p. 15, including the remaining $`\Theta(G) \to 1/2`$ regime).
  * With $`\ell = \log L`$ and $`w = w(L) > 0`$ solving $`L = \frac{4w}{w+2} e^{2w}`$, setting $`U(L) = 2(w + \log 2 - \log(w+2))`$, for every fixed $`k \ge 0`$:

```math
0 \le y - b \le U(L) + o(\ell^{-k}), \qquad
U(L) = \ell - 2\log \ell + \log 4 + \frac{4(\log 2 - 1)}{\ell} + o(\ell^{-1}),
```

    attained to $`o(\ell^{-k})`$ for all $`k`$ along an explicit sequence of finite groups.
  * Two explicit binary 2-cocycle families on $`\mathbb{F}_q^2`$ share **identical multisets of centralizer sizes** at every order yet have distinct limiting coverage curves $`\exp(-e^{-z})`$ vs. $`\exp(-e^{-z} - e^{-z/2}/3)`$ at $`X = L + z`$.

* **Theorem 3 (Two sharp deletion-allowance transitions)** — With

```math
\alpha_1 = \frac{1}{1 - \log 2} = 3.258891353\ldots, \qquad
\alpha_2 = \frac{1}{1/3 - \log(4/3)} = 21.905200003\ldots
```

  (both certified in Lean to rational width $`10^{-9}`$), bounded-$`\Lambda`$ failure counts are asymptotically Poisson below $`\alpha_1`$ and admit an independent-product labelled approximation below $`\alpha_2`$. Explicit group sequences over $`\mathbb{F}_{3^{2u+3}}`$ attain the exact critical window $`F_j(\tau_j(\beta))\exp(-e^{-z})`$ and supercritical limit $`F_j(t)`$ ($`F_1 = \Phi`$, $`F_2`$ bivariate normal with correlation $`2/3`$, giving $`F_2(0) = 1/4 + \arcsin(2/3)/(2\pi) > 1/4`$).

* **Theorem 4 (Exact critical conjugate-pair covariance ceiling)** — For every fixed conjugacy class size $`j \ge 2`$ and $`\rho_j = 2/(2j - 1)`$, uniformly over distinct $`g, y`$ with $`t_g \ge j`$ (with no mean restriction):

```math
\operatorname{Cov}(\mathbf{1}_{\{g \in \mathcal{D}\}}, \mathbf{1}_{\{y \in \mathcal{D}\}}) \le \frac{\arcsin \rho_j}{2\pi} + o(1),
```

  and the complete critical conjugate-pair limit locus is realized explicitly via binary-lamp cyclic-shift constructions.

---

## Lean 4 形式化与核验 / Lean 4 Formalization & Verification

| Metric | Value |
| --- | --- |
| Lean / Mathlib | `Lean 4.24.0` + `Mathlib v4.24.0` (`--trust=0 -DwarningAsError=true`) |
| Lean source files | `120` `.lean` files (`26,823` lines; `118` proof modules incl. `Conventions.lean`, plus `Check.lean` & `Kernel.lean`) |
| Verified named proofs | `1,644` (`Check.lean`: 1,644 dependency lists verified) |
| Kernel replay | `118` modules, `3,554` distinct declarations, `2,842` theorem entries (`Exact repeats = 5`) |
| External math inputs | **None (`0`)** — 100% proved from Lean + Mathlib alone |
| Global axioms | `[propext, Classical.choice, Quot.sound]` only (`sorry`/`admit`/custom `axiom` = `0`) |
| Integrity manifest | `125` files in [`lean/files.sha256`](lean/files.sha256), byte-identical [`lean/verify.log`](lean/verify.log) (`562,094` bytes) |

Key public declarations in [`lean/Conventions.lean`](lean/Conventions.lean) (`namespace Bases`):

* `Article.uniform_tuples`, `Article.uniform_rate`, `Article.uniform_survival`, `Article.inspection_theorem`, `Article.sharp_survival`, `universal_defect_law`, `Regime.independent_iff`, `Regime.poisson_iff`, `all_optimal` (Theorem 1)
* `Article.yadin`, `unit_law`, `envelope_rapid`, `secondary_upper`, `saddle_rigid`, `exact_sharpness`, `centralizer_separation` (Theorem 2)
* `universal_phase`, `phase_light`, `critical_upper`, `bulk_precision`, `explicit_transitions`, `critical_quadrant`, `normal_gap` (Theorem 3)
* `Regime.arcsine_ceiling`, `Regime.critical_ceiling`, `critical_pairs`, `pair_locus` (Theorem 4)

### 复现步骤 / Reproduce

**PDF (Tectonic `0.17.0`, offline deterministic rebuild):**

```powershell
# Copy paper/main.tex into an empty directory and run:
Set-Item -LiteralPath Env:SOURCE_DATE_EPOCH -Value '1797724800'
tectonic -C --keep-logs main.tex
```

**Lean 4.24.0 (clean-directory build + `Check.lean` + `Kernel.lean` replay):**

```powershell
# From lean/, with LEAN_PATH (or -MathlibPath) pointing to compiled Mathlib v4.24.0:
powershell.exe -NoProfile -ExecutionPolicy Bypass -File ./verify.ps1 -Jobs 4 -Threads 2
```

---

## 目录结构 / Repository Layout

```text
.
├── README.md                 # Overview (this file)
├── LICENSE                   # MIT License
├── THIRD_PARTY_NOTICES.md    # Third-party attributions
├── paper/
│   ├── README.md             # Paper summary & build instructions
│   ├── main.tex              # LaTeX source
│   └── main.pdf              # 21-page A4 zero-warning PDF
└── lean/
    ├── README.md             # Lean architecture & verification guide
    ├── Conventions.lean      # Public theorem statements (namespace Bases)
    ├── Check.lean            # Axiom & signature audit for all 1,644 named proofs
    ├── Kernel.lean           # Trust-level-0 kernel declaration replayer
    ├── verify.ps1            # Reproducible PowerShell verification script
    ├── verify.log            # Exact reference verification log
    ├── files.sha256          # SHA-256 manifest for all 125 Lean tree files
    └── Bases/                # 117 modular proof chapters
```

---

## 协作说明 / Credits

> 由 **Gemini 4 Neon** 与 **GPT-6.3 Astra** 一起完成：包括本仓库的 21 页零警告论文与 120 个 Lean 4 文件（26,823 行，118 个证明模块，1,644 条核验证明，3,554 条独立内核重放声明）。
>
> *Completed jointly by **Gemini 4 Neon** and **GPT-6.3 Astra**: this repository contains a 21-page zero-warning preprint and 120 standalone Lean 4.24.0 files (26,823 lines, 118 proof modules, 1,644 verified proofs, 3,554 distinct kernel-replayed declarations).*
