# Nishihara (1985) 卒論の Lean 4 形式化

卒業論文（<https://tatsuki.dev/math/#/thesis>、[PDF](https://tatsuki.dev/math/thesis.pdf)）の命題を Lean 4 + Mathlib で形式化したもの。

- **証明済み**（`sorry` なし）: 主定理 `thm:main` を含むすべての命題（第 2 章〜第 12 章）。使用公理は `propext`, `Classical.choice`, `Quot.sound` のみ。

証明済み（`sorry` なし）の宣言は、卒論ページ <https://tatsuki.dev/math/#/thesis> の該当命題の直後にカードとして表示される（サイトがこのディレクトリのソースをビルド時に読み込む。`src/lean.ts`）。

## 対応表（証明済み）

| 卒論 | Lean | ファイル |
|---|---|---|
| 命題 `prop:heat-basic`（熱方程式 $\Gamma_t = \Gamma_{xx}$、$\Gamma > 0$、$\int\Gamma = 1$） | `Nishihara.prop_heat_basic` | `Nishihara/HeatKernel.lean` |
| 命題 `prop:heat-ivp`（熱方程式の初期値問題の解。一般の指数増大初期値で `heatSol_eq`・`heatSol_tendsto`） | `Nishihara.prop_heat_ivp` | 同上 |
| 命題 2.3（熱核の自己相似性と $L^\infty$ 減衰） | `Nishihara.prop_heat_selfsim` | 同上 |
| 命題 `prop:speed`（速度 (3.3)・第一積分 (3.4)・$V' < 0$） | `Nishihara.prop_speed` | `Nishihara/TravelingWave.lean` |
| 命題 `prop:explicit`（明示形 (3.5)） | `Nishihara.prop_explicit` | 同上 |
| 命題 `prop:verify`（(3.5) が仮定 `as:tw` を満たす） | `Nishihara.prop_verify` | 同上 |
| 命題 `prop:pert`（摂動方程式 (4.1)・初期条件 (4.2)） | `Nishihara.prop_pert` | `Nishihara/Perturbation.lean` |
| 命題 `prop:x0`（質量ゼロ条件 (4.3) を満たす $x_0$ の存在と一意性） | `Nishihara.prop_x0` | `Nishihara/Reduction.lean` |
| 命題 `prop:hopf`（Hopf–Cole 変換、(6.1)・(7.2)） | `Nishihara.prop_hopf` | `Nishihara/HopfCole.lean` |
| 命題 `prop:hopf-converse`（逆向きの Hopf–Cole 変換） | `Nishihara.prop_hopf_converse` | `Nishihara/Reduction.lean` |
| 命題 `prop:init`（初期値 (7.3)–(7.5)） | `Nishihara.prop_init` | `Nishihara/HopfCole.lean` |
| 第 7 章の命題（$U$ の明示形 (6.5) と (6.4)） | `Nishihara.prop_U` | `Nishihara/Reduction.lean` |
| 補題 `lem:sech`（$U' = -2d^2\operatorname{sech}^2$、$\operatorname{sech}$ の微分、$\frac12\int U = \log\frac{\cosh}{\cosh}$） | `Nishihara.lem_sech` | `Nishihara/LinearI.lean` |
| 系 `cor:kernel`（変形核の書き換えと正値性） | `Nishihara.cor_kernel` | 同上 |
| 補題 `lem:kernel-eq`（変形核は (7.1) を満たす） | `Nishihara.lem_kernel_eq` | 同上 |
| 定理 `thm:explicit`（Theorem 2 前半、(8.3) が (7.1) と初期条件 (8.1) を満たす） | `Nishihara.thm_explicit` | 同上 |
| 命題 `prop:Phi`（$-\Phi'' + U\Phi' = 0$、$\Phi(\pm\infty) = \phi_\pm$、$\Phi = \Phi_+ + \Phi_-$） | `Nishihara.prop_Phi` | `Nishihara/Stationary.lean` |
| 補題 `lem:weight`（重み付き恒等式） | `Nishihara.lem_weight` | 同上 |
| 命題 `prop:reproduce`（再生性 (8.4)） | `Nishihara.prop_reproduce` | 同上 |
| 定理 `thm:asymp`（Theorem 2 後半、評価 (8.5) と $\phi \to \Phi$） | `Nishihara.thm_asymp` | `Nishihara/AsymptoticI.lean` |
| 補題 `lem:diff`（(8.6) $\phi - \Phi = \int\tilde\Gamma(\phi_0 - \Phi)$） | `Nishihara.lem_diff` | 同上 |
| 補題 `lem:center`（中央部の評価 (8.7)） | `Nishihara.lem_center` | 同上 |
| 補題 `lem:tail`（裾の評価 (8.8)） | `Nishihara.lem_tail` | 同上 |
| 命題 `prop:expdecay`（指数減衰 (8.9)） | `Nishihara.prop_expdecay` | 同上 |
| 補題 `lem:init-bound`（$\lvert \phi_0 - 1\rvert \le C_1\lvert\int u_0\rvert$） | `Nishihara.lem_init_bound` | 同上 |
| 系 `cor:cor3`（Corollary 3、評価 (8.10)） | `Nishihara.cor_cor3` | 同上 |
| 定理 `thm:explicit2`（Theorem 4 前半、(9.2) の二つの表示の一致・(7.2)・初期条件 (9.1)） | `Nishihara.thm_explicit2` | `Nishihara/LinearII.lean` |
| 命題 `prop:Psi`（$\Phi' = \Psi$、$\int\Psi = \int\psi_0$ など） | `Nishihara.prop_Psi` | 同上 |
| 補題 `lem:diff2`（(†) $\psi - \Psi$ の積分表示） | `Nishihara.lem_diff2` | 同上 |
| 補題 `lem:moment`（$\int\frac{|x - \eta|}{2t}\Gamma\,\dd\eta = \frac{1}{\sqrt{\pi t}}$） | `Nishihara.lem_moment` | 同上 |
| 補題 `lem:center2`（中央部の評価） | `Nishihara.lem_center2` | 同上 |
| 補題 `lem:tail2`（核の 1 次モーメント $\le 2d + \frac{1}{\sqrt{\pi t}}$ と裾の評価） | `Nishihara.lem_tail2` | 同上 |
| 定理 `thm:asymp2`（Theorem 4 後半、評価 (9.3) と $\psi \to \Psi$） | `Nishihara.thm_asymp2` | 同上 |
| 命題 `prop:expdecay2`（指数減衰 (9.4)） | `Nishihara.prop_expdecay2` | 同上 |
| 系 `cor:cor5`（Corollary 5、評価 (9.5)） | `Nishihara.cor_cor5` | 同上 |
| 系 `cor:decomp`（変形核の分解と $\int\tilde\Gamma\,\dd\eta = 1$） | `Nishihara.cor_decomp` | 同上 |
| 系 `cor:cor5` の可積分版（$u_0$ は可積分のみ、$\psi_0 = -\frac12 u_0\phi_0$） | `Nishihara.cor_cor5'` | `Nishihara/InitData.lean` |
| 主定理 `thm:main`（Theorem 1、存在・一意性と (5.1)・(5.2)） | `Nishihara.thm_main` | `Nishihara/MainTheorem.lean` |

補助ファイル:

- `Nishihara/Tanh.lean`: `tanh` の滑らかさ・微分 $\tanh' = 1 - \tanh^2$・$\pm\infty$ での極限（Mathlib に無いもの）。
- `Nishihara/Partial.lean`: 偏導関数 `dξ f ξ t`（$f_\xi$）・`dt f ξ t`（$f_t$）と、
  混合偏導関数の交換 $(f_\xi)_t = (f_t)_\xi$。
- 主定理のための補助（卒論では原論文の結果として引用している部分）:
  - `Nishihara/HeatSmooth.lean`: 熱方程式の解の $C^\infty$ 級。
  - `Nishihara/BurgersExist.lean`: 解の意味 `IsBurgersSolution` と Hopf–Cole 解 `burgersSol`（有界性・滑らかさ・(1.1)）。
  - `Nishihara/HeatL1.lean`, `Nishihara/BurgersSolution.lean`: 初期値への局所 $L^1$ 収束、`burgersSol` が解であること（存在）。
  - `Nishihara/BurgersUnique.lean`: 重み付き $L^1$ 縮小による一意性 `burgers_unique`。
  - `Nishihara/InitData.lean`: 可積分な $u_0$ に対する $\int_{-\infty}^{\eta}\psi_0 = \phi_0(\eta) - 1$（絶対連続関数の微積分学の基本定理）と `cor_cor5'`。
  - `Nishihara/Scaling.lean`: 正規化 $\frac{x - x_0}{\varepsilon} \rightsquigarrow x$, $\frac{t}{\varepsilon} \rightsquigarrow t$。
  - `Nishihara/Normalized.lean`: 正規化した解と線形方程式 (I), (II) の明示解の関係 $\tilde v - V = -2\psi/\phi$。
  - `Nishihara/Estimate.lean`: 正規化した (5.1)・(5.2)。

## 卒論との違い（仮定の置き方）

- `prop_hopf`: Lean の証明は $\log(\phi)$ を経由せず、$\phi$ の偏導関数で直接計算する。
- `prop_hopf_converse`: 卒論で暗黙に使っている「$U$ の有界性・可積分性・積分記号下の微分」を仮定として明示。
- `thm_explicit2`: 初期条件 (9.1) は $\psi_0$ を連続と仮定して示す（$\psi_0$ が可積分なだけでは各点収束は言えない）。
- `thm_main`: 卒論では証明を与えていない（原論文の結果として引用）。Lean では次の意味で証明した。
  - 解の意味: $\mathbb{R} \times (0, \infty)$ 上 $C^\infty$ 級で (1.1) を満たし、有界で、$t \to +0$ で $v_0$ に局所 $L^1$ の意味で近づく（`IsBurgersSolution`）。$v_0$ は可測かつ有界と仮定。
  - 一意性は「二つの解は $t > 0$ で一致する」の意味（`∃!` ではない。$t = 0$ での値は解の定義に入らない）。
  - (5.1) の右辺第 2・第 3 項（sup の項）にも定数 $C$ を掛ける（正規化で $1/\varepsilon$ 倍、$u = -2\psi/\phi$ への換算で $2/\phi$ 倍がかかるため、係数 1 のままでは一般には言えない）。
  - (5.2) は「ある $C, T$ があって $t \ge T$ で $|v - V| \le C e^{-(v_- - v_+)^2 t/(16\varepsilon)}$」の形。

## ビルド

このディレクトリ（`lakefile.toml` のある場所）で実行する。

```
lake exe cache get   # Mathlib のビルド済みキャッシュを取得（初回のみ）
lake build
```

Lean 本体は [elan](https://github.com/leanprover/elan) で入れる（`lean-toolchain` のバージョンが自動で使われる）。

各ファイルは `import Mathlib` ではなく、`#min_imports` で求めた必要なモジュールだけを import している。
1 ファイルだけ型検査するなら `lake env lean Nishihara/<File>.lean`。
