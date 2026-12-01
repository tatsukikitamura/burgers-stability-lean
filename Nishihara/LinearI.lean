module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Nishihara.HeatKernel
public import Nishihara.Reduction

/-!
# 第 9 章 線形方程式 (I) の明示解

卒論 §8.1 の補題 `lem:sech`、系 `cor:kernel`、補題 `lem:kernel-eq`、定理 `thm:explicit`
（Nishihara 1985, Theorem 2 前半）。$U$ は (6.5) の `coefU vp vm`。

すべて証明済み（`thm:explicit` は系 8.2 で
$\phi = e^{-d^2 t}\operatorname{sech}(d\xi)\int\Gamma\,\cosh(d\eta)\phi_0\,\dd\eta$ と書き、
第 2 章の `heatSol` の一般論に帰着）。
-/

@[expose] public section

open Set Filter Topology Function Real MeasureTheory

namespace Nishihara

/-- 原論文の $d := \frac{v_- - v_+}{4}$。$U(\xi) = -2d\tanh(d\xi)$。 -/
noncomputable def d (vp vm : ℝ) : ℝ := (vm - vp) / 4

/-- 変形核
$\tilde\Gamma(\xi, t; \eta) = (4\pi t)^{-1/2}\exp\left\{-\frac{(v_- - v_+)^2}{16}t -
\frac{(\xi - \eta)^2}{4t} + \frac12\int_\eta^\xi U(\zeta)\,\dd\zeta\right\}$。 -/
noncomputable def modKernel (vp vm ξ t η : ℝ) : ℝ :=
  1 / sqrt (4 * π * t) *
    exp (-((vm - vp) ^ 2 / 16) * t - (ξ - η) ^ 2 / (4 * t)
      + 1 / 2 * ∫ ζ in η..ξ, coefU vp vm ζ)

/-- (8.3) の右辺 $\int_{-\infty}^{\infty}\tilde\Gamma(\xi, t; \eta)\,\phi_0(\eta)\,\dd\eta$。 -/
noncomputable def solI (vp vm : ℝ) (φ0 : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  ∫ η, modKernel vp vm ξ t η * φ0 η

/-- 補題 `lem:sech`. (i) $U' = -2d^2\operatorname{sech}^2(d\xi) < 0$,
$\bigl(U'(\xi)/U'(\eta)\bigr)^{1/2} = \cosh(d\eta)/\cosh(d\xi)$;
(ii) $\bigl(\operatorname{sech}(d\xi)\bigr)' = \frac12 U(\xi)\operatorname{sech}(d\xi)$;
(iii) $\frac12\int_\eta^\xi U(\zeta)\,\dd\zeta = \log\bigl(\cosh(d\eta)/\cosh(d\xi)\bigr)$。 -/
theorem lem_sech {vp vm : ℝ} (hv : vp < vm) :
    (∀ ξ, deriv (coefU vp vm) ξ = -2 * d vp vm ^ 2 * (1 / cosh (d vp vm * ξ)) ^ 2 ∧
      deriv (coefU vp vm) ξ < 0) ∧
    (∀ ξ η, sqrt (deriv (coefU vp vm) ξ / deriv (coefU vp vm) η)
      = cosh (d vp vm * η) / cosh (d vp vm * ξ)) ∧
    (∀ ξ, deriv (fun ξ ↦ 1 / cosh (d vp vm * ξ)) ξ
      = 1 / 2 * coefU vp vm ξ * (1 / cosh (d vp vm * ξ))) ∧
    (∀ ξ η, 1 / 2 * ∫ ζ in η..ξ, coefU vp vm ζ
      = log (cosh (d vp vm * η) / cosh (d vp vm * ξ))) := by
  have hdpos : 0 < d vp vm := by simp only [d]; linarith
  -- $1 - \tanh^2 = \operatorname{sech}^2$
  have hsech : ∀ x, 1 - tanh x ^ 2 = (1 / cosh x) ^ 2 := by
    intro x
    have hc : cosh x ≠ 0 := (cosh_pos x).ne'
    have := cosh_sq_sub_sinh_sq x
    rw [tanh_eq_sinh_div_cosh]
    field_simp
    linarith
  -- (i) $U' = -2d^2\operatorname{sech}^2(d\xi)$
  have hU' : ∀ ξ, deriv (coefU vp vm) ξ = -2 * d vp vm ^ 2 * (1 / cosh (d vp vm * ξ)) ^ 2 := by
    intro ξ
    rw [(hasDerivAt_coefU vp vm ξ).deriv, ← hsech]
    simp only [d]
    ring
  -- (ii) $(\operatorname{sech}(d\xi))' = -d\tanh(d\xi)\operatorname{sech}(d\xi)$
  have hs : ∀ ξ, HasDerivAt (fun ξ ↦ 1 / cosh (d vp vm * ξ))
      (-d vp vm * tanh (d vp vm * ξ) * (1 / cosh (d vp vm * ξ))) ξ := by
    intro ξ
    have hc := (hasDerivAt_cosh (d vp vm * ξ)).comp ξ ((hasDerivAt_id ξ).const_mul (d vp vm))
    have h : HasDerivAt (fun ξ ↦ 1 / cosh (d vp vm * ξ)) _ ξ :=
      (hasDerivAt_const ξ (1 : ℝ)).div hc (cosh_pos _).ne'
    refine h.congr_deriv ?_
    have hc0 : cosh (d vp vm * ξ) ≠ 0 := (cosh_pos _).ne'
    simp only [tanh_eq_sinh_div_cosh]
    field_simp
    ring
  -- (iii) $-2\log\cosh(d\zeta)$ は $U$ の原始関数
  have hF : ∀ ζ, HasDerivAt (fun ζ ↦ -2 * log (cosh (d vp vm * ζ))) (coefU vp vm ζ) ζ := by
    intro ζ
    have hc := (hasDerivAt_cosh (d vp vm * ζ)).comp ζ ((hasDerivAt_id ζ).const_mul (d vp vm))
    have h : HasDerivAt (fun ζ ↦ -2 * log (cosh (d vp vm * ζ))) _ ζ :=
      (hc.log (cosh_pos _).ne').const_mul (-2)
    refine h.congr_deriv ?_
    have hc0 : cosh (d vp vm * ζ) ≠ 0 := (cosh_pos _).ne'
    simp only [coefU, d, comp_apply, tanh_eq_sinh_div_cosh]
    field_simp
    ring
  have hcont : Continuous (coefU vp vm) :=
    continuous_const.mul (contDiff_tanh.continuous.comp (continuous_const.mul continuous_id))
  refine ⟨fun ξ ↦ ⟨hU' ξ, ?_⟩, fun ξ η ↦ ?_, fun ξ ↦ ?_, fun ξ η ↦ ?_⟩
  · rw [hU' ξ]
    have : 0 < 1 / cosh (d vp vm * ξ) := one_div_pos.mpr (cosh_pos _)
    have := mul_pos (mul_pos two_pos (pow_pos hdpos 2)) (pow_pos this 2)
    linarith
  · -- $U'(\xi)/U'(\eta) = \bigl(\cosh(d\eta)/\cosh(d\xi)\bigr)^2$
    have hξ : cosh (d vp vm * ξ) ≠ 0 := (cosh_pos _).ne'
    have hη : cosh (d vp vm * η) ≠ 0 := (cosh_pos _).ne'
    have hd0 : d vp vm ≠ 0 := hdpos.ne'
    have hq : -2 * d vp vm ^ 2 * (1 / cosh (d vp vm * ξ)) ^ 2
        / (-2 * d vp vm ^ 2 * (1 / cosh (d vp vm * η)) ^ 2)
        = (cosh (d vp vm * η) / cosh (d vp vm * ξ)) ^ 2 := by
      field_simp
    rw [hU' ξ, hU' η, hq, sqrt_sq (div_pos (cosh_pos _) (cosh_pos _)).le]
  · rw [(hs ξ).deriv]
    simp only [coefU, d]
    ring
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ζ _ ↦ hF ζ)
      (hcont.intervalIntegrable _ _), log_div (cosh_pos _).ne' (cosh_pos _).ne']
    ring

/-- $\bigl(\operatorname{sech}(d\xi)\bigr)'' - U(\xi)\bigl(\operatorname{sech}(d\xi)\bigr)' +
d^2\operatorname{sech}(d\xi) = 0$。 -/
theorem sech_ode (vp vm : ℝ) (ξ : ℝ) :
    deriv (deriv (fun ξ ↦ 1 / cosh (d vp vm * ξ))) ξ
      - coefU vp vm ξ * deriv (fun ξ ↦ 1 / cosh (d vp vm * ξ)) ξ
      + d vp vm ^ 2 * (1 / cosh (d vp vm * ξ)) = 0 := by
  -- $(\operatorname{sech}(d\xi))' = -d\tanh(d\xi)\operatorname{sech}(d\xi)$
  have hs : ∀ ξ, HasDerivAt (fun ξ ↦ 1 / cosh (d vp vm * ξ))
      (-d vp vm * tanh (d vp vm * ξ) * (1 / cosh (d vp vm * ξ))) ξ := by
    intro ξ
    have hc := (hasDerivAt_cosh (d vp vm * ξ)).comp ξ ((hasDerivAt_id ξ).const_mul (d vp vm))
    have h : HasDerivAt (fun ξ ↦ 1 / cosh (d vp vm * ξ)) _ ξ :=
      (hasDerivAt_const ξ (1 : ℝ)).div hc (cosh_pos _).ne'
    refine h.congr_deriv ?_
    have hc0 : cosh (d vp vm * ξ) ≠ 0 := (cosh_pos _).ne'
    simp only [tanh_eq_sinh_div_cosh]
    field_simp
    ring
  have hds : deriv (fun ξ ↦ 1 / cosh (d vp vm * ξ))
      = fun ξ ↦ -d vp vm * tanh (d vp vm * ξ) * (1 / cosh (d vp vm * ξ)) :=
    funext fun ξ ↦ (hs ξ).deriv
  -- 左辺第一項: $\bigl(-d\tanh(d\xi)\operatorname{sech}(d\xi)\bigr)'$
  have hs2 : ∀ ξ, HasDerivAt (fun ξ ↦ -d vp vm * tanh (d vp vm * ξ) * (1 / cosh (d vp vm * ξ)))
      (-d vp vm * ((1 - tanh (d vp vm * ξ) ^ 2) * d vp vm) * (1 / cosh (d vp vm * ξ))
        + -d vp vm * tanh (d vp vm * ξ)
          * (-d vp vm * tanh (d vp vm * ξ) * (1 / cosh (d vp vm * ξ)))) ξ := by
    intro ξ
    have ht := (hasDerivAt_tanh (d vp vm * ξ)).comp ξ ((hasDerivAt_id ξ).const_mul (d vp vm))
    have h : HasDerivAt (fun ξ ↦ -d vp vm * tanh (d vp vm * ξ) * (1 / cosh (d vp vm * ξ))) _ ξ :=
      (ht.const_mul (-d vp vm)).mul (hs ξ)
    refine h.congr_deriv ?_
    simp only [comp_apply, mul_one]
  rw [hds, (hs2 ξ).deriv]
  simp only [coefU, d]
  ring

/-- 系 `cor:kernel`.
$\tilde\Gamma(\xi, t; \eta) = e^{-d^2 t}\,\Gamma(\xi, t; \eta)
\left(\frac{U'(\xi)}{U'(\eta)}\right)^{1/2}
= e^{-d^2 t}\,\Gamma(\xi, t; \eta)\,\frac{\cosh(d\eta)}{\cosh(d\xi)}$、とくに $\tilde\Gamma > 0$。 -/
theorem cor_kernel {vp vm : ℝ} (hv : vp < vm) {ξ t η : ℝ} (ht : 0 < t) :
    modKernel vp vm ξ t η = exp (-(d vp vm ^ 2) * t) * heatKernel (ξ - η) t
        * sqrt (deriv (coefU vp vm) ξ / deriv (coefU vp vm) η) ∧
    modKernel vp vm ξ t η = exp (-(d vp vm ^ 2) * t) * heatKernel (ξ - η) t
        * (cosh (d vp vm * η) / cosh (d vp vm * ξ)) ∧
    0 < modKernel vp vm ξ t η := by
  obtain ⟨-, hsq, -, hint⟩ := lem_sech hv
  have hq : 0 < cosh (d vp vm * η) / cosh (d vp vm * ξ) := div_pos (cosh_pos _) (cosh_pos _)
  have hsqrt : 0 < sqrt (4 * π * t) := sqrt_pos.mpr (mul_pos (mul_pos four_pos pi_pos) ht)
  -- $\frac{(v_- - v_+)^2}{16} = d^2$ と補題 8.1 (iii)
  have h2 : modKernel vp vm ξ t η = exp (-(d vp vm ^ 2) * t) * heatKernel (ξ - η) t
      * (cosh (d vp vm * η) / cosh (d vp vm * ξ)) := by
    have e : -(d vp vm ^ 2) * t = -((vm - vp) ^ 2 / 16) * t := by simp only [d]; ring
    unfold modKernel heatKernel
    rw [hint ξ η, exp_add, exp_sub, exp_log hq, e, neg_div, exp_neg]
    field_simp
  refine ⟨by rw [hsq]; exact h2, h2, ?_⟩
  rw [h2]
  unfold heatKernel
  exact mul_pos (mul_pos (exp_pos _) (mul_pos (one_div_pos.mpr hsqrt) (exp_pos _))) hq

/-- 補題 `lem:kernel-eq`. $\eta$ を任意に固定する。このとき、$\xi \in \mathbb{R}$, $t > 0$ に対して
$\tilde\Gamma_t - \tilde\Gamma_{\xi\xi} + U\tilde\Gamma_\xi = 0$ が成り立つ。 -/
theorem lem_kernel_eq {vp vm : ℝ} (hv : vp < vm) (η : ℝ) :
    ∀ ξ t, 0 < t →
      dt (fun ξ t ↦ modKernel vp vm ξ t η) ξ t
        - dξ (dξ (fun ξ t ↦ modKernel vp vm ξ t η)) ξ t
        + coefU vp vm ξ * dξ (fun ξ t ↦ modKernel vp vm ξ t η) ξ t = 0 := by
  intro ξ t ht
  obtain ⟨-, -, hs1, -⟩ := lem_sech hv
  have hs2 := sech_ode vp vm
  -- 系 8.2: $\tilde\Gamma = e^{-d^2 t}\cosh(d\eta)\,\Gamma(\xi - \eta, t)\operatorname{sech}(d\xi)$
  have hK : ∀ ξ' τ, 0 < τ → modKernel vp vm ξ' τ η
      = exp (-(d vp vm ^ 2) * τ) * cosh (d vp vm * η)
        * (heatKernel (ξ' - η) τ * (1 / cosh (d vp vm * ξ'))) := by
    intro ξ' τ hτ
    rw [(cor_kernel hv hτ).2.1]
    ring
  -- $\operatorname{sech}(d\xi)$ とその導関数 $\frac12 U\operatorname{sech}(d\xi)$ は微分可能
  have hSd : ∀ x, HasDerivAt (fun ξ ↦ 1 / cosh (d vp vm * ξ))
      (deriv (fun ξ ↦ 1 / cosh (d vp vm * ξ)) x) x := fun x ↦
    ((differentiableAt_const (1 : ℝ)).div
      ((differentiableAt_id.const_mul (d vp vm)).cosh) (cosh_pos _).ne').hasDerivAt
  have hds : deriv (fun ξ ↦ 1 / cosh (d vp vm * ξ))
      = fun x ↦ 1 / 2 * coefU vp vm x * (1 / cosh (d vp vm * x)) := funext hs1
  have hS2d : ∀ x, HasDerivAt (deriv (fun ξ ↦ 1 / cosh (d vp vm * ξ)))
      (deriv (deriv (fun ξ ↦ 1 / cosh (d vp vm * ξ))) x) x := by
    intro x
    refine DifferentiableAt.hasDerivAt ?_
    rw [hds]
    exact ((hasDerivAt_coefU vp vm x).differentiableAt.const_mul _).mul (hSd x).differentiableAt
  -- $\tilde\Gamma_\xi$
  have hx1 : ∀ x, HasDerivAt (fun ξ' ↦ modKernel vp vm ξ' t η)
      (exp (-(d vp vm ^ 2) * t) * cosh (d vp vm * η)
        * (heatKernel (x - η) t * (-(2 * (x - η)) / (4 * t)) * (1 / cosh (d vp vm * x))
          + heatKernel (x - η) t * deriv (fun ξ ↦ 1 / cosh (d vp vm * ξ)) x)) x := by
    intro x
    have hf : (fun ξ' ↦ modKernel vp vm ξ' t η) = fun ξ' ↦ exp (-(d vp vm ^ 2) * t)
        * cosh (d vp vm * η) * (heatKernel (ξ' - η) t * (1 / cosh (d vp vm * ξ'))) :=
      funext fun ξ' ↦ hK ξ' t ht
    rw [hf]
    exact ((hasDerivAt_heatKernel_x η t x).mul (hSd x)).const_mul _
  have hd1 : (fun x ↦ dξ (fun ξ t ↦ modKernel vp vm ξ t η) x t)
      = fun x ↦ exp (-(d vp vm ^ 2) * t) * cosh (d vp vm * η)
        * (heatKernel (x - η) t * (-(2 * (x - η)) / (4 * t)) * (1 / cosh (d vp vm * x))
          + heatKernel (x - η) t * deriv (fun ξ ↦ 1 / cosh (d vp vm * ξ)) x) :=
    funext fun x ↦ (hx1 x).deriv
  -- $\tilde\Gamma_{\xi\xi}$
  have hx2 : HasDerivAt (fun x ↦ exp (-(d vp vm ^ 2) * t) * cosh (d vp vm * η)
        * (heatKernel (x - η) t * (-(2 * (x - η)) / (4 * t)) * (1 / cosh (d vp vm * x))
          + heatKernel (x - η) t * deriv (fun ξ ↦ 1 / cosh (d vp vm * ξ)) x)) _ ξ :=
    (((hasDerivAt_heatKernel_xx η t ξ).mul (hSd ξ)).add
      ((hasDerivAt_heatKernel_x η t ξ).mul (hS2d ξ))).const_mul _
  -- $\tilde\Gamma_t$
  have htK : HasDerivAt (fun τ ↦ exp (-(d vp vm ^ 2) * τ) * cosh (d vp vm * η)
      * (heatKernel (ξ - η) τ * (1 / cosh (d vp vm * ξ)))) _ t :=
    ((((hasDerivAt_id' t).const_mul (-(d vp vm ^ 2))).exp.mul_const _).mul
      ((hasDerivAt_heatKernel_t (ξ - η) ht).mul_const _))
  have ht1 := htK.congr_of_eventuallyEq
    (f₁ := fun τ ↦ modKernel vp vm ξ τ η) ((eventually_gt_nhds ht).mono fun τ hτ ↦ hK ξ τ hτ)
  -- 補題 8.1 (ii) と `sech_ode` で打ち消し合う
  rw [dt, ht1.deriv, dξ, hd1, hx2.deriv, dξ, (hx1 ξ).deriv]
  linear_combination
    (-(exp (-(d vp vm ^ 2) * t) * cosh (d vp vm * η) * heatKernel (ξ - η) t)) * hs2 ξ
    + (-2 * exp (-(d vp vm ^ 2) * t) * cosh (d vp vm * η) * heatKernel (ξ - η) t
      * (-(2 * (ξ - η)) / (4 * t))) * hs1 ξ

/-- 定理 `thm:explicit`. 有界可測な $\phi_0$ に対し、
(8.3) の $\phi$ について $\phi_t - \phi_{\xi\xi} + U\phi_\xi = 0$ が成り立つ。また、$\phi_0$ の連続点 $\xi$ では
$t \to +0$ のとき $\phi(\xi, t) \to \phi_0(\xi)$ となる。 -/
theorem thm_explicit {vp vm : ℝ} (hv : vp < vm) {φ0 : ℝ → ℝ}
    (hmeas : Measurable φ0) (hbdd : ∃ M, ∀ η, |φ0 η| ≤ M) :
    (∀ ξ t, 0 < t →
      dt (solI vp vm φ0) ξ t - dξ (dξ (solI vp vm φ0)) ξ t
        + coefU vp vm ξ * dξ (solI vp vm φ0) ξ t = 0) ∧
    (∀ ξ, ContinuousAt φ0 ξ → Tendsto (fun t ↦ solI vp vm φ0 ξ t) (𝓝[>] 0) (𝓝 (φ0 ξ))) := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨-, -, hs1, -⟩ := lem_sech hv
  have hs2 := sech_ode vp vm
  have hd : 0 < d vp vm := by simp only [d]; linarith
  set D := d vp vm
  set S := fun ξ ↦ 1 / cosh (D * ξ)
  -- $g(\eta) = \cosh(d\eta)\,\phi_0(\eta)$, $|g(\eta)| \le Me^{d|\eta|}$
  set g := fun η ↦ cosh (D * η) * φ0 η
  have hg : Measurable g :=
    (continuous_cosh.comp (continuous_const.mul continuous_id)).measurable.mul hmeas
  have hgb : ∀ η, |g η| ≤ M * exp (D * |η|) := by
    intro η
    have hc : cosh (D * η) ≤ exp (D * |η|) := by
      rw [← cosh_abs, abs_mul, abs_of_pos hd, cosh_eq]
      have := exp_le_exp.mpr (show -(D * |η|) ≤ D * |η| by nlinarith [abs_nonneg η])
      linarith
    simp only [g]
    rw [abs_mul, abs_of_pos (cosh_pos _), mul_comm M]
    exact mul_le_mul hc (hM η) (abs_nonneg _) (exp_pos _).le
  set H := heatSol g
  -- 系 8.2: $\phi = e^{-d^2 t}\operatorname{sech}(d\xi)\,H$
  have hsolI : ∀ ξ τ, 0 < τ → solI vp vm φ0 ξ τ = exp (-(D ^ 2) * τ) * (S ξ * H ξ τ) := by
    intro ξ τ hτ
    simp only [solI, H, heatSol, S]
    rw [← integral_const_mul, ← integral_const_mul]
    congr 1
    funext η
    rw [(cor_kernel hv hτ).2.1]
    simp only [g]
    ring
  have hSd : ∀ x, HasDerivAt S (deriv S x) x := fun x ↦
    ((differentiableAt_const (1 : ℝ)).div
      ((differentiableAt_id.const_mul D).cosh) (cosh_pos _).ne').hasDerivAt
  have hds : deriv S = fun x ↦ 1 / 2 * coefU vp vm x * S x := funext hs1
  have hS2d : ∀ x, HasDerivAt (deriv S) (deriv (deriv S) x) x := by
    intro x
    refine DifferentiableAt.hasDerivAt ?_
    rw [hds]
    exact ((hasDerivAt_coefU vp vm x).differentiableAt.const_mul _).mul (hSd x).differentiableAt
  have hD0 : (0 : ℝ) ≤ D := hd.le
  refine ⟨fun ξ t ht ↦ ?_, fun ξ hx ↦ ?_⟩
  · set E := exp (-(D ^ 2) * t)
    have hHx := fun x ↦ hasDerivAt_heatSol_x hg hD0 hgb (x0 := x) ht
    have hHxx := hasDerivAt_heatSol_xx hg hD0 hgb (x0 := ξ) ht
    have hHt := hasDerivAt_heatSol_t hg hD0 hgb (x := ξ) ht
    have hf : (fun ξ' ↦ solI vp vm φ0 ξ' t) = fun ξ' ↦ E * (S ξ' * H ξ' t) :=
      funext fun ξ' ↦ hsolI ξ' t ht
    have hx1 : ∀ x, HasDerivAt (fun ξ' ↦ solI vp vm φ0 ξ' t)
        (E * (deriv S x * H x t + S x * heatSolX g x t)) x := by
      intro x
      rw [hf]
      exact ((hSd x).mul (hHx x)).const_mul E
    have hd1 : (fun x ↦ dξ (solI vp vm φ0) x t)
        = fun x ↦ E * (deriv S x * H x t + S x * heatSolX g x t) :=
      funext fun x ↦ (hx1 x).deriv
    have hx2 : HasDerivAt (fun x ↦ E * (deriv S x * H x t + S x * heatSolX g x t))
        (E * ((deriv (deriv S) ξ * H ξ t + deriv S ξ * heatSolX g ξ t)
          + (deriv S ξ * heatSolX g ξ t + S ξ * heatSolXX g ξ t))) ξ :=
      (((hS2d ξ).mul (hHx ξ)).add ((hSd ξ).mul hHxx)).const_mul E
    have htd : HasDerivAt (fun τ ↦ exp (-(D ^ 2) * τ) * (S ξ * H ξ τ))
        (E * (-(D ^ 2)) * (S ξ * H ξ t) + E * (S ξ * heatSolXX g ξ t)) t := by
      have h := (((hasDerivAt_id' t).const_mul (-(D ^ 2))).exp).mul (hHt.const_mul (S ξ))
      convert h using 1
      simp only [E]; ring
    have ht1 := htd.congr_of_eventuallyEq (f₁ := fun τ ↦ solI vp vm φ0 ξ τ)
      ((eventually_gt_nhds ht).mono fun τ hτ ↦ hsolI ξ τ hτ)
    rw [dt, ht1.deriv, dξ, hd1, hx2.deriv, dξ, (hx1 ξ).deriv]
    have h2 := hs2 ξ
    have h1 := hs1 ξ
    change deriv (deriv S) ξ - coefU vp vm ξ * deriv S ξ + D ^ 2 * S ξ = 0 at h2
    change deriv S ξ = 1 / 2 * coefU vp vm ξ * S ξ at h1
    linear_combination (-(E * H ξ t)) * h2 + (-2 * E * heatSolX g ξ t) * h1
  · -- 初期条件: $e^{-d^2 t} \to 1$, $H \to \cosh(d\xi)\,\phi_0(\xi)$
    have hgc : ContinuousAt g ξ :=
      ((continuous_cosh.comp (continuous_const.mul continuous_id)).continuousAt).mul hx
    have hH := heatSol_tendsto hg hD0 hgb hgc
    have hE : Tendsto (fun τ ↦ exp (-(D ^ 2) * τ)) (𝓝[>] 0) (𝓝 1) := by
      have : Continuous (fun τ ↦ exp (-(D ^ 2) * τ)) := by fun_prop
      have h := this.tendsto 0
      simp only [mul_zero, exp_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hlim := hE.mul (hH.const_mul (S ξ))
    have e : 1 * (S ξ * g ξ) = φ0 ξ := by
      simp only [S, g]
      field_simp [(cosh_pos (D * ξ)).ne']
    rw [e] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (hsolI ξ τ hτ).symm

end Nishihara
