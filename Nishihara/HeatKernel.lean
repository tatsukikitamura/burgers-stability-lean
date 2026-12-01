module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Nishihara.Partial

/-!
# 第 2 章 予備知識（熱核）

卒論 §2 の命題 `prop:heat-basic`、`prop:heat-ivp`、自己相似性と $L^\infty$ 減衰。

すべて証明済み（積分 1 は Mathlib のガウス積分 `integral_gaussian` から）。
`prop:heat-ivp` は、初期値が $|g(y)| \le Me^{c|y|}$ を満たす一般の場合（`heatSol_eq`, `heatSol_tendsto`）から従う。
-/

@[expose] public section

open Set Filter Topology Function Real MeasureTheory

namespace Nishihara

/-- 熱核 $\Gamma(x, t) = (4\pi t)^{-1/2}\exp\left(-\frac{x^2}{4t}\right)$。
始点 $y$ を明示した $\Gamma(x, t; y)$ は `heatKernel (x - y) t`。 -/
noncomputable def heatKernel (x t : ℝ) : ℝ :=
  1 / sqrt (4 * π * t) * exp (-(x ^ 2) / (4 * t))

/-- $\Gamma_x(x - y, t) = \Gamma(x - y, t)\cdot\left(-\frac{2(x - y)}{4t}\right)$。 -/
theorem hasDerivAt_heatKernel_x (y t x : ℝ) :
    HasDerivAt (fun x ↦ heatKernel (x - y) t)
      (heatKernel (x - y) t * (-(2 * (x - y)) / (4 * t))) x := by
  have hz : HasDerivAt (fun x ↦ -((x - y) ^ 2) / (4 * t)) (-(2 * (x - y)) / (4 * t)) x := by
    have h := (((hasDerivAt_id x).sub_const y).pow 2).neg.div_const (4 * t)
    refine h.congr_deriv ?_
    simp only [id, Nat.cast_ofNat]
    ring
  have h : HasDerivAt (fun x ↦ heatKernel (x - y) t) _ x := hz.exp.const_mul (1 / sqrt (4 * π * t))
  refine h.congr_deriv ?_
  simp only [heatKernel]
  ring

/-- $\Gamma_{xx}(x - y, t) = \Gamma(x - y, t)\left(\frac{(x - y)^2}{4t^2} - \frac{1}{2t}\right)$
（$\Gamma_x$ をもう一度 $x$ で微分する）。 -/
theorem hasDerivAt_heatKernel_xx (y t x : ℝ) :
    HasDerivAt (fun x ↦ heatKernel (x - y) t * (-(2 * (x - y)) / (4 * t)))
      (heatKernel (x - y) t * ((x - y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t))) x := by
  have hl : HasDerivAt (fun η ↦ -(2 * (η - y)) / (4 * t)) (-2 / (4 * t)) x := by
    have h := (((hasDerivAt_id x).sub_const y).const_mul 2).neg.div_const (4 * t)
    refine h.congr_deriv ?_
    ring
  refine ((hasDerivAt_heatKernel_x y t x).mul hl).congr_deriv ?_
  ring

/-- $\Gamma_t(z, t) = \Gamma(z, t)\left(\frac{z^2}{4t^2} - \frac{1}{2t}\right)$（$t > 0$）。 -/
theorem hasDerivAt_heatKernel_t (z : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ heatKernel z τ)
      (heatKernel z t * (z ^ 2 / (4 * t ^ 2) - 1 / (2 * t))) t := by
  have h4 : 0 < 4 * π * t := by positivity
  have hs : 0 < sqrt (4 * π * t) := sqrt_pos.mpr h4
  have hsq : sqrt (4 * π * t) ^ 2 = 4 * π * t := sq_sqrt h4.le
  -- $(4\pi t)^{-1/2}$ と $\exp\left(-\frac{z^2}{4t}\right)$ の積の微分
  have hsqrt : HasDerivAt (fun τ ↦ sqrt (4 * π * τ)) (4 * π / (2 * sqrt (4 * π * t))) t := by
    have h := ((hasDerivAt_id t).const_mul (4 * π)).sqrt h4.ne'
    refine h.congr_deriv ?_
    simp only [id, mul_one]
  have hinv : HasDerivAt (fun τ ↦ 1 / sqrt (4 * π * τ))
      (-(4 * π / (2 * sqrt (4 * π * t))) / sqrt (4 * π * t) ^ 2) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).div hsqrt hs.ne'
    refine h.congr_deriv ?_
    ring
  have hexp : HasDerivAt (fun τ ↦ exp (-(z ^ 2) / (4 * τ)))
      (exp (-(z ^ 2) / (4 * t)) * (z ^ 2 * 4 / (4 * t) ^ 2)) t := by
    have h := ((hasDerivAt_const t (-(z ^ 2))).div
      ((hasDerivAt_id t).const_mul 4) (mul_pos four_pos ht).ne').exp
    refine h.congr_deriv ?_
    simp only [Pi.div_apply, id, mul_one]
    ring
  have h : HasDerivAt (fun τ ↦ heatKernel z τ) _ t := hinv.mul hexp
  refine h.congr_deriv ?_
  simp only [heatKernel]
  rw [hsq]
  field_simp
  ring

/-- 命題 `prop:heat-basic`. 各 $y$ について $\Gamma(\cdot - y, \cdot)$ は $t > 0$ で
$\Gamma_t = \Gamma_{xx}$ を満たし、$\Gamma > 0$、$\int_{-\infty}^{\infty}\Gamma(x, t)\,\dd x = 1$。 -/
theorem prop_heat_basic (y : ℝ) :
    (∀ x t, 0 < t →
      dt (fun x t ↦ heatKernel (x - y) t) x t
        = dξ (dξ (fun x t ↦ heatKernel (x - y) t)) x t) ∧
    (∀ x t, 0 < t → 0 < heatKernel x t) ∧
    (∀ t, 0 < t → ∫ x, heatKernel x t = 1) := by
  refine ⟨fun x t ht ↦ ?_, fun x t ht ↦ ?_, fun t ht ↦ ?_⟩
  · -- $\Gamma_t$ と $\Gamma_{xx}$ はどちらも $\Gamma\left(\frac{(x - y)^2}{4t^2} - \frac{1}{2t}\right)$
    have hx1 : (fun η ↦ dξ (fun x t ↦ heatKernel (x - y) t) η t)
        = fun η ↦ heatKernel (η - y) t * (-(2 * (η - y)) / (4 * t)) :=
      funext fun η ↦ (hasDerivAt_heatKernel_x y t η).deriv
    rw [dt, (hasDerivAt_heatKernel_t (x - y) ht).deriv, dξ, hx1,
      (hasDerivAt_heatKernel_xx y t x).deriv]
  · unfold heatKernel
    have : 0 < sqrt (4 * π * t) := sqrt_pos.mpr (by positivity)
    positivity
  · -- $\int e^{-x^2/(4t)}\,\dd x = \sqrt{4\pi t}$(ガウス積分)
    have h4 : 0 < 4 * π * t := by positivity
    have hs : sqrt (4 * π * t) ≠ 0 := (sqrt_pos.mpr h4).ne'
    have hg : (fun x : ℝ ↦ exp (-(x ^ 2) / (4 * t))) = fun x ↦ exp (-(1 / (4 * t)) * x ^ 2) := by
      funext x
      ring_nf
    have hπ : π / (1 / (4 * t)) = 4 * π * t := by field_simp
    simp only [heatKernel]
    rw [integral_const_mul, hg, integral_gaussian, hπ]
    field_simp

/-- $t > 0$ で $\Gamma(\cdot, t)$ は可積分。 -/
theorem integrable_heatKernel {t : ℝ} (ht : 0 < t) : Integrable (fun x ↦ heatKernel x t) := by
  have h := (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * t))).const_mul
    (1 / sqrt (4 * π * t))
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  simp only [heatKernel]
  ring_nf

/-- 優関数の評価: $|x - x_0| \le 1$, $t_0/2 \le \tau \le 2t_0$ のとき
$\Gamma(x - y, \tau)(1 + (x - y)^2)e^{c|y|} \le C e^{-\beta(x_0 - y)^2}$。 -/
theorem heat_dom {t0 : ℝ} (ht0 : 0 < t0) (c x0 : ℝ) (hc : 0 ≤ c) :
    ∃ C β, 0 < β ∧ ∀ x τ y, |x - x0| ≤ 1 → t0 / 2 ≤ τ → τ ≤ 2 * t0 →
      heatKernel (x - y) τ * (1 + (x - y) ^ 2) * exp (c * |y|) ≤ C * exp (-β * (x0 - y) ^ 2) := by
  set β := 1 / (64 * t0)
  set K := (1 + 16 * t0) / sqrt (2 * π * t0)
  set E := 1 / (16 * t0) + c * |x0| + 16 * t0 * c ^ 2
  refine ⟨K * exp E, β, by positivity, fun x τ y hx hτ1 hτ2 ↦ ?_⟩
  have hτ : 0 < τ := by linarith
  set z := x - y
  set w := x0 - y
  have hs1 : 0 < sqrt (2 * π * t0) := sqrt_pos.mpr (by positivity)
  -- $(4\pi\tau)^{-1/2} \le (2\pi t_0)^{-1/2}$
  have h1 : 1 / sqrt (4 * π * τ) ≤ 1 / sqrt (2 * π * t0) := by
    exact one_div_le_one_div_of_le hs1 (sqrt_le_sqrt (by nlinarith [pi_pos]))
  -- $e^{-z^2/(4\tau)} \le e^{-z^2/(8t_0)}$
  have h2 : exp (-(z ^ 2) / (4 * τ)) ≤ exp (-(z ^ 2) / (8 * t0)) := by
    refine exp_le_exp.mpr ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg z]
  -- $1 + z^2 \le (1 + 16t_0)e^{z^2/(16t_0)}$
  have h3 : 1 + z ^ 2 ≤ (1 + 16 * t0) * exp (z ^ 2 / (16 * t0)) := by
    have := add_one_le_exp (z ^ 2 / (16 * t0))
    have hz : 0 ≤ z ^ 2 / (16 * t0) := by positivity
    have e : (1 + 16 * t0) * (z ^ 2 / (16 * t0) + 1) = z ^ 2 / (16 * t0) + z ^ 2 + 1 + 16 * t0 := by
      field_simp; ring
    nlinarith
  -- 指数部: $-\frac{z^2}{16t_0} + c|y| \le -\beta w^2 + E$
  have h4 : -(z ^ 2) / (8 * t0) + z ^ 2 / (16 * t0) + c * |y| ≤ -β * w ^ 2 + E := by
    have hzw : z = w + (x - x0) := by simp only [z, w]; ring
    have hy : |y| ≤ |x0| + |w| := by
      have : y = x0 - w := by simp only [w]; ring
      rw [this]; exact abs_sub _ _
    have hz2 : w ^ 2 / 2 - 1 ≤ z ^ 2 := by
      rw [hzw]
      have : (x - x0) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (x - x0)]
      nlinarith [sq_nonneg (w + 2 * (x - x0))]
    have hcw : c * |w| ≤ 16 * t0 * c ^ 2 + w ^ 2 / (64 * t0) := by
      rw [← sq_abs w]
      have : 0 ≤ (|w| - 32 * t0 * c) ^ 2 / (64 * t0) := by positivity
      have e : (|w| - 32 * t0 * c) ^ 2 / (64 * t0)
          = |w| ^ 2 / (64 * t0) - c * |w| + 16 * t0 * c ^ 2 := by
        field_simp; ring
      nlinarith [abs_nonneg w]
    have e1 : -(z ^ 2) / (8 * t0) + z ^ 2 / (16 * t0) = -(z ^ 2 / (16 * t0)) := by ring
    rw [e1]
    have : -(z ^ 2 / (16 * t0)) ≤ -((w ^ 2 / 2 - 1) / (16 * t0)) := by
      rw [neg_le_neg_iff]; exact div_le_div_of_nonneg_right hz2 (by positivity)
    simp only [β, E]
    have e2 : -((w ^ 2 / 2 - 1) / (16 * t0)) = -(w ^ 2 / (32 * t0)) + 1 / (16 * t0) := by
      field_simp; ring
    have e3 : -(1 / (64 * t0)) * w ^ 2 = -(w ^ 2 / (32 * t0)) + w ^ 2 / (64 * t0) := by
      field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left hy hc]
  calc heatKernel z τ * (1 + z ^ 2) * exp (c * |y|)
      = 1 / sqrt (4 * π * τ) * exp (-(z ^ 2) / (4 * τ)) * (1 + z ^ 2) * exp (c * |y|) := rfl
    _ ≤ 1 / sqrt (2 * π * t0) * exp (-(z ^ 2) / (8 * t0))
          * ((1 + 16 * t0) * exp (z ^ 2 / (16 * t0))) * exp (c * |y|) := by gcongr
    _ = K * exp (-(z ^ 2) / (8 * t0) + z ^ 2 / (16 * t0) + c * |y|) := by
        simp only [K, exp_add]; ring
    _ ≤ K * exp (-β * w ^ 2 + E) := by gcongr
    _ = K * exp E * exp (-β * w ^ 2) := by rw [exp_add]; ring

/-- $\int_{-\infty}^{\infty}\Gamma(x - y, t)\,g(y)\,\dd y$。 -/
noncomputable def heatSol (g : ℝ → ℝ) (x t : ℝ) : ℝ := ∫ y, heatKernel (x - y) t * g y

/-- $\int_{-\infty}^{\infty}\Gamma_x(x - y, t)\,g(y)\,\dd y$。 -/
noncomputable def heatSolX (g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ y, heatKernel (x - y) t * (-(2 * (x - y)) / (4 * t)) * g y

/-- $\int_{-\infty}^{\infty}\Gamma_{xx}(x - y, t)\,g(y)\,\dd y$。 -/
noncomputable def heatSolXX (g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ y, heatKernel (x - y) t * ((x - y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * g y

theorem continuous_heatKernel_sub_left (x t : ℝ) : Continuous (fun y ↦ heatKernel (x - y) t) := by
  unfold heatKernel; fun_prop

/-- 被積分関数の評価: $|P| \le A(1 + (x - y)^2)$ ならば
$|\Gamma(x - y, \tau)\,P\,g(y)| \le AMC e^{-\beta(x_0 - y)^2}$。 -/
theorem heat_dom_mul {t0 c x0 M C β A : ℝ} {g : ℝ → ℝ}
    (hdom : ∀ x τ y, |x - x0| ≤ 1 → t0 / 2 ≤ τ → τ ≤ 2 * t0 →
      heatKernel (x - y) τ * (1 + (x - y) ^ 2) * exp (c * |y|) ≤ C * exp (-β * (x0 - y) ^ 2))
    (hgb : ∀ y, |g y| ≤ M * exp (c * |y|)) (hA : 0 ≤ A) {x τ y P : ℝ}
    (hx : |x - x0| ≤ 1) (hτ1 : t0 / 2 ≤ τ) (hτ2 : τ ≤ 2 * t0) (hτ : 0 < τ)
    (hP : |P| ≤ A * (1 + (x - y) ^ 2)) :
    ‖heatKernel (x - y) τ * P * g y‖ ≤ A * M * (C * exp (-β * (x0 - y) ^ 2)) := by
  have hM : 0 ≤ M := by
    have := (abs_nonneg _).trans (hgb 0)
    rw [abs_zero, mul_zero, exp_zero, mul_one] at this; exact this
  have hΓ := ((prop_heat_basic 0).2.1 (x - y) τ hτ).le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hΓ]
  calc heatKernel (x - y) τ * |P| * |g y|
      ≤ heatKernel (x - y) τ * (A * (1 + (x - y) ^ 2)) * (M * exp (c * |y|)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hP hΓ) (hgb y) (abs_nonneg _) (by positivity)
    _ = A * M * (heatKernel (x - y) τ * (1 + (x - y) ^ 2) * exp (c * |y|)) := by ring
    _ ≤ A * M * (C * exp (-β * (x0 - y) ^ 2)) :=
        mul_le_mul_of_nonneg_left (hdom x τ y hx hτ1 hτ2) (mul_nonneg hA hM)

theorem abs_le_one_add_sq (z : ℝ) : |z| ≤ 1 + z ^ 2 := by
  nlinarith [sq_nonneg (|z| - 1), abs_nonneg z, sq_abs z]

section
variable {g : ℝ → ℝ} {c M : ℝ} (hg : Measurable g) (hc : 0 ≤ c)
  (hgb : ∀ y, |g y| ≤ M * exp (c * |y|))
include hg hc hgb

/-- $H_x = \int\Gamma_x g$。 -/
theorem hasDerivAt_heatSol_x {x0 t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x ↦ heatSol g x t) (heatSolX g x0 t) x0 := by
  obtain ⟨C, β, hβ, hdom⟩ := heat_dom ht c x0 hc
  have hb : Integrable (fun y ↦ 1 / (2 * t) * M * (C * exp (-β * (x0 - y) ^ 2))) :=
    (((integrable_exp_neg_mul_sq hβ).comp_sub_left x0).const_mul C).const_mul _
  have hball : ∀ x ∈ Metric.ball x0 1, |x - x0| ≤ 1 := fun x hx ↦
    (by rw [Metric.mem_ball, Real.dist_eq] at hx; exact hx.le)
  have hP : ∀ x y, |-(2 * (x - y)) / (4 * t)| ≤ 1 / (2 * t) * (1 + (x - y) ^ 2) := fun x y ↦ by
    rw [abs_div, abs_neg, abs_mul, abs_two, abs_of_pos (by positivity : (0:ℝ) < 4 * t)]
    have := abs_le_one_add_sq (x - y)
    rw [div_le_iff₀ (by positivity)]
    have e : 1 / (2 * t) * (1 + (x - y) ^ 2) * (4 * t) = 2 * (1 + (x - y) ^ 2) := by
      field_simp; ring
    rw [e]; linarith
  have hint0 : Integrable (fun y ↦ heatKernel (x0 - y) t * g y) := by
    have hb1 : Integrable (fun y ↦ 1 * M * (C * exp (-β * (x0 - y) ^ 2))) :=
      (((integrable_exp_neg_mul_sq hβ).comp_sub_left x0).const_mul C).const_mul _
    refine hb1.mono' ((continuous_heatKernel_sub_left _ _).aestronglyMeasurable.mul
      hg.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
    have h := heat_dom_mul hdom hgb zero_le_one (x := x0) (τ := t) (y := y) (P := 1)
      (by simp) (by linarith) (by linarith) ht
      (by rw [abs_one, one_mul]; linarith [sq_nonneg (x0 - y)])
    rwa [mul_one] at h
  unfold heatSol heatSolX
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x0 one_pos)
    (F := fun x y ↦ heatKernel (x - y) t * g y)
    (F' := fun x y ↦ heatKernel (x - y) t * (-(2 * (x - y)) / (4 * t)) * g y)
    (bound := fun y ↦ 1 / (2 * t) * M * (C * exp (-β * (x0 - y) ^ 2)))
    (Eventually.of_forall fun x ↦ (continuous_heatKernel_sub_left _ _).aestronglyMeasurable.mul
      hg.aestronglyMeasurable) hint0
    (((continuous_heatKernel_sub_left _ _).mul (by fun_prop)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable)
    (Eventually.of_forall fun y x hx ↦ heat_dom_mul hdom hgb (by positivity) (hball x hx)
      (by linarith) (by linarith) ht (hP x y)) hb
    (Eventually.of_forall fun y x _ ↦ (hasDerivAt_heatKernel_x y t x).mul_const (g y))).2

/-- $(H_x)_x = \int\Gamma_{xx} g$。 -/
theorem hasDerivAt_heatSol_xx {x0 t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x ↦ heatSolX g x t) (heatSolXX g x0 t) x0 := by
  obtain ⟨C, β, hβ, hdom⟩ := heat_dom ht c x0 hc
  set A := 1 / (4 * t ^ 2) + 1 / (2 * t)
  have hA : 0 ≤ A := by positivity
  have hb : Integrable (fun y ↦ A * M * (C * exp (-β * (x0 - y) ^ 2))) :=
    (((integrable_exp_neg_mul_sq hβ).comp_sub_left x0).const_mul C).const_mul _
  have hball : ∀ x ∈ Metric.ball x0 1, |x - x0| ≤ 1 := fun x hx ↦
    (by rw [Metric.mem_ball, Real.dist_eq] at hx; exact hx.le)
  have hP1 : ∀ x y, |-(2 * (x - y)) / (4 * t)| ≤ 1 / (2 * t) * (1 + (x - y) ^ 2) := fun x y ↦ by
    rw [abs_div, abs_neg, abs_mul, abs_two, abs_of_pos (by positivity : (0:ℝ) < 4 * t)]
    have := abs_le_one_add_sq (x - y)
    rw [div_le_iff₀ (by positivity)]
    have e : 1 / (2 * t) * (1 + (x - y) ^ 2) * (4 * t) = 2 * (1 + (x - y) ^ 2) := by
      field_simp; ring
    rw [e]; linarith
  have hP2 : ∀ x y, |(x - y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)| ≤
      A * (1 + (x - y) ^ 2) := fun x y ↦ by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have h1 : 0 ≤ 1 / (4 * t ^ 2) := by positivity
    have h2 : 0 ≤ 1 / (2 * t) := by positivity
    have e : (x - y) ^ 2 / (4 * t ^ 2) = 1 / (4 * t ^ 2) * (x - y) ^ 2 := by ring
    rw [e]; simp only [A]
    nlinarith [sq_nonneg (x - y)]
  have hint0 : Integrable (fun y ↦ heatKernel (x0 - y) t * (-(2 * (x0 - y)) / (4 * t)) * g y) := by
    have hb1 : Integrable (fun y ↦ 1 / (2 * t) * M * (C * exp (-β * (x0 - y) ^ 2))) :=
      (((integrable_exp_neg_mul_sq hβ).comp_sub_left x0).const_mul C).const_mul _
    exact hb1.mono'
      (((continuous_heatKernel_sub_left _ _).mul (by fun_prop)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable) (Eventually.of_forall fun y ↦ heat_dom_mul hdom hgb (by positivity)
        (by simp) (by linarith) (by linarith) ht (hP1 x0 y))
  unfold heatSolX heatSolXX
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x0 one_pos)
    (F := fun x y ↦ heatKernel (x - y) t * (-(2 * (x - y)) / (4 * t)) * g y)
    (F' := fun x y ↦ heatKernel (x - y) t * ((x - y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * g y)
    (bound := fun y ↦ A * M * (C * exp (-β * (x0 - y) ^ 2)))
    (Eventually.of_forall fun x ↦
      ((continuous_heatKernel_sub_left _ _).mul (by fun_prop)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable) hint0
    (((continuous_heatKernel_sub_left _ _).mul (by fun_prop)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable)
    (Eventually.of_forall fun y x hx ↦ heat_dom_mul hdom hgb hA (hball x hx)
      (by linarith) (by linarith) ht (hP2 x y)) hb
    (Eventually.of_forall fun y x _ ↦ (hasDerivAt_heatKernel_xx y t x).mul_const (g y))).2

/-- $H_t = \int\Gamma_t g = \int\Gamma_{xx} g$。 -/
theorem hasDerivAt_heatSol_t {x t0 : ℝ} (ht0 : 0 < t0) :
    HasDerivAt (fun t ↦ heatSol g x t) (heatSolXX g x t0) t0 := by
  obtain ⟨C, β, hβ, hdom⟩ := heat_dom ht0 c x hc
  set A := 1 / t0 ^ 2 + 1 / t0
  have hA : 0 ≤ A := by positivity
  have hb : Integrable (fun y ↦ A * M * (C * exp (-β * (x - y) ^ 2))) :=
    (((integrable_exp_neg_mul_sq hβ).comp_sub_left x).const_mul C).const_mul _
  have hball : ∀ τ ∈ Metric.ball t0 (t0 / 2), t0 / 2 ≤ τ ∧ τ ≤ 2 * t0 := fun τ hτ ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ
    constructor <;> linarith
  have hP : ∀ τ y, t0 / 2 ≤ τ →
      |(x - y) ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)| ≤ A * (1 + (x - y) ^ 2) := fun τ y hτ ↦ by
    have hτ0 : 0 < τ := by linarith
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have h1 : 1 / (4 * τ ^ 2) ≤ 1 / t0 ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h2 : 1 / (2 * τ) ≤ 1 / t0 := one_div_le_one_div_of_le ht0 (by linarith)
    have e : (x - y) ^ 2 / (4 * τ ^ 2) = 1 / (4 * τ ^ 2) * (x - y) ^ 2 := by ring
    rw [e]; simp only [A]
    have h0 : 0 ≤ 1 / (4 * τ ^ 2) := by positivity
    have h3 : 0 ≤ 1 / t0 ^ 2 := by positivity
    have h4 : 0 ≤ 1 / t0 * (x - y) ^ 2 := by positivity
    nlinarith [sq_nonneg (x - y), mul_le_mul_of_nonneg_right h1 (sq_nonneg (x - y))]
  have hint0 : Integrable (fun y ↦ heatKernel (x - y) t0 * g y) := by
    have hb1 : Integrable (fun y ↦ 1 * M * (C * exp (-β * (x - y) ^ 2))) :=
      (((integrable_exp_neg_mul_sq hβ).comp_sub_left x).const_mul C).const_mul _
    refine hb1.mono' ((continuous_heatKernel_sub_left _ _).aestronglyMeasurable.mul
      hg.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
    have h := heat_dom_mul hdom hgb zero_le_one (x := x) (τ := t0) (y := y) (P := 1)
      (by simp) (by linarith) (by linarith) ht0
      (by rw [abs_one, one_mul]; linarith [sq_nonneg (x - y)])
    rwa [mul_one] at h
  unfold heatSol heatSolXX
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t0 (by linarith : 0 < t0 / 2))
    (F := fun τ y ↦ heatKernel (x - y) τ * g y)
    (F' := fun τ y ↦ heatKernel (x - y) τ * ((x - y) ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)) * g y)
    (bound := fun y ↦ A * M * (C * exp (-β * (x - y) ^ 2)))
    (Eventually.of_forall fun τ ↦ (continuous_heatKernel_sub_left _ _).aestronglyMeasurable.mul
      hg.aestronglyMeasurable) hint0
    (((continuous_heatKernel_sub_left _ _).mul (by fun_prop)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable)
    (Eventually.of_forall fun y τ hτ ↦ heat_dom_mul hdom hgb hA (by simp)
      (hball τ hτ).1 (hball τ hτ).2 (by linarith [(hball τ hτ).1]) (hP τ y (hball τ hτ).1)) hb
    (Eventually.of_forall fun y τ hτ ↦
      (hasDerivAt_heatKernel_t (x - y) (by linarith [(hball τ hτ).1])).mul_const (g y))).2

/-- $H_t = H_{xx}$。 -/
theorem heatSol_eq {x t : ℝ} (ht : 0 < t) :
    dt (heatSol g) x t = dξ (dξ (heatSol g)) x t := by
  have h1 : (fun η ↦ dξ (heatSol g) η t) = fun η ↦ heatSolX g η t :=
    funext fun η ↦ (hasDerivAt_heatSol_x hg hc hgb (x0 := η) ht).deriv
  rw [dt, (hasDerivAt_heatSol_t hg hc hgb ht).deriv, dξ, h1,
    (hasDerivAt_heatSol_xx hg hc hgb ht).deriv]

/-- 初期条件: $g$ が $x$ で連続ならば $t \to +0$ で $H(x, t) \to g(x)$
（$y = x - \sqrt{t}\,s$ と置換して優収束定理）。 -/
theorem heatSol_tendsto {x : ℝ} (hcont : ContinuousAt g x) :
    Tendsto (fun t ↦ heatSol g x t) (𝓝[>] 0) (𝓝 (g x)) := by
  have hM : 0 ≤ M := by
    have := (abs_nonneg _).trans (hgb 0)
    rw [abs_zero, mul_zero, exp_zero, mul_one] at this; exact this
  -- 置換: $H(x, t) = \int\Gamma(s, 1)\,g(x - \sqrt{t}\,s)\,\dd s$
  have hsub : ∀ t, 0 < t → heatSol g x t = ∫ s, heatKernel s 1 * g (x - sqrt t * s) := by
    intro t ht
    have hst : 0 < sqrt t := sqrt_pos.mpr ht
    have e1 : heatSol g x t = ∫ z, heatKernel z t * g (x - z) := by
      unfold heatSol
      rw [← integral_sub_left_eq_self (fun z ↦ heatKernel z t * g (x - z)) volume x]
      simp only [sub_sub_cancel]
    have e2 := Measure.integral_comp_mul_left (fun z ↦ heatKernel z t * g (x - z)) (sqrt t)
    rw [e1, abs_of_pos (inv_pos.mpr hst), smul_eq_mul] at *
    rw [show (∫ z, heatKernel z t * g (x - z)) = sqrt t * ∫ s, heatKernel (sqrt t * s) t
        * g (x - sqrt t * s) by rw [e2]; field_simp]
    rw [← integral_const_mul]
    congr 1
    funext s
    have hk : sqrt t * heatKernel (sqrt t * s) t = heatKernel s 1 := by
      simp only [heatKernel]
      rw [mul_pow, sq_sqrt ht.le, sqrt_mul (by positivity : (0:ℝ) ≤ 4 * π) t]
      field_simp
    rw [← mul_assoc, hk]
  -- 優関数 $M e^{c|x| + 2c^2}\,\Gamma$ 型
  set B := M * exp (c * |x|) * (1 / sqrt (4 * π)) * exp (2 * c ^ 2)
  have hbi : Integrable (fun s ↦ B * exp (-(1 / 8) * s ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num)).const_mul B
  have hbound : ∀ t, 0 < t → t ≤ 1 → ∀ s, ‖heatKernel s 1 * g (x - sqrt t * s)‖
      ≤ B * exp (-(1 / 8) * s ^ 2) := by
    intro t ht ht1 s
    have hst : sqrt t ≤ 1 := sqrt_le_one.mpr ht1
    have hst0 : 0 ≤ sqrt t := sqrt_nonneg t
    have h1 : |x - sqrt t * s| ≤ |x| + |s| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hst0]
      nlinarith [abs_nonneg s]
    have h2 : c * |s| ≤ 2 * c ^ 2 + s ^ 2 / 8 := by
      nlinarith [sq_nonneg (|s| - 4 * c), sq_abs s]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos ((prop_heat_basic 0).2.1 s 1 one_pos)]
    calc heatKernel s 1 * |g (x - sqrt t * s)|
        ≤ heatKernel s 1 * (M * exp (c * |x| + c * |s|)) :=
          mul_le_mul_of_nonneg_left ((hgb _).trans (mul_le_mul_of_nonneg_left
            (exp_le_exp.mpr (by nlinarith)) hM)) ((prop_heat_basic 0).2.1 s 1 one_pos).le
      _ = M * exp (c * |x|) * (1 / sqrt (4 * π)) * exp (-(s ^ 2) / 4 + c * |s|) := by
          simp only [heatKernel, exp_add]; ring_nf
      _ ≤ M * exp (c * |x|) * (1 / sqrt (4 * π)) * exp (2 * c ^ 2 + -(1 / 8) * s ^ 2) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
      _ = B * exp (-(1 / 8) * s ^ 2) := by simp only [B, exp_add]; ring
  have hlim : Tendsto (fun t ↦ ∫ s, heatKernel s 1 * g (x - sqrt t * s)) (𝓝[>] 0)
      (𝓝 (∫ s, heatKernel s 1 * g x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ B * exp (-(1 / 8) * s ^ 2))
      (Eventually.of_forall fun t ↦ ((prop_heat_basic 0).2.1 0 1 one_pos |> fun _ ↦
        (by unfold heatKernel; fun_prop :
          Continuous fun s ↦ heatKernel s 1).aestronglyMeasurable.mul
        (hg.comp (by fun_prop : Measurable fun s ↦ x - sqrt t * s)).aestronglyMeasurable))
      ?_ hbi (Eventually.of_forall fun s ↦ ?_)
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with t ht
      exact Eventually.of_forall (hbound t ht.1 ht.2.le)
    · have h : Tendsto (fun t ↦ x - sqrt t * s) (𝓝[>] 0) (𝓝 x) := by
        have hc0 : ContinuousAt (fun t ↦ x - sqrt t * s) 0 := by fun_prop
        refine tendsto_nhdsWithin_of_tendsto_nhds ?_
        convert hc0.tendsto using 2
        simp
      exact (hcont.tendsto.comp h).const_mul _
  rw [integral_mul_const, (prop_heat_basic 0).2.2 1 one_pos, one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hsub t ht).symm

end

/-- 優関数の評価（2 乗版）: $|x - x_0| \le 1$, $t_0/2 \le \tau \le 2t_0$ のとき
$\Gamma(x - y, \tau)(1 + (x - y)^2)^2 e^{c|y|} \le C e^{-\beta(x_0 - y)^2}$。 -/
theorem heat_dom2 {t0 : ℝ} (ht0 : 0 < t0) (c x0 : ℝ) (hc : 0 ≤ c) :
    ∃ C β, 0 < β ∧ ∀ x τ y, |x - x0| ≤ 1 → t0 / 2 ≤ τ → τ ≤ 2 * t0 →
      heatKernel (x - y) τ * (1 + (x - y) ^ 2) ^ 2 * exp (c * |y|)
        ≤ C * exp (-β * (x0 - y) ^ 2) := by
  obtain ⟨C, β, hβ, h⟩ := heat_dom (t0 := 2 * t0) (by positivity) c x0 hc
  -- $\Gamma(z, \tau)(1 + z^2) \le K\,\Gamma(z, 2\tau)$ を使って 1 乗版に帰着
  set K := sqrt 2 * (1 + 16 * t0)
  refine ⟨K * C, β, hβ, fun x τ y hx hτ1 hτ2 ↦ ?_⟩
  have hτ : 0 < τ := by linarith
  set z := x - y
  have hs2 : sqrt (4 * π * (2 * τ)) = sqrt 2 * sqrt (4 * π * τ) := by
    rw [show 4 * π * (2 * τ) = 2 * (4 * π * τ) by ring, sqrt_mul (by norm_num)]
  have hs : 0 < sqrt (4 * π * τ) := sqrt_pos.mpr (by positivity)
  have hsq2 : 0 < sqrt 2 := sqrt_pos.mpr (by norm_num)
  -- $1 + z^2 \le (1 + 16t_0)e^{z^2/(8\tau)}$
  have h3 : 1 + z ^ 2 ≤ (1 + 16 * t0) * exp (z ^ 2 / (8 * τ)) := by
    have := add_one_le_exp (z ^ 2 / (8 * τ))
    have hz : 0 ≤ z ^ 2 / (8 * τ) := by positivity
    have h8 : z ^ 2 ≤ 16 * t0 * (z ^ 2 / (8 * τ)) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg z]
    nlinarith
  have hΓ : heatKernel z τ * (1 + z ^ 2) ≤ K * heatKernel z (2 * τ) := by
    simp only [heatKernel, K]
    rw [hs2]
    have e : exp (-(z ^ 2) / (4 * τ)) * exp (z ^ 2 / (8 * τ)) = exp (-(z ^ 2) / (4 * (2 * τ))) := by
      rw [← exp_add]; congr 1; field_simp; ring
    calc 1 / sqrt (4 * π * τ) * exp (-(z ^ 2) / (4 * τ)) * (1 + z ^ 2)
        ≤ 1 / sqrt (4 * π * τ) * exp (-(z ^ 2) / (4 * τ)) *
          ((1 + 16 * t0) * exp (z ^ 2 / (8 * τ))) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = sqrt 2 * (1 + 16 * t0) * (1 / (sqrt 2 * sqrt (4 * π * τ))
            * exp (-(z ^ 2) / (4 * (2 * τ)))) := by
          rw [← e]; field_simp
  have h1 := h x (2 * τ) y hx (by linarith) (by linarith)
  calc heatKernel z τ * (1 + z ^ 2) ^ 2 * exp (c * |y|)
      = heatKernel z τ * (1 + z ^ 2) * ((1 + z ^ 2) * exp (c * |y|)) := by ring
    _ ≤ K * heatKernel z (2 * τ) * ((1 + z ^ 2) * exp (c * |y|)) :=
        mul_le_mul_of_nonneg_right hΓ (by positivity)
    _ = K * (heatKernel z (2 * τ) * (1 + z ^ 2) * exp (c * |y|)) := by ring
    _ ≤ K * (C * exp (-β * (x0 - y) ^ 2)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = K * C * exp (-β * (x0 - y) ^ 2) := by ring

theorem heat_dom_mul2 {t0 c x0 M C β A : ℝ} {g : ℝ → ℝ}
    (hdom : ∀ x τ y, |x - x0| ≤ 1 → t0 / 2 ≤ τ → τ ≤ 2 * t0 →
      heatKernel (x - y) τ * (1 + (x - y) ^ 2) ^ 2 * exp (c * |y|) ≤ C * exp (-β * (x0 - y) ^ 2))
    (hgb : ∀ y, |g y| ≤ M * exp (c * |y|)) (hA : 0 ≤ A) {x τ y P : ℝ}
    (hx : |x - x0| ≤ 1) (hτ1 : t0 / 2 ≤ τ) (hτ2 : τ ≤ 2 * t0) (hτ : 0 < τ)
    (hP : |P| ≤ A * (1 + (x - y) ^ 2) ^ 2) :
    ‖heatKernel (x - y) τ * P * g y‖ ≤ A * M * (C * exp (-β * (x0 - y) ^ 2)) := by
  have hM : 0 ≤ M := by
    have := (abs_nonneg _).trans (hgb 0)
    rw [abs_zero, mul_zero, exp_zero, mul_one] at this; exact this
  have hΓ := ((prop_heat_basic 0).2.1 (x - y) τ hτ).le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hΓ]
  calc heatKernel (x - y) τ * |P| * |g y|
      ≤ heatKernel (x - y) τ * (A * (1 + (x - y) ^ 2) ^ 2) * (M * exp (c * |y|)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hP hΓ) (hgb y) (abs_nonneg _) (by positivity)
    _ = A * M * (heatKernel (x - y) τ * (1 + (x - y) ^ 2) ^ 2 * exp (c * |y|)) := by ring
    _ ≤ A * M * (C * exp (-β * (x0 - y) ^ 2)) :=
        mul_le_mul_of_nonneg_left (hdom x τ y hx hτ1 hτ2) (mul_nonneg hA hM)

theorem abs_cube_le (z : ℝ) : |z| ^ 3 ≤ (1 + z ^ 2) ^ 2 := by
  have h := sq_abs z
  nlinarith [sq_nonneg (|z| * (|z| - 1)), abs_nonneg z, sq_nonneg z]

/-- $\int_{-\infty}^{\infty}\Gamma_{xxx}(x - y, t)\,g(y)\,\dd y$。 -/
noncomputable def heatSolXXX (g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ y, heatKernel (x - y) t * (-(x - y) ^ 3 / (8 * t ^ 3) + 3 * (x - y) / (4 * t ^ 2)) * g y

/-- $\Gamma_{xxx} = \Gamma\left(-\frac{z^3}{8t^3} + \frac{3z}{4t^2}\right)$（$z = x - y$）。 -/
theorem hasDerivAt_heatKernel_xxx (y t x : ℝ) :
    HasDerivAt (fun x ↦ heatKernel (x - y) t * ((x - y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)))
      (heatKernel (x - y) t * (-(x - y) ^ 3 / (8 * t ^ 3) + 3 * (x - y) / (4 * t ^ 2))) x := by
  have hl : HasDerivAt (fun η ↦ (η - y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t))
      (2 * (x - y) / (4 * t ^ 2)) x := by
    have h :=
      ((((hasDerivAt_id x).sub_const y).pow 2).div_const (4 * t ^ 2)).sub_const (1 / (2 * t))
    refine h.congr_deriv ?_
    simp only [id, Nat.cast_ofNat]; ring
  refine ((hasDerivAt_heatKernel_x y t x).mul hl).congr_deriv ?_
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · field_simp; ring

/-- $(\Gamma_x)_t = \Gamma_{xxx}$。 -/
theorem hasDerivAt_heatKernel_xt (z : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ heatKernel z τ * (-(2 * z) / (4 * τ)))
      (heatKernel z t * (-z ^ 3 / (8 * t ^ 3) + 3 * z / (4 * t ^ 2))) t := by
  have hl : HasDerivAt (fun τ ↦ -(2 * z) / (4 * τ)) (2 * z * 4 / (4 * t) ^ 2) t := by
    have h := (hasDerivAt_const t (-(2 * z))).div ((hasDerivAt_id t).const_mul 4)
      (mul_pos four_pos ht).ne'
    refine h.congr_deriv ?_
    simp only [id]; ring
  refine ((hasDerivAt_heatKernel_t z ht).mul hl).congr_deriv ?_
  field_simp; ring

section
variable {g : ℝ → ℝ} {c M : ℝ} (hg : Measurable g) (hc : 0 ≤ c)
  (hgb : ∀ y, |g y| ≤ M * exp (c * |y|))
include hg hc hgb

/-- $(H_{xx})_x = \int\Gamma_{xxx} g$。 -/
theorem hasDerivAt_heatSol_xxx {x0 t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x ↦ heatSolXX g x t) (heatSolXXX g x0 t) x0 := by
  obtain ⟨C, β, hβ, hdom⟩ := heat_dom2 ht c x0 hc
  set A := 1 / (8 * t ^ 3) + 3 / (4 * t ^ 2) + 1 / (4 * t ^ 2) + 1 / (2 * t)
  have hA : 0 ≤ A := by positivity
  have hb : Integrable (fun y ↦ A * M * (C * exp (-β * (x0 - y) ^ 2))) :=
    (((integrable_exp_neg_mul_sq hβ).comp_sub_left x0).const_mul C).const_mul _
  have hball : ∀ x ∈ Metric.ball x0 1, |x - x0| ≤ 1 := fun x hx ↦
    (by rw [Metric.mem_ball, Real.dist_eq] at hx; exact hx.le)
  have hz : ∀ z : ℝ, 1 + z ^ 2 ≤ (1 + z ^ 2) ^ 2 := fun z ↦ by nlinarith [sq_nonneg z]
  have hP2 : ∀ x y, |(x - y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)| ≤ A * (1 + (x - y) ^ 2) ^ 2 :=
    fun x y ↦ by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have e : (x - y) ^ 2 / (4 * t ^ 2) = 1 / (4 * t ^ 2) * (x - y) ^ 2 := by ring
    rw [e]; simp only [A]
    have := hz (x - y)
    have h1 : 0 ≤ 1 / (8 * t ^ 3) := by positivity
    have h2 : 0 ≤ 3 / (4 * t ^ 2) := by positivity
    have h3 : 0 ≤ 1 / (4 * t ^ 2) := by positivity
    have h4 : 0 ≤ 1 / (2 * t) := by positivity
    nlinarith [sq_nonneg (x - y), mul_le_mul_of_nonneg_left this h3,
      mul_le_mul_of_nonneg_left this h4, mul_nonneg h1 (sq_nonneg (1 + (x - y) ^ 2)),
      mul_nonneg h2 (sq_nonneg (1 + (x - y) ^ 2))]
  have hP3 : ∀ x y, |-(x - y) ^ 3 / (8 * t ^ 3) + 3 * (x - y) / (4 * t ^ 2)|
      ≤ A * (1 + (x - y) ^ 2) ^ 2 := fun x y ↦ by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_div, abs_neg, abs_pow, abs_of_pos (by positivity : (0:ℝ) < 8 * t ^ 3),
      abs_of_pos (by positivity : (0:ℝ) < 4 * t ^ 2), abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    have c1 := abs_cube_le (x - y)
    have c2 := (abs_le_one_add_sq (x - y)).trans (hz (x - y))
    have e1 : |x - y| ^ 3 / (8 * t ^ 3) = 1 / (8 * t ^ 3) * |x - y| ^ 3 := by ring
    have e2 : 3 * |x - y| / (4 * t ^ 2) = 3 / (4 * t ^ 2) * |x - y| := by ring
    rw [e1, e2]; simp only [A]
    have h1 : 0 ≤ 1 / (8 * t ^ 3) := by positivity
    have h2 : 0 ≤ 3 / (4 * t ^ 2) := by positivity
    have h3 : 0 ≤ 1 / (4 * t ^ 2) := by positivity
    have h4 : 0 ≤ 1 / (2 * t) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left c1 h1, mul_le_mul_of_nonneg_left c2 h2,
      mul_nonneg h3 (sq_nonneg (1 + (x - y) ^ 2)), mul_nonneg h4 (sq_nonneg (1 + (x - y) ^ 2))]
  have hint0 : Integrable (fun y ↦ heatKernel (x0 - y) t *
      ((x0 - y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * g y) :=
    hb.mono' (((continuous_heatKernel_sub_left _ _).mul (by fun_prop)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable) (Eventually.of_forall fun y ↦ heat_dom_mul2 hdom hgb hA
        (by simp) (by linarith) (by linarith) ht (hP2 x0 y))
  unfold heatSolXX heatSolXXX
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x0 one_pos)
    (F := fun x y ↦ heatKernel (x - y) t * ((x - y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * g y)
    (F' := fun x y ↦ heatKernel (x - y) t * (-(x - y) ^ 3 / (8 * t ^ 3) + 3 * (x - y) / (4 * t ^ 2))
      * g y)
    (bound := fun y ↦ A * M * (C * exp (-β * (x0 - y) ^ 2)))
    (Eventually.of_forall fun x ↦
      ((continuous_heatKernel_sub_left _ _).mul (by fun_prop)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable) hint0
    (((continuous_heatKernel_sub_left _ _).mul (by fun_prop)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable)
    (Eventually.of_forall fun y x hx ↦ heat_dom_mul2 hdom hgb hA (hball x hx)
      (by linarith) (by linarith) ht (hP3 x y)) hb
    (Eventually.of_forall fun y x _ ↦ (hasDerivAt_heatKernel_xxx y t x).mul_const (g y))).2

/-- $(H_x)_t = \int\Gamma_{xxx} g$。 -/
theorem hasDerivAt_heatSolX_t {x t0 : ℝ} (ht0 : 0 < t0) :
    HasDerivAt (fun t ↦ heatSolX g x t) (heatSolXXX g x t0) t0 := by
  obtain ⟨C, β, hβ, hdom⟩ := heat_dom2 ht0 c x hc
  set A := 1 / t0 ^ 3 + 3 / t0 ^ 2 + 1 / t0
  have hA : 0 ≤ A := by positivity
  have hb : Integrable (fun y ↦ A * M * (C * exp (-β * (x - y) ^ 2))) :=
    (((integrable_exp_neg_mul_sq hβ).comp_sub_left x).const_mul C).const_mul _
  have hball : ∀ τ ∈ Metric.ball t0 (t0 / 2), t0 / 2 ≤ τ ∧ τ ≤ 2 * t0 := fun τ hτ ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ
    constructor <;> linarith
  have hz : ∀ z : ℝ, 1 + z ^ 2 ≤ (1 + z ^ 2) ^ 2 := fun z ↦ by nlinarith [sq_nonneg z]
  have hP1 : ∀ τ y, t0 / 2 ≤ τ → |-(2 * (x - y)) / (4 * τ)| ≤ A * (1 + (x - y) ^ 2) ^ 2 :=
    fun τ y hτ ↦ by
    have hτ0 : 0 < τ := by linarith
    rw [abs_div, abs_neg, abs_mul, abs_two, abs_of_pos (by positivity : (0:ℝ) < 4 * τ)]
    have c2 := (abs_le_one_add_sq (x - y)).trans (hz (x - y))
    have h5 : 1 / (2 * τ) ≤ 1 / t0 := one_div_le_one_div_of_le ht0 (by linarith)
    have e : 2 * |x - y| / (4 * τ) = 1 / (2 * τ) * |x - y| := by field_simp; ring
    rw [e]; simp only [A]
    have h1 : 0 ≤ 1 / t0 ^ 3 := by positivity
    have h2 : 0 ≤ 3 / t0 ^ 2 := by positivity
    have h6 : 0 ≤ 1 / (2 * τ) := by positivity
    nlinarith [mul_le_mul c2 h5 h6 (by positivity), mul_nonneg h1 (sq_nonneg (1 + (x - y) ^ 2)),
      mul_nonneg h2 (sq_nonneg (1 + (x - y) ^ 2)), abs_nonneg (x - y)]
  have hP3 : ∀ τ y, t0 / 2 ≤ τ → |-(x - y) ^ 3 / (8 * τ ^ 3) + 3 * (x - y) / (4 * τ ^ 2)|
      ≤ A * (1 + (x - y) ^ 2) ^ 2 := fun τ y hτ ↦ by
    have hτ0 : 0 < τ := by linarith
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_div, abs_neg, abs_pow, abs_of_pos (by positivity : (0:ℝ) < 8 * τ ^ 3),
      abs_of_pos (by positivity : (0:ℝ) < 4 * τ ^ 2), abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    have c1 := abs_cube_le (x - y)
    have c2 := (abs_le_one_add_sq (x - y)).trans (hz (x - y))
    have hp : t0 ^ 3 ≤ (2 * τ) ^ 3 := pow_le_pow_left₀ ht0.le (by linarith) 3
    have h5 : 1 / (8 * τ ^ 3) ≤ 1 / t0 ^ 3 :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h6 : 3 / (4 * τ ^ 2) ≤ 3 / t0 ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have e1 : |x - y| ^ 3 / (8 * τ ^ 3) = 1 / (8 * τ ^ 3) * |x - y| ^ 3 := by ring
    have e2 : 3 * |x - y| / (4 * τ ^ 2) = 3 / (4 * τ ^ 2) * |x - y| := by ring
    rw [e1, e2]; simp only [A]
    have h7 : 0 ≤ 1 / (8 * τ ^ 3) := by positivity
    have h8 : 0 ≤ 3 / (4 * τ ^ 2) := by positivity
    have h4 : 0 ≤ 1 / t0 := by positivity
    nlinarith [mul_le_mul h5 c1 (by positivity) (by positivity),
      mul_le_mul h6 c2 (abs_nonneg _) (by positivity),
      mul_nonneg h4 (sq_nonneg (1 + (x - y) ^ 2))]
  have hint0 : Integrable (fun y ↦ heatKernel (x - y) t0 * (-(2 * (x - y)) / (4 * t0)) * g y) :=
    hb.mono' (((continuous_heatKernel_sub_left _ _).mul (by fun_prop)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable) (Eventually.of_forall fun y ↦ heat_dom_mul2 hdom hgb hA
        (by simp) (by linarith) (by linarith) ht0 (hP1 t0 y (by linarith)))
  unfold heatSolX heatSolXXX
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t0 (by linarith : 0 < t0 / 2))
    (F := fun τ y ↦ heatKernel (x - y) τ * (-(2 * (x - y)) / (4 * τ)) * g y)
    (F' := fun τ y ↦ heatKernel (x - y) τ * (-(x - y) ^ 3 / (8 * τ ^ 3) + 3 * (x - y) / (4 * τ ^ 2))
      * g y)
    (bound := fun y ↦ A * M * (C * exp (-β * (x - y) ^ 2)))
    (Eventually.of_forall fun τ ↦
      ((continuous_heatKernel_sub_left _ _).mul (by fun_prop)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable) hint0
    (((continuous_heatKernel_sub_left _ _).mul (by fun_prop)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable)
    (Eventually.of_forall fun y τ hτ ↦ heat_dom_mul2 hdom hgb hA (by simp)
      (hball τ hτ).1 (hball τ hτ).2 (by linarith [(hball τ hτ).1]) (hP3 τ y (hball τ hτ).1)) hb
    (Eventually.of_forall fun y τ hτ ↦
      (hasDerivAt_heatKernel_xt (x - y) (by linarith [(hball τ hτ).1])).mul_const (g y))).2

end

/-- 熱方程式の解の被積分関数 $\Gamma(x - y, t)g(y)$, $\Gamma_x(x - y, t)g(y)$ は可積分。 -/
theorem integrable_heatSol {g : ℝ → ℝ} {c M : ℝ} (hg : Measurable g) (hc : 0 ≤ c)
    (hgb : ∀ y, |g y| ≤ M * exp (c * |y|)) {x t : ℝ} (ht : 0 < t) :
    Integrable (fun y ↦ heatKernel (x - y) t * g y) ∧
    Integrable (fun y ↦ heatKernel (x - y) t * (-(2 * (x - y)) / (4 * t)) * g y) := by
  obtain ⟨C, β, hβ, hdom⟩ := heat_dom ht c x hc
  have hb : ∀ A, Integrable (fun y ↦ A * M * (C * exp (-β * (x - y) ^ 2))) := fun A ↦
    (((integrable_exp_neg_mul_sq hβ).comp_sub_left x).const_mul C).const_mul _
  constructor
  · refine (hb 1).mono' ((continuous_heatKernel_sub_left _ _).aestronglyMeasurable.mul
      hg.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
    have h := heat_dom_mul hdom hgb zero_le_one (x := x) (τ := t) (y := y) (P := 1)
      (by simp) (by linarith) (by linarith) ht
      (by rw [abs_one, one_mul]; linarith [sq_nonneg (x - y)])
    rwa [mul_one] at h
  · have hP : ∀ y, |-(2 * (x - y)) / (4 * t)| ≤ 1 / (2 * t) * (1 + (x - y) ^ 2) := fun y ↦ by
      rw [abs_div, abs_neg, abs_mul, abs_two, abs_of_pos (by positivity : (0:ℝ) < 4 * t)]
      have := abs_le_one_add_sq (x - y)
      rw [div_le_iff₀ (by positivity)]
      have e : 1 / (2 * t) * (1 + (x - y) ^ 2) * (4 * t) = 2 * (1 + (x - y) ^ 2) := by
        field_simp; ring
      rw [e]; linarith
    exact (hb (1 / (2 * t))).mono' (((continuous_heatKernel_sub_left _ _).mul
      (by fun_prop)).aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ heat_dom_mul hdom hgb (by positivity)
        (by simp) (by linarith) (by linarith) ht (hP y))

/-- 命題 `prop:heat-ivp`. 有界可測な $\phi_0$ に対し
$\phi(x, t) = \int_{-\infty}^{\infty}\Gamma(x - y, t)\,\phi_0(y)\,\dd y$ は熱方程式を満たし、
$t \to +0$ で $\phi_0$ に戻る（$\Gamma(\cdot, t; y) \to \delta_y$ を、$\phi_0$ の連続点での
各点収束として表す）。 -/
theorem prop_heat_ivp {φ0 : ℝ → ℝ} (hmeas : Measurable φ0) (hbdd : ∃ M, ∀ y, |φ0 y| ≤ M) :
    let φ : ℝ → ℝ → ℝ := fun x t ↦ ∫ y, heatKernel (x - y) t * φ0 y
    (∀ x t, 0 < t → dt φ x t = dξ (dξ φ) x t) ∧
    (∀ x, ContinuousAt φ0 x → Tendsto (fun t ↦ φ x t) (𝓝[>] 0) (𝓝 (φ0 x))) := by
  intro φ
  obtain ⟨M, hM⟩ := hbdd
  have hgb : ∀ y, |φ0 y| ≤ M * exp (0 * |y|) := fun y ↦ by
    rw [zero_mul, exp_zero, mul_one]; exact hM y
  exact ⟨fun x t ht ↦ heatSol_eq hmeas le_rfl hgb ht,
    fun x hx ↦ heatSol_tendsto hmeas le_rfl hgb hx⟩

/-- 自己相似性 $\Gamma(x, t) = t^{-1/2}G(x/\sqrt{t})$（$G(z) = (4\pi)^{-1/2}e^{-z^2/4}$）と、
$\phi_0 \in L^1$ のときの $L^\infty$ 減衰
$|\phi(x, t)| \le (4\pi t)^{-1/2}\int_{-\infty}^{\infty}|\phi_0(y)|\,\dd y$。 -/
theorem prop_heat_selfsim :
    (∀ x t, 0 < t →
      heatKernel x t = t ^ (-(1 / 2 : ℝ)) * (1 / sqrt (4 * π) * exp (-((x / sqrt t) ^ 2) / 4))) ∧
    (∀ {φ0 : ℝ → ℝ}, Integrable φ0 → ∀ x t, 0 < t →
      |∫ y, heatKernel (x - y) t * φ0 y| ≤ 1 / sqrt (4 * π * t) * ∫ y, |φ0 y|) := by
  refine ⟨fun x t ht ↦ ?_, fun {φ0} hφ x t ht ↦ ?_⟩
  · -- $t^{-1/2} = 1/\sqrt{t}$, $(x/\sqrt{t})^2 = x^2/t$, $\sqrt{4\pi t} = \sqrt{4\pi}\sqrt{t}$
    have hs : 0 < sqrt t := sqrt_pos.mpr ht
    have hs4 : 0 < sqrt (4 * π) := sqrt_pos.mpr (by positivity)
    rw [rpow_neg ht.le, ← sqrt_eq_rpow, div_pow, sq_sqrt ht.le]
    unfold heatKernel
    have h1 : -(x ^ 2) / (4 * t) = -(x ^ 2 / t) / 4 := by ring
    rw [sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * π) t, h1]
    field_simp
  · -- $0 < \Gamma(x - y, t) \le (4\pi t)^{-1/2}$ を積分の中で使う
    have hs : 0 < sqrt (4 * π * t) := sqrt_pos.mpr (by positivity)
    have hb : ∀ y, ‖heatKernel (x - y) t * φ0 y‖ ≤ 1 / sqrt (4 * π * t) * |φ0 y| := by
      intro y
      rw [Real.norm_eq_abs, abs_mul]
      gcongr
      unfold heatKernel
      rw [abs_of_pos (mul_pos (one_div_pos.mpr hs) (exp_pos _))]
      have he : exp (-((x - y) ^ 2) / (4 * t)) ≤ 1 :=
        exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity))
      calc 1 / sqrt (4 * π * t) * exp (-((x - y) ^ 2) / (4 * t))
          ≤ 1 / sqrt (4 * π * t) * 1 := by gcongr
        _ = 1 / sqrt (4 * π * t) := mul_one _
    have h := norm_integral_le_of_norm_le (hφ.abs.const_mul (1 / sqrt (4 * π * t)))
      (Eventually.of_forall hb)
    rwa [integral_const_mul, Real.norm_eq_abs] at h

end Nishihara
