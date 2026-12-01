module

public import Mathlib.MeasureTheory.Group.Integral
public import Nishihara.LinearI

/-!
# 第 10 章 定常解 $\Phi$ と再生性

卒論 §8.2 の命題 `prop:Phi`、補題 `lem:weight`、命題 `prop:reproduce`、系 `cor:decomp`。
$\phi_\pm$ は (8.2) の定数（`φp` = $\phi_+$, `φm` = $\phi_-$）。

`prop:Phi`、`lem:weight`、`prop:reproduce`、`cor:decomp` はすべて証明済み。
-/

@[expose] public section

open Set Filter Topology Function Real MeasureTheory

namespace Nishihara

/-- $\Phi(\xi) = \frac{\phi_+ + \phi_-}{2} - \frac{\phi_+ - \phi_-}{v_- - v_+}\,U(\xi)$。 -/
noncomputable def Phi (vp vm φp φm ξ : ℝ) : ℝ :=
  (φp + φm) / 2 - (φp - φm) / (vm - vp) * coefU vp vm ξ

/-- $\Phi_+(\xi) = \frac{\phi_+}{2}\bigl(1 + \tanh(d\xi)\bigr)$。 -/
noncomputable def PhiPlus (vp vm φp ξ : ℝ) : ℝ := φp / 2 * (1 + tanh (d vp vm * ξ))

/-- $\Phi_-(\xi) = \frac{\phi_-}{2}\bigl(1 - \tanh(d\xi)\bigr)$。 -/
noncomputable def PhiMinus (vp vm φm ξ : ℝ) : ℝ := φm / 2 * (1 - tanh (d vp vm * ξ))

/-- 命題 `prop:Phi`. (i) $-\Phi'' + U\Phi' = 0$; (ii) $\Phi(\xi) \to \phi_\pm$ ($\xi \to \pm\infty$);
(iii) $\Phi = \Phi_+ + \Phi_-$。 -/
theorem prop_Phi {vp vm : ℝ} (hv : vp < vm) (φp φm : ℝ) :
    (∀ ξ, -deriv (deriv (Phi vp vm φp φm)) ξ + coefU vp vm ξ * deriv (Phi vp vm φp φm) ξ = 0) ∧
    Tendsto (Phi vp vm φp φm) atTop (𝓝 φp) ∧ Tendsto (Phi vp vm φp φm) atBot (𝓝 φm) ∧
    (∀ ξ, Phi vp vm φp φm ξ = PhiPlus vp vm φp ξ + PhiMinus vp vm φm ξ) := by
  have ha : vm - vp ≠ 0 := sub_ne_zero.mpr hv.ne'
  set k := (φp - φm) / (vm - vp) with hk
  set c := (φp + φm) / 2 with hc
  have hfun : Phi vp vm φp φm = fun ξ ↦ c - k * coefU vp vm ξ := rfl
  -- $\Phi' = -kU'$, $\Phi'' = -kU''$
  have hd1 : deriv (Phi vp vm φp φm) = fun ξ ↦ -(k * deriv (coefU vp vm) ξ) := by
    funext ξ
    rw [hfun]
    exact (((hasDerivAt_coefU vp vm ξ).const_mul k).const_sub c).deriv.trans
      (by rw [(hasDerivAt_coefU vp vm ξ).deriv])
  have hd2 : ∀ ξ, deriv (deriv (Phi vp vm φp φm)) ξ = -(k * deriv (deriv (coefU vp vm)) ξ) := by
    intro ξ
    rw [hd1, deriv.fun_neg, deriv_const_mul_field]
  -- $\xi \to \pm\infty$ で $\tanh\left(\frac{v_- - v_+}{4}\xi\right) \to \pm 1$
  have hpos : 0 < (vm - vp) / 4 := by linarith
  have htop : Tendsto (coefU vp vm) atTop (𝓝 (-(vm - vp) / 2 * 1)) :=
    (tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop hpos)).const_mul _
  have hbot : Tendsto (coefU vp vm) atBot (𝓝 (-(vm - vp) / 2 * (-1))) :=
    (tendsto_tanh_atBot.comp (tendsto_id.const_mul_atBot hpos)).const_mul _
  refine ⟨fun ξ ↦ ?_, ?_, ?_, fun ξ ↦ ?_⟩
  · -- (6.4) $U'' = UU'$ より
    rw [hd2, hd1, (prop_U vp vm).2.1 ξ]
    ring
  · have h := (htop.const_mul k).const_sub c
    have e : c - k * (-(vm - vp) / 2 * 1) = φp := by
      rw [hk, hc]
      field_simp
      ring
    rw [e] at h
    exact h
  · have h := (hbot.const_mul k).const_sub c
    have e : c - k * (-(vm - vp) / 2 * (-1)) = φm := by
      rw [hk, hc]
      field_simp
      ring
    rw [e] at h
    exact h
  · simp only [Phi, PhiPlus, PhiMinus, coefU, d]
    field_simp
    ring

/-- 補題 `lem:weight`.
$\left(\frac{U'(\xi)}{U'(\eta)}\right)^{1/2}\Phi(\eta)
= \Phi_+(\xi)\,e^{-d(\xi - \eta)} + \Phi_-(\xi)\,e^{d(\xi - \eta)}$。 -/
theorem lem_weight {vp vm : ℝ} (hv : vp < vm) (φp φm ξ η : ℝ) :
    sqrt (deriv (coefU vp vm) ξ / deriv (coefU vp vm) η) * Phi vp vm φp φm η
      = PhiPlus vp vm φp ξ * exp (-(d vp vm) * (ξ - η))
        + PhiMinus vp vm φm ξ * exp (d vp vm * (ξ - η)) := by
  obtain ⟨-, hsq, -, -⟩ := lem_sech hv
  -- $\cosh(x)\bigl(1 \pm \tanh(x)\bigr) = e^{\pm x}$ を指数関数で書いて確かめる
  have hX := exp_pos (d vp vm * ξ)
  have hY := exp_pos (d vp vm * η)
  rw [hsq, (prop_Phi hv φp φm).2.2.2 η]
  simp only [PhiPlus, PhiMinus, tanh_eq_sinh_div_cosh, cosh_eq, sinh_eq, neg_mul, exp_neg,
    mul_sub, exp_sub]
  field_simp
  ring

/-- 命題 `prop:reproduce`（再生性 (8.4)）.
$\Phi(\xi) = \int_{-\infty}^{\infty}\tilde\Gamma(\xi, t; \eta)\,\Phi(\eta)\,\dd\eta$。 -/
theorem prop_reproduce {vp vm : ℝ} (hv : vp < vm) (φp φm : ℝ) {ξ t : ℝ} (ht : 0 < t) :
    Phi vp vm φp φm ξ = ∫ η, modKernel vp vm ξ t η * Phi vp vm φp φm η := by
  -- 平方完成: $\Gamma(\xi - \eta, t)\,e^{\mp d(\xi - \eta)} = e^{d^2 t}\,\Gamma(\xi \pm 2dt - \eta, t)$
  have e1 : ∀ η, heatKernel (ξ - η) t * exp (-(d vp vm) * (ξ - η))
      = exp (d vp vm ^ 2 * t) * heatKernel (ξ + 2 * d vp vm * t - η) t := by
    intro η
    have h : -((ξ - η) ^ 2) / (4 * t) + -(d vp vm) * (ξ - η)
        = d vp vm ^ 2 * t + -((ξ + 2 * d vp vm * t - η) ^ 2) / (4 * t) := by
      field_simp
      ring
    simp only [heatKernel]
    rw [mul_assoc, ← exp_add, h, exp_add]
    ring
  have e2 : ∀ η, heatKernel (ξ - η) t * exp (d vp vm * (ξ - η))
      = exp (d vp vm ^ 2 * t) * heatKernel (ξ - 2 * d vp vm * t - η) t := by
    intro η
    have h : -((ξ - η) ^ 2) / (4 * t) + d vp vm * (ξ - η)
        = d vp vm ^ 2 * t + -((ξ - 2 * d vp vm * t - η) ^ 2) / (4 * t) := by
      field_simp
      ring
    simp only [heatKernel]
    rw [mul_assoc, ← exp_add, h, exp_add]
    ring
  -- 系 8.2 と補題 8.6 で被積分関数を書き換える
  have hw : ∀ η, modKernel vp vm ξ t η * Phi vp vm φp φm η
      = exp (-(d vp vm ^ 2) * t) * exp (d vp vm ^ 2 * t)
        * (PhiPlus vp vm φp ξ * heatKernel (ξ + 2 * d vp vm * t - η) t
          + PhiMinus vp vm φm ξ * heatKernel (ξ - 2 * d vp vm * t - η) t) := by
    intro η
    rw [(cor_kernel hv ht).1, mul_assoc, lem_weight hv]
    linear_combination (exp (-(d vp vm ^ 2) * t) * PhiPlus vp vm φp ξ) * e1 η
      + (exp (-(d vp vm ^ 2) * t) * PhiMinus vp vm φm ξ) * e2 η
  have hA : exp (-(d vp vm ^ 2) * t) * exp (d vp vm ^ 2 * t) = 1 := by
    rw [← exp_add, neg_mul, neg_add_cancel, exp_zero]
  -- $\int\Gamma = 1$(命題 2.1)と命題 8.5 (iii) $\Phi = \Phi_+ + \Phi_-$
  have hI : ∀ c, ∫ η, heatKernel (c - η) t = 1 := fun c ↦ by
    rw [integral_sub_left_eq_self (fun x ↦ heatKernel x t) volume c]
    exact (prop_heat_basic 0).2.2 t ht
  have hInt : ∀ c, Integrable (fun η ↦ heatKernel (c - η) t) :=
    fun c ↦ (integrable_heatKernel ht).comp_sub_left c
  simp_rw [hw, hA, one_mul]
  rw [integral_add ((hInt _).const_mul _) ((hInt _).const_mul _), integral_const_mul,
    integral_const_mul, hI, hI, (prop_Phi hv φp φm).2.2.2 ξ]
  ring

/-- 系 `cor:decomp`（変形核の分解）.
$\tilde\Gamma(\xi, t; \eta) = \frac{e^{d\xi}}{2\cosh(d\xi)}\,\Gamma(\xi + 2dt, t; \eta) +
\frac{e^{-d\xi}}{2\cosh(d\xi)}\,\Gamma(\xi - 2dt, t; \eta)$、
とくに $\int_{-\infty}^{\infty}\tilde\Gamma(\xi, t; \eta)\,\dd\eta = 1$。 -/
theorem cor_decomp {vp vm : ℝ} (hv : vp < vm) {ξ t : ℝ} (ht : 0 < t) :
    (∀ η, modKernel vp vm ξ t η
      = exp (d vp vm * ξ) / (2 * cosh (d vp vm * ξ))
          * heatKernel (ξ + 2 * d vp vm * t - η) t
        + exp (-(d vp vm * ξ)) / (2 * cosh (d vp vm * ξ))
          * heatKernel (ξ - 2 * d vp vm * t - η) t) ∧
    ∫ η, modKernel vp vm ξ t η = 1 := by
  have hc : cosh (d vp vm * ξ) ≠ 0 := (cosh_pos _).ne'
  have hs : sqrt (4 * π * t) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  have ht0 : t ≠ 0 := ht.ne'
  have hdecomp : ∀ η, modKernel vp vm ξ t η
      = exp (d vp vm * ξ) / (2 * cosh (d vp vm * ξ))
          * heatKernel (ξ + 2 * d vp vm * t - η) t
        + exp (-(d vp vm * ξ)) / (2 * cosh (d vp vm * ξ))
          * heatKernel (ξ - 2 * d vp vm * t - η) t := by
    intro η
    -- 平方完成: $e^{\pm d\xi}\,e^{-(\xi \pm 2dt - \eta)^2/(4t)}
    -- = e^{-d^2 t}\,e^{-(\xi - \eta)^2/(4t)}\,e^{\pm d\eta}$
    have e1 : exp (d vp vm * ξ) * exp (-((ξ + 2 * d vp vm * t - η) ^ 2) / (4 * t))
        = exp (-(d vp vm ^ 2) * t) * exp (-((ξ - η) ^ 2) / (4 * t)) * exp (d vp vm * η) := by
      rw [← exp_add, ← exp_add, ← exp_add]
      congr 1
      field_simp
      ring
    have e2 : exp (-(d vp vm * ξ)) * exp (-((ξ - 2 * d vp vm * t - η) ^ 2) / (4 * t))
        = exp (-(d vp vm ^ 2) * t) * exp (-((ξ - η) ^ 2) / (4 * t)) * exp (-(d vp vm * η)) := by
      rw [← exp_add, ← exp_add, ← exp_add]
      congr 1
      field_simp
      ring
    -- 系 8.2 の $\tilde\Gamma = e^{-d^2 t}\,\Gamma\,\cosh(d\eta)/\cosh(d\xi)$ と
    -- $\cosh(d\eta) = \frac{e^{d\eta} + e^{-d\eta}}{2}$
    rw [(cor_kernel hv ht).2.1, cosh_eq (d vp vm * η)]
    simp only [heatKernel]
    linear_combination (-(1 / (2 * cosh (d vp vm * ξ) * sqrt (4 * π * t)))) * e1
      + (-(1 / (2 * cosh (d vp vm * ξ) * sqrt (4 * π * t)))) * e2
  refine ⟨hdecomp, ?_⟩
  -- 各項の積分は $\int\Gamma = 1$(命題 2.1)、係数の和は $\frac{e^{d\xi} + e^{-d\xi}}{2\cosh(d\xi)} = 1$
  have hI : ∀ c, ∫ η, heatKernel (c - η) t = 1 := fun c ↦ by
    rw [integral_sub_left_eq_self (fun x ↦ heatKernel x t) volume c]
    exact (prop_heat_basic 0).2.2 t ht
  have hInt : ∀ c, Integrable (fun η ↦ heatKernel (c - η) t) :=
    fun c ↦ (integrable_heatKernel ht).comp_sub_left c
  simp_rw [hdecomp]
  rw [integral_add ((hInt _).const_mul _) ((hInt _).const_mul _), integral_const_mul,
    integral_const_mul, hI, hI, cosh_eq]
  field_simp

end Nishihara
