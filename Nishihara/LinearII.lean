module

public import Nishihara.AsymptoticI
public import Nishihara.HopfCole

/-!
# 第 12 章 線形方程式 (II) の明示解と漸近評価

卒論 §9 の定理 `thm:explicit2`（Theorem 4 前半）、命題 `prop:Psi`、補題 `lem:diff2`,
`lem:moment`, `lem:center2`, `lem:tail2`、定理 `thm:asymp2`（Theorem 4 後半）、
命題 `prop:expdecay2`、系 `cor:cor5`（Corollary 5）。

すべて証明済み。
-/

@[expose] public section

open Set Filter Topology Function Real MeasureTheory Asymptotics

namespace Nishihara

/-- (9.2) の右辺
$\int_{-\infty}^{\infty}\left(\frac{U(\xi)}{2} - \frac{\xi - \eta}{2t}\right)
\tilde\Gamma(\xi, t; \eta)
\int_{-\infty}^{\eta}\psi_0(\zeta)\,\dd\zeta\,\dd\eta$。 -/
noncomputable def solII (vp vm : ℝ) (ψ0 : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  ∫ η, (coefU vp vm ξ / 2 - (ξ - η) / (2 * t)) * modKernel vp vm ξ t η
    * ∫ ζ in Iic η, ψ0 ζ

/-- $\Psi(\xi) = -\frac{U'(\xi)}{v_- - v_+}\int_{-\infty}^{\infty}\psi_0(\zeta)\,\dd\zeta$。 -/
noncomputable def Psi (vp vm : ℝ) (ψ0 : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  -deriv (coefU vp vm) ξ / (vm - vp) * ∫ ζ, ψ0 ζ

/-- $U'$ は可積分（$\operatorname{sech}^2 \le \operatorname{sech} \le \frac{4}{1 + (d\xi)^2}$）。 -/
theorem integrable_deriv_coefU {vp vm : ℝ} (hv : vp < vm) : Integrable (deriv (coefU vp vm)) := by
  have hdpos : 0 < d vp vm := by simp only [d]; linarith
  have hfun : deriv (coefU vp vm) = fun ξ ↦ -2 * d vp vm ^ 2 * (1 / cosh (d vp vm * ξ)) ^ 2 :=
    funext fun ξ ↦ ((lem_sech hv).1 ξ).1
  rw [hfun]
  have hbound : Integrable (fun ξ ↦ 2 * d vp vm ^ 2 * 4 * (1 + (d vp vm * ξ) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_mul_left' hdpos.ne').const_mul _
  refine hbound.mono'
    (Continuous.aestronglyMeasurable (by fun_prop (disch := exact fun x ↦ (cosh_pos _).ne')))
    (Eventually.of_forall fun ξ ↦ ?_)
  have h1 : 1 / cosh (d vp vm * ξ) ≤ 1 := (div_le_one (cosh_pos _)).mpr (one_le_cosh _)
  have h0 : 0 ≤ 1 / cosh (d vp vm * ξ) := (one_div_pos.mpr (cosh_pos _)).le
  have h2 := inv_cosh_le (d vp vm * ξ)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg (sq_nonneg (d vp vm)),
    abs_of_nonneg (sq_nonneg (1 / cosh (d vp vm * ξ)))]
  calc 2 * d vp vm ^ 2 * (1 / cosh (d vp vm * ξ)) ^ 2
      ≤ 2 * d vp vm ^ 2 * (1 / cosh (d vp vm * ξ)) := by
        gcongr
        exact pow_le_of_le_one h0 h1 two_ne_zero
    _ ≤ 2 * d vp vm ^ 2 * (4 / (1 + (d vp vm * ξ) ^ 2)) := by gcongr
    _ = 2 * d vp vm ^ 2 * 4 * (1 + (d vp vm * ξ) ^ 2)⁻¹ := by ring

/-- 命題 `prop:Psi`. $\phi_- = 0$, $\phi_+ = \int_{-\infty}^{\infty}\psi_0$ に対する $\Phi$ について
(i) $\Phi' = \Psi$; (ii) $\int_{-\infty}^{\eta}\Psi = \Phi(\eta)$;
(iii) $\int_{-\infty}^{\infty}\Psi = \int_{-\infty}^{\infty}\psi_0$,
$\int_{-\infty}^{\infty}|\Psi| = \left|\int_{-\infty}^{\infty}\psi_0\right|$。 -/
theorem prop_Psi {vp vm : ℝ} (hv : vp < vm) {ψ0 : ℝ → ℝ} (_hint : Integrable ψ0) :
    (∀ ξ, deriv (Phi vp vm (∫ ζ, ψ0 ζ) 0) ξ = Psi vp vm ψ0 ξ) ∧
    (∀ η, ∫ ζ in Iic η, Psi vp vm ψ0 ζ = Phi vp vm (∫ ζ, ψ0 ζ) 0 η) ∧
    ∫ ζ, Psi vp vm ψ0 ζ = ∫ ζ, ψ0 ζ ∧
    ∫ ζ, |Psi vp vm ψ0 ζ| = |∫ ζ, ψ0 ζ| := by
  set I := ∫ ζ, ψ0 ζ with hI
  have ha : 0 < vm - vp := by linarith
  have hU' : ∀ ξ, HasDerivAt (coefU vp vm) (deriv (coefU vp vm) ξ) ξ :=
    fun ξ ↦ (hasDerivAt_coefU vp vm ξ).differentiableAt.hasDerivAt
  have hUint : Integrable (deriv (coefU vp vm)) := integrable_deriv_coefU hv
  -- $U(\pm\infty) = \mp\frac{v_- - v_+}{2}$
  have hpos : 0 < (vm - vp) / 4 := by linarith
  have htop : Tendsto (coefU vp vm) atTop (𝓝 (-(vm - vp) / 2 * 1)) :=
    (tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop hpos)).const_mul _
  have hbot : Tendsto (coefU vp vm) atBot (𝓝 (-(vm - vp) / 2 * (-1))) :=
    (tendsto_tanh_atBot.comp (tendsto_id.const_mul_atBot hpos)).const_mul _
  have hPsi : Psi vp vm ψ0 = fun ζ ↦ -I / (vm - vp) * deriv (coefU vp vm) ζ :=
    funext fun ζ ↦ by simp only [Psi]; ring
  have hPsiAbs :
      (fun ζ ↦ |Psi vp vm ψ0 ζ|) = fun ζ ↦ -(|I| / (vm - vp)) * deriv (coefU vp vm) ζ := by
    funext ζ
    simp only [Psi]
    rw [abs_mul, abs_div, abs_neg, abs_of_neg ((lem_sech hv).1 ζ).2, abs_of_pos ha]
    ring
  -- $\int_{-\infty}^{\infty} U' = U(+\infty) - U(-\infty) = -(v_- - v_+)$
  have hU1 : ∫ ζ, deriv (coefU vp vm) ζ = -(vm - vp) := by
    rw [integral_of_hasDerivAt_of_tendsto hU' hUint hbot htop]
    ring
  refine ⟨fun ξ ↦ ?_, fun η ↦ ?_, ?_, ?_⟩
  · -- (i) $\Phi' = -\frac{\phi_+}{v_- - v_+}U' = \Psi$
    have h : HasDerivAt (Phi vp vm I 0) _ ξ := ((hU' ξ).const_mul ((I - 0) / (vm - vp))).const_sub _
    rw [h.deriv, hPsi]
    ring
  · -- (ii) $\int_{-\infty}^{\eta}\Psi$
    -- $= -\frac{\phi_+}{v_- - v_+}\bigl(U(\eta) - U(-\infty)\bigr) = \Phi(\eta)$
    rw [hPsi, integral_const_mul,
      integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ ↦ hU' x) hUint.integrableOn hbot]
    simp only [Phi]
    field_simp
    ring
  · rw [hPsi, integral_const_mul, hU1]
    field_simp
  · rw [hPsiAbs, integral_const_mul, hU1]
    field_simp

/-- 補題 `lem:moment`.
$\int_{-\infty}^{\infty}\frac{|x - \eta|}{2t}\,\Gamma(x, t; \eta)\,\dd\eta =
\frac{1}{\sqrt{\pi t}}$。 -/
theorem lem_moment {x t : ℝ} (ht : 0 < t) :
    ∫ η, |x - η| / (2 * t) * heatKernel (x - η) t = 1 / sqrt (π * t) := by
  have hb : 0 < 1 / (4 * t) := by positivity
  set b := 1 / (4 * t) with hb_def
  -- $\int_0^\infty y\,e^{-by^2}\,\dd y = \frac{1}{2b}$（原始関数 $-\frac{1}{2b}e^{-by^2}$）
  have hG : ∫ y in Ioi (0 : ℝ), y * exp (-b * y ^ 2) = 1 / (2 * b) := by
    have hderiv : ∀ y ∈ Ici (0 : ℝ), HasDerivAt (fun y ↦ -(1 / (2 * b)) * exp (-b * y ^ 2))
        (y * exp (-b * y ^ 2)) y := by
      intro y _
      have h := (((hasDerivAt_pow 2 y).const_mul (-b)).exp).const_mul (-(1 / (2 * b)))
      refine h.congr_deriv ?_
      norm_num
      field_simp
    have hint : IntegrableOn (fun y ↦ y * exp (-b * y ^ 2)) (Ioi 0) :=
      (integrable_mul_exp_neg_mul_sq hb).integrableOn
    have hlim : Tendsto (fun y ↦ -(1 / (2 * b)) * exp (-b * y ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ ↦ -b * y ^ 2) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hb)).congr
          fun y ↦ by simp only [comp_apply]; ring
      simpa using (tendsto_exp_atBot.comp h1).const_mul (-(1 / (2 * b)))
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
    simp
  -- $z = x - \eta$ と置き、偶関数なので $2\int_0^\infty$
  rw [integral_sub_left_eq_self (fun z ↦ |z| / (2 * t) * heatKernel z t) volume x]
  have hf : (fun z ↦ |z| / (2 * t) * heatKernel z t)
      = fun z ↦ (fun y ↦ y / (2 * t) * heatKernel y t) |z| := by
    funext z
    simp only [heatKernel, sq_abs]
  have hf2 : (fun y ↦ y / (2 * t) * heatKernel y t)
      = fun y ↦ 1 / (2 * t * sqrt (4 * π * t)) * (y * exp (-b * y ^ 2)) := by
    funext y
    simp only [heatKernel]
    rw [show -(y ^ 2) / (4 * t) = -b * y ^ 2 by rw [hb_def]; ring]
    ring
  rw [hf, integral_comp_abs (f := fun y ↦ y / (2 * t) * heatKernel y t), hf2, integral_const_mul,
    hG, hb_def,
    show 4 * π * t = 2 ^ 2 * (π * t) by ring, sqrt_mul (by positivity), sqrt_sq (by norm_num)]
  have := sqrt_pos.mpr (show 0 < π * t by positivity)
  field_simp
  ring

/-- $\Psi$ は可積分。 -/
theorem integrable_Psi {vp vm : ℝ} (hv : vp < vm) (ψ0 : ℝ → ℝ) : Integrable (Psi vp vm ψ0) := by
  have h := ((integrable_deriv_coefU hv).neg.div_const (vm - vp)).mul_const (∫ ζ, ψ0 ζ)
  refine h.congr (Eventually.of_forall fun ξ ↦ ?_)
  simp only [Psi, Pi.neg_apply]

/-- $|U(\xi)/2| \le d$。 -/
theorem abs_coefU_half_le {vp vm : ℝ} (hv : vp < vm) (ξ : ℝ) : |coefU vp vm ξ / 2| ≤ d vp vm := by
  have hd : 0 < d vp vm := by simp only [d]; linarith
  have h := (abs_tanh_lt_one ((vm - vp) / 4 * ξ)).le
  have e : coefU vp vm ξ / 2 = -(d vp vm * tanh ((vm - vp) / 4 * ξ)) := by
    simp only [coefU, d]; ring
  rw [e, abs_neg, abs_mul, abs_of_pos hd]
  nlinarith

/-- $\Gamma(x, t; \cdot)$ は連続。 -/
theorem continuous_heatKernel_sub (x t : ℝ) : Continuous (fun η ↦ heatKernel (x - η) t) := by
  unfold heatKernel; fun_prop

/-- $\int\Gamma(x, t; \eta)\,\dd\eta = 1$。 -/
theorem integral_heatKernel_sub (x : ℝ) {t : ℝ} (ht : 0 < t) : ∫ η, heatKernel (x - η) t = 1 := by
  rw [integral_sub_left_eq_self (fun y ↦ heatKernel y t) volume x]
  exact (prop_heat_basic 0).2.2 t ht

/-- $\frac{|x - \eta|}{2t}\Gamma(x, t; \eta)$ は $\eta$ について可積分。 -/
theorem integrable_moment (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun η ↦ |x - η| / (2 * t) * heatKernel (x - η) t) := by
  have hb : 0 < 1 / (4 * t) := by positivity
  have h : Integrable (fun y : ℝ ↦
      1 / (2 * t * sqrt (4 * π * t)) * |y * exp (-(1 / (4 * t)) * y ^ 2)|) :=
    (integrable_mul_exp_neg_mul_sq hb).abs.const_mul _
  refine (h.comp_sub_left x).congr (Eventually.of_forall fun η ↦ ?_)
  simp only [heatKernel, abs_mul, abs_of_pos (exp_pos _)]
  rw [show -(1 / (4 * t)) * (x - η) ^ 2 = -((x - η) ^ 2) / (4 * t) by ring]
  ring

/-- $|k|$ が可積分、$F$ が有界なら
$\left|\int_A kF\right| \le \sup_A|F|\cdot\int_{-\infty}^{\infty}|k|$。 -/
theorem abs_setIntegral_le_sup {k F : ℝ → ℝ} {A : Set ℝ} (hA : MeasurableSet A)
    (hk : Integrable (fun η ↦ |k η|)) (hF : ∃ M, ∀ η, |F η| ≤ M) :
    |∫ η in A, k η * F η| ≤ sSup ((fun η ↦ |F η|) '' A) * ∫ η, |k η| := by
  obtain ⟨M, hM⟩ := hF
  set S := sSup ((fun η ↦ |F η|) '' A)
  have hS : ∀ η ∈ A, |F η| ≤ S := fun η hη ↦
    le_csSup ⟨M, by rintro _ ⟨y, -, rfl⟩; exact hM y⟩ ⟨η, hη, rfl⟩
  have hS0 : 0 ≤ S := Real.sSup_nonneg (by rintro _ ⟨y, -, rfl⟩; exact abs_nonneg _)
  calc |∫ η in A, k η * F η| ≤ ∫ η in A, S * |k η| := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hk.const_mul _).integrableOn ?_
        filter_upwards [ae_restrict_mem hA] with η hη
        rw [Real.norm_eq_abs, abs_mul, mul_comm S]
        exact mul_le_mul_of_nonneg_left (hS η hη) (abs_nonneg _)
    _ ≤ ∫ η, S * |k η| := setIntegral_le_integral (hk.const_mul _)
        (Eventually.of_forall fun η ↦ mul_nonneg hS0 (abs_nonneg _))
    _ = S * ∫ η, |k η| := integral_const_mul _ _

/-- $\left(c + \frac{|x - \eta|}{2t}\right)\Gamma(x, t; \eta)$ は可積分で、積分は
$c + \frac{1}{\sqrt{\pi t}}$（命題 2.1 と補題 9.4）。 -/
theorem integral_affine_moment (c x : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun η ↦ (c + |x - η| / (2 * t)) * heatKernel (x - η) t) ∧
    ∫ η, (c + |x - η| / (2 * t)) * heatKernel (x - η) t = c + 1 / sqrt (π * t) := by
  have h0 := ((integrable_heatKernel ht).comp_sub_left x).const_mul c
  have e : (fun η ↦ (c + |x - η| / (2 * t)) * heatKernel (x - η) t)
      = fun η ↦ c * heatKernel (x - η) t + |x - η| / (2 * t) * heatKernel (x - η) t :=
    funext fun η ↦ by ring
  rw [e]
  refine ⟨h0.add (integrable_moment x ht), ?_⟩
  rw [integral_add h0 (integrable_moment x ht), integral_const_mul, integral_heatKernel_sub x ht,
    lem_moment ht, mul_one]

/-- $\tilde\Gamma(\xi, t; \eta)\,\Phi(\eta) = \Phi_+(\xi)\,\Gamma(\xi + 2dt, t; \eta) +
\Phi_-(\xi)\,\Gamma(\xi - 2dt, t; \eta)$
（系 8.2・補題 8.6 と平方完成）。 -/
theorem modKernel_mul_Phi {vp vm : ℝ} (hv : vp < vm) (φp φm : ℝ) {ξ t : ℝ} (ht : 0 < t) (η : ℝ) :
    modKernel vp vm ξ t η * Phi vp vm φp φm η
      = PhiPlus vp vm φp ξ * heatKernel (ξ + 2 * d vp vm * t - η) t
        + PhiMinus vp vm φm ξ * heatKernel (ξ - 2 * d vp vm * t - η) t := by
  have e1 := heatKernel_mul_exp (ξ - η) (-(d vp vm)) ht
  have e2 := heatKernel_mul_exp (ξ - η) (d vp vm) ht
  rw [show ξ - η - 2 * -d vp vm * t = ξ + 2 * d vp vm * t - η by ring, neg_sq] at e1
  rw [show ξ - η - 2 * d vp vm * t = ξ - 2 * d vp vm * t - η by ring] at e2
  have hA : exp (-(d vp vm ^ 2) * t) * exp (d vp vm ^ 2 * t) = 1 := by
    rw [← exp_add, neg_mul, neg_add_cancel, exp_zero]
  rw [(cor_kernel hv ht).1, mul_assoc, lem_weight hv]
  linear_combination (exp (-(d vp vm ^ 2) * t) * PhiPlus vp vm φp ξ) * e1
    + (exp (-(d vp vm ^ 2) * t) * PhiMinus vp vm φm ξ) * e2
    + (PhiPlus vp vm φp ξ * heatKernel (ξ + 2 * d vp vm * t - η) t
        + PhiMinus vp vm φm ξ * heatKernel (ξ - 2 * d vp vm * t - η) t) * hA

/-- $\left(\alpha - \frac{x - \eta}{2t}\right)\Gamma(x, t; \eta)$ は可積分で、積分は $\alpha$
（$\frac{x - \eta}{2t}\Gamma$ は奇関数）。 -/
theorem integral_shift_moment (α x : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun η ↦ (α - (x - η) / (2 * t)) * heatKernel (x - η) t) ∧
    ∫ η, (α - (x - η) / (2 * t)) * heatKernel (x - η) t = α := by
  have hb : 0 < 1 / (4 * t) := by positivity
  set m := fun y : ℝ ↦ y / (2 * t) * heatKernel y t
  have hm : Integrable m := by
    refine ((integrable_mul_exp_neg_mul_sq hb).const_mul (1 / (2 * t * sqrt (4 * π * t)))).congr
      (Eventually.of_forall fun y ↦ ?_)
    simp only [m, heatKernel]
    rw [show -(1 / (4 * t)) * y ^ 2 = -(y ^ 2) / (4 * t) by ring]
    ring
  have hm0 : ∫ y, m y = 0 := by
    have h := integral_neg_eq_self m volume
    have e : (fun y ↦ m (-y)) = fun y ↦ -m y := funext fun y ↦ by
      simp only [m, heatKernel, neg_sq]; ring
    rw [e, integral_neg] at h
    linarith
  have hΓ := ((integrable_heatKernel ht).comp_sub_left x).const_mul α
  have hm' := hm.comp_sub_left x
  have e : (fun η ↦ (α - (x - η) / (2 * t)) * heatKernel (x - η) t)
      = fun η ↦ α * heatKernel (x - η) t - m (x - η) := funext fun η ↦ by simp only [m]; ring
  rw [e]
  refine ⟨hΓ.sub hm', ?_⟩
  rw [integral_sub hΓ hm', integral_const_mul, integral_heatKernel_sub x ht,
    integral_sub_left_eq_self m volume x, hm0]
  ring

/-- $\eta \mapsto \int_{-\infty}^{\eta} f$ は連続。 -/
theorem continuous_primitive_Iic {f : ℝ → ℝ} (hf : Integrable f) :
    Continuous (fun η ↦ ∫ ζ in Iic η, f ζ) := by
  have e : (fun η ↦ ∫ ζ in Iic η, f ζ) = fun η ↦ (∫ ζ in Iic 0, f ζ) + ∫ ζ in (0 : ℝ)..η, f ζ :=
    funext fun η ↦ by
      rw [← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]; ring
  rw [e]
  exact continuous_const.add (intervalIntegral.continuous_primitive
    (fun a b ↦ hf.intervalIntegrable) 0)

/-- $k(\eta) = \left(\frac{U(\xi)}{2} - \frac{\xi - \eta}{2t}\right)\tilde\Gamma(\xi, t; \eta)$
は可積分。 -/
theorem integrable_kernel2 {vp vm : ℝ} (hv : vp < vm) {ξ t : ℝ} (ht : 0 < t) :
    Integrable (fun η ↦ (coefU vp vm ξ / 2 - (ξ - η) / (2 * t)) * modKernel vp vm ξ t η) := by
  set D := d vp vm
  set c := coefU vp vm ξ / 2
  set a := exp (D * ξ) / (2 * cosh (D * ξ))
  set b := exp (-(D * ξ)) / (2 * cosh (D * ξ))
  have h := ((integral_shift_moment (c + D) (ξ + 2 * D * t) ht).1.const_mul a).add
    ((integral_shift_moment (c - D) (ξ - 2 * D * t) ht).1.const_mul b)
  refine h.congr (Eventually.of_forall fun η ↦ ?_)
  simp only [Pi.add_apply, a, b, D]
  rw [(cor_decomp hv ht).1 η]
  field_simp
  ring

/-- (★) $\int_{-\infty}^{\infty}k(\eta)\,\Phi(\eta)\,\dd\eta
= \Phi_+(\xi)\left(\frac{U(\xi)}{2} + d\right) + \Phi_-(\xi)\left(\frac{U(\xi)}{2} - d\right)$。 -/
theorem integral_kernel2_Phi {vp vm : ℝ} (hv : vp < vm) (φp φm : ℝ) {ξ t : ℝ} (ht : 0 < t) :
    ∫ η, (coefU vp vm ξ / 2 - (ξ - η) / (2 * t)) * modKernel vp vm ξ t η * Phi vp vm φp φm η
      = PhiPlus vp vm φp ξ * (coefU vp vm ξ / 2 + d vp vm)
        + PhiMinus vp vm φm ξ * (coefU vp vm ξ / 2 - d vp vm) := by
  set D := d vp vm
  set c := coefU vp vm ξ / 2
  obtain ⟨h1, i1⟩ := integral_shift_moment (c + D) (ξ + 2 * D * t) ht
  obtain ⟨h2, i2⟩ := integral_shift_moment (c - D) (ξ - 2 * D * t) ht
  have e : (fun η ↦ (c - (ξ - η) / (2 * t)) * modKernel vp vm ξ t η * Phi vp vm φp φm η)
      = fun η ↦ PhiPlus vp vm φp ξ * ((c + D - (ξ + 2 * D * t - η) / (2 * t))
            * heatKernel (ξ + 2 * D * t - η) t)
          + PhiMinus vp vm φm ξ * ((c - D - (ξ - 2 * D * t - η) / (2 * t))
            * heatKernel (ξ - 2 * D * t - η) t) := funext fun η ↦ by
    rw [mul_assoc, modKernel_mul_Phi hv φp φm ht η]
    field_simp
    ring
  rw [e, integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul,
    i1, i2]

/-- 補題 `lem:diff2`. (†)
$\psi(\xi, t) - \Psi(\xi) = \int_{-\infty}^{\infty}
\left(\frac{U(\xi)}{2} - \frac{\xi - \eta}{2t}\right)
\tilde\Gamma(\xi, t; \eta)
\int_{-\infty}^{\eta}\bigl(\psi_0(\zeta) - \Psi(\zeta)\bigr)\,\dd\zeta\,\dd\eta$。 -/
theorem lem_diff2 {vp vm : ℝ} (hv : vp < vm) {ψ0 : ℝ → ℝ} (hint : Integrable ψ0)
    {ξ t : ℝ} (ht : 0 < t) :
    solII vp vm ψ0 ξ t - Psi vp vm ψ0 ξ
      = ∫ η, (coefU vp vm ξ / 2 - (ξ - η) / (2 * t)) * modKernel vp vm ξ t η
          * ∫ ζ in Iic η, (ψ0 ζ - Psi vp vm ψ0 ζ) := by
  set I := ∫ ζ, ψ0 ζ
  set k := fun η ↦ (coefU vp vm ξ / 2 - (ξ - η) / (2 * t)) * modKernel vp vm ξ t η
  have hk := integrable_kernel2 hv (ξ := ξ) ht
  have hPsi := integrable_Psi hv ψ0
  have hP := prop_Psi hv hint
  -- (★) と命題 9.2 (ii) から $\Psi(\xi) = \int k(\eta)\int_{-\infty}^{\eta}\Psi\,\dd\eta$
  have hstar : Psi vp vm ψ0 ξ = ∫ η, k η * ∫ ζ in Iic η, Psi vp vm ψ0 ζ := by
    simp only [k, hP.2.1]
    rw [integral_kernel2_Phi hv I 0 ht]
    have hd : d vp vm = (vm - vp) / 4 := rfl
    have hvm : vm - vp ≠ 0 := sub_ne_zero.mpr hv.ne'
    simp only [Psi, PhiPlus, PhiMinus, coefU, (hasDerivAt_coefU vp vm ξ).deriv, hd]
    field_simp
    ring
  -- 内側の積分は有界連続
  have hF1c := continuous_primitive_Iic hint
  have hF2c := continuous_primitive_Iic hPsi
  have hF1b : ∀ η, ‖∫ ζ in Iic η, ψ0 ζ‖ ≤ ∫ ζ, ‖ψ0 ζ‖ := fun η ↦
    (norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral hint.norm (Eventually.of_forall fun ζ ↦ norm_nonneg _))
  have hF2b : ∀ η, ‖∫ ζ in Iic η, Psi vp vm ψ0 ζ‖ ≤ ∫ ζ, ‖Psi vp vm ψ0 ζ‖ := fun η ↦
    (norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral hPsi.norm (Eventually.of_forall fun ζ ↦ norm_nonneg _))
  have hi1 : Integrable (fun η ↦ k η * ∫ ζ in Iic η, ψ0 ζ) :=
    hk.mul_bdd hF1c.aestronglyMeasurable (Eventually.of_forall hF1b)
  have hi2 : Integrable (fun η ↦ k η * ∫ ζ in Iic η, Psi vp vm ψ0 ζ) :=
    hk.mul_bdd hF2c.aestronglyMeasurable (Eventually.of_forall hF2b)
  have e : (fun η ↦ k η * ∫ ζ in Iic η, (ψ0 ζ - Psi vp vm ψ0 ζ))
      = fun η ↦ k η * (∫ ζ in Iic η, ψ0 ζ) - k η * ∫ ζ in Iic η, Psi vp vm ψ0 ζ :=
    funext fun η ↦ by rw [integral_sub hint.integrableOn hPsi.integrableOn, mul_sub]
  change _ = ∫ η, k η * ∫ ζ in Iic η, (ψ0 ζ - Psi vp vm ψ0 ζ)
  rw [e, integral_sub hi1 hi2, ← hstar]
  rfl

/-- 補題 `lem:center2`. $0 < \beta < 1$ のとき、中央部 $|\eta| < d\beta t$ の積分は
$\sup_{|\eta| < d\beta t}\left|\int_{-\infty}^{\eta}(\psi_0 - \Psi)\right|\cdot e^{-d^2(1-\beta)t}
\left(d + \frac{1}{\sqrt{\pi t}}\right)$ で抑えられる。 -/
theorem lem_center2 {vp vm β : ℝ} (hv : vp < vm) {ψ0 : ℝ → ℝ} (hint : Integrable ψ0)
    (hβ0 : 0 < β) (hβ1 : β < 1) {ξ t : ℝ} (ht : 0 < t) :
    |∫ η in {η | |η| < d vp vm * β * t},
        (coefU vp vm ξ / 2 - (ξ - η) / (2 * t)) * modKernel vp vm ξ t η
          * ∫ ζ in Iic η, (ψ0 ζ - Psi vp vm ψ0 ζ)|
      ≤ sSup ((fun η ↦ |∫ ζ in Iic η, (ψ0 ζ - Psi vp vm ψ0 ζ)|)
            '' {η | |η| < d vp vm * β * t})
        * exp (-(d vp vm ^ 2) * (1 - β) * t) * (d vp vm + 1 / sqrt (π * t)) := by
  set D := d vp vm
  have hD0 : 0 < D := by simp only [D, d]; linarith
  set E := exp (-(D ^ 2) * (1 - β) * t)
  set A := {η : ℝ | |η| < D * β * t}
  set F := fun η ↦ ∫ ζ in Iic η, (ψ0 ζ - Psi vp vm ψ0 ζ)
  have hA : MeasurableSet A := (isOpen_lt continuous_abs continuous_const).measurableSet
  -- $F$ は有界
  have hgi : Integrable (fun ζ ↦ ψ0 ζ - Psi vp vm ψ0 ζ) := hint.sub (integrable_Psi hv ψ0)
  have hFb : ∀ η, |F η| ≤ ∫ ζ, |ψ0 ζ - Psi vp vm ψ0 ζ| := fun η ↦ by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral hgi.norm (Eventually.of_forall fun ζ ↦ norm_nonneg _))
  set S := sSup ((fun η ↦ |F η|) '' A)
  have hS : ∀ η ∈ A, |F η| ≤ S := fun η hη ↦
    le_csSup ⟨_, by rintro _ ⟨y, -, rfl⟩; exact hFb y⟩ ⟨η, hη, rfl⟩
  have hS0 : 0 ≤ S := Real.sSup_nonneg (by rintro _ ⟨y, -, rfl⟩; exact abs_nonneg _)
  have hE : 0 ≤ E := (exp_pos _).le
  -- 補題 8.11: $|\eta| < d\beta t$ で $\tilde\Gamma \le e^{-d^2(1-\beta)t}\Gamma$
  have hc := (lem_center (φp := 0) (φm := 0) (φ0 := fun _ ↦ 0) hv measurable_const
    ⟨0, fun _ ↦ by simp⟩ hβ0 hβ1 ht).1 ξ
  obtain ⟨hmi, hmI⟩ := integral_affine_moment D ξ ht
  have hU := abs_coefU_half_le hv ξ
  calc |∫ η in A, (coefU vp vm ξ / 2 - (ξ - η) / (2 * t)) * modKernel vp vm ξ t η * F η|
      ≤ ∫ η in A, S * E * ((D + |ξ - η| / (2 * t)) * heatKernel (ξ - η) t) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hmi.const_mul _).integrableOn ?_
        filter_upwards [ae_restrict_mem hA] with η hη
        have hK := hc η hη
        have hK0 := (cor_kernel hv (ξ := ξ) (η := η) ht).2.2
        have hΓ := ((prop_heat_basic 0).2.1 (ξ - η) t ht).le
        have h1 : |coefU vp vm ξ / 2 - (ξ - η) / (2 * t)| ≤ D + |ξ - η| / (2 * t) := by
          refine (abs_sub _ _).trans ?_
          rw [abs_div (ξ - η), abs_of_pos (by positivity : (0:ℝ) < 2 * t)]
          linarith
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hK0]
        calc |coefU vp vm ξ / 2 - (ξ - η) / (2 * t)| * modKernel vp vm ξ t η * |F η|
            ≤ (D + |ξ - η| / (2 * t)) * (E * heatKernel (ξ - η) t) * S :=
              mul_le_mul (mul_le_mul h1 hK hK0.le (by positivity)) (hS η hη) (abs_nonneg _)
                (mul_nonneg (by positivity) (mul_nonneg hE hΓ))
          _ = S * E * ((D + |ξ - η| / (2 * t)) * heatKernel (ξ - η) t) := by ring
    _ ≤ ∫ η, S * E * ((D + |ξ - η| / (2 * t)) * heatKernel (ξ - η) t) :=
        setIntegral_le_integral (hmi.const_mul _) (Eventually.of_forall fun η ↦
          mul_nonneg (mul_nonneg hS0 hE) (mul_nonneg (by positivity)
            ((prop_heat_basic 0).2.1 (ξ - η) t ht).le))
    _ = S * E * (D + 1 / sqrt (π * t)) := by rw [integral_const_mul, hmI]

/-- 補題 `lem:tail2`.
$\int_{-\infty}^{\infty}\left|\frac{U(\xi)}{2} - \frac{\xi - \eta}{2t}\right|
\tilde\Gamma(\xi, t; \eta)\,\dd\eta
\le 2d + \frac{1}{\sqrt{\pi t}}$。したがって両側の裾の積分の評価。 -/
theorem lem_tail2 {vp vm β : ℝ} (hv : vp < vm) {ψ0 : ℝ → ℝ} (hint : Integrable ψ0)
    (_hβ0 : 0 < β) (_hβ1 : β < 1) {ξ t : ℝ} (ht : 0 < t) :
    ∫ η, |coefU vp vm ξ / 2 - (ξ - η) / (2 * t)| * modKernel vp vm ξ t η
        ≤ 2 * d vp vm + 1 / sqrt (π * t) ∧
    |∫ η in {η | η < -(d vp vm * β * t)},
        (coefU vp vm ξ / 2 - (ξ - η) / (2 * t)) * modKernel vp vm ξ t η
          * ∫ ζ in Iic η, (ψ0 ζ - Psi vp vm ψ0 ζ)|
      ≤ sSup ((fun η ↦ |∫ ζ in Iic η, (ψ0 ζ - Psi vp vm ψ0 ζ)|)
            '' {η | η < -(d vp vm * β * t)})
        * (2 * d vp vm + 1 / sqrt (π * t)) ∧
    |∫ η in {η | d vp vm * β * t < η},
        (coefU vp vm ξ / 2 - (ξ - η) / (2 * t)) * modKernel vp vm ξ t η
          * ∫ ζ in Iic η, (ψ0 ζ - Psi vp vm ψ0 ζ)|
      ≤ sSup ((fun η ↦ |∫ ζ in Ioi η, (ψ0 ζ - Psi vp vm ψ0 ζ)|)
            '' {η | d vp vm * β * t < η})
        * (2 * d vp vm + 1 / sqrt (π * t)) := by
  have hd : 0 < d vp vm := by simp only [d]; linarith
  set D := d vp vm
  set a := exp (D * ξ) / (2 * cosh (D * ξ))
  set b := exp (-(D * ξ)) / (2 * cosh (D * ξ))
  set xp := ξ + 2 * D * t
  set xm := ξ - 2 * D * t
  have ha : 0 ≤ a := (div_pos (exp_pos _) (mul_pos two_pos (cosh_pos _))).le
  have hb : 0 ≤ b := (div_pos (exp_pos _) (mul_pos two_pos (cosh_pos _))).le
  have hab : a + b = 1 := by
    simp only [a, b, cosh_eq]
    have := exp_pos (D * ξ); have := exp_pos (-(D * ξ))
    field_simp
  have hK := (cor_decomp hv (ξ := ξ) ht).1
  set c := coefU vp vm ξ / 2
  have hc := abs_coefU_half_le hv ξ
  -- 優関数 $h$
  set h := fun η ↦ a * ((2 * D + |xp - η| / (2 * t)) * heatKernel (xp - η) t)
      + b * ((2 * D + |xm - η| / (2 * t)) * heatKernel (xm - η) t)
  have hInt1 : ∀ x, Integrable (fun η ↦ (2 * D + |x - η| / (2 * t)) * heatKernel (x - η) t) :=
    fun x ↦ (integral_affine_moment (2 * D) x ht).1
  have hI1 : ∀ x, ∫ η, (2 * D + |x - η| / (2 * t)) * heatKernel (x - η) t
      = 2 * D + 1 / sqrt (π * t) := fun x ↦ (integral_affine_moment (2 * D) x ht).2
  have hhi : Integrable h := ((hInt1 xp).const_mul a).add ((hInt1 xm).const_mul b)
  have hhI : ∫ η, h η = 2 * D + 1 / sqrt (π * t) := by
    rw [integral_add ((hInt1 xp).const_mul a) ((hInt1 xm).const_mul b), integral_const_mul,
      integral_const_mul, hI1, hI1, ← add_mul, hab, one_mul]
  -- $|k| \le h$
  have hkh : ∀ η, |c - (ξ - η) / (2 * t)| * modKernel vp vm ξ t η ≤ h η := by
    intro η
    have hΓp := ((prop_heat_basic 0).2.1 (xp - η) t ht).le
    have hΓm := ((prop_heat_basic 0).2.1 (xm - η) t ht).le
    have ep : c - (ξ - η) / (2 * t) = (c + D) - (xp - η) / (2 * t) := by
      simp only [xp]; field_simp; ring
    have em : c - (ξ - η) / (2 * t) = (c - D) - (xm - η) / (2 * t) := by
      simp only [xm]; field_simp; ring
    have bp : |c - (ξ - η) / (2 * t)| ≤ 2 * D + |xp - η| / (2 * t) := by
      rw [ep]
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * t)]
      have := abs_add_le c D
      rw [abs_of_pos hd] at this
      linarith
    have bm : |c - (ξ - η) / (2 * t)| ≤ 2 * D + |xm - η| / (2 * t) := by
      rw [em]
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * t)]
      have := abs_sub c D
      rw [abs_of_pos hd] at this
      linarith
    rw [hK η]
    change |c - (ξ - η) / (2 * t)| * (a * heatKernel (xp - η) t + b * heatKernel (xm - η) t) ≤ h η
    calc |c - (ξ - η) / (2 * t)| * (a * heatKernel (xp - η) t + b * heatKernel (xm - η) t)
        = a * (|c - (ξ - η) / (2 * t)| * heatKernel (xp - η) t)
          + b * (|c - (ξ - η) / (2 * t)| * heatKernel (xm - η) t) := by ring
      _ ≤ h η := add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right bp hΓp) ha)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right bm hΓm) hb)
  have hKc : Continuous (fun η ↦ modKernel vp vm ξ t η) := by
    rw [show (fun η ↦ modKernel vp vm ξ t η)
        = fun η ↦ a * heatKernel (xp - η) t + b * heatKernel (xm - η) t from funext hK]
    exact ((continuous_heatKernel_sub _ _).const_mul a).add
      ((continuous_heatKernel_sub _ _).const_mul b)
  have hk0 : ∀ η, 0 ≤ |c - (ξ - η) / (2 * t)| * modKernel vp vm ξ t η :=
    fun η ↦ mul_nonneg (abs_nonneg _) (cor_kernel hv ht).2.2.le
  have hki : Integrable (fun η ↦ |c - (ξ - η) / (2 * t)| * modKernel vp vm ξ t η) :=
    hhi.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun η ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hk0 η)]; exact hkh η)
  have h1 : ∫ η, |c - (ξ - η) / (2 * t)| * modKernel vp vm ξ t η ≤ 2 * D + 1 / sqrt (π * t) := by
    rw [← hhI]
    exact integral_mono_of_nonneg (Eventually.of_forall hk0) hhi (Eventually.of_forall hkh)
  -- 内側の積分 $F(\eta) = \int_{-\infty}^{\eta}(\psi_0 - \Psi)$ は有界
  set g := fun ζ ↦ ψ0 ζ - Psi vp vm ψ0 ζ
  have hgi : Integrable g := hint.sub (integrable_Psi hv ψ0)
  have hFb : ∃ M, ∀ η, |∫ ζ in Iic η, g ζ| ≤ M := ⟨∫ ζ, |g ζ|, fun η ↦ by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    exact setIntegral_le_integral hgi.norm (Eventually.of_forall fun ζ ↦ norm_nonneg _)⟩
  have habsk : ∀ η, |(c - (ξ - η) / (2 * t)) * modKernel vp vm ξ t η|
      = |c - (ξ - η) / (2 * t)| * modKernel vp vm ξ t η := fun η ↦ by
    rw [abs_mul, abs_of_pos (cor_kernel hv ht).2.2]
  have hki' : Integrable (fun η ↦ |(c - (ξ - η) / (2 * t)) * modKernel vp vm ξ t η|) := by
    simp only [habsk]; exact hki
  have h1' : ∫ η, |(c - (ξ - η) / (2 * t)) * modKernel vp vm ξ t η| ≤ 2 * D + 1 / sqrt (π * t) := by
    simp only [habsk]; exact h1
  have htail : ∀ A : Set ℝ, MeasurableSet A →
      |∫ η in A, (c - (ξ - η) / (2 * t)) * modKernel vp vm ξ t η * ∫ ζ in Iic η, g ζ|
        ≤ sSup ((fun η ↦ |∫ ζ in Iic η, g ζ|) '' A) * (2 * D + 1 / sqrt (π * t)) := by
    intro A hA
    have hS0 : 0 ≤ sSup ((fun η ↦ |∫ ζ in Iic η, g ζ|) '' A) :=
      Real.sSup_nonneg (by rintro _ ⟨y, -, rfl⟩; exact abs_nonneg _)
    exact (abs_setIntegral_le_sup hA hki' hFb).trans (mul_le_mul_of_nonneg_left h1' hS0)
  refine ⟨h1, htail _ (isOpen_lt continuous_id continuous_const).measurableSet, ?_⟩
  -- 右裾: $\int_{-\infty}^{\infty}(\psi_0 - \Psi) = 0$ より
  -- $\int_{-\infty}^{\eta} = -\int_{\eta}^{\infty}$
  have hg0 : ∫ ζ, g ζ = 0 := by
    rw [integral_sub hint (integrable_Psi hv ψ0), (prop_Psi hv hint).2.2.1, sub_self]
  have hIo : (fun η ↦ |∫ ζ in Iic η, g ζ|) = fun η ↦ |∫ ζ in Ioi η, g ζ| := by
    funext η
    have := intervalIntegral.integral_Iic_add_Ioi (b := η) hgi.integrableOn hgi.integrableOn
    rw [hg0] at this
    rw [show ∫ ζ in Iic η, g ζ = -∫ ζ in Ioi η, g ζ by linarith, abs_neg]
  have h3 := htail {η | D * β * t < η} (isOpen_lt continuous_const continuous_id).measurableSet
  rw [hIo] at h3
  exact h3

/-- $F(\eta) \to 0$ ($\eta \to \pm\infty$) ならば
$\sup_{|\eta| > R}|F(\eta)| \to 0$ ($R \to \infty$)。 -/
theorem tendsto_sSup_abs_gt {F : ℝ → ℝ} (htop : Tendsto F atTop (𝓝 0))
    (hbot : Tendsto F atBot (𝓝 0)) :
    Tendsto (fun R ↦ sSup ((fun η ↦ |F η|) '' {η | R < |η|})) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨A, hA⟩ := eventually_atTop.mp (htop.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
  obtain ⟨B, hB⟩ := eventually_atBot.mp (hbot.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
  refine ⟨max A (-B), fun R hR ↦ ?_⟩
  have hle : sSup ((fun η ↦ |F η|) '' {η | R < |η|}) ≤ ε / 2 := by
    refine csSup_le ⟨_, ⟨|R| + 1, by
      change R < |(|R| + 1)|
      rw [abs_of_pos (by positivity)]; linarith [le_abs_self R], rfl⟩⟩ ?_
    rintro _ ⟨η, hη, rfl⟩
    have hη' : R < |η| := hη
    rcases le_or_gt 0 η with h | h
    · rw [abs_of_nonneg h] at hη'
      have := hA η (by linarith [le_max_left A (-B)])
      rw [Real.dist_eq, sub_zero] at this
      exact this.le
    · rw [abs_of_neg h] at hη'
      have := hB η (by linarith [le_max_right A (-B)])
      rw [Real.dist_eq, sub_zero] at this
      exact this.le
  have h0 : 0 ≤ sSup ((fun η ↦ |F η|) '' {η | R < |η|}) :=
    Real.sSup_nonneg (by rintro _ ⟨y, -, rfl⟩; exact abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith

/-- 可積分な $g$ に対し $\eta \to -\infty$ で $\int_{-\infty}^{\eta} g \to 0$、
$\eta \to +\infty$ で $\int_{-\infty}^{\eta} g \to \int_{-\infty}^{\infty} g$。 -/
theorem tendsto_primitive_Iic {g : ℝ → ℝ} (hg : Integrable g) :
    Tendsto (fun η ↦ ∫ ζ in Iic η, g ζ) atBot (𝓝 0) ∧
    Tendsto (fun η ↦ ∫ ζ in Iic η, g ζ) atTop (𝓝 (∫ ζ, g ζ)) := by
  have e : ∀ η, ∫ ζ in Iic η, g ζ = (∫ ζ in Iic 0, g ζ) + ∫ ζ in (0 : ℝ)..η, g ζ := fun η ↦ by
    rw [← intervalIntegral.integral_Iic_sub_Iic hg.integrableOn hg.integrableOn]; ring
  constructor
  · have h := intervalIntegral_tendsto_integral_Iic (f := g) (μ := volume) 0 hg.integrableOn
      tendsto_id
    have h2 := (tendsto_const_nhds (x := ∫ ζ in Iic 0, g ζ)).sub h
    rw [sub_self] at h2
    refine h2.congr fun η ↦ ?_
    rw [e η, id, intervalIntegral.integral_symm η 0]
    ring
  · have h := intervalIntegral_tendsto_integral_Ioi (f := g) (μ := volume) 0 hg.integrableOn
      tendsto_id
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hg.integrableOn hg.integrableOn]
    exact (tendsto_const_nhds.add h).congr fun η ↦ (e η).symm

/-- 定理 `thm:asymp2`. $0 < \beta < 1$, $t \ge 1$ のとき
$C = 2d + 1$ として (9.3)。とくに $t \to \infty$ で $\psi(\xi, t) \to \Psi(\xi)$。 -/
theorem thm_asymp2 {vp vm β : ℝ} (hv : vp < vm) {ψ0 : ℝ → ℝ} (hint : Integrable ψ0)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∀ ξ t, 1 ≤ t →
      |solII vp vm ψ0 ξ t - Psi vp vm ψ0 ξ|
        ≤ (2 * d vp vm + 1) *
          (sSup ((fun η ↦ |∫ ζ in Iic η, (ψ0 ζ - Psi vp vm ψ0 ζ)|)
              '' {η | η < -(d vp vm * β * t)})
            + sSup ((fun η ↦ |∫ ζ in Ioi η, (ψ0 ζ - Psi vp vm ψ0 ζ)|)
              '' {η | d vp vm * β * t < η})
            + sSup (range fun η ↦ |∫ ζ in Iic η, (ψ0 ζ - Psi vp vm ψ0 ζ)|)
              * exp (-(d vp vm ^ 2) * (1 - β) * t))) ∧
    (∀ ξ, Tendsto (fun t ↦ solII vp vm ψ0 ξ t) atTop (𝓝 (Psi vp vm ψ0 ξ))) := by
  set D := d vp vm
  have hd : 0 < D := by simp only [D, d]; linarith
  set g := fun ζ ↦ ψ0 ζ - Psi vp vm ψ0 ζ
  have hgi : Integrable g := hint.sub (integrable_Psi hv ψ0)
  set F := fun η ↦ ∫ ζ in Iic η, g ζ
  have hFb : ∀ η, |F η| ≤ ∫ ζ, |g ζ| := fun η ↦ by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral hgi.norm (Eventually.of_forall fun ζ ↦ norm_nonneg _))
  -- $\int_{-\infty}^{\infty}(\psi_0 - \Psi) = 0$ より
  -- $|\int_{-\infty}^{\eta}| = |\int_{\eta}^{\infty}|$
  have hg0 : ∫ ζ, g ζ = 0 := by
    rw [integral_sub hint (integrable_Psi hv ψ0), (prop_Psi hv hint).2.2.1, sub_self]
  have hIo : (fun η ↦ |∫ ζ in Ioi η, g ζ|) = fun η ↦ |F η| := by
    funext η
    have := intervalIntegral.integral_Iic_add_Ioi (b := η) hgi.integrableOn hgi.integrableOn
    rw [hg0] at this
    simp only [F]
    rw [show ∫ ζ in Iic η, g ζ = -∫ ζ in Ioi η, g ζ by linarith, abs_neg]
  have hB : ∀ A : Set ℝ, BddAbove ((fun η ↦ |F η|) '' A) :=
    fun A ↦ ⟨_, by rintro _ ⟨y, -, rfl⟩; exact hFb y⟩
  have hS0 : ∀ A : Set ℝ, 0 ≤ sSup ((fun η ↦ |F η|) '' A) :=
    fun A ↦ Real.sSup_nonneg (by rintro _ ⟨y, -, rfl⟩; exact abs_nonneg _)
  have hmono : ∀ A B : Set ℝ, A.Nonempty → A ⊆ B →
      sSup ((fun η ↦ |F η|) '' A) ≤ sSup ((fun η ↦ |F η|) '' B) :=
    fun A B hA hAB ↦ csSup_le_csSup (hB B) (hA.image _) (image_mono hAB)
  have h1 : ∀ ξ t, 1 ≤ t →
      |solII vp vm ψ0 ξ t - Psi vp vm ψ0 ξ|
        ≤ (2 * D + 1) * (sSup ((fun η ↦ |F η|) '' {η | η < -(D * β * t)})
            + sSup ((fun η ↦ |F η|) '' {η | D * β * t < η})
            + sSup (range fun η ↦ |F η|) * exp (-(D ^ 2) * (1 - β) * t)) := by
    intro ξ t ht1
    have ht : 0 < t := by linarith
    set R := D * β * t with hR
    have hR0 : 0 < R := by positivity
    set k := fun η ↦ (coefU vp vm ξ / 2 - (ξ - η) / (2 * t)) * modKernel vp vm ξ t η
    set G := fun η ↦ k η * F η
    have hGi : Integrable G :=
      (integrable_kernel2 hv ht).mul_bdd (continuous_primitive_Iic hgi).aestronglyMeasurable
        (Eventually.of_forall fun η ↦ by rw [Real.norm_eq_abs]; exact hFb η)
    set L := {η : ℝ | η < -R}
    set C := {η : ℝ | |η| < R}
    set Rt := {η : ℝ | R < η}
    have hCm : MeasurableSet C := (isOpen_lt continuous_abs continuous_const).measurableSet
    have hRm : MeasurableSet Rt := (isOpen_lt continuous_const continuous_id).measurableSet
    have hLC : Disjoint L C := by
      rw [Set.disjoint_left]
      intro η h1 h2
      have h1' : η < -R := h1
      have h2' : |η| < R := h2
      have := neg_abs_le η
      linarith
    have hLCR : Disjoint (L ∪ C) Rt := by
      rw [Set.disjoint_left]
      rintro η (h1 | h2) h3
      · have h1' : η < -R := h1
        have h3' : R < η := h3
        linarith
      · have h2' : |η| < R := h2
        have h3' : R < η := h3
        have := le_abs_self η
        linarith
    have hae : (L ∪ C ∪ Rt : Set ℝ) =ᵐ[volume] (univ : Set ℝ) := by
      rw [ae_eq_univ]
      refine measure_mono_null (t := ({-R, R} : Set ℝ)) ?_ ((Set.toFinite _).measure_zero _)
      intro η hη
      simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_lt, L, C, Rt] at hη
      obtain ⟨⟨h1, h2⟩, h3⟩ := hη
      rcases le_or_gt 0 η with h | h
      · rw [abs_of_nonneg h] at h2
        right; simp only [mem_singleton_iff]; linarith
      · rw [abs_of_neg h] at h2
        left; linarith
    have hsplit : ∫ η, G η = (∫ η in L, G η) + (∫ η in C, G η) + ∫ η in Rt, G η := by
      rw [← setIntegral_univ, ← setIntegral_congr_set hae,
        setIntegral_union hLCR hRm hGi.integrableOn hGi.integrableOn,
        setIntegral_union hLC hCm hGi.integrableOn hGi.integrableOn]
    have hc := lem_center2 hv hint hβ0 hβ1 (ξ := ξ) ht
    obtain ⟨-, hl, hr⟩ := lem_tail2 hv hint hβ0 hβ1 (ξ := ξ) ht
    change |∫ η in C, G η| ≤ _ at hc
    change |∫ η in L, G η| ≤ _ at hl
    change |∫ η in Rt, G η| ≤ sSup ((fun η ↦ |∫ ζ in Ioi η, g ζ|) '' Rt) * _ at hr
    rw [hIo] at hr
    have hsub3 : sSup ((fun η ↦ |F η|) '' C) ≤ sSup (range fun η ↦ |F η|) := by
      rw [← image_univ]
      exact hmono _ _ ⟨0, by simp only [C, mem_ofPred_eq, abs_zero]; exact hR0⟩ (subset_univ _)
    have he := (exp_pos (-(D ^ 2) * (1 - β) * t)).le
    have hs : 1 / sqrt (π * t) ≤ 1 := by
      rw [div_le_one (sqrt_pos.mpr (by positivity)), one_le_sqrt]
      nlinarith [two_le_pi]
    have hs0 : 0 ≤ 1 / sqrt (π * t) := by positivity
    have hSL := hS0 L
    have hSR := hS0 Rt
    have hSC := hS0 C
    rw [lem_diff2 hv hint ht]
    change |∫ η, G η| ≤ _
    rw [hsplit]
    calc |(∫ η in L, G η) + (∫ η in C, G η) + ∫ η in Rt, G η|
        ≤ |∫ η in L, G η| + |∫ η in C, G η| + |∫ η in Rt, G η| := abs_add_three _ _ _
      _ ≤ sSup ((fun η ↦ |F η|) '' L) * (2 * D + 1 / sqrt (π * t))
          + sSup ((fun η ↦ |F η|) '' C) * exp (-(D ^ 2) * (1 - β) * t) * (D + 1 / sqrt (π * t))
          + sSup ((fun η ↦ |F η|) '' Rt) * (2 * D + 1 / sqrt (π * t)) :=
          add_le_add (add_le_add hl hc) hr
      _ ≤ _ := by
          have a1 : sSup ((fun η ↦ |F η|) '' L) * (2 * D + 1 / sqrt (π * t))
              ≤ sSup ((fun η ↦ |F η|) '' L) * (2 * D + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hSL
          have a2 : sSup ((fun η ↦ |F η|) '' Rt) * (2 * D + 1 / sqrt (π * t))
              ≤ sSup ((fun η ↦ |F η|) '' Rt) * (2 * D + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hSR
          have a3 : sSup ((fun η ↦ |F η|) '' C) * exp (-(D ^ 2) * (1 - β) * t)
                * (D + 1 / sqrt (π * t))
              ≤ sSup (range fun η ↦ |F η|) * exp (-(D ^ 2) * (1 - β) * t) * (2 * D + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hsub3 he) (by linarith)
              (by positivity) (mul_nonneg (le_trans hSC hsub3) he)
          nlinarith
  refine ⟨fun ξ t ht ↦ by rw [hIo]; exact h1 ξ t ht, fun ξ ↦ ?_⟩
  -- 収束
  obtain ⟨Fbot, Ftop⟩ := tendsto_primitive_Iic hgi
  rw [hg0] at Ftop
  have hsup := tendsto_sSup_abs_gt Ftop Fbot
  have hdβ : 0 < D * β := by positivity
  have hRt : Tendsto (fun t ↦ D * β * t) atTop atTop := tendsto_id.const_mul_atTop hdβ
  have hsup' := hsup.comp hRt
  have hle : ∀ t, sSup ((fun η ↦ |F η|) '' {η | η < -(D * β * t)})
      + sSup ((fun η ↦ |F η|) '' {η | D * β * t < η})
      ≤ 2 * sSup ((fun η ↦ |F η|) '' {η | D * β * t < |η|}) := by
    intro t
    have l1 : sSup ((fun η ↦ |F η|) '' {η | η < -(D * β * t)})
        ≤ sSup ((fun η ↦ |F η|) '' {η | D * β * t < |η|}) :=
      hmono _ _ ⟨-(|D * β * t| + 1), by
        change -(|D * β * t| + 1) < -(D * β * t); linarith [le_abs_self (D * β * t)]⟩
        fun η (h : η < -(D * β * t)) ↦ by
          change D * β * t < |η|
          have := neg_abs_le η; linarith
    have l2 : sSup ((fun η ↦ |F η|) '' {η | D * β * t < η})
        ≤ sSup ((fun η ↦ |F η|) '' {η | D * β * t < |η|}) :=
      hmono _ _ ⟨|D * β * t| + 1, by
        change D * β * t < |D * β * t| + 1; linarith [le_abs_self (D * β * t)]⟩
        fun η (h : D * β * t < η) ↦ by
          change D * β * t < |η|
          have := le_abs_self η; linarith
    linarith
  have hexp : Tendsto (fun t ↦ exp (-(D ^ 2) * (1 - β) * t)) atTop (𝓝 0) := by
    have hk : 0 < D ^ 2 * (1 - β) := by
      have : 0 < 1 - β := by linarith
      positivity
    refine tendsto_exp_atBot.comp ?_
    have := (tendsto_id (α := ℝ)).const_mul_atTop hk
    exact (tendsto_neg_atTop_atBot.comp this).congr fun t ↦ by simp only [comp_apply, id]; ring
  have hlim := ((hsup'.const_mul 2).add (hexp.const_mul (sSup (range fun η ↦ |F η|)))).const_mul
    (2 * D + 1)
  simp only [mul_zero, add_zero] at hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [Real.norm_eq_abs]
  refine (h1 ξ t ht).trans ?_
  simp only [comp_apply]
  have := hle t
  have h2D : 0 ≤ 2 * D + 1 := by positivity
  nlinarith

/-- 命題 `prop:expdecay2`.
$\left|\int_{-\infty}^{\eta}(\psi_0 - \Psi)\right| \le C\,e^{-d|\eta|}$ ならば、$t \ge 1$ で
$|\psi(\xi, t) - \Psi(\xi)| \le \frac{C\,e^{-d^2 t}}{\cosh(d\xi)}
\left(d + \frac{1}{\sqrt{\pi t}}\right)
\le C(d + 1)\,e^{-d^2 t}$、とくに (9.4)。 -/
theorem prop_expdecay2 {vp vm C : ℝ} (hv : vp < vm) {ψ0 : ℝ → ℝ} (hint : Integrable ψ0)
    (hC : ∀ η, |∫ ζ in Iic η, (ψ0 ζ - Psi vp vm ψ0 ζ)| ≤ C * exp (-(d vp vm) * |η|)) :
    (∀ ξ t, 1 ≤ t →
      |solII vp vm ψ0 ξ t - Psi vp vm ψ0 ξ|
        ≤ C * exp (-(d vp vm ^ 2) * t) / cosh (d vp vm * ξ) * (d vp vm + 1 / sqrt (π * t)) ∧
      C * exp (-(d vp vm ^ 2) * t) / cosh (d vp vm * ξ) * (d vp vm + 1 / sqrt (π * t))
        ≤ C * (d vp vm + 1) * exp (-(d vp vm ^ 2) * t)) ∧
    (∀ ξ, (fun t ↦ solII vp vm ψ0 ξ t - Psi vp vm ψ0 ξ)
      =O[atTop] fun t ↦ exp (-((vm - vp) ^ 2 / 16) * t)) := by
  set D := d vp vm
  have hd : 0 < D := by simp only [D, d]; linarith
  have hC0 : 0 ≤ C := by
    have h0 := (abs_nonneg _).trans (hC 0)
    rwa [abs_zero, mul_zero, exp_zero, mul_one] at h0
  -- $\cosh(d\eta)\,e^{-d|\eta|} \le 1$
  have hce : ∀ η, cosh (D * η) * exp (-D * |η|) ≤ 1 := by
    intro η
    have hx : 0 ≤ D * |η| := mul_nonneg hd.le (abs_nonneg η)
    have e1 : exp (D * |η|) * exp (-(D * |η|)) = 1 := by
      rw [← exp_add, add_neg_cancel, exp_zero]
    have e2 : exp (-(D * |η|)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have e3 := exp_pos (-(D * |η|))
    rw [← cosh_abs, abs_mul, abs_of_pos hd, cosh_eq, neg_mul]
    nlinarith
  have h1 : ∀ ξ t, 1 ≤ t →
      |solII vp vm ψ0 ξ t - Psi vp vm ψ0 ξ|
        ≤ C * exp (-(D ^ 2) * t) / cosh (D * ξ) * (D + 1 / sqrt (π * t)) ∧
      C * exp (-(D ^ 2) * t) / cosh (D * ξ) * (D + 1 / sqrt (π * t))
        ≤ C * (D + 1) * exp (-(D ^ 2) * t) := by
    intro ξ t ht1
    have ht : 0 < t := by linarith
    set B := C * exp (-(D ^ 2) * t) / cosh (D * ξ)
    have hB : 0 ≤ B := div_nonneg (mul_nonneg hC0 (exp_pos _).le) (cosh_pos _).le
    obtain ⟨hmi, hmI⟩ := integral_affine_moment D ξ ht
    have hU := abs_coefU_half_le hv ξ
    have hb : ∀ η, ‖(coefU vp vm ξ / 2 - (ξ - η) / (2 * t)) * modKernel vp vm ξ t η
        * ∫ ζ in Iic η, (ψ0 ζ - Psi vp vm ψ0 ζ)‖
        ≤ B * ((D + |ξ - η| / (2 * t)) * heatKernel (ξ - η) t) := by
      intro η
      have hK0 := (cor_kernel hv (ξ := ξ) (η := η) ht).2.2
      have hΓ := ((prop_heat_basic 0).2.1 (ξ - η) t ht).le
      have hk : |coefU vp vm ξ / 2 - (ξ - η) / (2 * t)| ≤ D + |ξ - η| / (2 * t) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_div (ξ - η), abs_of_pos (by positivity : (0:ℝ) < 2 * t)]
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hK0]
      calc |coefU vp vm ξ / 2 - (ξ - η) / (2 * t)| * modKernel vp vm ξ t η
            * |∫ ζ in Iic η, (ψ0 ζ - Psi vp vm ψ0 ζ)|
          ≤ (D + |ξ - η| / (2 * t)) * modKernel vp vm ξ t η * (C * exp (-D * |η|)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hk hK0.le) (hC η) (abs_nonneg _)
              (mul_nonneg (by positivity) hK0.le)
        _ = B * ((D + |ξ - η| / (2 * t)) * heatKernel (ξ - η) t)
              * (cosh (D * η) * exp (-D * |η|)) := by
            rw [(cor_kernel hv ht).2.1]
            simp only [B, D]
            field_simp
        _ ≤ B * ((D + |ξ - η| / (2 * t)) * heatKernel (ξ - η) t) * 1 :=
            mul_le_mul_of_nonneg_left (hce η) (mul_nonneg hB (mul_nonneg (by positivity) hΓ))
        _ = _ := mul_one _
    -- $\frac{1}{\sqrt{\pi t}} \le 1$ ($t \ge 1$)
    have hs : 1 / sqrt (π * t) ≤ 1 := by
      rw [div_le_one (sqrt_pos.mpr (by positivity)), one_le_sqrt]
      nlinarith [two_le_pi]
    refine ⟨?_, ?_⟩
    · rw [lem_diff2 hv hint ht, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (hmi.const_mul B) (Eventually.of_forall hb)).trans_eq ?_
      rw [integral_const_mul, hmI]
    · calc B * (D + 1 / sqrt (π * t)) ≤ C * exp (-(D ^ 2) * t) * (D + 1) :=
            mul_le_mul (div_le_self (mul_nonneg hC0 (exp_pos _).le) (one_le_cosh _))
              (by linarith) (by positivity) (mul_nonneg hC0 (exp_pos _).le)
        _ = C * (D + 1) * exp (-(D ^ 2) * t) := by ring
  refine ⟨h1, fun ξ ↦ ?_⟩
  have e : -((vm - vp) ^ 2 / 16) = -(D ^ 2) := by simp only [D, d]; ring
  refine IsBigO.of_bound (C * (D + 1)) ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _), e]
  exact (h1 ξ t ht).1.trans (h1 ξ t ht).2

/-- 系 `cor:cor5`. $\psi_0$ が (7.4) $\psi_0 = \phi_0'$
（$\phi_0$ は (7.3)）で与えられているとき、$0 < \beta < 1$, $t \ge 1$ に対し、$\xi$ によらない
定数 $C$ が存在して (9.5)。 -/
theorem cor_cor5 {vp vm β : ℝ} (hv : vp < vm) (hβ0 : 0 < β) (hβ1 : β < 1) {u0 : ℝ → ℝ}
    (hcont : Continuous u0) (hint : Integrable u0) (h23 : ∫ ζ, u0 ζ = 0) :
    ∃ C, ∀ ξ t, 1 ≤ t →
      |solII vp vm (deriv fun ξ ↦ exp (-(1 / 2) * ∫ ζ in Iic ξ, u0 ζ)) ξ t|
        ≤ C * exp (-((vm - vp) ^ 2 / 16) * (1 - β) * t)
          + C * sSup ((fun η ↦ |∫ ζ in Iic η, u0 ζ|) '' {η | (vm - vp) / 4 * β * t < |η|}) := by
  set w := fun η ↦ ∫ ζ in Iic η, u0 ζ
  set φ0 := fun ξ ↦ exp (-(1 / 2) * w ξ) with hφ0
  set ψ0 := deriv φ0
  obtain ⟨-, hder, -, htop, hbot⟩ := prop_init hcont hint h23
  set W := ∫ ζ, |u0 ζ|
  have hwb : ∀ η, |w η| ≤ W := fun η ↦ by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral hint.norm (Eventually.of_forall fun ζ ↦ norm_nonneg _))
  have hW : 0 ≤ W := (abs_nonneg _).trans (hwb 0)
  have hφb : ∀ η, |φ0 η| ≤ exp (W / 2) := fun η ↦ by
    rw [abs_of_pos (exp_pos _)]
    refine exp_le_exp.mpr ?_
    have := neg_abs_le (w η); have := hwb η
    linarith
  have hφ1 : ∀ η, |φ0 η - 1| ≤ exp (W / 2) / 2 * |w η| := fun η ↦ by
    refine (abs_exp_sub_one_le_mul _).trans ?_
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    have : exp (1 / 2 * |w η|) ≤ exp (W / 2) := exp_le_exp.mpr (by linarith [hwb η])
    nlinarith [abs_nonneg (w η)]
  -- $\psi_0 = \phi_0' = -\frac12 u_0\phi_0$ は可積分で $\int\psi_0 = 1 - 1 = 0$
  have hψ : ψ0 = fun ξ ↦ -(1 / 2) * u0 ξ * φ0 ξ := funext fun ξ ↦ (hder ξ).deriv
  have hder' : ∀ ξ, HasDerivAt φ0 (ψ0 ξ) ξ := fun ξ ↦ by rw [hψ]; exact hder ξ
  have hψi : Integrable ψ0 := by
    rw [hψ]
    exact (hint.const_mul (-(1 / 2))).mul_bdd
      (continuous_exp.comp
        (continuous_const.mul (continuous_primitive_Iic hint))).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by rw [Real.norm_eq_abs]; exact hφb ξ)
  have hI0 : ∫ ζ, ψ0 ζ = 0 := by
    rw [integral_of_hasDerivAt_of_tendsto hder' hψi hbot htop, sub_self]
  have hPsi : Psi vp vm ψ0 = fun _ ↦ 0 := funext fun ξ ↦ by simp only [Psi, hI0, mul_zero]
  -- $\int_{-\infty}^{\eta}\psi_0 = \phi_0(\eta) - 1$,
  -- $\left|\int_{\eta}^{\infty}\psi_0\right| = |\phi_0(\eta) - 1|$
  have hIic : ∀ η, ∫ ζ in Iic η, (ψ0 ζ - Psi vp vm ψ0 ζ) = φ0 η - 1 := fun η ↦ by
    simp only [hPsi, sub_zero]
    exact integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ ↦ hder' x) hψi.integrableOn hbot
  have hF : (fun η ↦ |∫ ζ in Iic η, (ψ0 ζ - Psi vp vm ψ0 ζ)|) = fun η ↦ |φ0 η - 1| :=
    funext fun η ↦ by rw [hIic]
  have hG : (fun η ↦ |∫ ζ in Ioi η, (ψ0 ζ - Psi vp vm ψ0 ζ)|) = fun η ↦ |φ0 η - 1| := by
    funext η
    have hgi : Integrable (fun ζ ↦ ψ0 ζ - Psi vp vm ψ0 ζ) := by
      simp only [hPsi, sub_zero]; exact hψi
    have := intervalIntegral.integral_Iic_add_Ioi (b := η) hgi.integrableOn hgi.integrableOn
    simp only [hPsi, sub_zero, hI0] at this ⊢
    have h2 := hIic η
    simp only [hPsi, sub_zero] at h2
    rw [show ∫ ζ in Ioi η, ψ0 ζ = -(φ0 η - 1) by linarith, abs_neg]
  set K := exp (W / 2) / 2
  have hK : 0 ≤ K := by positivity
  set S0 := sSup (range fun η ↦ |φ0 η - 1|)
  have hS0 : 0 ≤ S0 := Real.sSup_nonneg (by rintro _ ⟨y, rfl⟩; exact abs_nonneg _)
  set D := d vp vm
  have hd : 0 < D := by simp only [D, d]; linarith
  refine ⟨(2 * D + 1) * (2 * K + S0), fun ξ t ht ↦ ?_⟩
  have h := (thm_asymp2 hv hψi hβ0 hβ1).1 ξ t ht
  rw [hF, hG, hPsi, sub_zero] at h
  set A := {η : ℝ | D * β * t < |η|}
  have hA : A.Nonempty := ⟨|D * β * t| + 1, by
    change D * β * t < |(|D * β * t| + 1)|
    rw [abs_of_pos (by positivity)]; linarith [le_abs_self (D * β * t)]⟩
  have hwB : BddAbove ((fun η ↦ |w η|) '' A) := ⟨W, by rintro _ ⟨y, -, rfl⟩; exact hwb y⟩
  set Sw := sSup ((fun η ↦ |w η|) '' A)
  have hSw0 : 0 ≤ Sw := Real.sSup_nonneg (by rintro _ ⟨y, -, rfl⟩; exact abs_nonneg _)
  have hL : sSup ((fun η ↦ |φ0 η - 1|) '' {η | η < -(D * β * t)}) ≤ K * Sw := by
    refine csSup_le ⟨_, ⟨-(|D * β * t| + 1), by
      change -(|D * β * t| + 1) < -(D * β * t); linarith [le_abs_self (D * β * t)], rfl⟩⟩ ?_
    rintro _ ⟨η, (hη : η < -(D * β * t)), rfl⟩
    have hηA : η ∈ A := by
      change D * β * t < |η|
      have := neg_abs_le η; linarith
    exact (hφ1 η).trans (mul_le_mul_of_nonneg_left (le_csSup hwB ⟨η, hηA, rfl⟩) hK)
  have hR : sSup ((fun η ↦ |φ0 η - 1|) '' {η | D * β * t < η}) ≤ K * Sw := by
    refine csSup_le ⟨_, ⟨|D * β * t| + 1, by
      change D * β * t < |D * β * t| + 1; linarith [le_abs_self (D * β * t)], rfl⟩⟩ ?_
    rintro _ ⟨η, (hη : D * β * t < η), rfl⟩
    have hηA : η ∈ A := by
      change D * β * t < |η|
      have := le_abs_self η; linarith
    exact (hφ1 η).trans (mul_le_mul_of_nonneg_left (le_csSup hwB ⟨η, hηA, rfl⟩) hK)
  have e1 : -((vm - vp) ^ 2 / 16) = -(D ^ 2) := by simp only [D, d]; ring
  have e2 : (vm - vp) / 4 = D := rfl
  rw [e1, e2]
  have hE := (exp_pos (-(D ^ 2) * (1 - β) * t)).le
  have h2D : 0 ≤ 2 * D + 1 := by positivity
  refine h.trans ?_
  have := mul_le_mul_of_nonneg_left (add_le_add hL hR) h2D
  nlinarith [mul_nonneg h2D (mul_nonneg hS0 hE), mul_nonneg h2D (mul_nonneg hK hSw0),
    mul_nonneg (mul_nonneg h2D hK) hE, mul_nonneg (mul_nonneg h2D hS0) hSw0]

/-- 定理 `thm:explicit2`. 可積分な $\psi_0$ に対し、(9.2) の
二つの表示は一致し、$\psi_t - \psi_{\xi\xi} + (U\psi)_\xi = 0$ が成り立つ。$\psi_0$ が連続ならば、
$t \to +0$ のとき $\psi(\xi, t) \to \psi_0(\xi)$ となる。 -/
theorem thm_explicit2 {vp vm : ℝ} (hv : vp < vm) {ψ0 : ℝ → ℝ} (hint : Integrable ψ0) :
    (∀ ξ t, 0 < t →
      solII vp vm ψ0 ξ t
        = deriv (fun ξ ↦ ∫ η, modKernel vp vm ξ t η * ∫ ζ in Iic η, ψ0 ζ) ξ) ∧
    (∀ ξ t, 0 < t →
      dt (solII vp vm ψ0) ξ t - dξ (dξ (solII vp vm ψ0)) ξ t
        + dξ (fun ξ t ↦ coefU vp vm ξ * solII vp vm ψ0 ξ t) ξ t = 0) ∧
    (Continuous ψ0 → ∀ ξ, Tendsto (fun t ↦ solII vp vm ψ0 ξ t) (𝓝[>] 0) (𝓝 (ψ0 ξ))) := by
  obtain ⟨-, -, hs1, -⟩ := lem_sech hv
  have hs2 := sech_ode vp vm
  have hd : 0 < d vp vm := by simp only [d]; linarith
  have hU2 := (prop_U vp vm).2.2
  set D := d vp vm with hD
  have hDD : ((vm - vp) / 2) ^ 2 = 4 * D ^ 2 := by simp only [D, d]; ring
  set U := coefU vp vm
  set S := fun ξ ↦ 1 / cosh (D * ξ)
  set Ψ0 := fun η ↦ ∫ ζ in Iic η, ψ0 ζ with hΨ0
  set M := ∫ ζ, |ψ0 ζ|
  have hΨc : Continuous Ψ0 := continuous_primitive_Iic hint
  have hΨb : ∀ η, |Ψ0 η| ≤ M := fun η ↦
    abs_integral_le_integral_abs.trans
      (setIntegral_le_integral hint.abs (Eventually.of_forall fun _ ↦ abs_nonneg _))
  have hcosh : ∀ η, cosh (D * η) ≤ exp (D * |η|) := by
    intro η
    rw [← cosh_abs, abs_mul, abs_of_pos hd, cosh_eq]
    have := exp_le_exp.mpr (show -(D * |η|) ≤ D * |η| by nlinarith [abs_nonneg η])
    linarith
  -- $g(\eta) = \cosh(d\eta)\,\Psi_0(\eta)$, $|g(\eta)| \le Me^{d|\eta|}$
  set g := fun η ↦ cosh (D * η) * Ψ0 η
  have hgc : Continuous g := (continuous_cosh.comp (continuous_const.mul continuous_id)).mul hΨc
  have hg : Measurable g := hgc.measurable
  have hgb : ∀ η, |g η| ≤ M * exp (D * |η|) := by
    intro η
    simp only [g]
    rw [abs_mul, abs_of_pos (cosh_pos _), mul_comm M]
    exact mul_le_mul (hcosh η) (hΨb η) (abs_nonneg _) (exp_pos _).le
  have hD0 : (0 : ℝ) ≤ D := hd.le
  set H := heatSol g
  set Hx := heatSolX g
  have hSd : ∀ x, HasDerivAt S (deriv S x) x := fun x ↦
    ((differentiableAt_const (1 : ℝ)).div
      ((differentiableAt_id.const_mul D).cosh) (cosh_pos _).ne').hasDerivAt
  have hds : deriv S = fun x ↦ 1 / 2 * U x * S x := funext hs1
  have hU' : ∀ x, HasDerivAt U (deriv U x) x := fun x ↦
    (hasDerivAt_coefU vp vm x).differentiableAt.hasDerivAt
  have hS2d : ∀ x, HasDerivAt (deriv S) (deriv (deriv S) x) x := by
    intro x
    refine DifferentiableAt.hasDerivAt ?_
    rw [hds]
    exact ((hU' x).differentiableAt.const_mul _).mul (hSd x).differentiableAt
  have hdds : deriv (deriv S) = fun x ↦ U x * deriv S x - D ^ 2 * S x :=
    funext fun x ↦ by have := hs2 x; change _ - U x * _ + D ^ 2 * S x = 0 at this; linarith
  have hS3d : ∀ x, HasDerivAt (deriv (deriv S))
      (deriv U x * deriv S x + U x * deriv (deriv S) x - D ^ 2 * deriv S x) x := by
    intro x
    have h := ((hU' x).mul (hS2d x)).sub ((hSd x).const_mul (D ^ 2))
    convert h using 1
  -- 系 8.2: $\tilde\Gamma = e^{-d^2 t}\Gamma\cosh(d\eta)/\cosh(d\xi)$
  have hF : ∀ ξ τ, 0 < τ → ∫ η, modKernel vp vm ξ τ η * Ψ0 η
      = exp (-(D ^ 2) * τ) * (S ξ * H ξ τ) := by
    intro ξ τ hτ
    simp only [H, heatSol, S]
    rw [← integral_const_mul, ← integral_const_mul]
    congr 1
    funext η
    rw [(cor_kernel hv hτ).2.1]
    simp only [g]
    ring
  -- (9.2) の第 1 の表示 $= e^{-d^2 t}\operatorname{sech}(d\xi)\left(\frac{U}{2}H + H_x\right)$
  have hsol : ∀ ξ τ, 0 < τ → solII vp vm ψ0 ξ τ
      = exp (-(D ^ 2) * τ) * (deriv S ξ * H ξ τ + S ξ * Hx ξ τ) := by
    intro ξ τ hτ
    obtain ⟨i1, i2⟩ := integrable_heatSol hg hD0 hgb (x := ξ) hτ
    have e : (fun η ↦ (U ξ / 2 - (ξ - η) / (2 * τ)) * modKernel vp vm ξ τ η * Ψ0 η)
        = fun η ↦ exp (-(D ^ 2) * τ) * S ξ * (U ξ / 2 * (heatKernel (ξ - η) τ * g η)
          + heatKernel (ξ - η) τ * (-(2 * (ξ - η)) / (4 * τ)) * g η) := by
      funext η
      rw [(cor_kernel hv hτ).2.1]
      simp only [g, S]
      field_simp
      ring
    change ∫ η, (U ξ / 2 - (ξ - η) / (2 * τ)) * modKernel vp vm ξ τ η * Ψ0 η = _
    rw [e, integral_const_mul, integral_add (i1.const_mul _) i2, integral_const_mul, hs1]
    simp only [H, Hx, heatSol, heatSolX]
    ring
  refine ⟨fun ξ t ht ↦ ?_, fun ξ t ht ↦ ?_, ?_⟩
  · -- (i) 二つの表示の一致
    have hHx := hasDerivAt_heatSol_x hg hD0 hgb (x0 := ξ) ht
    have h : HasDerivAt (fun ξ' ↦ exp (-(D ^ 2) * t) * (S ξ' * H ξ' t))
        (exp (-(D ^ 2) * t) * (deriv S ξ * H ξ t + S ξ * Hx ξ t)) ξ :=
      ((hSd ξ).mul hHx).const_mul _
    have e : (fun ξ' ↦ ∫ η, modKernel vp vm ξ' t η * Ψ0 η)
        = fun ξ' ↦ exp (-(D ^ 2) * t) * (S ξ' * H ξ' t) := funext fun ξ' ↦ hF ξ' t ht
    change _ = deriv (fun ξ' ↦ ∫ η, modKernel vp vm ξ' t η * Ψ0 η) ξ
    rw [e, h.deriv, hsol ξ t ht]
  · -- (ii) (7.2)
    set E := exp (-(D ^ 2) * t)
    set Hxx := heatSolXX g
    set Hxxx := heatSolXXX g
    have hHx := fun x ↦ hasDerivAt_heatSol_x hg hD0 hgb (x0 := x) ht
    have hHxx := fun x ↦ hasDerivAt_heatSol_xx hg hD0 hgb (x0 := x) ht
    have hHxxx := hasDerivAt_heatSol_xxx hg hD0 hgb (x0 := ξ) ht
    have hHt := hasDerivAt_heatSol_t hg hD0 hgb (x := ξ) ht
    have hHxt := hasDerivAt_heatSolX_t hg hD0 hgb (x := ξ) ht
    have hf : (fun ξ' ↦ solII vp vm ψ0 ξ' t)
        = fun ξ' ↦ E * (deriv S ξ' * H ξ' t + S ξ' * Hx ξ' t) := funext fun ξ' ↦ hsol ξ' t ht
    have hx1 : ∀ x, HasDerivAt (fun ξ' ↦ solII vp vm ψ0 ξ' t)
        (E * ((deriv (deriv S) x * H x t + deriv S x * Hx x t)
          + (deriv S x * Hx x t + S x * Hxx x t))) x := by
      intro x
      rw [hf]
      exact (((hS2d x).mul (hHx x)).add ((hSd x).mul (hHxx x))).const_mul E
    have hd1 : (fun x ↦ dξ (solII vp vm ψ0) x t)
        = fun x ↦ E * ((deriv (deriv S) x * H x t + deriv S x * Hx x t)
          + (deriv S x * Hx x t + S x * Hxx x t)) :=
      funext fun x ↦ (hx1 x).deriv
    have hx2 : HasDerivAt (fun x ↦ E * ((deriv (deriv S) x * H x t + deriv S x * Hx x t)
          + (deriv S x * Hx x t + S x * Hxx x t)))
        (E * (((deriv U ξ * deriv S ξ + U ξ * deriv (deriv S) ξ - D ^ 2 * deriv S ξ) * H ξ t
          + deriv (deriv S) ξ * Hx ξ t) + (deriv (deriv S) ξ * Hx ξ t + deriv S ξ * Hxx ξ t)
          + ((deriv (deriv S) ξ * Hx ξ t + deriv S ξ * Hxx ξ t)
          + (deriv S ξ * Hxx ξ t + S ξ * Hxxx ξ t)))) ξ :=
      (((((hS3d ξ).mul (hHx ξ)).add ((hS2d ξ).mul (hHxx ξ))).add
        (((hS2d ξ).mul (hHxx ξ)).add ((hSd ξ).mul hHxxx)))).const_mul E
    have hux : HasDerivAt (fun x ↦ U x * solII vp vm ψ0 x t)
        (deriv U ξ * (E * (deriv S ξ * H ξ t + S ξ * Hx ξ t))
          + U ξ * (E * ((deriv (deriv S) ξ * H ξ t + deriv S ξ * Hx ξ t)
          + (deriv S ξ * Hx ξ t + S ξ * Hxx ξ t)))) ξ := by
      have := (hU' ξ).mul (hx1 ξ)
      rwa [hsol ξ t ht] at this
    have htd : HasDerivAt (fun τ ↦ exp (-(D ^ 2) * τ) * (deriv S ξ * H ξ τ + S ξ * Hx ξ τ))
        (E * (-(D ^ 2)) * (deriv S ξ * H ξ t + S ξ * Hx ξ t)
          + E * (deriv S ξ * Hxx ξ t + S ξ * Hxxx ξ t)) t := by
      have h := (((hasDerivAt_id' t).const_mul (-(D ^ 2))).exp).mul
        ((hHt.const_mul (deriv S ξ)).add (hHxt.const_mul (S ξ)))
      convert h using 1
      simp only [E, Pi.add_apply, H, Hx, Hxx, Hxxx]; ring
    have ht1 := htd.congr_of_eventuallyEq (f₁ := fun τ ↦ solII vp vm ψ0 ξ τ)
      ((eventually_gt_nhds ht).mono fun τ hτ ↦ hsol ξ τ hτ)
    rw [dt, ht1.deriv, dξ, hd1, hx2.deriv, dξ, hux.deriv]
    have h1 := hs1 ξ
    have h2 := hs2 ξ
    have hu := hU2 ξ
    change deriv S ξ = 1 / 2 * U ξ * S ξ at h1
    change deriv (deriv S) ξ - U ξ * deriv S ξ + D ^ 2 * S ξ = 0 at h2
    rw [hDD] at hu
    linear_combination (E * Hx ξ t) * (-3 * h2 + (S ξ / 2) * hu - U ξ * h1)
      + (E * Hxx ξ t) * (-2 * h1)
  · -- (iii) 初期条件
    intro hψc ξ
    -- $\Psi_0' = \psi_0$
    have hΨd : ∀ η, HasDerivAt Ψ0 (ψ0 η) η := by
      intro η
      have e : Ψ0 = fun u ↦ (∫ ζ in Iic 0, ψ0 ζ) + ∫ ζ in (0 : ℝ)..u, ψ0 ζ := funext fun u ↦ by
        simp only [Ψ0]
        rw [← intervalIntegral.integral_Iic_sub_Iic hint.integrableOn hint.integrableOn]; ring
      rw [e]
      exact ((hψc.integral_hasStrictDerivAt 0 η).hasDerivAt).const_add _
    have hsinh : ∀ η, |sinh (D * η)| ≤ cosh (D * η) := fun η ↦ by
      rw [abs_le, sinh_eq, cosh_eq]
      constructor <;> linarith [exp_pos (D * η), exp_pos (-(D * η))]
    -- $g_s(\eta) = \sinh(d\eta)\,\Psi_0(\eta)$, $k(\eta) = \cosh(d\eta)\,\psi_0(\eta)$
    set gs := fun η ↦ sinh (D * η) * Ψ0 η
    have hgsc : Continuous gs :=
      (continuous_sinh.comp (continuous_const.mul continuous_id)).mul hΨc
    have hgsb : ∀ η, |gs η| ≤ M * exp (D * |η|) := by
      intro η
      simp only [gs]
      rw [abs_mul, mul_comm M]
      exact mul_le_mul ((hsinh η).trans (hcosh η)) (hΨb η) (abs_nonneg _) (exp_pos _).le
    set k := fun η ↦ cosh (D * η) * ψ0 η
    have hkc : Continuous k := (continuous_cosh.comp (continuous_const.mul continuous_id)).mul hψc
    have hgd : ∀ η, HasDerivAt g (D * gs η + k η) η := by
      intro η
      have h1 : HasDerivAt (fun η ↦ cosh (D * η)) (sinh (D * η) * D) η := by
        simpa using ((hasDerivAt_id η).const_mul D).cosh
      exact (h1.mul (hΨd η)).congr_deriv (by simp only [gs, k]; ring)
    -- $\Gamma(\xi - \eta, t)\cosh(d\eta) \le (4\pi t)^{-1/2}e^{d^2 t}e^{d|\xi|}$
    have hexp : ∀ η, exp (D * |η|) ≤ exp (D * |ξ|) * exp (D * |ξ - η|) := fun η ↦ by
      rw [← exp_add]
      refine exp_le_exp.mpr ?_
      have : |η| ≤ |ξ| + |ξ - η| := by
        have := abs_sub_abs_le_abs_sub ξ (ξ - η)
        have e : ξ - (ξ - η) = η := by ring
        rw [e] at this
        linarith [abs_sub_comm η ξ, abs_sub_abs_le_abs_sub η ξ, abs_add_le (η - ξ) ξ,
          show η - ξ + ξ = η by ring, abs_sub_comm ξ η]
      nlinarith
    have hΓ0 : ∀ z τ, 0 < τ → 0 ≤ heatKernel z τ := fun z τ hτ ↦
      ((prop_heat_basic 0).2.1 z τ hτ).le
    have hker : ∀ τ η, 0 < τ → heatKernel (ξ - η) τ * cosh (D * η)
        ≤ 1 / sqrt (4 * π * τ) * exp (D ^ 2 * τ) * exp (D * |ξ|) := by
      intro τ η hτ
      calc heatKernel (ξ - η) τ * cosh (D * η)
          ≤ heatKernel (ξ - η) τ * (exp (D * |ξ|) * exp (D * |ξ - η|)) :=
            mul_le_mul_of_nonneg_left ((hcosh η).trans (hexp η)) (hΓ0 _ _ hτ)
        _ = 1 / sqrt (4 * π * τ) * exp (-((ξ - η) ^ 2) / (4 * τ) + D * |ξ - η|)
              * exp (D * |ξ|) := by
            simp only [heatKernel]; rw [exp_add]; ring
        _ ≤ 1 / sqrt (4 * π * τ) * exp (D ^ 2 * τ) * exp (D * |ξ|) := by
            gcongr
            rw [div_add' _ _ _ (by positivity), div_le_iff₀ (by positivity)]
            have := sq_abs (ξ - η)
            nlinarith [sq_nonneg (|ξ - η| - 2 * D * τ)]
    -- $\Gamma(\xi - \eta, t)\,k(\eta)$ は可積分
    have hkint : ∀ τ, 0 < τ → Integrable (fun η ↦ heatKernel (ξ - η) τ * k η) := by
      intro τ hτ
      refine (hint.abs.const_mul (1 / sqrt (4 * π * τ) * exp (D ^ 2 * τ) * exp (D * |ξ|))).mono'
        ((continuous_heatKernel_sub_left _ _).mul hkc).aestronglyMeasurable
        (Eventually.of_forall fun η ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΓ0 _ _ hτ)]
      simp only [k]
      rw [abs_mul, abs_of_pos (cosh_pos _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hker τ η hτ) (abs_nonneg _)
    -- 部分積分: $H_x = d\,H[g_s] + \int\Gamma k$
    have hsymm : ∀ τ, (fun η ↦ heatKernel (ξ - η) τ) = fun η ↦ heatKernel (η - ξ) τ :=
      fun τ ↦ funext fun η ↦ by simp only [heatKernel]; ring_nf
    have hibp : ∀ τ, 0 < τ → Hx ξ τ = D * heatSol gs ξ τ + ∫ η, heatKernel (ξ - η) τ * k η := by
      intro τ hτ
      obtain ⟨i1, i2⟩ := integrable_heatSol hg hD0 hgb (x := ξ) hτ
      have i3 := (integrable_heatSol hgsc.measurable hD0 hgsb (x := ξ) hτ).1
      have hv : ∀ η, HasDerivAt (fun η ↦ heatKernel (ξ - η) τ)
          (heatKernel (ξ - η) τ * (2 * (ξ - η) / (4 * τ))) η := by
        intro η
        rw [hsymm]
        refine (hasDerivAt_heatKernel_x ξ τ η).congr_deriv ?_
        rw [← congr_fun (hsymm τ) η]
        ring
      have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := g)
        (v := fun η ↦ heatKernel (ξ - η) τ) (u' := fun η ↦ D * gs η + k η)
        (v' := fun η ↦ heatKernel (ξ - η) τ * (2 * (ξ - η) / (4 * τ)))
        (fun η _ ↦ hgd η) (fun η _ ↦ hv η)
        (i2.neg.congr (Eventually.of_forall fun η ↦ by
          simp only [Pi.mul_apply, Pi.neg_apply]; ring))
        (((i3.const_mul D).add (hkint τ hτ)).congr
          (Eventually.of_forall fun η ↦ by simp only [Pi.mul_apply, Pi.add_apply]; ring))
        (i1.congr (Eventually.of_forall fun η ↦ by simp only [Pi.mul_apply]; ring))
      have e1 : Hx ξ τ = -∫ η, g η * (heatKernel (ξ - η) τ * (2 * (ξ - η) / (4 * τ))) := by
        simp only [Hx, heatSolX]
        rw [← integral_neg]
        congr 1; funext η; ring
      rw [e1, h, neg_neg]
      simp only [heatSol]
      rw [← integral_const_mul, ← integral_add (i3.const_mul D) (hkint τ hτ)]
      congr 1; funext η; ring
    -- 近傍部分と遠方部分に分ける
    set s := Metric.closedBall ξ 1
    have hsm : MeasurableSet s := Metric.isClosed_closedBall.measurableSet
    set k1 := s.indicator k
    set k2 := sᶜ.indicator k
    obtain ⟨K, hK⟩ := (isCompact_closedBall ξ 1).exists_bound_of_continuousOn hkc.continuousOn
    have hk1b : ∀ y, |k1 y| ≤ K * exp (0 * |y|) := fun y ↦ by
      rw [zero_mul, exp_zero, mul_one]
      by_cases hy : y ∈ s
      · simp only [k1, indicator_of_mem hy]; exact hK y hy
      · simp only [k1, indicator_of_notMem hy, abs_zero]
        exact (abs_nonneg _).trans (hK ξ (Metric.mem_closedBall_self zero_le_one))
    have hk1m : Measurable k1 := hkc.measurable.indicator hsm
    have hk1c : ContinuousAt k1 ξ := by
      refine hkc.continuousAt.congr ?_
      filter_upwards [Metric.closedBall_mem_nhds ξ one_pos] with y hy
      exact (indicator_of_mem hy k).symm
    have hJ1 := heatSol_tendsto hk1m le_rfl hk1b hk1c
    rw [show k1 ξ = k ξ from indicator_of_mem (Metric.mem_closedBall_self zero_le_one) k] at hJ1
    have hsplit : ∀ τ, 0 < τ → ∫ η, heatKernel (ξ - η) τ * k η
        = heatSol k1 ξ τ + ∫ η, heatKernel (ξ - η) τ * k2 η := by
      intro τ hτ
      have hm : ∀ (u : Set ℝ), MeasurableSet u →
          Integrable (fun η ↦ heatKernel (ξ - η) τ * u.indicator k η) := fun u hu ↦
        (hkint τ hτ).norm.mono' ((continuous_heatKernel_sub_left _ _).aestronglyMeasurable.mul
          (hkc.measurable.indicator hu).aestronglyMeasurable)
          (Eventually.of_forall fun η ↦ by
            rw [norm_mul, norm_mul]
            exact mul_le_mul_of_nonneg_left (norm_indicator_le_norm_self _ _) (norm_nonneg _))
      simp only [heatSol]
      rw [← integral_add (hm s hsm) (hm sᶜ hsm.compl)]
      congr 1; funext η
      rw [← mul_add]
      congr 1
      exact (congr_fun (indicator_self_add_compl s k) η).symm
    -- 遠方部分: $|\xi - \eta| \ge 1$, $4dt \le 1$ で $\Gamma\cosh(d\eta) \le 2e^{d(|\xi| + 1)}\sqrt t$
    have hfar : ∀ τ η, 0 < τ → 4 * D * τ ≤ 1 → 1 ≤ |ξ - η| →
        heatKernel (ξ - η) τ * cosh (D * η) ≤ 2 * exp (D * (|ξ| + 1)) * sqrt τ := by
      intro τ η hτ hτ1 hz
      have hs : 0 < sqrt (4 * π * τ) := sqrt_pos.mpr (by positivity)
      have hsτ : 0 < sqrt τ := sqrt_pos.mpr hτ
      have hsq : sqrt τ * sqrt τ = τ := mul_self_sqrt hτ.le
      have h4 : 2 * sqrt τ ≤ sqrt (4 * π * τ) := by
        rw [show 4 * π * τ = (2 * sqrt τ) ^ 2 * π by rw [mul_pow, sq_sqrt hτ.le]; ring]
        rw [sqrt_mul (by positivity), sqrt_sq (by positivity)]
        have : 1 ≤ sqrt π := by
          rw [show (1 : ℝ) = sqrt 1 by simp]; exact sqrt_le_sqrt (by linarith [two_le_pi])
        nlinarith
      have he : exp (-(1 / (4 * τ))) ≤ 4 * τ := by
        have := add_one_le_exp (1 / (4 * τ))
        rw [exp_neg, inv_le_comm₀ (exp_pos _) (by positivity)]
        rw [one_div] at this ⊢
        linarith
      calc heatKernel (ξ - η) τ * cosh (D * η)
          ≤ heatKernel (ξ - η) τ * (exp (D * |ξ|) * exp (D * |ξ - η|)) :=
            mul_le_mul_of_nonneg_left ((hcosh η).trans (hexp η)) (hΓ0 _ _ hτ)
        _ = 1 / sqrt (4 * π * τ) * exp (-((ξ - η) ^ 2) / (4 * τ) + D * |ξ - η|)
              * exp (D * |ξ|) := by
            simp only [heatKernel]; rw [exp_add]; ring
        _ ≤ 1 / sqrt (4 * π * τ) * (exp D * exp (-(1 / (4 * τ)))) * exp (D * |ξ|) := by
            rw [← exp_add]
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
              (by positivity)) (exp_pos _).le
            rw [div_add' _ _ _ (by positivity), div_le_iff₀ (by positivity)]
            have e : (D + -(1 / (4 * τ))) * (4 * τ) = 4 * D * τ - 1 := by field_simp; ring
            rw [e]
            have := sq_abs (ξ - η)
            nlinarith [mul_nonneg (sub_nonneg.mpr hz)
              (show 0 ≤ 1 + |ξ - η| - 4 * D * τ by linarith)]
        _ ≤ 1 / sqrt (4 * π * τ) * (exp D * (4 * τ)) * exp (D * |ξ|) := by gcongr
        _ = 4 * τ / sqrt (4 * π * τ) * exp (D * (|ξ| + 1)) := by
            rw [mul_add, mul_one, exp_add]; ring
        _ ≤ 2 * sqrt τ * exp (D * (|ξ| + 1)) := by
            gcongr
            rw [div_le_iff₀ hs]
            nlinarith
        _ = 2 * exp (D * (|ξ| + 1)) * sqrt τ := by ring
    have hJ2 : Tendsto (fun τ ↦ ∫ η, heatKernel (ξ - η) τ * k2 η) (𝓝[>] 0) (𝓝 0) := by
      set B := 2 * exp (D * (|ξ| + 1))
      have hlim : Tendsto (fun τ ↦ B * M * sqrt τ) (𝓝[>] 0) (𝓝 0) := by
        have h := ((continuous_sqrt.tendsto 0).const_mul (B * M)).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using h
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (4 * D) by positivity)] with τ ⟨hτ, hτ1⟩
      have hτ1' : 4 * D * τ ≤ 1 := by
        rw [lt_div_iff₀ (by positivity)] at hτ1; linarith
      have hb : ∀ η, ‖heatKernel (ξ - η) τ * k2 η‖ ≤ B * sqrt τ * |ψ0 η| := by
        intro η
        by_cases hη : η ∈ s
        · simp only [k2, indicator_of_notMem (show η ∉ sᶜ from fun h ↦ h hη), mul_zero, norm_zero]
          positivity
        · have hz : 1 ≤ |ξ - η| := by
            simp only [s, Metric.mem_closedBall, Real.dist_eq, not_le] at hη
            rw [abs_sub_comm]; exact hη.le
          simp only [k2, indicator_of_mem (show η ∈ sᶜ from hη), k]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hΓ0 _ _ hτ),
            abs_of_pos (cosh_pos _), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hfar τ η hτ hτ1' hz) (abs_nonneg _)
      refine (norm_integral_le_of_norm_le (hint.abs.const_mul _) (Eventually.of_forall hb)).trans ?_
      rw [integral_const_mul]
      apply le_of_eq; ring
    -- まとめ
    have hE : Tendsto (fun τ ↦ exp (-(D ^ 2) * τ)) (𝓝[>] 0) (𝓝 1) := by
      have : Continuous (fun τ ↦ exp (-(D ^ 2) * τ)) := by fun_prop
      have h := this.tendsto 0
      simp only [mul_zero, exp_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hH := heatSol_tendsto hg hD0 hgb (hgc.continuousAt (x := ξ))
    have hHs := heatSol_tendsto hgsc.measurable hD0 hgsb (hgsc.continuousAt (x := ξ))
    have hlim := hE.mul ((hH.const_mul (deriv S ξ)).add
      ((((hHs.const_mul D).add hJ1).add hJ2).const_mul (S ξ)))
    have hUξ : U ξ = -(2 * D) * (sinh (D * ξ) / cosh (D * ξ)) := by
      rw [← tanh_eq_sinh_div_cosh]; simp only [U, coefU, D, d]; ring
    have e : 1 * (deriv S ξ * g ξ + S ξ * (D * gs ξ + k ξ + 0)) = ψ0 ξ := by
      rw [hs1, hUξ]
      simp only [g, gs, k, S]
      field_simp [(cosh_pos (D * ξ)).ne']
      ring
    rw [e] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [hsol ξ τ hτ, hibp τ hτ, hsplit τ hτ]
    simp only [H]
    ring

end Nishihara
