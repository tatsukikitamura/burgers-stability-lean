module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Nishihara.Perturbation
public import Nishihara.TravelingWave

/-!
# 第 5・7・8 章の残りの命題

* 第 5 章 命題 `prop:x0`（質量ゼロ条件 (4.3) による $x_0$ の決定）
* 第 7 章 $U = V - s$ の明示形 (6.5) と (6.4)
* 第 8 章 命題 `prop:hopf-converse`（逆向きの帰着）

すべて証明済み。
-/

@[expose] public section

open Set Filter Topology Function Real MeasureTheory
open scoped ContDiff

namespace Nishihara

/-- $\frac{1}{\cosh y} \le \frac{4}{1 + y^2}$
（$\cosh y \ge \frac{e^{|y|}}{2} \ge \frac{1 + |y| + y^2/2}{2}$ から）。 -/
theorem inv_cosh_le (y : ℝ) : 1 / cosh y ≤ 4 / (1 + y ^ 2) := by
  have h1 : 1 + |y| + |y| ^ 2 / 2 ≤ exp |y| := quadratic_le_exp_of_nonneg (abs_nonneg y)
  have h2 : exp |y| / 2 ≤ cosh y := by
    rw [← cosh_abs, cosh_eq]
    have := exp_pos (-|y|)
    linarith
  rw [sq_abs] at h1
  rw [div_le_div_iff₀ (cosh_pos y) (by positivity)]
  have := abs_nonneg y
  linarith

/-- $\int_{-\infty}^{\infty}\bigl(\tanh(k(x - b)) - \tanh(k(x - a))\bigr)\,\dd x = 2(a - b)$
（$k > 0$）。被積分関数は可積分。 -/
theorem integral_tanh_shift {k : ℝ} (hk : 0 < k) (a b : ℝ) :
    Integrable (fun x ↦ tanh (k * (x - b)) - tanh (k * (x - a))) ∧
    ∫ x, (tanh (k * (x - b)) - tanh (k * (x - a))) = 2 * (a - b) := by
  set c := k * (a - b) with hc
  have hu : ∀ x, k * (x - b) = k * (x - a) + c := fun x ↦ by rw [hc]; ring
  -- $\tanh(v + c) - \tanh v = \frac{\sinh c}{\cosh(v + c)\cosh v}$
  have hdiff : ∀ v, tanh (v + c) - tanh v = sinh c / (cosh (v + c) * cosh v) := by
    intro v
    have h1 : sinh c = sinh (v + c) * cosh v - cosh (v + c) * sinh v := by
      rw [← sinh_sub, add_sub_cancel_left]
    have := (cosh_pos (v + c)).ne'
    have := (cosh_pos v).ne'
    rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, h1]
    field_simp
  -- $\cosh c + \sinh c\tanh v = \frac{\cosh(v + c)}{\cosh v}$
  have hP : ∀ v, cosh c + sinh c * tanh v = cosh (v + c) / cosh v := by
    intro v
    have := (cosh_pos v).ne'
    rw [tanh_eq_sinh_div_cosh, cosh_add]
    field_simp
  -- 可積分性: $|\tanh(k(x - b)) - \tanh(k(x - a))| \le \frac{4|\sinh c|}{1 + k^2(x - a)^2}$
  have htc : Continuous tanh := contDiff_tanh.continuous
  have hmeas : AEStronglyMeasurable (fun x ↦ tanh (k * (x - b)) - tanh (k * (x - a))) volume :=
    ((htc.comp (continuous_const.mul (continuous_id.sub continuous_const))).sub
      (htc.comp (continuous_const.mul (continuous_id.sub continuous_const)))).aestronglyMeasurable
  have hbound : Integrable (fun x ↦ |sinh c| * 4 * (1 + (k * (x - a)) ^ 2)⁻¹) :=
    ((integrable_inv_one_add_sq.comp_mul_left' hk.ne').comp_sub_right a).const_mul _
  have hb : ∀ x, ‖tanh (k * (x - b)) - tanh (k * (x - a))‖
      ≤ |sinh c| * 4 * (1 + (k * (x - a)) ^ 2)⁻¹ := by
    intro x
    rw [hu x, hdiff, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos (cosh_pos _) (cosh_pos _))]
    have h1 := inv_cosh_le (k * (x - a))
    have h2 : 1 ≤ cosh (k * (x - a) + c) := one_le_cosh _
    have h3 := cosh_pos (k * (x - a))
    calc |sinh c| / (cosh (k * (x - a) + c) * cosh (k * (x - a)))
        ≤ |sinh c| / cosh (k * (x - a)) := by
          gcongr
          nlinarith
      _ = |sinh c| * (1 / cosh (k * (x - a))) := by ring
      _ ≤ |sinh c| * (4 / (1 + (k * (x - a)) ^ 2)) := by gcongr
      _ = |sinh c| * 4 * (1 + (k * (x - a)) ^ 2)⁻¹ := by ring
  have hint : Integrable (fun x ↦ tanh (k * (x - b)) - tanh (k * (x - a))) :=
    hbound.mono' hmeas (Eventually.of_forall hb)
  -- 原始関数 $\frac1k\log\bigl(\cosh c + \sinh c\tanh(k(x - a))\bigr)$
  have hG : ∀ x, HasDerivAt (fun x ↦ 1 / k * log (cosh c + sinh c * tanh (k * (x - a))))
      (tanh (k * (x - b)) - tanh (k * (x - a))) x := by
    intro x
    have hv := (hasDerivAt_tanh (k * (x - a))).comp x (((hasDerivAt_id' x).sub_const a).const_mul k)
    have hpos : 0 < cosh c + sinh c * tanh (k * (x - a)) := by
      rw [hP]; exact div_pos (cosh_pos _) (cosh_pos _)
    have h : HasDerivAt (fun x ↦ 1 / k * log (cosh c + sinh c * tanh (k * (x - a)))) _ x :=
      (((hv.const_mul (sinh c)).const_add (cosh c)).log hpos.ne').const_mul (1 / k)
    refine h.congr_deriv ?_
    simp only [comp_apply]
    rw [hu x, hdiff, hP]
    have := (cosh_pos (k * (x - a))).ne'
    have := (cosh_pos (k * (x - a) + c)).ne'
    simp only [tanh_eq_sinh_div_cosh]
    field_simp
    rw [cosh_sq_sub_sinh_sq, mul_one]
  have hlin_top : Tendsto (fun x ↦ k * (x - a)) atTop atTop :=
    tendsto_atTop_atTop.2 fun M ↦ ⟨a + M / k, fun x hx ↦ by
      calc M = k * (M / k) := by field_simp
        _ ≤ k * (x - a) := by gcongr; linarith⟩
  have hlin_bot : Tendsto (fun x ↦ k * (x - a)) atBot atBot :=
    tendsto_atBot_atBot.2 fun M ↦ ⟨a + M / k, fun x hx ↦ by
      calc k * (x - a) ≤ k * (M / k) := by gcongr; linarith
        _ = M := by field_simp⟩
  have htop : Tendsto (fun x ↦ 1 / k * log (cosh c + sinh c * tanh (k * (x - a)))) atTop
      (𝓝 (a - b)) := by
    have h := ((tendsto_const_nhds (x := cosh c)).add
      ((tendsto_const_nhds (x := sinh c)).mul (tendsto_tanh_atTop.comp hlin_top))).log
      (by rw [mul_one, cosh_add_sinh]; exact (exp_pos c).ne') |>.const_mul (1 / k)
    simp only [comp_apply] at h
    convert h using 2
    rw [mul_one, cosh_add_sinh, log_exp, hc]
    field_simp
  have hbot : Tendsto (fun x ↦ 1 / k * log (cosh c + sinh c * tanh (k * (x - a)))) atBot
      (𝓝 (b - a)) := by
    have h := ((tendsto_const_nhds (x := cosh c)).add
      ((tendsto_const_nhds (x := sinh c)).mul (tendsto_tanh_atBot.comp hlin_bot))).log
      (by rw [mul_neg_one, ← sub_eq_add_neg, cosh_sub_sinh]; exact (exp_pos _).ne')
      |>.const_mul (1 / k)
    simp only [comp_apply] at h
    convert h using 2
    rw [mul_neg_one, ← sub_eq_add_neg, cosh_sub_sinh, log_exp, hc]
    field_simp
    ring
  refine ⟨hint, ?_⟩
  rw [integral_of_hasDerivAt_of_tendsto hG hint hbot htop]
  ring

/-- 命題 `prop:x0`. $v_0 - V(\,\cdot\,; x_0)$ がある一つの $x_0$ について可積分ならば、
質量ゼロ条件 (4.3) $\int_{-\infty}^{\infty}\bigl(v_0(x) - V(x)\bigr)\,\dd x = 0$ を満たす $x_0$ が
ただ一つ存在する。 -/
theorem prop_x0 {vp vm ε : ℝ} {v0 : ℝ → ℝ} (hε : 0 < ε) (hv : vp < vm)
    (hint : ∃ a, Integrable (fun x ↦ v0 x - travelingWave vp vm ε a x)) :
    ∃! x0 : ℝ, ∫ x, (v0 x - travelingWave vp vm ε x0 x) = 0 := by
  obtain ⟨a, ha⟩ := hint
  have hk : 0 < (vm - vp) / (4 * ε) := div_pos (by linarith) (by positivity)
  have hvm : vm - vp ≠ 0 := (sub_pos.mpr hv).ne'
  -- $x_0 \mapsto \int(v_0 - V(\cdot; x_0))$ は傾き $-(v_- - v_+)$ の一次関数
  have hI : ∀ b, ∫ x, (v0 x - travelingWave vp vm ε b x)
      = (∫ x, (v0 x - travelingWave vp vm ε a x)) - (vm - vp) * (b - a) := by
    intro b
    obtain ⟨hg, hgi⟩ := integral_tanh_shift hk a b
    have he : (fun x ↦ v0 x - travelingWave vp vm ε b x)
        = fun x ↦ (v0 x - travelingWave vp vm ε a x) + (vm - vp) / 2
          * (tanh ((vm - vp) / (4 * ε) * (x - b)) - tanh ((vm - vp) / (4 * ε) * (x - a))) := by
      funext x
      simp only [travelingWave]
      ring
    rw [he, integral_add ha (hg.const_mul _), integral_const_mul, hgi]
    ring
  refine ⟨a + (∫ x, (v0 x - travelingWave vp vm ε a x)) / (vm - vp), ?_, fun y hy ↦ ?_⟩
  · dsimp only
    rw [hI]
    field_simp
    ring
  · dsimp only at hy
    rw [hI] at hy
    have : y - a = (∫ x, (v0 x - travelingWave vp vm ε a x)) / (vm - vp) := by
      rw [eq_div_iff hvm]
      linear_combination -hy
    linarith

/-- 正規化 $\varepsilon = 1$, $x_0 = 0$ の下の $U$ の明示形 (6.5):
$U(\xi) = -\frac{v_- - v_+}{2}\tanh\left(\frac{v_- - v_+}{4}\xi\right)$。 -/
noncomputable def coefU (vp vm ξ : ℝ) : ℝ := -(vm - vp) / 2 * tanh ((vm - vp) / 4 * ξ)

/-- $U'(\xi) = -\frac{v_- - v_+}{2}\cdot\frac{v_- - v_+}{4}
\left(1 - \tanh^2\left(\frac{v_- - v_+}{4}\xi\right)\right)$。 -/
theorem hasDerivAt_coefU (vp vm ξ : ℝ) : HasDerivAt (coefU vp vm)
    (-(vm - vp) / 2 * ((vm - vp) / 4) * (1 - tanh ((vm - vp) / 4 * ξ) ^ 2)) ξ := by
  have h := ((hasDerivAt_tanh ((vm - vp) / 4 * ξ)).comp ξ
    ((hasDerivAt_id ξ).const_mul ((vm - vp) / 4))).const_mul (-(vm - vp) / 2)
  convert h using 1
  · funext y
    simp only [coefU, comp_apply]
  · ring

/-- 第 7 章の命題. 正規化 $\varepsilon = 1$, $x_0 = 0$ の下で $U = V - s$ は明示形 (6.5) で表され、
(6.4) $U'' = UU'$, $2U' = U^2 - \left(\frac{v_- - v_+}{2}\right)^2$ を満たす。 -/
theorem prop_U (vp vm : ℝ) :
    (∀ ξ, travelingWave vp vm 1 0 ξ - (vp + vm) / 2 = coefU vp vm ξ) ∧
    (∀ ξ, deriv (deriv (coefU vp vm)) ξ = coefU vp vm ξ * deriv (coefU vp vm) ξ) ∧
    (∀ ξ, 2 * deriv (coefU vp vm) ξ = coefU vp vm ξ ^ 2 - ((vm - vp) / 2) ^ 2) := by
  set a := vm - vp with ha
  -- (6.5): $\varepsilon = 1$, $x_0 = 0$ を (3.5) に代入して $s = \frac{v_+ + v_-}{2}$ を引く
  have h25 : ∀ ξ, travelingWave vp vm 1 0 ξ - (vp + vm) / 2 = coefU vp vm ξ := by
    intro ξ
    simp only [travelingWave, coefU, mul_one, sub_zero]
    ring
  have hU1 := hasDerivAt_coefU vp vm
  have hd1 : deriv (coefU vp vm) = fun ξ ↦ -a / 2 * (a / 4) * (1 - tanh (a / 4 * ξ) ^ 2) :=
    funext fun ξ ↦ (hU1 ξ).deriv
  -- $U'' = -\frac{a}{2}\cdot\frac{a}{4}\cdot\bigl(-2\tanh(\frac{a}{4}\xi)\bigr)
  -- \cdot\frac{a}{4}\bigl(1 - \tanh^2(\frac{a}{4}\xi)\bigr)$
  have hU2 : ∀ ξ, HasDerivAt (deriv (coefU vp vm))
      (-a / 2 * (a / 4) *
        (-(2 * tanh (a / 4 * ξ) * ((1 - tanh (a / 4 * ξ) ^ 2) * (a / 4))))) ξ := by
    intro ξ
    rw [hd1]
    have ht := (hasDerivAt_tanh (a / 4 * ξ)).comp ξ ((hasDerivAt_id ξ).const_mul (a / 4))
    have h := ((ht.pow 2).const_sub 1).const_mul (-a / 2 * (a / 4))
    convert h using 1
    · rfl
    · simp only [comp_apply]
      ring
  refine ⟨h25, fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · -- (6.4) 前半 $U'' = UU'$
    rw [(hU2 ξ).deriv, hd1]
    simp only [coefU]
    ring
  · -- (6.4) 後半 $2U' = U^2 - (a/2)^2$
    rw [hd1]
    simp only [coefU]
    ring

/-- 命題 `prop:hopf-converse`. $u$ を (6.1) の解とし、$\xi \to -\infty$ で $u \to 0$,
$u_\xi \to 0$ とする。このとき
$\phi(\xi, t) := \exp\left(-\frac12\int_{-\infty}^{\xi} u(\zeta, t)\,\dd\zeta\right)$
は正値であり、$\phi_t - \phi_{\xi\xi} + U\phi_\xi = 0$, $u = -2\phi_\xi/\phi$ が成り立つ。

卒論で暗に用いている「積分が意味をもつこと」「積分記号下で $t$ 微分できること」「$U$ が有界」を
仮定として明示する。 -/
theorem prop_hopf_converse {U : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hU : Differentiable ℝ U) (hUb : ∃ M, ∀ ξ, |U ξ| ≤ M)
    (hu : ContDiffOn ℝ ∞ (uncurry u) upperHalf)
    (h21 : ∀ ξ t, 0 < t →
      dt u ξ t - dξ (dξ u) ξ t + dξ (fun ξ t ↦ u ξ t ^ 2 / 2 + U ξ * u ξ t) ξ t = 0)
    (hlim : ∀ t, 0 < t → Tendsto (fun ξ ↦ u ξ t) atBot (𝓝 0))
    (hlimξ : ∀ t, 0 < t → Tendsto (fun ξ ↦ dξ u ξ t) atBot (𝓝 0))
    (hint : ∀ ξ t, 0 < t → IntegrableOn (fun ζ ↦ u ζ t) (Iic ξ))
    (hintt : ∀ ξ t, 0 < t → IntegrableOn (fun ζ ↦ dt u ζ t) (Iic ξ))
    (hdiff : ∀ ξ t, 0 < t →
      HasDerivAt (fun τ ↦ ∫ ζ in Iic ξ, u ζ τ) (∫ ζ in Iic ξ, dt u ζ t) t) :
    let φ : ℝ → ℝ → ℝ := fun ξ t ↦ exp (-(1 / 2) * ∫ ζ in Iic ξ, u ζ t)
    (∀ ξ t, 0 < φ ξ t) ∧
    (∀ ξ t, 0 < t → dt φ ξ t - dξ (dξ φ) ξ t + U ξ * dξ φ ξ t = 0) ∧
    (∀ ξ t, 0 < t → u ξ t = -2 * dξ φ ξ t / φ ξ t) := by
  intro φ
  have hpos : ∀ ξ t, 0 < φ ξ t := fun ξ t ↦ exp_pos _
  -- 各 $t > 0$ で $u(\cdot, t)$, $u_\xi(\cdot, t)$ は微分可能
  have hux : ∀ ξ t, 0 < t → HasDerivAt (fun η ↦ u η t) (dξ u ξ t) ξ :=
    fun ξ t ht ↦ hasDerivAt_dξ hu isOpen_upperHalf (show (0 : ℝ) < t from ht)
  have huxx : ∀ ξ t, 0 < t → HasDerivAt (fun η ↦ dξ u η t) (dξ (dξ u) ξ t) ξ :=
    fun ξ t ht ↦ hasDerivAt_dξ (contDiffOn_dξ hu isOpen_upperHalf) isOpen_upperHalf
      (show (0 : ℝ) < t from ht)
  -- $\frac{\partial}{\partial\xi}\int_{-\infty}^{\xi} u = u$
  have hw : ∀ ξ t, 0 < t → HasDerivAt (fun η ↦ ∫ ζ in Iic η, u ζ t) (u ξ t) ξ := by
    intro ξ t ht
    have hc : Continuous (fun η ↦ u η t) :=
      continuous_iff_continuousAt.mpr fun η ↦ (hux η t ht).continuousAt
    have hsplit : ∀ η, ∫ ζ in Iic η, u ζ t = (∫ ζ in Iic 0, u ζ t) + ∫ ζ in (0)..η, u ζ t := by
      intro η
      rw [← intervalIntegral.integral_Iic_sub_Iic (hint 0 t ht) (hint η t ht)]
      ring
    have h := ((hc.integral_hasStrictDerivAt 0 ξ).hasDerivAt).const_add (∫ ζ in Iic 0, u ζ t)
    exact h.congr_of_eventuallyEq (Eventually.of_forall hsplit)
  -- $\phi_\xi = -\frac12 u\phi$
  have hφx : ∀ ξ t, 0 < t → HasDerivAt (fun η ↦ φ η t) (-(1 / 2) * u ξ t * φ ξ t) ξ := by
    intro ξ t ht
    have h := ((hw ξ t ht).const_mul (-(1 / 2))).exp
    convert h using 1
    simp only [φ]
    ring
  have hdφ : ∀ ξ t, 0 < t → dξ φ ξ t = -(1 / 2) * u ξ t * φ ξ t :=
    fun ξ t ht ↦ (hφx ξ t ht).deriv
  -- $\phi_{\xi\xi} = -\frac12 u_\xi\phi - \frac12 u\phi_\xi$
  have hdφφ : ∀ ξ t, 0 < t →
      dξ (dξ φ) ξ t = -(1 / 2) * (dξ u ξ t * φ ξ t + u ξ t * (-(1 / 2) * u ξ t * φ ξ t)) := by
    intro ξ t ht
    have he : (fun η ↦ dξ φ η t) = fun η ↦ -(1 / 2) * (u η t * φ η t) :=
      funext fun η ↦ by rw [hdφ η t ht]; ring
    have h := ((hux ξ t ht).mul (hφx ξ t ht)).const_mul (-(1 / 2))
    rw [dξ, he]
    exact h.deriv
  -- $\phi_t = -\frac12\left(\int_{-\infty}^{\xi} u_t\right)\phi$
  have hdt : ∀ ξ t, 0 < t → dt φ ξ t = -(1 / 2) * (∫ ζ in Iic ξ, dt u ζ t) * φ ξ t := by
    intro ξ t ht
    have h := ((hdiff ξ t ht).const_mul (-(1 / 2))).exp
    rw [dt]
    convert h.deriv using 1
    simp only [φ]
    ring
  -- (6.1) を $(-\infty, \xi]$ で積分: $\int_{-\infty}^{\xi} u_t = u_\xi - \frac{u^2}{2} - Uu$
  have hIt : ∀ ξ t, 0 < t →
      ∫ ζ in Iic ξ, dt u ζ t = dξ u ξ t - (u ξ t ^ 2 / 2 + U ξ * u ξ t) := by
    intro ξ t ht
    have hg : ∀ ζ, HasDerivAt (fun η ↦ u η t ^ 2 / 2 + U η * u η t)
        (u ζ t * dξ u ζ t + (deriv U ζ * u ζ t + U ζ * dξ u ζ t)) ζ := by
      intro ζ
      have h := (((hux ζ t ht).pow 2).div_const 2).add
        ((hU ζ).hasDerivAt.mul (hux ζ t ht))
      convert h using 1
      push_cast
      ring
    have hderiv : ∀ ζ ∈ Iic ξ, HasDerivAt (fun η ↦ dξ u η t - (u η t ^ 2 / 2 + U η * u η t))
        (dt u ζ t) ζ := by
      intro ζ _
      have h := (huxx ζ t ht).sub (hg ζ)
      have h2 := h21 ζ t ht
      have hdg : dξ (fun ξ t ↦ u ξ t ^ 2 / 2 + U ξ * u ξ t) ζ t
          = u ζ t * dξ u ζ t + (deriv U ζ * u ζ t + U ζ * dξ u ζ t) := (hg ζ).deriv
      rw [hdg] at h2
      convert h using 1
      linarith
    -- $\xi \to -\infty$ で $u_\xi - \frac{u^2}{2} - Uu \to 0$
    obtain ⟨M, hM⟩ := hUb
    have hUu : Tendsto (fun η ↦ U η * u η t) atBot (𝓝 0) := by
      have h0 : Tendsto (fun η ↦ M * |u η t|) atBot (𝓝 0) := by
        simpa using ((hlim t ht).abs).const_mul M
      refine squeeze_zero_norm (fun η ↦ ?_) h0
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM η) (abs_nonneg _)
    have hf : Tendsto (fun η ↦ dξ u η t - (u η t ^ 2 / 2 + U η * u η t)) atBot (𝓝 0) := by
      have := (hlimξ t ht).sub ((((hlim t ht).pow 2).div_const 2).add hUu)
      simpa using this
    rw [integral_Iic_of_hasDerivAt_of_tendsto' hderiv (hintt ξ t ht) hf, sub_zero]
  refine ⟨hpos, fun ξ t ht ↦ ?_, fun ξ t ht ↦ ?_⟩
  · rw [hdt ξ t ht, hdφφ ξ t ht, hdφ ξ t ht, hIt ξ t ht]
    ring
  · rw [hdφ ξ t ht]
    field_simp [(hpos ξ t).ne']

end Nishihara
