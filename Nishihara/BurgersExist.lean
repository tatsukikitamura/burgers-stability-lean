module

public import Nishihara.HeatSmooth
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# 主定理の解の存在（Hopf–Cole 変換）

有界可測な $v_0$ に対し、$G(y) = \int_0^y v_0$, $g(y) = e^{-G(y)/(2\varepsilon)}$,
$\Phi(x, t) = \int\Gamma(x - y, \varepsilon t)g(y)\,\dd y$ として
$v = -2\varepsilon\Phi_x/\Phi$ が (1.1), (1.2) の解であることを示す。
-/

@[expose] public section

open Set Filter Topology Function Real MeasureTheory
open scoped ContDiff

namespace Nishihara

/-- (1.1), (1.2) の解の意味: $\mathbb{R} \times (0, \infty)$ 上 $C^\infty$ 級で (1.1) を満たし、
有界で、$t \to +0$ で $v_0$ に局所 $L^1$ の意味で近づく。 -/
structure IsBurgersSolution (ε : ℝ) (v0 : ℝ → ℝ) (v : ℝ → ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ (uncurry v) upperHalf
  eq : ∀ x t, 0 < t → dt v x t + dξ (fun x t ↦ v x t ^ 2 / 2) x t = ε * dξ (dξ v) x t
  bdd : ∃ M, ∀ x t, 0 < t → |v x t| ≤ M
  init : ∀ a b, Tendsto (fun t ↦ ∫ x in a..b, |v x t - v0 x|) (𝓝[>] 0) (𝓝 0)

/-- $g(y) = \exp\left(-\frac{1}{2\varepsilon}\int_0^y v_0\right)$。 -/
noncomputable def burgersInit (ε : ℝ) (v0 : ℝ → ℝ) (y : ℝ) : ℝ :=
  exp (-(1 / (2 * ε)) * ∫ z in (0 : ℝ)..y, v0 z)

/-- Hopf–Cole 解 $v = -2\varepsilon\Phi_x/\Phi$,
$\Phi(x, t) = \int\Gamma(x - y, \varepsilon t)g(y)\,\dd y$。 -/
noncomputable def burgersSol (ε : ℝ) (v0 : ℝ → ℝ) (x t : ℝ) : ℝ :=
  -2 * ε * heatSolX (burgersInit ε v0) x (ε * t) / heatSol (burgersInit ε v0) x (ε * t)

/-- $\Gamma(x - y, t)$ の $y$ 微分。 -/
theorem hasDerivAt_heatKernel_sub_right (x t y : ℝ) :
    HasDerivAt (fun y ↦ heatKernel (x - y) t)
      (heatKernel (x - y) t * (2 * (x - y) / (4 * t))) y := by
  have e : (fun y ↦ heatKernel (x - y) t) = fun y ↦ heatKernel (y - x) t :=
    funext fun y ↦ by simp only [heatKernel]; ring_nf
  rw [e]
  refine (hasDerivAt_heatKernel_x x t y).congr_deriv ?_
  rw [show heatKernel (y - x) t = heatKernel (x - y) t by simp only [heatKernel]; ring_nf]
  ring

/-- $\Gamma(x - R, t)e^{L|R|} \to 0$（$R \to \pm\infty$）。 -/
theorem tendsto_heatKernel_mul_exp {x t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L) {l : Filter ℝ}
    (hl : Tendsto (fun R ↦ (x - R) ^ 2) l atTop) :
    Tendsto (fun R ↦ heatKernel (x - R) t * exp (L * |R|)) l (𝓝 0) := by
  obtain ⟨C, β, hβ, hdom⟩ := heat_dom ht L x hL
  have hlim : Tendsto (fun R ↦ C * exp (-β * (x - R) ^ 2)) l (𝓝 0) := by
    have h1 : Tendsto (fun R ↦ -β * (x - R) ^ 2) l atBot :=
      tendsto_neg_atTop_atBot.comp (hl.const_mul_atTop hβ) |>.congr fun R ↦ by simp
    simpa using (tendsto_exp_atBot.comp h1).const_mul C
  refine squeeze_zero (fun R ↦ by
    have := ((prop_heat_basic 0).2.1 (x - R) t ht).le; positivity) (fun R ↦ ?_) hlim
  have h := hdom x t R (by simp) (by linarith) (by linarith)
  have hΓ := ((prop_heat_basic 0).2.1 (x - R) t ht).le
  calc heatKernel (x - R) t * exp (L * |R|)
      ≤ heatKernel (x - R) t * (1 + (x - R) ^ 2) * exp (L * |R|) := by
        gcongr; nlinarith [sq_nonneg (x - R)]
    _ ≤ C * exp (-β * (x - R) ^ 2) := h

section
variable {ε M : ℝ} {v0 : ℝ → ℝ}

theorem intervalIntegrable_of_bdd (hmeas : Measurable v0) (hM : ∀ x, |v0 x| ≤ M) (a b : ℝ) :
    IntervalIntegrable v0 volume a b := by
  rw [intervalIntegrable_iff]
  exact IntegrableOn.of_bound measure_Ioc_lt_top hmeas.aestronglyMeasurable.restrict M
    (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hM x))

theorem locallyIntegrable_of_bdd (hmeas : Measurable v0) (hM : ∀ x, |v0 x| ≤ M) :
    LocallyIntegrable v0 volume := by
  refine (locallyIntegrable_iff).mpr fun K hK ↦ ?_
  exact IntegrableOn.of_bound hK.measure_lt_top hmeas.aestronglyMeasurable.restrict M
    (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hM x))

/-- $|G(y) - G(y')| \le M|y - y'|$。 -/
theorem primitive_lipschitz (hmeas : Measurable v0) (hM : ∀ x, |v0 x| ≤ M) (y y' : ℝ) :
    |(∫ z in (0 : ℝ)..y, v0 z) - ∫ z in (0 : ℝ)..y', v0 z| ≤ M * |y - y'| := by
  rw [intervalIntegral.integral_interval_sub_left (intervalIntegrable_of_bdd hmeas hM 0 y)
    (intervalIntegrable_of_bdd hmeas hM 0 y'), ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦
    (Real.norm_eq_abs _).trans_le (hM x)

theorem continuous_primitive_of_bdd (hmeas : Measurable v0) (hM : ∀ x, |v0 x| ≤ M) :
    Continuous fun y ↦ ∫ z in (0 : ℝ)..y, v0 z :=
  intervalIntegral.continuous_primitive (intervalIntegrable_of_bdd hmeas hM) 0

theorem burgersInit_pos (y : ℝ) : 0 < burgersInit ε v0 y := exp_pos _

theorem continuous_burgersInit (hmeas : Measurable v0) (hM : ∀ x, |v0 x| ≤ M) :
    Continuous (burgersInit ε v0) :=
  continuous_exp.comp (continuous_const.mul (continuous_primitive_of_bdd hmeas hM))

theorem M_nonneg (hM : ∀ x, |v0 x| ≤ M) : 0 ≤ M := (abs_nonneg _).trans (hM 0)

/-- $g(y) \le g(x)e^{L|y - x|}$（$L = M/(2\varepsilon)$）。 -/
theorem burgersInit_le (hε : 0 < ε) (hmeas : Measurable v0) (hM : ∀ x, |v0 x| ≤ M) (x y : ℝ) :
    burgersInit ε v0 y ≤ burgersInit ε v0 x * exp (M / (2 * ε) * |y - x|) := by
  simp only [burgersInit]
  rw [← exp_add]
  refine exp_le_exp.mpr ?_
  have h := primitive_lipschitz hmeas hM y x
  have h1 : 0 < 1 / (2 * ε) := by positivity
  rw [abs_le] at h
  have e : M / (2 * ε) * |y - x| = 1 / (2 * ε) * (M * |y - x|) := by ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h.1 h1.le]

/-- $|g(y)| \le e^{L|y|}$。 -/
theorem burgersInit_bound (hε : 0 < ε) (hmeas : Measurable v0) (hM : ∀ x, |v0 x| ≤ M) (y : ℝ) :
    |burgersInit ε v0 y| ≤ 1 * exp (M / (2 * ε) * |y|) := by
  rw [abs_of_pos (burgersInit_pos y), one_mul]
  have h := burgersInit_le hε hmeas hM 0 y
  simpa [burgersInit] using h

theorem measurable_burgersInit (hmeas : Measurable v0) (hM : ∀ x, |v0 x| ≤ M) :
    Measurable (burgersInit ε v0) :=
  (continuous_burgersInit hmeas hM).measurable


theorem tendsto_sub_sq_atTop (x : ℝ) : Tendsto (fun R ↦ (x - R) ^ 2) atTop atTop := by
  have h : Tendsto (fun R ↦ R - x) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  exact ((tendsto_pow_atTop two_ne_zero).comp h).congr fun R ↦ by simp only [comp_apply]; ring

theorem tendsto_sub_sq_atBot (x : ℝ) : Tendsto (fun R ↦ (x - R) ^ 2) atBot atTop := by
  have h : Tendsto (fun R ↦ x - R) atBot atTop :=
    (tendsto_atTop_add_const_left _ x tendsto_neg_atBot_atTop).congr fun R ↦ by ring
  exact (tendsto_pow_atTop two_ne_zero).comp h

/-- 加重平均の表示: $\Phi_x = -\frac{1}{2\varepsilon}\int\Gamma(x - y, t)v_0(y)g(y)\,\dd y$
（$g' = -\frac{1}{2\varepsilon}v_0 g$ a.e. を使った部分積分）。 -/
theorem heatSolX_burgersInit (hε : 0 < ε) (hmeas : Measurable v0) (hM : ∀ x, |v0 x| ≤ M)
    {x t : ℝ} (ht : 0 < t) :
    heatSolX (burgersInit ε v0) x t
      = -(1 / (2 * ε)) * heatSol (fun y ↦ v0 y * burgersInit ε v0 y) x t := by
  set g := burgersInit ε v0
  set L := M / (2 * ε)
  have hL : 0 ≤ L := div_nonneg (M_nonneg hM) (by positivity)
  have hg := measurable_burgersInit (ε := ε) hmeas hM
  have hgb := burgersInit_bound hε hmeas hM
  obtain ⟨I0, I1⟩ := integrable_heatSol hg hL hgb (x := x) ht
  have I2 : Integrable (fun y ↦ heatKernel (x - y) t * (v0 y * g y)) := by
    refine (I0.const_mul M).mono' ((continuous_heatKernel_sub_left _ _).aestronglyMeasurable.mul
      (hmeas.mul hg).aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
    have hΓ := ((prop_heat_basic 0).2.1 (x - y) t ht).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hΓ, abs_of_pos (burgersInit_pos y)]
    nlinarith [hM y, burgersInit_pos (ε := ε) (v0 := v0) y,
      mul_nonneg hΓ (burgersInit_pos (ε := ε) (v0 := v0) y).le]
  set h := fun y ↦ heatKernel (x - y) t
  have hderiv_h : ∀ y, deriv h y = heatKernel (x - y) t * (2 * (x - y) / (4 * t)) :=
    fun y ↦ (hasDerivAt_heatKernel_sub_right x t y).deriv
  -- $g' = -\frac{1}{2\varepsilon}v_0 g$ a.e.
  have hLeb := LocallyIntegrable.ae_hasDerivAt_integral (locallyIntegrable_of_bdd hmeas hM)
  have hderiv_g : ∀ᵐ y, deriv g y = -(1 / (2 * ε)) * v0 y * g y := by
    filter_upwards [hLeb] with y hy
    have : HasDerivAt g _ y := ((hy 0).const_mul (-(1 / (2 * ε)))).exp
    rw [this.deriv]; simp only [g, burgersInit]; ring
  -- 区間 $[-R, R]$ での部分積分
  have hid : ∀ R, ∫ y in -R..R, heatKernel (x - y) t * (-(2 * (x - y)) / (4 * t)) * g y
      = -(g R * h R - g (-R) * h (-R))
        + -(1 / (2 * ε)) * ∫ y in -R..R, heatKernel (x - y) t * (v0 y * g y) := by
    intro R
    have h0 : (0 : ℝ) ∈ uIcc (-R) R := by
      rw [mem_uIcc]
      rcases le_total 0 R with hR | hR
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    have hacG := (intervalIntegrable_of_bdd hmeas hM (-R) R)
      |>.absolutelyContinuousOnInterval_intervalIntegral h0
    obtain ⟨K, hK⟩ :=
      (show ContDiff ℝ 1 (fun u : ℝ ↦ exp (-(1 / (2 * ε)) * u)) by fun_prop).contDiffOn
      (s := Icc (-(M * |R|)) (M * |R|)) |>.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _)
        isCompact_Icc
    have hmaps :
        MapsTo (fun y ↦ ∫ z in (0 : ℝ)..y, v0 z) (uIcc (-R) R) (Icc (-(M * |R|)) (M * |R|)) := by
      intro y hy
      have h1 := primitive_lipschitz hmeas hM y 0
      simp only [intervalIntegral.integral_same, sub_zero] at h1
      have hy' : |y| ≤ |R| := by
        rw [mem_uIcc] at hy
        rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;>
          cases abs_cases R <;> linarith
      have := mul_le_mul_of_nonneg_left hy' (M_nonneg hM)
      exact ⟨by linarith [neg_abs_le (∫ z in (0 : ℝ)..y, v0 z)],
        by linarith [le_abs_self (∫ z in (0 : ℝ)..y, v0 z)]⟩
    have hacg : AbsolutelyContinuousOnInterval g (-R) R :=
      hK.comp_absolutelyContinuousOnInterval hmaps hacG
    have hach : AbsolutelyContinuousOnInterval h (-R) R :=
      ContDiffOn.absolutelyContinuousOnInterval (by simp only [h, heatKernel]; fun_prop)
    have hibp := hacg.integral_mul_deriv_eq_deriv_mul hach
    have e1 : ∫ y in -R..R, heatKernel (x - y) t * (-(2 * (x - y)) / (4 * t)) * g y
        = -∫ y in -R..R, g y * deriv h y := by
      rw [← intervalIntegral.integral_neg]
      congr 1; funext y; rw [hderiv_h]; ring
    have e2 : ∫ y in -R..R, deriv g y * h y
        = -(1 / (2 * ε)) * ∫ y in -R..R, heatKernel (x - y) t * (v0 y * g y) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hderiv_g] with y hy _
      rw [hy]; simp only [h]; ring
    rw [e1, hibp, e2]; ring
  -- $R \to \infty$
  have T1 := intervalIntegral_tendsto_integral I1 tendsto_neg_atTop_atBot tendsto_id
  have T2 := intervalIntegral_tendsto_integral I2 tendsto_neg_atTop_atBot tendsto_id
  have hb1 : Tendsto (fun R ↦ g R * h R) atTop (𝓝 0) := by
    refine squeeze_zero (fun R ↦ mul_nonneg (burgersInit_pos R).le
      ((prop_heat_basic 0).2.1 _ t ht).le) (fun R ↦ ?_)
      (tendsto_heatKernel_mul_exp ht hL (tendsto_sub_sq_atTop x))
    have := hgb R
    rw [abs_of_pos (burgersInit_pos R), one_mul] at this
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left this ((prop_heat_basic 0).2.1 _ t ht).le
  have hb2 : Tendsto (fun R ↦ g (-R) * h (-R)) atTop (𝓝 0) := by
    have hb : Tendsto (fun R ↦ g R * h R) atBot (𝓝 0) := by
      refine squeeze_zero (fun R ↦ mul_nonneg (burgersInit_pos R).le
        ((prop_heat_basic 0).2.1 _ t ht).le) (fun R ↦ ?_)
        (tendsto_heatKernel_mul_exp ht hL (tendsto_sub_sq_atBot x))
      have := hgb R
      rw [abs_of_pos (burgersInit_pos R), one_mul] at this
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left this ((prop_heat_basic 0).2.1 _ t ht).le
    exact hb.comp tendsto_neg_atTop_atBot
  have T3 := ((hb1.sub hb2).neg).add (T2.const_mul (-(1 / (2 * ε))))
  simp only [sub_zero, neg_zero, zero_add] at T3
  have := tendsto_nhds_unique (T1.congr fun R ↦ hid R) T3
  simpa [heatSolX, heatSol] using this


/-- 正値関数の熱方程式の解は正。 -/
theorem heatSol_pos {g : ℝ → ℝ} {c M : ℝ} (hg : Measurable g) (hc : 0 ≤ c)
    (hgb : ∀ y, |g y| ≤ M * exp (c * |y|)) (hpos : ∀ y, 0 < g y) {x t : ℝ} (ht : 0 < t) :
    0 < heatSol g x t := by
  have hf : ∀ y, 0 < heatKernel (x - y) t * g y := fun y ↦
    mul_pos ((prop_heat_basic 0).2.1 _ t ht) (hpos y)
  unfold heatSol
  rw [integral_pos_iff_support_of_nonneg (fun y ↦ (hf y).le) (integrable_heatSol hg hc hgb ht).1]
  have : support (fun y ↦ heatKernel (x - y) t * g y) = univ :=
    eq_univ_of_forall fun y ↦ (hf y).ne'
  rw [this, Real.volume_univ]
  exact ENNReal.zero_lt_top

/-- $v = \frac{\int\Gamma v_0 g}{\int\Gamma g}$（時刻 $\varepsilon t$）。 -/
theorem burgersSol_eq (hε : 0 < ε) (hmeas : Measurable v0) (hM : ∀ x, |v0 x| ≤ M)
    {x t : ℝ} (ht : 0 < t) :
    burgersSol ε v0 x t = heatSol (fun y ↦ v0 y * burgersInit ε v0 y) x (ε * t)
      / heatSol (burgersInit ε v0) x (ε * t) := by
  rw [burgersSol, heatSolX_burgersInit hε hmeas hM (by positivity)]
  congr 1
  field_simp

/-- 有界性 $|v| \le M$。 -/
theorem burgersSol_bound (hε : 0 < ε) (hmeas : Measurable v0) (hM : ∀ x, |v0 x| ≤ M)
    {x t : ℝ} (ht : 0 < t) : |burgersSol ε v0 x t| ≤ M := by
  set g := burgersInit ε v0
  set L := M / (2 * ε)
  have hL : 0 ≤ L := div_nonneg (M_nonneg hM) (by positivity)
  have hg := measurable_burgersInit (ε := ε) hmeas hM
  have hgb := burgersInit_bound hε hmeas hM
  have hτ : 0 < ε * t := by positivity
  have hH := heatSol_pos hg hL hgb burgersInit_pos (x := x) hτ
  rw [burgersSol_eq hε hmeas hM ht, abs_div, abs_of_pos hH, div_le_iff₀ hH]
  have I0 := (integrable_heatSol hg hL hgb (x := x) hτ).1
  unfold heatSol
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (I0.const_mul M) (Eventually.of_forall fun y ↦ ?_)
  have hΓ := ((prop_heat_basic 0).2.1 (x - y) (ε * t) hτ).le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hΓ, abs_of_pos (burgersInit_pos y)]
  have := hM y
  have := burgersInit_pos (ε := ε) (v0 := v0) y
  nlinarith [mul_nonneg hΓ this.le]

/-- 滑らかさ。 -/
theorem burgersSol_smooth (hε : 0 < ε) (hmeas : Measurable v0) (hM : ∀ x, |v0 x| ≤ M) :
    ContDiffOn ℝ ∞ (uncurry (burgersSol ε v0)) upperHalf := by
  set g := burgersInit ε v0
  set L := M / (2 * ε)
  have hL : 0 ≤ L := div_nonneg (M_nonneg hM) (by positivity)
  have hg := measurable_burgersInit (ε := ε) hmeas hM
  have hgb := burgersInit_bound hε hmeas hM
  set φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, ε * p.2)
  have hφ : ContDiffOn ℝ ∞ φ upperHalf := by fun_prop
  have hmaps : MapsTo φ upperHalf upperHalf := fun p hp ↦ by
    change 0 < ε * p.2; exact mul_pos hε hp
  have h1 := (contDiffOn_heatSolX hg hL hgb).comp hφ hmaps
  have h2 := (contDiffOn_heatSol hg hL hgb).comp hφ hmaps
  refine ((contDiffOn_const (c := -2 * ε)).mul h1).div h2 (fun p hp ↦ ?_) |>.congr fun p hp ↦ ?_
  · exact (heatSol_pos hg hL hgb burgersInit_pos (mul_pos hε hp)).ne'
  · simp only [uncurry, burgersSol, comp_apply, φ, Pi.div_apply]

/-- (1.1) を満たす。 -/
theorem burgersSol_eq_pde (hε : 0 < ε) (hmeas : Measurable v0) (hM : ∀ x, |v0 x| ≤ M)
    {x t : ℝ} (ht : 0 < t) :
    dt (burgersSol ε v0) x t + dξ (fun x t ↦ burgersSol ε v0 x t ^ 2 / 2) x t
      = ε * dξ (dξ (burgersSol ε v0)) x t := by
  set g := burgersInit ε v0
  set L := M / (2 * ε)
  have hL : 0 ≤ L := div_nonneg (M_nonneg hM) (by positivity)
  have hg := measurable_burgersInit (ε := ε) hmeas hM
  have hgb := burgersInit_bound hε hmeas hM
  set τ := ε * t
  have hτ : 0 < τ := by positivity
  set H := heatSol g
  set Hx := heatSolX g
  set Hxx := heatSolXX g
  set Hxxx := heatSolXXX g
  have hHpos : ∀ x', 0 < H x' τ := fun x' ↦ heatSol_pos hg hL hgb burgersInit_pos hτ
  have hH1 : ∀ x', HasDerivAt (fun x ↦ H x τ) (Hx x' τ) x' := fun x' ↦
    hasDerivAt_heatSol_x hg hL hgb hτ
  have hH2 : ∀ x', HasDerivAt (fun x ↦ Hx x τ) (Hxx x' τ) x' := fun x' ↦
    hasDerivAt_heatSol_xx hg hL hgb hτ
  have hH3 : HasDerivAt (fun x ↦ Hxx x τ) (Hxxx x τ) x := hasDerivAt_heatSol_xxx hg hL hgb hτ
  have hHt : HasDerivAt (fun s ↦ H x (ε * s)) (Hxx x τ * ε) t := by
    have := (hasDerivAt_heatSol_t hg hL hgb (x := x) hτ).comp t ((hasDerivAt_id t).const_mul ε)
    convert this using 1 <;> first
      | rfl
      | (simp only [mul_one, mul_eq_mul_right_iff]; exact Or.inl rfl)
  have hHxt : HasDerivAt (fun s ↦ Hx x (ε * s)) (Hxxx x τ * ε) t := by
    have := (hasDerivAt_heatSolX_t hg hL hgb (x := x) hτ).comp t ((hasDerivAt_id t).const_mul ε)
    convert this using 1 <;> first
      | rfl
      | (simp only [mul_one, mul_eq_mul_right_iff]; exact Or.inl rfl)
  set v := burgersSol ε v0
  have hvdef : ∀ x' s, v x' s = -2 * ε * Hx x' (ε * s) / H x' (ε * s) := fun _ _ ↦ rfl
  -- $x$ 微分
  have hvx : ∀ x', HasDerivAt (fun x ↦ v x t)
      (-2 * ε * ((Hxx x' τ * H x' τ - Hx x' τ * Hx x' τ) / H x' τ ^ 2)) x' := by
    intro x'
    have := ((hH2 x').div (hH1 x') (hHpos x').ne').const_mul (-2 * ε)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_) |>.congr_deriv rfl
    simp only [hvdef, τ, Pi.div_apply]; ring
  have hd1 : (fun x' ↦ dξ v x' t)
      = fun x' ↦ -2 * ε * ((Hxx x' τ * H x' τ - Hx x' τ * Hx x' τ) / H x' τ ^ 2) :=
    funext fun x' ↦ (hvx x').deriv
  have hvxx : HasDerivAt (fun x' ↦ -2 * ε * ((Hxx x' τ * H x' τ - Hx x' τ * Hx x' τ) / H x' τ ^ 2))
      (-2 * ε * (((Hxxx x τ * H x τ + Hxx x τ * Hx x τ - (Hxx x τ * Hx x τ + Hx x τ * Hxx x τ))
        * H x τ ^ 2 - (Hxx x τ * H x τ - Hx x τ * Hx x τ) * (2 * H x τ * Hx x τ))
        / (H x τ ^ 2) ^ 2)) x := by
    have hn := ((hH3.mul (hH1 x)).sub ((hH2 x).mul (hH2 x)))
    have hd := (hH1 x).pow 2
    have := (hn.div hd (pow_ne_zero 2 (hHpos x).ne')).const_mul (-2 * ε)
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
    · simp only [Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply]
    · simp only [Nat.cast_ofNat, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
      have := (hHpos x).ne'
      field_simp
      ring
  have hsq : HasDerivAt (fun x' ↦ v x' t ^ 2 / 2)
      (v x t * (-2 * ε * ((Hxx x τ * H x τ - Hx x τ * Hx x τ) / H x τ ^ 2))) x := by
    have := ((hvx x).pow 2).div_const 2
    refine this.congr_deriv ?_
    simp only [Nat.cast_ofNat]; ring
  have hvt : HasDerivAt (fun s ↦ v x s)
      (-2 * ε * ((Hxxx x τ * ε * H x τ - Hx x τ * (Hxx x τ * ε)) / H x τ ^ 2)) t := by
    have := (hHxt.div hHt (hHpos x).ne').const_mul (-2 * ε)
    exact this.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp only [hvdef, Pi.div_apply]; ring)
  rw [dt, hvt.deriv, dξ, hsq.deriv, dξ, hd1, hvxx.deriv]
  rw [show v x t = -2 * ε * Hx x τ / H x τ from rfl]
  have := hHpos x
  field_simp
  ring

end

end Nishihara
