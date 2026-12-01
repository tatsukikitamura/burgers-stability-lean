module

public import Nishihara.BurgersExist
public import Nishihara.HeatL1

/-!
# Hopf–Cole 解は (1.1), (1.2) の解

`BurgersExist` の $v = -2\varepsilon\Phi_x/\Phi$ が初期条件
（$t \to +0$ で $v_0$ に局所 $L^1$ の意味で近づく）を満たすことを示し、
`IsBurgersSolution` をまとめる。
-/

@[expose] public section

open Set Filter Topology Function Real MeasureTheory

namespace Nishihara

section
variable {ε M : ℝ} {v0 : ℝ → ℝ}

theorem burgersInit_zero : burgersInit ε v0 0 = 1 := by simp [burgersInit]

theorem expBdd_burgersInit (hε : 0 < ε) (hmeas : Measurable v0) (hM : ∀ x, |v0 x| ≤ M) :
    ExpBdd (burgersInit ε v0) :=
  ⟨measurable_burgersInit hmeas hM, 1, M / (2 * ε), div_nonneg (M_nonneg hM) (by positivity),
    burgersInit_bound hε hmeas hM⟩

theorem expBdd_burgersInit_mul (hε : 0 < ε) (hmeas : Measurable v0) (hM : ∀ x, |v0 x| ≤ M) :
    ExpBdd (fun y ↦ v0 y * burgersInit ε v0 y) := by
  refine ⟨hmeas.mul (measurable_burgersInit hmeas hM), M, M / (2 * ε),
    div_nonneg (M_nonneg hM) (by positivity), fun y ↦ ?_⟩
  rw [abs_mul]
  calc |v0 y| * |burgersInit ε v0 y| ≤ M * (1 * exp (M / (2 * ε) * |y|)) :=
        mul_le_mul (hM y) (burgersInit_bound hε hmeas hM y) (abs_nonneg _) (M_nonneg hM)
    _ = M * exp (M / (2 * ε) * |y|) := by ring

/-- 下からの評価 $\Phi(x, \tau) \ge g(x)\int\Gamma(z, \tau)e^{-L|z|}\,\dd z$。 -/
theorem heatSol_burgersInit_ge (hε : 0 < ε) (hmeas : Measurable v0) (hM : ∀ x, |v0 x| ≤ M)
    {x τ : ℝ} (hτ : 0 < τ) :
    burgersInit ε v0 x * ∫ z, heatKernel z τ * exp (-(M / (2 * ε)) * |z|)
      ≤ heatSol (burgersInit ε v0) x τ := by
  set L := M / (2 * ε)
  have hL : 0 ≤ L := div_nonneg (M_nonneg hM) (by positivity)
  have hcF : Continuous (fun z ↦ heatKernel z τ * exp (-L * |z|)) := by
    unfold heatKernel; fun_prop
  have hF : Integrable (fun z ↦ heatKernel z τ * exp (-L * |z|)) := by
    refine (integrable_heatKernel hτ).mono' hcF.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    have hΓ := (prop_heat_basic 0).2.1 z τ hτ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hΓ, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right hΓ.le (exp_le_one_iff.mpr (by nlinarith [abs_nonneg z]))
  rw [← integral_sub_left_eq_self _ volume x, ← integral_const_mul]
  unfold heatSol
  refine integral_mono ((hF.comp_sub_left x).const_mul _)
    ((expBdd_burgersInit hε hmeas hM).integrable hτ) fun y ↦ ?_
  have h := burgersInit_le hε hmeas hM y x
  have hΓ := (prop_heat_basic 0).2.1 (x - y) τ hτ
  have he := exp_pos (L * |x - y|)
  have h2 : burgersInit ε v0 x * exp (-L * |x - y|) ≤ burgersInit ε v0 y := by
    rw [show -L * |x - y| = -(L * |x - y|) by ring, exp_neg, ← div_eq_mul_inv, div_le_iff₀ he]
    exact h
  calc burgersInit ε v0 x * (heatKernel (x - y) τ * exp (-L * |x - y|))
      = heatKernel (x - y) τ * (burgersInit ε v0 x * exp (-L * |x - y|)) := by ring
    _ ≤ heatKernel (x - y) τ * burgersInit ε v0 y := by gcongr

/-- $[a, b]$ 上の初期条件。 -/
theorem burgersSol_init_Icc (hε : 0 < ε) (hmeas : Measurable v0) (hM : ∀ x, |v0 x| ≤ M)
    (a b : ℝ) :
    Tendsto (fun t ↦ ∫ x in Icc a b, |burgersSol ε v0 x t - v0 x|) (𝓝[>] 0) (𝓝 0) := by
  set g := burgersInit ε v0
  set f := fun y ↦ v0 y * g y
  set L := M / (2 * ε)
  have hL : 0 ≤ L := div_nonneg (M_nonneg hM) (by positivity)
  have hEg := expBdd_burgersInit hε hmeas hM
  have hEf := expBdd_burgersInit_mul hε hmeas hM
  have hE0 : ExpBdd v0 := ⟨hmeas, M, 0, le_rfl, fun y ↦ by simpa using hM y⟩
  set R := |a| + |b|
  set d := exp (-L * R) / 2
  have hd : 0 < d := by positivity
  have hτ : Tendsto (fun t ↦ ε * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using ((continuous_const_mul ε).tendsto 0).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ mul_pos hε ht⟩
  -- $m(\tau) = \int\Gamma(z, \tau)e^{-L|z|}\,\dd z \to 1$
  have hm : Tendsto (fun τ ↦ ∫ z, heatKernel z τ * exp (-L * |z|)) (𝓝[>] 0) (𝓝 1) := by
    have hgb : ∀ y, |exp (-L * |y|)| ≤ 1 * exp (0 * |y|) := fun y ↦ by
      rw [abs_of_pos (exp_pos _), zero_mul, exp_zero, one_mul]
      exact exp_le_one_iff.mpr (by nlinarith [abs_nonneg y])
    have := heatSol_tendsto (g := fun y ↦ exp (-L * |y|)) (by fun_prop) le_rfl hgb (x := 0)
      (by fun_prop)
    simp only [abs_zero, mul_zero, exp_zero] at this
    refine this.congr fun τ ↦ ?_
    unfold heatSol; congr 1; funext y; simp only [heatKernel, zero_sub, neg_sq]
  have hev : ∀ᶠ t in 𝓝[>] 0, 0 < t ∧ 1 / 2 < ∫ z, heatKernel z (ε * t) * exp (-L * |z|) :=
    (eventually_mem_nhdsWithin).and (hτ.eventually ((tendsto_order.1 hm).1 (1 / 2) (by norm_num)))
  have T :=
    (((errL1_tendsto hEf a b).add ((errL1_tendsto hEg a b).const_mul M)).div_const d).comp hτ
  simp only [mul_zero, add_zero, zero_div] at T
  refine squeeze_zero' (Eventually.of_forall fun t ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_ T
  filter_upwards [hev] with t ⟨ht, hmt⟩
  set τ := ε * t
  have hτ0 : 0 < τ := mul_pos hε ht
  have hpt : ∀ x ∈ Icc a b, |burgersSol ε v0 x t - v0 x|
      ≤ (|heatSol f x τ - f x| + M * |heatSol g x τ - g x|) / d := by
    intro x hx
    have hD := heatSol_burgersInit_ge hε hmeas hM (x := x) hτ0
    have hg0 := burgersInit_le hε hmeas hM x 0
    rw [burgersInit_zero, zero_sub, abs_neg] at hg0
    have hxR : |x| ≤ R := abs_le.mpr ⟨by linarith [neg_abs_le a, abs_nonneg b, hx.1],
      by linarith [le_abs_self b, abs_nonneg a, hx.2]⟩
    have hgx : exp (-L * R) ≤ g x := by
      have he := exp_pos (L * |x|)
      have h1 : exp (-L * R) ≤ exp (-(L * |x|)) := exp_le_exp.mpr (by nlinarith)
      rw [exp_neg] at h1
      refine h1.trans ?_
      calc (exp (L * |x|))⁻¹ ≤ (g x * exp (L * |x|)) * (exp (L * |x|))⁻¹ :=
            le_mul_of_one_le_left (inv_nonneg.mpr he.le) hg0
        _ = g x := by field_simp
    have hDd : d ≤ heatSol g x τ := by
      have hg := (exp_pos (-L * R)).le
      calc d = exp (-L * R) * (1 / 2) := by ring
        _ ≤ g x * ∫ z, heatKernel z τ * exp (-L * |z|) := by
          gcongr; exact hg.trans hgx
        _ ≤ heatSol g x τ := hD
    have hDpos : 0 < heatSol g x τ := hd.trans_le hDd
    rw [burgersSol_eq hε hmeas hM ht]
    have e1 : heatSol f x τ / heatSol g x τ - v0 x
        = (heatSol f x τ - v0 x * heatSol g x τ) / heatSol g x τ := by field_simp
    rw [e1, abs_div, abs_of_pos hDpos]
    refine div_le_div₀ (add_nonneg (abs_nonneg _) (mul_nonneg (M_nonneg hM) (abs_nonneg _)))
      ?_ hd hDd
    have e2 : heatSol f x τ - v0 x * heatSol g x τ
        = (heatSol f x τ - f x) - v0 x * (heatSol g x τ - g x) := by simp only [f]; ring
    rw [e2]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _)
  have hc : Continuous (fun x ↦ burgersSol ε v0 x t) := by
    have := (burgersSol_smooth hε hmeas hM).continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const : Continuous fun x : ℝ ↦ (x, t))
      (fun x ↦ by simpa [upperHalf] using ht)
    exact this
  calc ∫ x in Icc a b, |burgersSol ε v0 x t - v0 x|
      ≤ ∫ x in Icc a b, (|heatSol f x τ - f x| + M * |heatSol g x τ - g x|) / d :=
        setIntegral_mono_on ((hc.integrableOn_Icc.sub (hE0.integrableOn_Icc a b)).abs)
          (((hEf.integrableOn_err hτ0 a b).add
            ((hEg.integrableOn_err hτ0 a b).const_mul M)).div_const d) measurableSet_Icc hpt
    _ = (errL1 f τ a b + M * errL1 g τ a b) / d := by
        rw [integral_div, integral_add (hEf.integrableOn_err hτ0 a b)
          ((hEg.integrableOn_err hτ0 a b).const_mul M), integral_const_mul]
        rfl

/-- 初期条件: 任意の $a, b$ で $\int_a^b |v(x, t) - v_0(x)|\,\dd x \to 0$。 -/
theorem burgersSol_init (hε : 0 < ε) (hmeas : Measurable v0) (hM : ∀ x, |v0 x| ≤ M) (a b : ℝ) :
    Tendsto (fun t ↦ ∫ x in a..b, |burgersSol ε v0 x t - v0 x|) (𝓝[>] 0) (𝓝 0) := by
  rcases le_total a b with hab | hab
  · refine (burgersSol_init_Icc hε hmeas hM a b).congr fun t ↦ ?_
    rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  · have := (burgersSol_init_Icc hε hmeas hM b a).neg
    rw [neg_zero] at this
    refine this.congr fun t ↦ ?_
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hab,
      integral_Icc_eq_integral_Ioc]

/-- Hopf–Cole 解は (1.1), (1.2) の解。 -/
theorem burgersSol_isSolution (hε : 0 < ε) (hmeas : Measurable v0) (hM : ∀ x, |v0 x| ≤ M) :
    IsBurgersSolution ε v0 (burgersSol ε v0) :=
  ⟨burgersSol_smooth hε hmeas hM, fun _ _ ht ↦ burgersSol_eq_pde hε hmeas hM ht,
    ⟨M, fun _ _ ht ↦ burgersSol_bound hε hmeas hM ht⟩, burgersSol_init hε hmeas hM⟩

end

end Nishihara
