module

public import Nishihara.HeatKernel
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# 熱方程式の解の初期値への局所 $L^1$ 収束

指数増大の可測関数 $h$（$|h(y)| \le Ke^{c|y|}$）に対し、
$t \to +0$ で $\int_a^b |H(x, t) - h(x)|\,\dd x \to 0$
（$H(x, t) = \int\Gamma(x - y, t)h(y)\,\dd y$）。
$h$ を区間 $[a - 1, b + 1]$ の内側と外側に分け、内側は連続関数で $L^1$ 近似、
外側は各点収束と優収束定理で示す。
-/

@[expose] public section

open Set Filter Topology Function Real MeasureTheory

namespace Nishihara

/-- 指数増大の可測関数。 -/
def ExpBdd (k : ℝ → ℝ) : Prop :=
  Measurable k ∧ ∃ K c, 0 ≤ c ∧ ∀ y, |k y| ≤ K * exp (c * |y|)

/-- 局所 $L^1$ 誤差 $\int_a^b |H(x, t) - k(x)|\,\dd x$。 -/
noncomputable def errL1 (k : ℝ → ℝ) (t a b : ℝ) : ℝ :=
  ∫ x in Icc a b, |heatSol k x t - k x|

namespace ExpBdd

theorem coef_nonneg {k : ℝ → ℝ} {K c : ℝ} (hb : ∀ y, |k y| ≤ K * exp (c * |y|)) : 0 ≤ K := by
  have := (abs_nonneg _).trans (hb 0)
  simpa using this

theorem add {k1 k2 : ℝ → ℝ} (h1 : ExpBdd k1) (h2 : ExpBdd k2) : ExpBdd (k1 + k2) := by
  obtain ⟨m1, K1, c1, hc1, b1⟩ := h1
  obtain ⟨m2, K2, c2, hc2, b2⟩ := h2
  have hK1 := coef_nonneg b1
  have hK2 := coef_nonneg b2
  refine ⟨m1.add m2, K1 + K2, max c1 c2, le_max_of_le_left hc1, fun y ↦ ?_⟩
  have e1 : exp (c1 * |y|) ≤ exp (max c1 c2 * |y|) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg y))
  have e2 : exp (c2 * |y|) ≤ exp (max c1 c2 * |y|) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg y))
  calc |(k1 + k2) y| ≤ |k1 y| + |k2 y| := abs_add_le _ _
    _ ≤ K1 * exp (c1 * |y|) + K2 * exp (c2 * |y|) := add_le_add (b1 y) (b2 y)
    _ ≤ K1 * exp (max c1 c2 * |y|) + K2 * exp (max c1 c2 * |y|) := by gcongr
    _ = (K1 + K2) * exp (max c1 c2 * |y|) := by ring

theorem neg {k : ℝ → ℝ} (h : ExpBdd k) : ExpBdd (-k) := by
  obtain ⟨m, K, c, hc, b⟩ := h
  exact ⟨m.neg, K, c, hc, fun y ↦ by simpa using b y⟩

theorem sub {k1 k2 : ℝ → ℝ} (h1 : ExpBdd k1) (h2 : ExpBdd k2) : ExpBdd (k1 - k2) := by
  rw [sub_eq_add_neg]; exact h1.add h2.neg

theorem indicator {k : ℝ → ℝ} (h : ExpBdd k) {s : Set ℝ} (hs : MeasurableSet s) :
    ExpBdd (s.indicator k) := by
  obtain ⟨m, K, c, hc, b⟩ := h
  refine ⟨m.indicator hs, K, c, hc, fun y ↦ ?_⟩
  by_cases hy : y ∈ s
  · simpa [hy] using b y
  · simp only [hy, not_false_eq_true, indicator_of_notMem, abs_zero]
    exact mul_nonneg (coef_nonneg b) (exp_pos _).le

theorem of_continuous {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ) : ExpBdd ψ := by
  obtain ⟨B, hB⟩ := hψ.bounded_above_of_compact_support hs
  exact ⟨hψ.measurable, B, 0, le_rfl, fun y ↦ by simpa using hB y⟩

theorem expFun {K c : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) : ExpBdd (fun y ↦ K * exp (c * |y|)) :=
  ⟨by fun_prop, K, c, hc, fun y ↦ by rw [abs_of_nonneg (by positivity)]⟩

theorem integrable {k : ℝ → ℝ} (h : ExpBdd k) {x t : ℝ} (ht : 0 < t) :
    Integrable (fun y ↦ heatKernel (x - y) t * k y) :=
  let ⟨m, _, _, hc, b⟩ := h
  (integrable_heatSol m hc b ht).1

theorem heatSol_add {k1 k2 : ℝ → ℝ} (h1 : ExpBdd k1) (h2 : ExpBdd k2) {x t : ℝ} (ht : 0 < t) :
    heatSol (k1 + k2) x t = heatSol k1 x t + heatSol k2 x t := by
  unfold heatSol
  rw [← integral_add (h1.integrable ht) (h2.integrable ht)]
  congr 1; funext y; simp [mul_add]

theorem continuous_heatSol {k : ℝ → ℝ} (h : ExpBdd k) {t : ℝ} (ht : 0 < t) :
    Continuous (fun x ↦ heatSol k x t) :=
  let ⟨m, _, _, hc, b⟩ := h
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_heatSol_x m hc b (x0 := x) ht).continuousAt

theorem integrableOn_Icc {k : ℝ → ℝ} (h : ExpBdd k) (a b : ℝ) : IntegrableOn k (Icc a b) := by
  obtain ⟨m, K, c, hc, bd⟩ := h
  refine IntegrableOn.of_bound measure_Icc_lt_top m.aestronglyMeasurable.restrict
    (K * exp (c * (|a| + |b|))) ((ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall fun y hy ↦ ?_))
  rw [Real.norm_eq_abs]
  refine (bd y).trans ?_
  have hK := coef_nonneg bd
  have : |y| ≤ |a| + |b| := abs_le.mpr ⟨by linarith [neg_abs_le a, abs_nonneg b, hy.1],
    by linarith [le_abs_self b, abs_nonneg a, hy.2]⟩
  gcongr

theorem integrableOn_err {k : ℝ → ℝ} (h : ExpBdd k) {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    IntegrableOn (fun x ↦ |heatSol k x t - k x|) (Icc a b) :=
  ((h.continuous_heatSol ht).integrableOn_Icc.sub (h.integrableOn_Icc a b)).abs

theorem errL1_add_le {k1 k2 : ℝ → ℝ} (h1 : ExpBdd k1) (h2 : ExpBdd k2) {t : ℝ} (ht : 0 < t)
    (a b : ℝ) : errL1 (k1 + k2) t a b ≤ errL1 k1 t a b + errL1 k2 t a b := by
  unfold errL1
  rw [← integral_add (h1.integrableOn_err ht a b) (h2.integrableOn_err ht a b)]
  refine integral_mono ((h1.add h2).integrableOn_err ht a b)
    ((h1.integrableOn_err ht a b).add (h2.integrableOn_err ht a b)) fun x ↦ ?_
  simp only [h1.heatSol_add h2 ht, Pi.add_apply]
  have : heatSol k1 x t + heatSol k2 x t - (k1 x + k2 x)
      = (heatSol k1 x t - k1 x) + (heatSol k2 x t - k2 x) := by ring
  rw [this]; exact abs_add_le _ _

end ExpBdd

theorem errL1_nonneg (k : ℝ → ℝ) (t a b : ℝ) : 0 ≤ errL1 k t a b :=
  integral_nonneg fun _ ↦ abs_nonneg _

/-- $L^1$ 縮小: $\int_a^b |H| \le \int|k|$ なので $\int_a^b|H - k| \le 2\int|k|$。 -/
theorem errL1_le_of_integrable {k : ℝ → ℝ} (h : ExpBdd k) (hk : Integrable k) {t : ℝ} (ht : 0 < t)
    (a b : ℝ) : errL1 k t a b ≤ 2 * ∫ y, |k y| := by
  set conv := convolution (fun y ↦ |k y|) (fun z ↦ heatKernel z t)
    (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hconv : ∀ x, conv x = ∫ y, |k y| * heatKernel (x - y) t := fun x ↦ by
    simp only [conv, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hci : Integrable conv := hk.abs.integrable_convolution _ (integrable_heatKernel ht)
  have hcint : ∫ x, conv x = ∫ y, |k y| := by
    rw [integral_convolution _ hk.abs (integrable_heatKernel ht), (prop_heat_basic 0).2.2 t ht]
    simp
  have hpt : ∀ x, |heatSol k x t| ≤ conv x := fun x ↦ by
    rw [hconv]
    refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
    congr 1; funext y
    rw [abs_mul, abs_of_pos ((prop_heat_basic 0).2.1 _ t ht), mul_comm]
  have hconv0 : ∀ x, 0 ≤ conv x := fun x ↦ (abs_nonneg _).trans (hpt x)
  unfold errL1
  calc ∫ x in Icc a b, |heatSol k x t - k x|
      ≤ ∫ x in Icc a b, (conv x + |k x|) := by
        refine integral_mono (h.integrableOn_err ht a b)
          (hci.integrableOn.add hk.abs.integrableOn) fun x ↦ ?_
        exact (abs_sub _ _).trans (add_le_add (hpt x) le_rfl)
    _ = (∫ x in Icc a b, conv x) + ∫ x in Icc a b, |k x| :=
        integral_add hci.integrableOn hk.abs.integrableOn
    _ ≤ (∫ x, conv x) + ∫ x, |k x| :=
        add_le_add (setIntegral_le_integral hci (Eventually.of_forall hconv0))
          (setIntegral_le_integral hk.abs (Eventually.of_forall fun _ ↦ abs_nonneg _))
    _ = 2 * ∫ y, |k y| := by rw [hcint]; ring

/-- 有界な $k$ に対して $|H| \le B$。 -/
theorem abs_heatSol_le {k : ℝ → ℝ} {B : ℝ} (hm : Measurable k) (hB : ∀ y, |k y| ≤ B)
    {x t : ℝ} (ht : 0 < t) : |heatSol k x t| ≤ B := by
  have hgb : ∀ y, |k y| ≤ B * exp (0 * |y|) := fun y ↦ by simpa using hB y
  have hi := (integrable_heatSol hm le_rfl hgb (x := x) ht).1
  have hΓ : Integrable (fun y ↦ heatKernel (x - y) t * B) :=
    ((integrable_heatKernel ht).comp_sub_left x).mul_const B
  unfold heatSol
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ y, |heatKernel (x - y) t * k y| ≤ ∫ y, heatKernel (x - y) t * B := by
        refine integral_mono hi.abs hΓ fun y ↦ ?_
        rw [abs_mul, abs_of_pos ((prop_heat_basic 0).2.1 _ t ht)]
        exact mul_le_mul_of_nonneg_left (hB y) ((prop_heat_basic 0).2.1 _ t ht).le
    _ = B := by
        rw [integral_mul_const, integral_sub_left_eq_self (fun z ↦ heatKernel z t) volume x,
          (prop_heat_basic 0).2.2 t ht, one_mul]

/-- 連続でコンパクト台の $\psi$ では $\int_a^b|H - \psi| \to 0$（優収束定理）。 -/
theorem errL1_tendsto_of_continuous {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ)
    (a b : ℝ) : Tendsto (fun t ↦ errL1 ψ t a b) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B, hB⟩ := hψ.bounded_above_of_compact_support hs
  have hB' : ∀ y, |ψ y| ≤ B := fun y ↦ by simpa using hB y
  have hE := ExpBdd.of_continuous hψ hs
  have hgb : ∀ y, |ψ y| ≤ B * exp (0 * |y|) := fun y ↦ by simpa using hB y
  have := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Icc a b))
    (l := 𝓝[>] (0 : ℝ)) (F := fun t x ↦ |heatSol ψ x t - ψ x|) (f := fun _ ↦ 0)
    (fun _ ↦ 2 * B)
    (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦
      ((hE.continuous_heatSol ht).sub hψ).abs.aestronglyMeasurable)
    (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      linarith [abs_sub (heatSol ψ x t) (ψ x), abs_heatSol_le hψ.measurable hB' (x := x) ht,
        hB' x])
    (continuous_const.integrableOn_Icc)
    (Eventually.of_forall fun x ↦ by
      have :=
        ((heatSol_tendsto hψ.measurable le_rfl hgb (x := x) hψ.continuousAt).sub_const (ψ x)).abs
      simpa using this)
  simpa [errL1] using this

/-- $0 < t \le 1$, $|z| \ge 1$ のとき $\Gamma(z, t) \le 3\Gamma(z, 1)$。 -/
theorem heatKernel_le_three {z t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hz : 1 ≤ |z|) :
    heatKernel z t ≤ 3 * heatKernel z 1 := by
  set s := sqrt t
  have hs : 0 < s := sqrt_pos.mpr ht
  have hs1 : s ≤ 1 := sqrt_le_one.mpr ht1
  have hss : s ^ 2 = t := sq_sqrt ht.le
  have hz2 : 1 ≤ z ^ 2 := by nlinarith [sq_abs z, abs_nonneg z]
  -- $e^{-w} \le 1/(1 + w) \le s$（$w = 1/(4s^2)$）
  have hw : exp (-(1 / (4 * s ^ 2))) ≤ s := by
    have h1 := add_one_le_exp (1 / (4 * s ^ 2))
    rw [exp_neg]
    rw [inv_le_comm₀ (exp_pos _) hs]
    refine le_trans ?_ h1
    rw [div_add_one (by positivity), inv_le_comm₀ hs (by positivity), inv_div,
      div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * s - 1)]
  have he : exp (1 / 4) ≤ 3 := by
    have h1 := add_one_le_exp (-(1 / 4) : ℝ)
    have h2 : exp (1 / 4) * exp (-(1 / 4)) = 1 := by rw [← exp_add]; norm_num
    nlinarith [exp_pos (1 / 4 : ℝ)]
  have key : exp (-(z ^ 2) / (4 * t)) ≤ 3 * s * exp (-(z ^ 2) / 4) := by
    have hsplit : -(z ^ 2) / (4 * t) = -(z ^ 2) / 4 + (-(z ^ 2) * (1 / (4 * s ^ 2) - 1 / 4)) := by
      rw [← hss]; field_simp; ring
    have hc : 0 ≤ 1 / (4 * s ^ 2) - 1 / 4 := by
      rw [sub_nonneg]; gcongr; nlinarith
    have h2 : exp (-(z ^ 2) * (1 / (4 * s ^ 2) - 1 / 4)) ≤ 3 * s := by
      calc exp (-(z ^ 2) * (1 / (4 * s ^ 2) - 1 / 4))
          ≤ exp (-(1 / (4 * s ^ 2) - 1 / 4)) := by
            apply exp_le_exp.mpr; nlinarith
        _ = exp (1 / 4) * exp (-(1 / (4 * s ^ 2))) := by rw [← exp_add]; ring_nf
        _ ≤ 3 * s := by
            have := exp_pos (1 / 4)
            calc exp (1 / 4) * exp (-(1 / (4 * s ^ 2))) ≤ exp (1 / 4) * s := by gcongr
              _ ≤ 3 * s := by gcongr
    rw [hsplit, exp_add]
    calc exp (-(z ^ 2) / 4) * exp (-(z ^ 2) * (1 / (4 * s ^ 2) - 1 / 4))
        ≤ exp (-(z ^ 2) / 4) * (3 * s) := by gcongr
      _ = 3 * s * exp (-(z ^ 2) / 4) := by ring
  have hsq : sqrt (4 * π * t) = sqrt (4 * π) * s := by
    rw [show 4 * π * t = (4 * π) * t by ring, sqrt_mul (by positivity)]
  have h4 : 0 < sqrt (4 * π) := sqrt_pos.mpr (by positivity)
  simp only [heatKernel, mul_one]
  rw [hsq]
  calc 1 / (sqrt (4 * π) * s) * exp (-(z ^ 2) / (4 * t))
      ≤ 1 / (sqrt (4 * π) * s) * (3 * s * exp (-(z ^ 2) / 4)) := by gcongr
    _ = 3 * (1 / sqrt (4 * π) * exp (-(z ^ 2) / 4)) := by field_simp

/-- 外側の部分: $h_2 = h\,1_{[a - 1, b + 1]^c}$ は $[a, b]$ の近くで 0 なので
$\int_a^b|H_2 - h_2| \to 0$。 -/
theorem errL1_tendsto_outer {h : ℝ → ℝ} (hE : ExpBdd h) (a b : ℝ) :
    Tendsto (fun t ↦ errL1 ((Icc (a - 1) (b + 1))ᶜ.indicator h) t a b) (𝓝[>] 0) (𝓝 0) := by
  set I := Icc (a - 1) (b + 1)
  set h2 := Iᶜ.indicator h
  have hI : MeasurableSet Iᶜ := measurableSet_Icc.compl
  have hE2 : ExpBdd h2 := hE.indicator hI
  obtain ⟨m, K, c, hc, bd⟩ := hE
  have hK := ExpBdd.coef_nonneg bd
  have hEe := ExpBdd.expFun hK hc
  set E := fun y ↦ K * exp (c * |y|)
  have hcontE := hEe.continuous_heatSol (t := 1) one_pos
  have := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Icc a b))
    (l := 𝓝[>] (0 : ℝ)) (F := fun t x ↦ |heatSol h2 x t - h2 x|) (f := fun _ ↦ 0)
    (fun x ↦ 3 * heatSol E x 1)
    (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦
      (continuous_abs.measurable.comp
        ((hE2.continuous_heatSol ht).measurable.sub hE2.1)).aestronglyMeasurable)
    (Filter.mem_of_superset (Ioc_mem_nhdsGT one_pos) fun t ⟨ht, ht1⟩ ↦
      (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun x hx ↦ ?_))
    ((hcontE.const_mul 3).integrableOn_Icc)
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun x hx ↦ ?_))
  · simpa [errL1] using this
  · -- 優関数
    have hx0 : h2 x = 0 := indicator_of_notMem (Set.notMem_compl_iff.mpr
      (show x ∈ I from ⟨by linarith [hx.1], by linarith [hx.2]⟩)) _
    rw [Real.norm_eq_abs, abs_abs, hx0, sub_zero]
    unfold heatSol
    refine (abs_integral_le_integral_abs).trans ?_
    rw [← integral_const_mul]
    refine integral_mono (hE2.integrable ht).abs ((hEe.integrable one_pos).const_mul 3)
      fun y ↦ ?_
    have hΓ := ((prop_heat_basic 0).2.1 (x - y) t ht)
    have hΓ1 := ((prop_heat_basic 0).2.1 (x - y) 1 one_pos)
    rw [abs_mul, abs_of_pos hΓ]
    by_cases hy : y ∈ I
    · rw [show h2 y = 0 from indicator_of_notMem (Set.notMem_compl_iff.mpr hy) _, abs_zero,
        mul_zero]
      exact mul_nonneg (by norm_num) (mul_nonneg hΓ1.le (mul_nonneg hK (exp_pos _).le))
    · have hxy : 1 ≤ |x - y| := by
        simp only [I, mem_Icc, not_and_or, not_le] at hy
        rcases hy with hy | hy
        · rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1]
        · rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2]
      have h2y : |h2 y| ≤ E y := by
        simp only [h2, indicator_of_mem (show y ∈ Iᶜ from hy), E]; exact bd y
      calc heatKernel (x - y) t * |h2 y| ≤ (3 * heatKernel (x - y) 1) * E y := by
            gcongr
            exact heatKernel_le_three ht ht1 hxy
        _ = 3 * (heatKernel (x - y) 1 * E y) := by ring
  · -- 各点収束: $h_2$ は $x$ の近くで 0 なので連続
    have hcont : ContinuousAt h2 x := by
      have hev : h2 =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [Ioo_mem_nhds (show a - 1 < x by linarith [hx.1])
          (show x < b + 1 by linarith [hx.2])] with y hy
        exact indicator_of_notMem (Set.notMem_compl_iff.mpr (show y ∈ I from ⟨hy.1.le, hy.2.le⟩)) _
      exact (continuousAt_const.congr hev.symm)
    have hb2 : ∀ y, |h2 y| ≤ K * exp (c * |y|) := fun y ↦ by
      by_cases hy : y ∈ Iᶜ
      · simp only [h2, indicator_of_mem hy]; exact bd y
      · simp only [h2, indicator_of_notMem hy, abs_zero]; positivity
    have := ((heatSol_tendsto hE2.1 hc hb2 hcont).sub_const (h2 x)).abs
    simpa using this

/-- 局所 $L^1$ 収束: $\int_a^b |H(x, t) - h(x)|\,\dd x \to 0$。 -/
theorem errL1_tendsto {h : ℝ → ℝ} (hE : ExpBdd h) (a b : ℝ) :
    Tendsto (fun t ↦ errL1 h t a b) (𝓝[>] 0) (𝓝 0) := by
  set I := Icc (a - 1) (b + 1)
  have hI : MeasurableSet I := measurableSet_Icc
  have hE1 : ExpBdd (I.indicator h) := hE.indicator hI
  have hE2 : ExpBdd (Iᶜ.indicator h) := hE.indicator hI.compl
  have hi1 : Integrable (I.indicator h) :=
    (integrable_indicator_iff hI).mpr (hE.integrableOn_Icc _ _)
  -- 内側: 連続関数で $L^1$ 近似
  have T1 : Tendsto (fun t ↦ errL1 (I.indicator h) t a b) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro e he
    obtain ⟨ψ, hψs, hψi, hψc, hψint⟩ :=
      hi1.exists_hasCompactSupport_integral_sub_le (by positivity : 0 < e / 4)
    have hEψ := ExpBdd.of_continuous hψc hψs
    have hd : ExpBdd (I.indicator h - ψ) := hE1.sub hEψ
    have hdi : Integrable (I.indicator h - ψ) := hi1.sub hψint
    have T := (Metric.tendsto_nhds.mp (errL1_tendsto_of_continuous hψc hψs a b)) (e / 2)
      (by positivity)
    filter_upwards [T, self_mem_nhdsWithin] with t ht (htpos : 0 < t)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (errL1_nonneg _ _ _ _)] at ht ⊢
    have h2' : errL1 (I.indicator h - ψ) t a b ≤ 2 * (e / 4) := by
      refine (errL1_le_of_integrable hd hdi htpos a b).trans ?_
      gcongr
      simpa [Real.norm_eq_abs] using hψi
    calc errL1 (I.indicator h) t a b = errL1 ((I.indicator h - ψ) + ψ) t a b := by
          rw [sub_add_cancel]
      _ ≤ errL1 (I.indicator h - ψ) t a b + errL1 ψ t a b := hd.errL1_add_le hEψ htpos a b
      _ < e := by linarith
  have T2 := errL1_tendsto_outer hE a b
  refine squeeze_zero' (Eventually.of_forall fun t ↦ errL1_nonneg _ _ _ _) ?_
    (by simpa using T1.add T2)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  calc errL1 h t a b = errL1 (I.indicator h + Iᶜ.indicator h) t a b := by
        rw [indicator_self_add_compl]
    _ ≤ _ := hE1.errL1_add_le hE2 ht a b

end Nishihara
