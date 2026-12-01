module

public import Nishihara.HeatKernel
public import Nishihara.Perturbation
public import Mathlib.Analysis.Calculus.FDeriv.Partial

/-!
# 熱方程式の解の滑らかさ

$|g(y)| \le Me^{c|y|}$ を満たす可測関数 $g$ に対し、
$K_{i,j}(x, t) = \int\Gamma(x - y, t)(x - y)^i t^{-j} g(y)\,\dd y$ は上半平面で $C^\infty$ 級。
とくに $\int\Gamma(x - y, t)g(y)\,\dd y$ とその $x$ 微分は $C^\infty$ 級（主定理の解の存在に使う）。
-/

@[expose] public section

open Set Filter Topology Function Real MeasureTheory
open scoped ContDiff

namespace Nishihara

/-- $\Gamma(z, \tau)(1 + z^2) \le \sqrt2(1 + 16t_0)\,\Gamma(z, 2\tau)$（$0 < \tau \le 2t_0$）。 -/
theorem heatKernel_mul_le {t0 τ : ℝ} (hτ : 0 < τ) (hτ2 : τ ≤ 2 * t0) (z : ℝ) :
    heatKernel z τ * (1 + z ^ 2) ≤ sqrt 2 * (1 + 16 * t0) * heatKernel z (2 * τ) := by
  have ht0 : 0 < t0 := by linarith
  have hs2 : sqrt (4 * π * (2 * τ)) = sqrt 2 * sqrt (4 * π * τ) := by
    rw [show 4 * π * (2 * τ) = 2 * (4 * π * τ) by ring, sqrt_mul (by norm_num)]
  have hs : 0 < sqrt (4 * π * τ) := sqrt_pos.mpr (by positivity)
  have hsq2 : 0 < sqrt 2 := sqrt_pos.mpr (by norm_num)
  have h3 : 1 + z ^ 2 ≤ (1 + 16 * t0) * exp (z ^ 2 / (8 * τ)) := by
    have := add_one_le_exp (z ^ 2 / (8 * τ))
    have hz : 0 ≤ z ^ 2 / (8 * τ) := by positivity
    have h8 : z ^ 2 ≤ 16 * t0 * (z ^ 2 / (8 * τ)) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg z]
    nlinarith
  simp only [heatKernel]
  rw [hs2]
  have e : exp (-(z ^ 2) / (4 * τ)) * exp (z ^ 2 / (8 * τ)) = exp (-(z ^ 2) / (4 * (2 * τ))) := by
    rw [← exp_add]; congr 1; field_simp; ring
  calc 1 / sqrt (4 * π * τ) * exp (-(z ^ 2) / (4 * τ)) * (1 + z ^ 2)
      ≤ 1 / sqrt (4 * π * τ) * exp (-(z ^ 2) / (4 * τ)) * ((1 + 16 * t0) * exp (z ^ 2 / (8 * τ))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = sqrt 2 * (1 + 16 * t0) * (1 / (sqrt 2 * sqrt (4 * π * τ))
          * exp (-(z ^ 2) / (4 * (2 * τ)))) := by
        rw [← e]; field_simp

/-- 優関数の評価（$m$ 乗版）。 -/
theorem heat_domN (m : ℕ) : ∀ {t0 : ℝ}, 0 < t0 → ∀ (c x0 : ℝ), 0 ≤ c →
    ∃ C β, 0 < β ∧ ∀ x τ y, |x - x0| ≤ 1 → t0 / 2 ≤ τ → τ ≤ 2 * t0 →
      heatKernel (x - y) τ * (1 + (x - y) ^ 2) ^ m * exp (c * |y|)
        ≤ C * exp (-β * (x0 - y) ^ 2) := by
  induction m with
  | zero =>
    intro t0 ht0 c x0 hc
    obtain ⟨C, β, hβ, h⟩ := heat_dom ht0 c x0 hc
    refine ⟨C, β, hβ, fun x τ y hx hτ1 hτ2 ↦ le_trans ?_ (h x τ y hx hτ1 hτ2)⟩
    have hΓ := ((prop_heat_basic 0).2.1 (x - y) τ (by linarith)).le
    rw [pow_zero, mul_one]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hΓ (by nlinarith [sq_nonneg (x - y)]))
      (exp_pos _).le
  | succ m ih =>
    intro t0 ht0 c x0 hc
    obtain ⟨C, β, hβ, h⟩ := ih (t0 := 2 * t0) (by positivity) c x0 hc
    set K := sqrt 2 * (1 + 16 * t0)
    refine ⟨K * C, β, hβ, fun x τ y hx hτ1 hτ2 ↦ ?_⟩
    have hτ : 0 < τ := by linarith
    have hΓ := heatKernel_mul_le hτ hτ2 (x - y)
    have h1 := h x (2 * τ) y hx (by linarith) (by linarith)
    calc heatKernel (x - y) τ * (1 + (x - y) ^ 2) ^ (m + 1) * exp (c * |y|)
        = heatKernel (x - y) τ * (1 + (x - y) ^ 2) * ((1 + (x - y) ^ 2) ^ m * exp (c * |y|)) := by
          ring
      _ ≤ K * heatKernel (x - y) (2 * τ) * ((1 + (x - y) ^ 2) ^ m * exp (c * |y|)) :=
          mul_le_mul_of_nonneg_right hΓ (by positivity)
      _ = K * (heatKernel (x - y) (2 * τ) * (1 + (x - y) ^ 2) ^ m * exp (c * |y|)) := by ring
      _ ≤ K * (C * exp (-β * (x0 - y) ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = K * C * exp (-β * (x0 - y) ^ 2) := by ring

theorem heat_dom_mulN {m : ℕ} {t0 c x0 M C β A : ℝ} {g : ℝ → ℝ}
    (hdom : ∀ x τ y, |x - x0| ≤ 1 → t0 / 2 ≤ τ → τ ≤ 2 * t0 →
      heatKernel (x - y) τ * (1 + (x - y) ^ 2) ^ m * exp (c * |y|) ≤ C * exp (-β * (x0 - y) ^ 2))
    (hgb : ∀ y, |g y| ≤ M * exp (c * |y|)) (hA : 0 ≤ A) {x τ y P : ℝ}
    (hx : |x - x0| ≤ 1) (hτ1 : t0 / 2 ≤ τ) (hτ2 : τ ≤ 2 * t0) (hτ : 0 < τ)
    (hP : |P| ≤ A * (1 + (x - y) ^ 2) ^ m) :
    ‖heatKernel (x - y) τ * P * g y‖ ≤ A * M * (C * exp (-β * (x0 - y) ^ 2)) := by
  have hM : 0 ≤ M := by
    have := (abs_nonneg _).trans (hgb 0)
    rw [abs_zero, mul_zero, exp_zero, mul_one] at this; exact this
  have hΓ := ((prop_heat_basic 0).2.1 (x - y) τ hτ).le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hΓ]
  calc heatKernel (x - y) τ * |P| * |g y|
      ≤ heatKernel (x - y) τ * (A * (1 + (x - y) ^ 2) ^ m) * (M * exp (c * |y|)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hP hΓ) (hgb y) (abs_nonneg _) (by positivity)
    _ = A * M * (heatKernel (x - y) τ * (1 + (x - y) ^ 2) ^ m * exp (c * |y|)) := by ring
    _ ≤ A * M * (C * exp (-β * (x0 - y) ^ 2)) :=
        mul_le_mul_of_nonneg_left (hdom x τ y hx hτ1 hτ2) (mul_nonneg hA hM)

/-- $|z|^k \le (1 + z^2)^m$（$k \le m$）。 -/
theorem abs_pow_le_one_add_sq_pow {k m : ℕ} (hkm : k ≤ m) (z : ℝ) : |z| ^ k ≤ (1 + z ^ 2) ^ m :=
  (pow_le_pow_left₀ (abs_nonneg z) (abs_le_one_add_sq z) k).trans
    (pow_le_pow_right₀ (by nlinarith [sq_nonneg z]) hkm)

/-- 偏導関数 $f_x, f_t$ が開集合 $s$ 上で存在して $C^n$ 級ならば、$f$ は $s$ 上 $C^{n+1}$ 級。 -/
theorem contDiffOn_succ_of_partials {f fx ft : ℝ → ℝ → ℝ} {s : Set (ℝ × ℝ)} (hs : IsOpen s)
    {n : ℕ}
    (hx : ∀ p ∈ s, HasDerivAt (fun x ↦ f x p.2) (fx p.1 p.2) p.1)
    (ht : ∀ p ∈ s, HasDerivAt (fun t ↦ f p.1 t) (ft p.1 p.2) p.2)
    (hfx : ContDiffOn ℝ n (uncurry fx) s) (hft : ContDiffOn ℝ n (uncurry ft) s) :
    ContDiffOn ℝ (n + 1) (uncurry f) s := by
  set L1 := ContinuousLinearMap.fst ℝ ℝ ℝ
  set L2 := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hF : ∀ p ∈ s, HasFDerivAt (uncurry f) (fx p.1 p.2 • L1 + ft p.1 p.2 • L2) p := by
    intro p hp
    have hev : ∀ᶠ v in 𝓝 p, v ∈ s := hs.mem_nhds hp
    have hc1 : ContinuousAt (fun v : ℝ × ℝ ↦ fx v.1 v.2 • ContinuousLinearMap.id ℝ ℝ) p :=
      ((hfx.continuousOn.continuousAt (hs.mem_nhds hp)).smul continuousAt_const)
    have hc2 : ContinuousAt (fun v : ℝ × ℝ ↦ ft v.1 v.2 • ContinuousLinearMap.id ℝ ℝ) p :=
      ((hft.continuousOn.continuousAt (hs.mem_nhds hp)).smul continuousAt_const)
    have h := hasStrictFDerivAt_uncurry_coprod (u := p) (f := f)
      (f₁ := fun x t ↦ fx x t • ContinuousLinearMap.id ℝ ℝ)
      (f₂ := fun x t ↦ ft x t • ContinuousLinearMap.id ℝ ℝ)
      (hev.mono fun v hv ↦ by
        refine (hx v hv).hasFDerivAt.congr_fderiv ?_
        ext; simp [Function.HasUncurry.uncurry])
      (hev.mono fun v hv ↦ by
        refine (ht v hv).hasFDerivAt.congr_fderiv ?_
        ext; simp [Function.HasUncurry.uncurry]) hc1 hc2
    refine h.hasFDerivAt.congr_fderiv ?_
    ext <;> simp [L1, L2, Function.HasUncurry.uncurry]
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hs]
  refine ⟨fun p hp ↦ (hF p hp).differentiableAt.differentiableWithinAt, fun h ↦ ?_, ?_⟩
  · exact absurd h (by simp)
  · refine ((hfx.smul (contDiffOn_const (c := L1))).add
      (hft.smul (contDiffOn_const (c := L2)))).congr fun p hp ↦ ?_
    exact (hF p hp).fderiv

/-- $K_{i,j}(x, t) = \int\Gamma(x - y, t)(x - y)^i t^{-j} g(y)\,\dd y$。 -/
noncomputable def heatK (g : ℝ → ℝ) (i j : ℕ) (x t : ℝ) : ℝ :=
  ∫ y, heatKernel (x - y) t * ((x - y) ^ i * t⁻¹ ^ j) * g y

/-- 被積分関数の $x$ 微分。 -/
theorem hasDerivAt_heatK_integrand_x (g : ℝ → ℝ) (i j : ℕ) (y t x : ℝ) :
    HasDerivAt (fun x ↦ heatKernel (x - y) t * ((x - y) ^ i * t⁻¹ ^ j) * g y)
      (heatKernel (x - y) t * (-(1 / 2) * ((x - y) ^ (i + 1) * t⁻¹ ^ (j + 1))
        + i * ((x - y) ^ (i - 1) * t⁻¹ ^ j)) * g y) x := by
  have h2 : HasDerivAt (fun x ↦ (x - y) ^ i * t⁻¹ ^ j) (i * (x - y) ^ (i - 1) * t⁻¹ ^ j) x := by
    have := (((hasDerivAt_id x).sub_const y).pow i).mul_const (t⁻¹ ^ j)
    refine this.congr_deriv ?_
    simp
  refine (((hasDerivAt_heatKernel_x y t x).mul h2).mul_const (g y)).congr_deriv ?_
  ring

/-- 被積分関数の $t$ 微分。 -/
theorem hasDerivAt_heatK_integrand_t (g : ℝ → ℝ) (i j : ℕ) (y x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t ↦ heatKernel (x - y) t * ((x - y) ^ i * t⁻¹ ^ j) * g y)
      (heatKernel (x - y) t * (1 / 4 * ((x - y) ^ (i + 2) * t⁻¹ ^ (j + 2))
        - (1 / 2 + j) * ((x - y) ^ i * t⁻¹ ^ (j + 1))) * g y) t := by
  have h2 : HasDerivAt (fun t ↦ (x - y) ^ i * t⁻¹ ^ j)
      ((x - y) ^ i * (-(j * t⁻¹ ^ (j + 1)))) t := by
    have := ((hasDerivAt_inv ht.ne').pow j).const_mul ((x - y) ^ i)
    refine this.congr_deriv ?_
    rcases j with _ | k
    · simp
    · simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, ← inv_pow]
      ring
  refine (((hasDerivAt_heatKernel_t (x - y) ht).mul h2).mul_const (g y)).congr_deriv ?_
  ring

section
variable {g : ℝ → ℝ} {c M : ℝ} (hg : Measurable g) (hc : 0 ≤ c)
  (hgb : ∀ y, |g y| ≤ M * exp (c * |y|))
include hg hc hgb

/-- 被積分関数は可積分。 -/
theorem integrable_heatK (i j : ℕ) {x t : ℝ} (ht : 0 < t) :
    Integrable (fun y ↦ heatKernel (x - y) t * ((x - y) ^ i * t⁻¹ ^ j) * g y) := by
  obtain ⟨C, β, hβ, hdom⟩ := heat_domN i ht c x hc
  have hb : Integrable (fun y ↦ t⁻¹ ^ j * M * (C * exp (-β * (x - y) ^ 2))) :=
    (((integrable_exp_neg_mul_sq hβ).comp_sub_left x).const_mul C).const_mul _
  refine hb.mono' (((continuous_heatKernel_sub_left _ _).mul (by fun_prop)).aestronglyMeasurable.mul
    hg.aestronglyMeasurable) (Eventually.of_forall fun y ↦ heat_dom_mulN hdom hgb (by positivity)
      (by simp) (by linarith) (by linarith) ht ?_)
  rw [abs_mul, abs_pow, abs_pow, abs_of_pos (inv_pos.mpr ht), mul_comm]
  exact mul_le_mul_of_nonneg_left (abs_pow_le_one_add_sq_pow le_rfl _) (by positivity)

/-- $\partial_x K_{i,j} = -\frac12 K_{i+1,j+1} + i K_{i-1,j}$。 -/
theorem hasDerivAt_heatK_x (i j : ℕ) {x0 t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x ↦ heatK g i j x t)
      (-(1 / 2) * heatK g (i + 1) (j + 1) x0 t + i * heatK g (i - 1) j x0 t) x0 := by
  obtain ⟨C, β, hβ, hdom⟩ := heat_domN (i + 1) ht c x0 hc
  set A := 1 / 2 * t⁻¹ ^ (j + 1) + i * t⁻¹ ^ j
  have hA : 0 ≤ A := by positivity
  have hb : Integrable (fun y ↦ A * M * (C * exp (-β * (x0 - y) ^ 2))) :=
    (((integrable_exp_neg_mul_sq hβ).comp_sub_left x0).const_mul C).const_mul _
  have hball : ∀ x ∈ Metric.ball x0 1, |x - x0| ≤ 1 := fun x hx ↦
    (by rw [Metric.mem_ball, Real.dist_eq] at hx; exact hx.le)
  have hP : ∀ x y, |-(1 / 2) * ((x - y) ^ (i + 1) * t⁻¹ ^ (j + 1))
      + i * ((x - y) ^ (i - 1) * t⁻¹ ^ j)| ≤ A * (1 + (x - y) ^ 2) ^ (i + 1) := fun x y ↦ by
    have hT : 0 < t⁻¹ := inv_pos.mpr ht
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_pow, abs_of_pos hT, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2),
      Nat.abs_cast]
    have h1 := abs_pow_le_one_add_sq_pow (le_refl (i + 1)) (x - y)
    have h2 := abs_pow_le_one_add_sq_pow (show i - 1 ≤ i + 1 by omega) (x - y)
    simp only [A]
    have : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 1 / 2 * t⁻¹ ^ (j + 1)),
      mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ i * t⁻¹ ^ j)]
  have hF' : ∀ x, Integrable (fun y ↦ heatKernel (x - y) t * (-(1 / 2) * ((x - y) ^ (i + 1)
      * t⁻¹ ^ (j + 1)) + i * ((x - y) ^ (i - 1) * t⁻¹ ^ j)) * g y) := fun x ↦ by
    have := ((integrable_heatK hg hc hgb (i + 1) (j + 1) (x := x) ht).const_mul (-(1 / 2))).add
      ((integrable_heatK hg hc hgb (i - 1) j (x := x) ht).const_mul i)
    refine this.congr (Eventually.of_forall fun y ↦ ?_)
    simp only [Pi.add_apply]; ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x0 one_pos)
    (F := fun x y ↦ heatKernel (x - y) t * ((x - y) ^ i * t⁻¹ ^ j) * g y)
    (F' := fun x y ↦ heatKernel (x - y) t * (-(1 / 2) * ((x - y) ^ (i + 1) * t⁻¹ ^ (j + 1))
        + i * ((x - y) ^ (i - 1) * t⁻¹ ^ j)) * g y)
    (bound := fun y ↦ A * M * (C * exp (-β * (x0 - y) ^ 2)))
    (Eventually.of_forall fun x ↦ (integrable_heatK hg hc hgb i j ht).aestronglyMeasurable)
    (integrable_heatK hg hc hgb i j ht) (hF' x0).aestronglyMeasurable
    (Eventually.of_forall fun y x hx ↦ heat_dom_mulN hdom hgb hA (hball x hx)
      (by linarith) (by linarith) ht (hP x y)) hb
    (Eventually.of_forall fun y x _ ↦ hasDerivAt_heatK_integrand_x g i j y t x)
  unfold heatK
  refine h.2.congr_deriv ?_
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_heatK hg hc hgb (i + 1) (j + 1) ht).const_mul _)
      ((integrable_heatK hg hc hgb (i - 1) j ht).const_mul _)]
  congr 1; funext y; ring

/-- $\partial_t K_{i,j} = \frac14 K_{i+2,j+2} - \left(\frac12 + j\right)K_{i,j+1}$。 -/
theorem hasDerivAt_heatK_t (i j : ℕ) {x t0 : ℝ} (ht0 : 0 < t0) :
    HasDerivAt (fun t ↦ heatK g i j x t)
      (1 / 4 * heatK g (i + 2) (j + 2) x t0 - (1 / 2 + j) * heatK g i (j + 1) x t0) t0 := by
  obtain ⟨C, β, hβ, hdom⟩ := heat_domN (i + 2) ht0 c x hc
  set T := 2 / t0
  set A := 1 / 4 * T ^ (j + 2) + (1 / 2 + j) * T ^ (j + 1)
  have hA : 0 ≤ A := by positivity
  have hb : Integrable (fun y ↦ A * M * (C * exp (-β * (x - y) ^ 2))) :=
    (((integrable_exp_neg_mul_sq hβ).comp_sub_left x).const_mul C).const_mul _
  have hball : ∀ τ ∈ Metric.ball t0 (t0 / 2), t0 / 2 ≤ τ ∧ τ ≤ 2 * t0 := fun τ hτ ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ
    constructor <;> linarith
  have hP : ∀ τ y, t0 / 2 ≤ τ → |1 / 4 * ((x - y) ^ (i + 2) * τ⁻¹ ^ (j + 2))
      - (1 / 2 + j) * ((x - y) ^ i * τ⁻¹ ^ (j + 1))| ≤ A * (1 + (x - y) ^ 2) ^ (i + 2) := by
    intro τ y hτ
    have hτ0 : 0 < τ := by linarith
    have hT : τ⁻¹ ≤ T := by
      simp only [T]; rw [inv_le_comm₀ hτ0 (by positivity)]; field_simp; linarith
    have hT0 : 0 < τ⁻¹ := inv_pos.mpr hτ0
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul, abs_pow, abs_of_pos hT0, abs_of_pos (by norm_num : (0:ℝ) < 1 / 4),
      abs_of_pos (by positivity : (0:ℝ) < 1 / 2 + j)]
    have h1 := abs_pow_le_one_add_sq_pow (le_refl (i + 2)) (x - y)
    have h2 := abs_pow_le_one_add_sq_pow (show i ≤ i + 2 by omega) (x - y)
    have hT1 := pow_le_pow_left₀ hT0.le hT (j + 2)
    have hT2 := pow_le_pow_left₀ hT0.le hT (j + 1)
    simp only [A]
    have hq : 0 ≤ (1 + (x - y) ^ 2) ^ (i + 2) := by positivity
    calc 1 / 4 * (|x - y| ^ (i + 2) * τ⁻¹ ^ (j + 2)) + (1 / 2 + j) * (|x - y| ^ i * τ⁻¹ ^ (j + 1))
        ≤ 1 / 4 * ((1 + (x - y) ^ 2) ^ (i + 2) * T ^ (j + 2))
          + (1 / 2 + j) * ((1 + (x - y) ^ 2) ^ (i + 2) * T ^ (j + 1)) := by
          gcongr
      _ = (1 / 4 * T ^ (j + 2) + (1 / 2 + j) * T ^ (j + 1)) * (1 + (x - y) ^ 2) ^ (i + 2) := by
          ring
  have hF' : Integrable (fun y ↦ heatKernel (x - y) t0 * (1 / 4 * ((x - y) ^ (i + 2)
      * t0⁻¹ ^ (j + 2)) - (1 / 2 + j) * ((x - y) ^ i * t0⁻¹ ^ (j + 1))) * g y) := by
    have := ((integrable_heatK hg hc hgb (i + 2) (j + 2) (x := x) ht0).const_mul (1 / 4)).sub
      ((integrable_heatK hg hc hgb i (j + 1) (x := x) ht0).const_mul (1 / 2 + j))
    refine this.congr (Eventually.of_forall fun y ↦ ?_)
    simp only [Pi.sub_apply]; ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t0 (by linarith : 0 < t0 / 2))
    (F := fun τ y ↦ heatKernel (x - y) τ * ((x - y) ^ i * τ⁻¹ ^ j) * g y)
    (F' := fun τ y ↦ heatKernel (x - y) τ * (1 / 4 * ((x - y) ^ (i + 2) * τ⁻¹ ^ (j + 2))
        - (1 / 2 + j) * ((x - y) ^ i * τ⁻¹ ^ (j + 1))) * g y)
    (bound := fun y ↦ A * M * (C * exp (-β * (x - y) ^ 2)))
    (Eventually.of_forall fun τ ↦ ((continuous_heatKernel_sub_left _ _).mul
      (by fun_prop)).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (integrable_heatK hg hc hgb i j ht0) hF'.aestronglyMeasurable
    (Eventually.of_forall fun y τ hτ ↦ heat_dom_mulN hdom hgb hA (by simp)
      (hball τ hτ).1 (hball τ hτ).2 (by linarith [(hball τ hτ).1]) (hP τ y (hball τ hτ).1)) hb
    (Eventually.of_forall fun y τ hτ ↦
      hasDerivAt_heatK_integrand_t g i j y x (by linarith [(hball τ hτ).1]))
  unfold heatK
  refine h.2.congr_deriv ?_
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((integrable_heatK hg hc hgb (i + 2) (j + 2) ht0).const_mul _)
      ((integrable_heatK hg hc hgb i (j + 1) ht0).const_mul _)]
  congr 1; funext y; ring

/-- $K_{i,j}$ は上半平面で連続。 -/
theorem continuousOn_heatK (i j : ℕ) : ContinuousOn (uncurry (heatK g i j)) upperHalf := by
  intro p0 hp0
  obtain ⟨x0, t0⟩ := p0
  change 0 < t0 at hp0
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨C, β, hβ, hdom⟩ := heat_domN i hp0 c x0 hc
  set A := (2 / t0) ^ j
  have hn : ∀ᶠ p : ℝ × ℝ in 𝓝 (x0, t0), |p.1 - x0| < 1 ∧ t0 / 2 < p.2 ∧ p.2 < 2 * t0 := by
    have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (x0, t0), p.1 ∈ Ioo (x0 - 1) (x0 + 1) :=
      continuous_fst.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
    have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (x0, t0), p.2 ∈ Ioo (t0 / 2) (2 * t0) :=
      continuous_snd.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [h1, h2] with p hp1 hp2
    refine ⟨?_, hp2.1, hp2.2⟩
    rw [abs_lt]; constructor <;> linarith [hp1.1, hp1.2]
  have hcont : ∀ y, ContinuousAt
      (fun p : ℝ × ℝ ↦ heatKernel (p.1 - y) p.2 * ((p.1 - y) ^ i * p.2⁻¹ ^ j) * g y) (x0, t0) := by
    intro y
    have h4 : (4 * π * t0) ≠ 0 := by positivity
    unfold heatKernel
    fun_prop (disch := simp [Real.sqrt_ne_zero', hp0, hp0.ne', pi_pos])
  have := continuousAt_of_dominated (x₀ := (x0, t0))
    (F := fun p y ↦ heatKernel (p.1 - y) p.2 * ((p.1 - y) ^ i * p.2⁻¹ ^ j) * g y)
    (bound := fun y ↦ A * M * (C * exp (-β * (x0 - y) ^ 2)))
    (Eventually.of_forall fun p ↦ ((continuous_heatKernel_sub_left _ _).mul
      (by fun_prop)).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (hn.mono fun p hp ↦ Eventually.of_forall fun y ↦ by
      have hτ : 0 < p.2 := by linarith [hp.2.1]
      refine heat_dom_mulN hdom hgb (by positivity) hp.1.le hp.2.1.le hp.2.2.le hτ ?_
      have hT : p.2⁻¹ ≤ 2 / t0 := by
        rw [inv_le_comm₀ hτ (by positivity)]; field_simp; linarith [hp.2.1]
      rw [abs_mul, abs_pow, abs_pow, abs_of_pos (inv_pos.mpr hτ), mul_comm]
      exact mul_le_mul (pow_le_pow_left₀ (inv_pos.mpr hτ).le hT j)
        (abs_pow_le_one_add_sq_pow le_rfl _) (by positivity) (by positivity))
    ((((integrable_exp_neg_mul_sq hβ).comp_sub_left x0).const_mul C).const_mul _)
    (Eventually.of_forall hcont)
  exact this

/-- $K_{i,j}$ は上半平面で $C^\infty$ 級。 -/
theorem contDiffOn_heatK (i j : ℕ) : ContDiffOn ℝ ∞ (uncurry (heatK g i j)) upperHalf := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing i j with
  | zero => exact contDiffOn_zero.mpr (continuousOn_heatK hg hc hgb i j)
  | succ n ih =>
    have h := contDiffOn_succ_of_partials isOpen_upperHalf (n := n) (f := heatK g i j)
      (fx := fun x t ↦ -(1 / 2) * heatK g (i + 1) (j + 1) x t + i * heatK g (i - 1) j x t)
      (ft := fun x t ↦ 1 / 4 * heatK g (i + 2) (j + 2) x t - (1 / 2 + j) * heatK g i (j + 1) x t)
      (fun p hp ↦ hasDerivAt_heatK_x hg hc hgb i j hp)
      (fun p hp ↦ hasDerivAt_heatK_t hg hc hgb i j hp)
      (((ih (i + 1) (j + 1)).const_smul (-(1 / 2) : ℝ)).add ((ih (i - 1) j).const_smul (i : ℝ)))
      (((ih (i + 2) (j + 2)).const_smul (1 / 4 : ℝ)).sub
        ((ih i (j + 1)).const_smul (1 / 2 + j : ℝ)))
    exact_mod_cast h

/-- 熱方程式の解 $\int\Gamma(x - y, t)g(y)\,\dd y$ は上半平面で $C^\infty$ 級。 -/
theorem contDiffOn_heatSol : ContDiffOn ℝ ∞ (uncurry (heatSol g)) upperHalf := by
  refine (contDiffOn_heatK hg hc hgb 0 0).congr fun p _ ↦ ?_
  simp only [uncurry, heatSol, heatK, pow_zero, mul_one]

/-- $\int\Gamma_x(x - y, t)g(y)\,\dd y$ は上半平面で $C^\infty$ 級。 -/
theorem contDiffOn_heatSolX : ContDiffOn ℝ ∞ (uncurry (heatSolX g)) upperHalf := by
  refine ((contDiffOn_heatK hg hc hgb 1 1).const_smul (-(1 / 2) : ℝ)).congr fun p hp ↦ ?_
  change 0 < p.2 at hp
  simp only [uncurry, heatSolX, heatK, smul_eq_mul, pow_one]
  rw [← integral_const_mul]
  congr 1; funext y
  field_simp; ring

end

end Nishihara
