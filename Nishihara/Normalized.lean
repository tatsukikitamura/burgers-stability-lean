module

public import Nishihara.Scaling

/-!
# 正規化した Hopf–Cole 解と線形方程式 (I), (II) の明示解

正規化 $\varepsilon = 1$, $x_0 = 0$ の下で、初期値 $\tilde v_0$ の Hopf–Cole 解 $\tilde v$ と進行波
$V(\xi) = s + U(\xi)$ に対し、$u_0 := \tilde v_0 - V$ が可積分ならば、$\xi = x - st$ として
$$\tilde v(x, t) - V(\xi) = -2\,\frac{\psi(\xi, t)}{\phi(\xi, t)},$$
$\phi$ は (8.3)（初期値 $\phi_0$ (7.3)）、$\psi$ は (9.2)（初期値 $\psi_0 = -\frac12 u_0\phi_0$）。
鍵は $g(y) = c\,e^{-sy/2}\cosh(dy)\,\phi_0(y)$ と、平方完成
$\Gamma(x - y, t)\,e^{-sy/2} = e^{-sx/2 + s^2t/4}\,\Gamma(x - st - y, t)$。
-/

@[expose] public section

open Set Filter Topology Function Real MeasureTheory

namespace Nishihara

theorem modKernel_nonneg (vp vm ξ t η : ℝ) : 0 ≤ modKernel vp vm ξ t η := by
  unfold modKernel; positivity

/-- $\int\tilde\Gamma(\xi, t; \eta)\,\dd\eta = 1$（再生性 (8.4) で $\phi_\pm = 1$）。 -/
theorem integral_modKernel {vp vm : ℝ} (hv : vp < vm) (ξ : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ η, modKernel vp vm ξ t η = 1 := by
  have h := prop_reproduce hv 1 1 (ξ := ξ) ht
  simp only [Phi, sub_self, zero_div, zero_mul, sub_zero] at h
  norm_num at h
  exact h.symm

/-- 正規化した進行波 $V(\xi) = s + U(\xi)$。 -/
theorem travelingWave_one {vp vm : ℝ} (ζ : ℝ) :
    travelingWave vp vm 1 0 ζ = (vp + vm) / 2 + coefU vp vm ζ := by
  simp only [travelingWave, coefU, mul_one, sub_zero]
  ring

section
variable {vp vm M : ℝ} {w0 : ℝ → ℝ}

theorem integrable_modKernel_mul_initPhi (hv : vp < vm) {u0 : ℝ → ℝ} (hint : Integrable u0)
    (ξ : ℝ) {t : ℝ} (ht : 0 < t) : Integrable (fun η ↦ modKernel vp vm ξ t η * initPhi u0 η) :=
  (integrable_modKernel hv ht).mul_bdd (continuous_initPhi hint).aestronglyMeasurable
    (Eventually.of_forall fun η ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (initPhi_pos η)]; exact initPhi_le hint η)

/-- $\phi(\xi, t) \ge e^{-W/2}$, $W = \int|u_0|$。 -/
theorem solI_initPhi_ge (hv : vp < vm) {u0 : ℝ → ℝ} (hint : Integrable u0) (ξ : ℝ) {t : ℝ}
    (ht : 0 < t) : exp (-(∫ ζ, |u0 ζ|) / 2) ≤ solI vp vm (initPhi u0) ξ t := by
  unfold solI
  calc exp (-(∫ ζ, |u0 ζ|) / 2) = ∫ η, modKernel vp vm ξ t η * exp (-(∫ ζ, |u0 ζ|) / 2) := by
        rw [integral_mul_const, integral_modKernel hv ξ ht, one_mul]
    _ ≤ _ := integral_mono ((integrable_modKernel hv ht).mul_const _)
        (integrable_modKernel_mul_initPhi hv hint ξ ht) fun η ↦
          mul_le_mul_of_nonneg_left (initPhi_ge hint η) (modKernel_nonneg _ _ _ _ _)

/-- $\psi = \phi_\xi$。 -/
theorem deriv_solI_initPhi (hv : vp < vm) {u0 : ℝ → ℝ} (hint : Integrable u0) (ξ : ℝ) {t : ℝ}
    (ht : 0 < t) :
    deriv (fun ξ ↦ solI vp vm (initPhi u0) ξ t) ξ = solII vp vm (initPsi u0) ξ t := by
  rw [(thm_explicit2 hv (integrable_initPsi hint)).1 ξ t ht]
  simp_rw [integral_initPsi_Iic hint]
  have e : (fun ξ ↦ ∫ η, modKernel vp vm ξ t η * (initPhi u0 η - 1))
      = fun ξ ↦ solI vp vm (initPhi u0) ξ t - 1 := by
    funext ξ
    simp_rw [mul_sub, mul_one]
    rw [integral_sub (integrable_modKernel_mul_initPhi hv hint ξ ht) (integrable_modKernel hv ht),
      integral_modKernel hv ξ ht]
    rfl
  rw [e, deriv_sub_const]

/-- $g(y) = c\,e^{-sy/2}\cosh(dy)\,\phi_0(y)$, $c = e^{w(0)/2}$。 -/
theorem burgersInit_one_eq (hv : vp < vm) (hmeas : Measurable w0) (hM : ∀ x, |w0 x| ≤ M)
    (hint : Integrable (fun η ↦ w0 η - travelingWave vp vm 1 0 η)) (y : ℝ) :
    burgersInit 1 w0 y = exp (1 / 2 * ∫ ζ in Iic 0, (w0 ζ - travelingWave vp vm 1 0 ζ))
      * (exp (-((vp + vm) / 2 * y / 2)) * (cosh (d vp vm * y)
        * initPhi (fun η ↦ w0 η - travelingWave vp vm 1 0 η) y)) := by
  set u0 := fun η ↦ w0 η - travelingWave vp vm 1 0 η
  have hU : Continuous (coefU vp vm) := continuous_coefU vp vm
  have hV : ∀ a b, IntervalIntegrable (travelingWave vp vm 1 0) volume a b := fun a b ↦ by
    rw [show travelingWave vp vm 1 0 = fun ζ ↦ (vp + vm) / 2 + coefU vp vm ζ from
      funext travelingWave_one]
    exact (continuous_const.add hU).intervalIntegrable a b
  have hw : (∫ ζ in Iic y, u0 ζ) - ∫ ζ in Iic 0, u0 ζ
      = (∫ ζ in (0)..y, w0 ζ) - ((vp + vm) / 2 * y + ∫ ζ in (0)..y, coefU vp vm ζ) := by
    rw [intervalIntegral.integral_Iic_sub_Iic hint.integrableOn hint.integrableOn,
      intervalIntegral.integral_sub (intervalIntegrable_of_bdd hmeas hM 0 y) (hV 0 y)]
    simp_rw [travelingWave_one]
    rw [intervalIntegral.integral_add intervalIntegrable_const (hU.intervalIntegrable 0 y),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  have hlog := (lem_sech hv).2.2.2 y 0
  rw [mul_zero, cosh_zero] at hlog
  have hc := cosh_pos (d vp vm * y)
  rw [one_div (cosh _), log_inv] at hlog
  simp only [burgersInit, initPhi]
  rw [← exp_log hc]
  simp only [← exp_add]
  congr 1
  simp only [u0] at hw
  linarith

/-- $H(x, t) = c\,e^{-sx/2 + s^2t/4 + d^2t}\cosh(d\xi)\,\phi(\xi, t)$, $\xi = x - st$。 -/
theorem heatSol_burgersInit_one (hv : vp < vm) (hmeas : Measurable w0) (hM : ∀ x, |w0 x| ≤ M)
    (hint : Integrable (fun η ↦ w0 η - travelingWave vp vm 1 0 η)) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    heatSol (burgersInit 1 w0) x t
      = exp (1 / 2 * ∫ ζ in Iic 0, (w0 ζ - travelingWave vp vm 1 0 ζ))
        * (exp (-((vp + vm) / 2 * x / 2) + ((vp + vm) / 2) ^ 2 * t / 4 + d vp vm ^ 2 * t)
          * cosh (d vp vm * (x - (vp + vm) / 2 * t)))
        * solI vp vm (initPhi (fun η ↦ w0 η - travelingWave vp vm 1 0 η))
          (x - (vp + vm) / 2 * t) t := by
  unfold heatSol solI
  rw [← integral_const_mul]
  congr 1
  funext y
  rw [burgersInit_one_eq hv hmeas hM hint y]
  unfold modKernel heatKernel
  have hlog := (lem_sech hv).2.2.2 (x - (vp + vm) / 2 * t) y
  rw [hlog, exp_add (-((vm - vp) ^ 2 / 16) * t - (x - (vp + vm) / 2 * t - y) ^ 2 / (4 * t)),
    exp_log (div_pos (cosh_pos _) (cosh_pos _))]
  have hE : exp (-(x - y) ^ 2 / (4 * t)) * exp (-((vp + vm) / 2 * y / 2))
      = exp (-((vp + vm) / 2 * x / 2) + ((vp + vm) / 2) ^ 2 * t / 4 + d vp vm ^ 2 * t)
        * exp (-((vm - vp) ^ 2 / 16) * t - (x - (vp + vm) / 2 * t - y) ^ 2 / (4 * t)) := by
    rw [← exp_add, ← exp_add]
    congr 1
    simp only [d]
    field_simp
    ring
  have hCC : cosh (d vp vm * (x - (vp + vm) / 2 * t)) * (cosh (d vp vm * (x - (vp + vm) / 2 * t)))⁻¹
      = 1 := mul_inv_cancel₀ (cosh_pos _).ne'
  rw [div_eq_mul_inv (cosh (d vp vm * y))]
  set A := 1 / sqrt (4 * π * t)
  set c := exp (1 / 2 * ∫ ζ in Iic 0, (w0 ζ - travelingWave vp vm 1 0 ζ))
  set P := initPhi (fun η ↦ w0 η - travelingWave vp vm 1 0 η) y
  set cy := cosh (d vp vm * y)
  linear_combination (A * c * cy * P) * hE
    - (A * c * cy * P
      * exp (-((vp + vm) / 2 * x / 2) + ((vp + vm) / 2) ^ 2 * t / 4 + d vp vm ^ 2 * t)
      * exp (-((vm - vp) ^ 2 / 16) * t - (x - (vp + vm) / 2 * t - y) ^ 2 / (4 * t))) * hCC

/-- 正規化した主恒等式 $\tilde v(x, t) - V(x - st) = -2\psi(x - st, t)/\phi(x - st, t)$。 -/
theorem burgersSol_one_sub (hv : vp < vm) (hmeas : Measurable w0) (hM : ∀ x, |w0 x| ≤ M)
    (hint : Integrable (fun η ↦ w0 η - travelingWave vp vm 1 0 η)) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    burgersSol 1 w0 x t - travelingWave vp vm 1 0 (x - (vp + vm) / 2 * t)
      = -2 * solII vp vm (initPsi (fun η ↦ w0 η - travelingWave vp vm 1 0 η))
          (x - (vp + vm) / 2 * t) t
        / solI vp vm (initPhi (fun η ↦ w0 η - travelingWave vp vm 1 0 η))
          (x - (vp + vm) / 2 * t) t := by
  set u0 := fun η ↦ w0 η - travelingWave vp vm 1 0 η
  set c := exp (1 / 2 * ∫ ζ in Iic 0, u0 ζ)
  set s := (vp + vm) / 2
  set D := d vp vm
  set g := burgersInit 1 w0
  set S := fun ξ ↦ solI vp vm (initPhi u0) ξ t
  set E := fun x' ↦ -(s * x' / 2) + s ^ 2 * t / 4 + D ^ 2 * t
  set A := fun x' ↦ c * (exp (E x') * cosh (D * (x' - s * t)))
  have hHS : ∀ x', heatSol g x' t = A x' * S (x' - s * t) := fun x' ↦
    heatSol_burgersInit_one hv hmeas hM hint x' ht
  have hApos : ∀ x', 0 < A x' := fun x' ↦ by
    simp only [A]; have := cosh_pos (D * (x' - s * t)); positivity
  have hSpos : ∀ ξ, 0 < S ξ := fun ξ ↦
    (exp_pos _).trans_le (solI_initPhi_ge hv hint ξ ht)
  have hH : ∀ x', HasDerivAt (fun x' ↦ heatSol g x' t) (heatSolX g x' t) x' := fun x' ↦
    hasDerivAt_heatSol_x (measurable_burgersInit hmeas hM)
      (div_nonneg (M_nonneg hM) (by norm_num) : (0:ℝ) ≤ M / (2 * 1))
      (burgersInit_bound one_pos hmeas hM) ht
  set A' := fun x' ↦ c * (exp (E x') * (-(s / 2)) * cosh (D * (x' - s * t))
    + exp (E x') * (sinh (D * (x' - s * t)) * D))
  have hA : ∀ x', HasDerivAt A (A' x') x' := fun x' ↦ by
    have h1 : HasDerivAt E (-(s / 2)) x' := by
      have := ((hasDerivAt_id x').mul_const (s / 2)).neg.add_const (s ^ 2 * t / 4 + D ^ 2 * t)
      convert this using 1
      · funext y; simp only [E, id, Pi.neg_apply]; ring
      · simp
    have h2 : HasDerivAt (fun y ↦ cosh (D * (y - s * t))) (sinh (D * (x' - s * t)) * D) x' := by
      have := (((hasDerivAt_id x').sub_const (s * t)).const_mul D).cosh
      convert this using 1 <;> simp
    exact ((h1.exp.mul h2).const_mul c)
  -- $S(\xi) = H(\xi + st)/A(\xi + st)$
  set ξ := x - s * t
  have hSeq : S = fun ξ' ↦ heatSol g (ξ' + s * t) t / A (ξ' + s * t) := funext fun ξ' ↦ by
    rw [hHS, add_sub_cancel_right, mul_div_cancel_left₀ _ (hApos _).ne']
  have hxe : ξ + s * t = x := sub_add_cancel x (s * t)
  have hSd : HasDerivAt S ((heatSolX g x t * A x - heatSol g x t * A' x) / A x ^ 2) ξ := by
    rw [hSeq]
    have := ((hH (ξ + s * t)).div (hA (ξ + s * t)) (hApos _).ne').comp_add_const ξ (s * t)
    rw [hxe] at this
    exact this
  rw [← deriv_solI_initPhi hv hint ξ ht]
  change _ = -2 * deriv S ξ / S ξ
  rw [hSd.deriv, burgersSol, one_mul, travelingWave_one]
  have hS := hHS x
  rw [show x - s * t = ξ from rfl] at hS
  rw [hS]
  have hc0 := (cosh_pos (D * ξ)).ne'
  have hAx := (hApos x).ne'
  have hSx := (hSpos ξ).ne'
  simp only [A, A', coefU, tanh_eq_sinh_div_cosh] at *
  rw [show x - s * t = ξ from rfl]
  have hD : (vm - vp) / 4 = D := rfl
  rw [hD]
  have hce := (exp_pos (E x)).ne'
  have hcc : c ≠ 0 := (exp_pos _).ne'
  field_simp
  simp only [D, d, s]
  ring

end

end Nishihara
