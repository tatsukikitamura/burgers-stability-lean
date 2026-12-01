module

public import Nishihara.InitData
public import Nishihara.BurgersSolution

/-!
# 正規化 $\frac{x - x_0}{\varepsilon} \rightsquigarrow x$, $\frac{t}{\varepsilon} \rightsquigarrow t$

卒論 §6 冒頭の正規化を Hopf–Cole 解 `burgersSol` について示す:
$v(x, t) = \tilde v\left(\frac{x - x_0}{\varepsilon}, \frac{t}{\varepsilon}\right)$,
$\tilde v$ は $\varepsilon = 1$、初期値 $\tilde v_0(\eta) = v_0(x_0 + \varepsilon\eta)$ の Hopf–Cole 解。
-/

@[expose] public section

open Set Filter Topology Function Real MeasureTheory

namespace Nishihara

/-- 一次変換による置換積分 $\int G(a + \varepsilon\eta)\,\dd\eta = \varepsilon^{-1}\int G$。 -/
theorem integral_comp_affine {ε : ℝ} (hε : 0 < ε) (G : ℝ → ℝ) (a : ℝ) :
    ∫ η, G (a + ε * η) = ε⁻¹ * ∫ y, G y := by
  have h := Measure.integral_comp_mul_left (fun y ↦ G (a + y)) ε
  simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr hε)] at h
  rw [h, integral_add_left_eq_self]

/-- $\Gamma(\varepsilon z, \varepsilon^2 t) = \varepsilon^{-1}\Gamma(z, t)$。 -/
theorem heatKernel_scale {ε : ℝ} (hε : 0 < ε) (z : ℝ) {t : ℝ} (ht : 0 < t) :
    heatKernel (ε * z) (ε ^ 2 * t) = ε⁻¹ * heatKernel z t := by
  unfold heatKernel
  have e1 : 4 * π * (ε ^ 2 * t) = ε ^ 2 * (4 * π * t) := by ring
  rw [e1, Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le]
  have e2 : -(ε * z) ^ 2 / (4 * (ε ^ 2 * t)) = -z ^ 2 / (4 * t) := by
    field_simp
  rw [e2]
  have : 0 < sqrt (4 * π * t) := Real.sqrt_pos.mpr (by positivity)
  field_simp

/-- 熱方程式の解のスケーリング。 -/
theorem heatSol_scale {ε : ℝ} (hε : 0 < ε) (g : ℝ → ℝ) (a x t : ℝ) (ht : 0 < t) :
    heatSol g (a + ε * x) (ε ^ 2 * t) = heatSol (fun η ↦ g (a + ε * η)) x t := by
  unfold heatSol
  rw [← mul_inv_cancel_left₀ hε.ne' (∫ y, heatKernel (a + ε * x - y) (ε ^ 2 * t) * g y),
    ← integral_comp_affine hε (fun y ↦ heatKernel (a + ε * x - y) (ε ^ 2 * t) * g y) a,
    ← integral_const_mul]
  congr 1
  funext η
  rw [show a + ε * x - (a + ε * η) = ε * (x - η) by ring, heatKernel_scale hε _ ht]
  field_simp

section
variable {ε M : ℝ} {v0 : ℝ → ℝ}

/-- $g(a + \varepsilon\eta) = g(a)\,\tilde g(\eta)$。 -/
theorem burgersInit_scale (hε : 0 < ε) (hmeas : Measurable v0) (hM : ∀ x, |v0 x| ≤ M)
    (a η : ℝ) :
    burgersInit ε v0 (a + ε * η) =
      burgersInit ε v0 a * burgersInit 1 (fun ζ ↦ v0 (a + ε * ζ)) η := by
  simp only [burgersInit]
  rw [← exp_add]
  congr 1
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_bdd hmeas hM 0 a)
    (intervalIntegrable_of_bdd hmeas hM a (a + ε * η))
  have h2 := intervalIntegral.integral_comp_add_mul (f := v0) (a := 0) (b := η) hε.ne' a
  simp only [mul_zero, add_zero, smul_eq_mul] at h2
  rw [← h1, h2]
  field_simp
  ring

theorem measurable_scale (hmeas : Measurable v0) (a : ℝ) :
    Measurable (fun ζ ↦ v0 (a + ε * ζ)) :=
  hmeas.comp (measurable_const.add (measurable_const.mul measurable_id))

/-- $v(a + \varepsilon x, \varepsilon t) = \tilde v(x, t)$
（$\tilde v_0(\eta) = v_0(a + \varepsilon\eta)$, 粘性 $1$）。 -/
theorem burgersSol_scale (hε : 0 < ε) (hmeas : Measurable v0) (hM : ∀ x, |v0 x| ≤ M)
    (a x : ℝ) {t : ℝ} (ht : 0 < t) :
    burgersSol ε v0 (a + ε * x) (ε * t) = burgersSol 1 (fun ζ ↦ v0 (a + ε * ζ)) x t := by
  have hM' : ∀ x, |v0 (a + ε * x)| ≤ M := fun x ↦ hM _
  rw [burgersSol_eq hε hmeas hM (by positivity),
    burgersSol_eq one_pos (measurable_scale hmeas a) hM' ht]
  rw [show ε * (ε * t) = ε ^ 2 * t by ring, heatSol_scale hε _ _ _ _ ht,
    heatSol_scale hε _ _ _ _ ht, one_mul]
  simp_rw [burgersInit_scale hε hmeas hM a]
  have hc := burgersInit_pos (ε := ε) (v0 := v0) a
  have e1 : (fun η ↦ v0 (a + ε * η) *
        (burgersInit ε v0 a * burgersInit 1 (fun ζ ↦ v0 (a + ε * ζ)) η))
      = fun η ↦ burgersInit ε v0 a * (v0 (a + ε * η) * burgersInit 1 (fun ζ ↦ v0 (a + ε * ζ)) η) :=
    funext fun η ↦ by ring
  rw [e1]
  unfold heatSol
  simp_rw [mul_left_comm _ (burgersInit ε v0 a)]
  rw [integral_const_mul, integral_const_mul, mul_div_mul_left _ _ hc.ne']

end

end Nishihara
