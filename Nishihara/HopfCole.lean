module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Nishihara.Perturbation

/-!
# 第 8 章 Hopf–Cole 変換による線形化

卒論 §7 の命題 `prop:hopf`（Hopf–Cole 変換 $u = -2(\log(\phi))_\xi$ で (7.1) の解から
(6.1) の解が得られ、$\psi = \phi_\xi$ が (7.2) を満たすこと）と、
命題 `prop:init`（初期値 (7.3)–(7.5)）。

`prop:hopf` の Lean での証明は、$\log(\phi)$ を経由せず $\phi$ の偏導関数で直接計算する。
-/

@[expose] public section

open Set Filter Topology Function Real MeasureTheory
open scoped ContDiff

namespace Nishihara

/-- 命題 `prop:hopf`. $\phi$ を $\mathbb{R} \times (0, \infty)$ 上で $C^\infty$ 級の正値関数とし、
(7.1) $\phi_t - \phi_{\xi\xi} + U\phi_\xi = 0$ を満たすとする。このとき
$u := -2\phi_\xi/\phi = -2(\log(\phi))_\xi$ は $u_t - u_{\xi\xi} + (u^2/2 + Uu)_\xi = 0$ を満たし、
$\psi := \phi_\xi$ は (7.2) $\psi_t - \psi_{\xi\xi} + (U\psi)_\xi = 0$ を満たす。 -/
theorem prop_hopf {U : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    (hU : Differentiable ℝ U)
    (hφ : ContDiffOn ℝ ∞ (uncurry φ) upperHalf)
    (hpos : ∀ ξ t, 0 < t → 0 < φ ξ t)
    (h26 : ∀ ξ t, 0 < t → dt φ ξ t - dξ (dξ φ) ξ t + U ξ * dξ φ ξ t = 0) :
    let u : ℝ → ℝ → ℝ := fun ξ t ↦ -2 * dξ φ ξ t / φ ξ t
    let ψ : ℝ → ℝ → ℝ := dξ φ
    (∀ ξ t, 0 < t → u ξ t = -2 * dξ (fun ξ t ↦ log (φ ξ t)) ξ t) ∧
    (∀ ξ t, 0 < t →
      dt u ξ t - dξ (dξ u) ξ t + dξ (fun ξ t ↦ u ξ t ^ 2 / 2 + U ξ * u ξ t) ξ t = 0) ∧
    (∀ ξ t, 0 < t → dt ψ ξ t - dξ (dξ ψ) ξ t + dξ (fun ξ t ↦ U ξ * ψ ξ t) ξ t = 0) := by
  intro u ψ
  have hΩ := isOpen_upperHalf
  have hφ1 := contDiffOn_dξ hφ hΩ
  have hφ2 := contDiffOn_dξ hφ1 hΩ
  have hφt := contDiffOn_dt hφ hΩ
  -- 各 $t > 0$ での $\xi$ 方向・$t$ 方向の微分
  have d0 : ∀ η t, 0 < t → HasDerivAt (fun η ↦ φ η t) (dξ φ η t) η :=
    fun η t ht ↦ hasDerivAt_dξ hφ hΩ (show (η, t) ∈ upperHalf from ht)
  have d1 : ∀ η t, 0 < t → HasDerivAt (fun η ↦ dξ φ η t) (dξ (dξ φ) η t) η :=
    fun η t ht ↦ hasDerivAt_dξ hφ1 hΩ (show (η, t) ∈ upperHalf from ht)
  have d2 : ∀ η t, 0 < t → HasDerivAt (fun η ↦ dξ (dξ φ) η t) (dξ (dξ (dξ φ)) η t) η :=
    fun η t ht ↦ hasDerivAt_dξ hφ2 hΩ (show (η, t) ∈ upperHalf from ht)
  have dtt : ∀ η t, 0 < t → HasDerivAt (fun η ↦ dt φ η t) (dξ (dt φ) η t) η :=
    fun η t ht ↦ hasDerivAt_dξ hφt hΩ (show (η, t) ∈ upperHalf from ht)
  have e0 : ∀ ξ t, 0 < t → HasDerivAt (fun τ ↦ φ ξ τ) (dt φ ξ t) t :=
    fun ξ t ht ↦ hasDerivAt_dt hφ hΩ (show (ξ, t) ∈ upperHalf from ht)
  have e1 : ∀ ξ t, 0 < t → HasDerivAt (fun τ ↦ dξ φ ξ τ) (dt (dξ φ) ξ t) t :=
    fun ξ t ht ↦ hasDerivAt_dt hφ1 hΩ (show (ξ, t) ∈ upperHalf from ht)
  -- (7.2): (7.1) を $\xi$ で微分し、$(\phi_t)_\xi = (\phi_\xi)_t$ を用いる
  have h27 : ∀ ξ t, 0 < t → dt (dξ φ) ξ t
      = dξ (dξ (dξ φ)) ξ t - deriv U ξ * dξ φ ξ t - U ξ * dξ (dξ φ) ξ t := by
    intro ξ t ht
    have hg := ((dtt ξ t ht).sub (d2 ξ t ht)).add ((hU ξ).hasDerivAt.mul (d1 ξ t ht))
    have hz : (fun η ↦ dt φ η t - dξ (dξ φ) η t + U η * dξ φ η t) = fun _ ↦ 0 :=
      funext fun η ↦ h26 η t ht
    have h0 : dξ (dt φ) ξ t - dξ (dξ (dξ φ)) ξ t + (deriv U ξ * dξ φ ξ t + U ξ * dξ (dξ φ) ξ t)
        = 0 := by
      have h1 : deriv (fun η ↦ dt φ η t - dξ (dξ φ) η t + U η * dξ φ η t) ξ = _ := hg.deriv
      rw [hz, deriv_const] at h1
      linarith
    rw [dt_dξ hφ hΩ (show (ξ, t) ∈ upperHalf from ht)]
    linarith
  refine ⟨fun ξ t ht ↦ ?_, fun ξ t ht ↦ ?_, fun ξ t ht ↦ ?_⟩
  · -- $u = -2(\log(\phi))_\xi$
    have hl := (d0 ξ t ht).log (hpos ξ t ht).ne'
    change _ = -2 * deriv (fun η ↦ log (φ η t)) ξ
    rw [hl.deriv]
    simp only [u]
    ring
  · -- (6.1)
    have hne : ∀ η, φ η t ≠ 0 := fun η ↦ (hpos η t ht).ne'
    -- $u_\xi$
    have hu1 : ∀ η, HasDerivAt (fun η ↦ u η t)
        ((-2 * dξ (dξ φ) η t * φ η t - -2 * dξ φ η t * dξ φ η t) / φ η t ^ 2) η :=
      fun η ↦ ((d1 η t ht).const_mul (-2)).div (d0 η t ht) (hne η)
    have hu1' : (fun η ↦ dξ u η t) = fun η ↦
        (-2 * dξ (dξ φ) η t * φ η t - -2 * dξ φ η t * dξ φ η t) / φ η t ^ 2 :=
      funext fun η ↦ (hu1 η).deriv
    -- $u_{\xi\xi}$
    have hu2 := ((((d2 ξ t ht).const_mul (-2)).mul (d0 ξ t ht)).sub
      (((d1 ξ t ht).const_mul (-2)).mul (d1 ξ t ht))).div ((d0 ξ t ht).pow 2)
      (pow_ne_zero 2 (hne ξ))
    have hu2' := (show dξ (dξ u) ξ t = deriv (fun η ↦
        (-2 * dξ (dξ φ) η t * φ η t - -2 * dξ φ η t * dξ φ η t) / φ η t ^ 2) ξ by
      change deriv (fun η ↦ dξ u η t) ξ = _
      rw [hu1']).trans hu2.deriv
    -- $u_t$
    have hut : dt u ξ t = _ :=
      (((e1 ξ t ht).const_mul (-2)).div (e0 ξ t ht) (hne ξ)).deriv
    -- $\left(\frac{u^2}{2} + Uu\right)_\xi$
    have hflux : dξ (fun ξ t ↦ u ξ t ^ 2 / 2 + U ξ * u ξ t) ξ t = _ :=
      ((((hu1 ξ).pow 2).div_const 2).add ((hU ξ).hasDerivAt.mul (hu1 ξ))).deriv
    rw [hu2', hut, hflux, h27 ξ t ht]
    have h26' : dt φ ξ t = dξ (dξ φ) ξ t - U ξ * dξ φ ξ t := by linarith [h26 ξ t ht]
    rw [h26']
    simp only [u, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
    have hφne := hne ξ
    field_simp
    push_cast
    ring_nf
    field_simp
    ring
  · -- (7.2)
    have hflux : dξ (fun ξ t ↦ U ξ * ψ ξ t) ξ t
        = deriv U ξ * dξ φ ξ t + U ξ * dξ (dξ φ) ξ t :=
      ((hU ξ).hasDerivAt.mul (d1 ξ t ht)).deriv
    change dt (dξ φ) ξ t - dξ (dξ (dξ φ)) ξ t + _ = 0
    rw [hflux, h27 ξ t ht]
    ring

/-- 命題 `prop:init`. $\int_{-\infty}^{\infty} u_0(\xi)\,\dd\xi = 0$ を満たす $u_0$ に対し
$\phi_0(\xi) := \exp\left(-\frac12\int_{-\infty}^{\xi} u_0(\zeta)\,\dd\zeta\right)$ (7.3) と定めると、
$\phi_0 > 0$, $\phi_0' = -\frac12 u_0 \phi_0$, $u_0 = -2\phi_0'/\phi_0 = -2\psi_0/\phi_0$（(7.4)）、
$\phi_0(\xi) \to 1$ ($\xi \to \pm\infty$) (7.5)。 -/
theorem prop_init {u0 : ℝ → ℝ} (hcont : Continuous u0) (hint : Integrable u0)
    (h23 : ∫ ζ, u0 ζ = 0) :
    let φ0 : ℝ → ℝ := fun ξ ↦ exp (-(1 / 2) * ∫ ζ in Iic ξ, u0 ζ)
    (∀ ξ, 0 < φ0 ξ) ∧
    (∀ ξ, HasDerivAt φ0 (-(1 / 2) * u0 ξ * φ0 ξ) ξ) ∧
    (∀ ξ, u0 ξ = -2 * deriv φ0 ξ / φ0 ξ) ∧
    Tendsto φ0 atTop (𝓝 1) ∧ Tendsto φ0 atBot (𝓝 1) := by
  intro φ0
  have hI : ∀ a, IntegrableOn u0 (Iic a) := fun a ↦ hint.integrableOn
  -- $\int_{-\infty}^{\xi} u_0 = \int_{-\infty}^{0} u_0 + \int_0^{\xi} u_0$
  have hsplit : ∀ ξ, ∫ ζ in Iic ξ, u0 ζ = (∫ ζ in Iic 0, u0 ζ) + ∫ ζ in (0)..ξ, u0 ζ := by
    intro ξ
    rw [← intervalIntegral.integral_Iic_sub_Iic (hI 0) (hI ξ)]
    ring
  have hIder : ∀ ξ, HasDerivAt (fun ξ ↦ ∫ ζ in Iic ξ, u0 ζ) (u0 ξ) ξ := by
    intro ξ
    have h := ((hcont.integral_hasStrictDerivAt 0 ξ).hasDerivAt).const_add (∫ ζ in Iic 0, u0 ζ)
    exact h.congr_of_eventuallyEq (Eventually.of_forall hsplit)
  have hpos : ∀ ξ, 0 < φ0 ξ := fun ξ ↦ exp_pos _
  have hder : ∀ ξ, HasDerivAt φ0 (-(1 / 2) * u0 ξ * φ0 ξ) ξ := by
    intro ξ
    have h := ((hIder ξ).const_mul (-(1 / 2))).exp
    convert h using 1
    simp only [φ0]
    ring
  -- $\xi \to -\infty$:
  -- $\int_{-\infty}^{\xi} u_0 = \int_{-\infty}^{0} u_0 - \int_{\xi}^{0} u_0 \to 0$
  have hbot : Tendsto (fun ξ ↦ ∫ ζ in Iic ξ, u0 ζ) atBot (𝓝 0) := by
    have h := (intervalIntegral_tendsto_integral_Iic 0 (hI 0) tendsto_id).const_sub
      (∫ ζ in Iic 0, u0 ζ)
    rw [sub_self] at h
    refine h.congr fun ξ ↦ ?_
    change (∫ ζ in Iic 0, u0 ζ) - ∫ x in ξ..0, u0 x = _
    rw [← intervalIntegral.integral_Iic_sub_Iic (hI ξ) (hI 0)]
    ring
  -- $\xi \to +\infty$: $\int_{-\infty}^{\xi} u_0 \to \int_{-\infty}^{0} u_0 + \int_{0}^{\infty} u_0
  -- = \int_{-\infty}^{\infty} u_0 = 0$
  have htop : Tendsto (fun ξ ↦ ∫ ζ in Iic ξ, u0 ζ) atTop (𝓝 0) := by
    have h := (intervalIntegral_tendsto_integral_Ioi 0 hint.integrableOn tendsto_id).const_add
      (∫ ζ in Iic 0, u0 ζ)
    rw [intervalIntegral.integral_Iic_add_Ioi (hI 0) hint.integrableOn, h23] at h
    exact h.congr fun ξ ↦ (hsplit ξ).symm
  have hlim : ∀ {l : Filter ℝ}, Tendsto (fun ξ ↦ ∫ ζ in Iic ξ, u0 ζ) l (𝓝 0) →
      Tendsto φ0 l (𝓝 1) := by
    intro l h
    have := (continuous_exp.tendsto _).comp (h.const_mul (-(1 / 2)))
    rw [mul_zero, exp_zero] at this
    exact this
  refine ⟨hpos, hder, fun ξ ↦ ?_, hlim htop, hlim hbot⟩
  rw [(hder ξ).deriv]
  field_simp [(hpos ξ).ne']

end Nishihara
