module

public import Nishihara.LinearII
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# 可積分な初期擾乱に対する初期値 (7.3), (7.4) と系 `cor:cor5`

卒論の系 `cor:cor5` は $u_0$ の連続性を仮定する（`cor_cor5`）。主定理では $v_0$ は可測かつ
有界であるだけなので、$u_0$ は可積分としか分からない。そこで
$\phi_0 = \exp\left(-\frac12\int_{-\infty}^{\xi}u_0\right)$ に対し
$\psi_0 := -\frac12 u_0\phi_0$ とおき（$\phi_0$ は絶対連続で a.e. に $\phi_0' = \psi_0$）、
$\int_{-\infty}^{\eta}\psi_0 = \phi_0(\eta) - 1$ を絶対連続関数の微積分学の基本定理から示して、
`cor_cor5` と同じ評価を得る。
-/

@[expose] public section

open Set Filter Topology Function Real MeasureTheory

namespace Nishihara

/-- 初期値 (7.3) の $\phi_0$。 -/
noncomputable def initPhi (u0 : ℝ → ℝ) (ξ : ℝ) : ℝ := exp (-(1 / 2) * ∫ ζ in Iic ξ, u0 ζ)

/-- (7.4) の $\psi_0 := -\frac12 u_0\phi_0$（$u_0$ が連続なら $\phi_0'$ に一致）。 -/
noncomputable def initPsi (u0 : ℝ → ℝ) (ξ : ℝ) : ℝ := -(1 / 2) * u0 ξ * initPhi u0 ξ

variable {u0 : ℝ → ℝ}

theorem abs_primitive_le (hint : Integrable u0) (η : ℝ) :
    |∫ ζ in Iic η, u0 ζ| ≤ ∫ ζ, |u0 ζ| := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral hint.norm (Eventually.of_forall fun ζ ↦ norm_nonneg _))

theorem initPhi_pos (ξ : ℝ) : 0 < initPhi u0 ξ := exp_pos _

theorem initPhi_le (hint : Integrable u0) (ξ : ℝ) : initPhi u0 ξ ≤ exp ((∫ ζ, |u0 ζ|) / 2) := by
  refine exp_le_exp.mpr ?_
  have := neg_abs_le (∫ ζ in Iic ξ, u0 ζ); have := abs_primitive_le hint ξ
  linarith

theorem initPhi_ge (hint : Integrable u0) (ξ : ℝ) : exp (-(∫ ζ, |u0 ζ|) / 2) ≤ initPhi u0 ξ := by
  refine exp_le_exp.mpr ?_
  have := le_abs_self (∫ ζ in Iic ξ, u0 ζ); have := abs_primitive_le hint ξ
  linarith

theorem continuous_initPhi (hint : Integrable u0) : Continuous (initPhi u0) :=
  continuous_exp.comp (continuous_const.mul (continuous_primitive_Iic hint))

theorem integrable_initPsi (hint : Integrable u0) : Integrable (initPsi u0) :=
  (hint.const_mul (-(1 / 2))).mul_bdd (continuous_initPhi hint).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (initPhi_pos ξ)]; exact initPhi_le hint ξ)

/-- 絶対連続関数の微積分学の基本定理から $\int_a^b\psi_0 = \phi_0(b) - \phi_0(a)$。 -/
theorem integral_initPsi_interval (hint : Integrable u0) (a b : ℝ) :
    ∫ ζ in a..b, initPsi u0 ζ = initPhi u0 b - initPhi u0 a := by
  set w := fun ξ ↦ ∫ ζ in Iic ξ, u0 ζ
  set W := ∫ ζ, |u0 ζ|
  have hw : ∀ ξ, w ξ = w a + ∫ ζ in a..ξ, u0 ζ := fun ξ ↦ by
    simp only [w]
    rw [← intervalIntegral.integral_Iic_sub_Iic hint.integrableOn hint.integrableOn]; ring
  have hwAC : AbsolutelyContinuousOnInterval w a b := by
    have h := (hint.intervalIntegrable (a := a) (b := b))
      |>.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
    have h2 := (AbsolutelyContinuousOnInterval.const_mul (-1) (f := fun _ : ℝ ↦ w a)
      (a := a) (b := b) (by
        rw [absolutelyContinuousOnInterval_iff]
        intro ε hε
        exact ⟨1, one_pos, fun E _ _ ↦ by simp [hε]⟩))
    have := h.sub h2
    refine this.congr ?_
    intro ξ _
    simp [hw ξ, add_comm]
  -- $\exp$ は $[-W, W]$ 上 Lipschitz
  have hLip : LipschitzOnWith (Real.toNNReal (exp W)) exp (Icc (-W) W) := by
    refine (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := exp) (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt) fun x hx ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_of_pos (exp_pos x),
      Real.coe_toNNReal _ (exp_pos W).le]
    exact exp_le_exp.mpr hx.2
  have hW : 0 ≤ W := integral_nonneg fun _ ↦ abs_nonneg _
  have hφAC : AbsolutelyContinuousOnInterval (initPhi u0) a b := by
    have h := hLip.comp_absolutelyContinuousOnInterval (g := fun ξ ↦ -(1 / 2) * w ξ)
      (fun ξ _ ↦ ?_) (hwAC.const_mul _)
    · exact h
    · have := abs_primitive_le hint ξ
      have := neg_abs_le (w ξ); have := le_abs_self (w ξ)
      constructor <;> simp only [w] at * <;> linarith
  rw [← hφAC.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral (hint.locallyIntegrable)] with ξ hξ _
  have hd : HasDerivAt w (u0 ξ) ξ := by
    have := (hξ a).const_add (w a)
    exact this.congr_of_eventuallyEq (Eventually.of_forall hw)
  have := (hd.const_mul (-(1 / 2))).exp
  rw [show initPhi u0 = fun ξ ↦ exp (-(1 / 2) * w ξ) from rfl, this.deriv, initPsi, initPhi]
  ring

theorem tendsto_initPhi (hint : Integrable u0) (h23 : ∫ ζ, u0 ζ = 0) :
    Tendsto (initPhi u0) atBot (𝓝 1) ∧ Tendsto (initPhi u0) atTop (𝓝 1) := by
  obtain ⟨hb, ht⟩ := tendsto_primitive_Iic hint
  rw [h23] at ht
  have hlim : ∀ {l : Filter ℝ}, Tendsto (fun ξ ↦ ∫ ζ in Iic ξ, u0 ζ) l (𝓝 0) →
      Tendsto (initPhi u0) l (𝓝 1) := by
    intro l h
    have := (continuous_exp.tendsto _).comp (h.const_mul (-(1 / 2)))
    rw [mul_zero, exp_zero] at this
    exact this
  exact ⟨hlim hb, hlim ht⟩

/-- $\int_{-\infty}^{\eta}\psi_0 = \phi_0(\eta) - 1$。 -/
theorem integral_initPsi_Iic (hint : Integrable u0) (η : ℝ) :
    ∫ ζ in Iic η, initPsi u0 ζ = initPhi u0 η - 1 := by
  have hψ := integrable_initPsi hint
  have hb := (tendsto_primitive_Iic hint).1
  have hφb : Tendsto (initPhi u0) atBot (𝓝 1) := by
    have := (continuous_exp.tendsto _).comp (hb.const_mul (-(1 / 2)))
    rw [mul_zero, exp_zero] at this
    exact this
  have h1 := intervalIntegral_tendsto_integral_Iic η hψ.integrableOn tendsto_id
  have h2 : Tendsto (fun a ↦ ∫ ζ in a..η, initPsi u0 ζ) atBot (𝓝 (initPhi u0 η - 1)) := by
    simp_rw [integral_initPsi_interval hint]
    exact tendsto_const_nhds.sub hφb
  exact tendsto_nhds_unique h1 h2

theorem integral_initPsi (hint : Integrable u0) (h23 : ∫ ζ, u0 ζ = 0) :
    ∫ ζ, initPsi u0 ζ = 0 := by
  have h1 := (tendsto_primitive_Iic (integrable_initPsi hint)).2
  simp_rw [integral_initPsi_Iic hint] at h1
  have h2 := ((tendsto_initPhi hint h23).2).sub_const 1
  rw [sub_self] at h2
  exact tendsto_nhds_unique h1 h2

/-- 系 `cor:cor5` の可積分版. $u_0$ は可積分で (6.3) を満たすとし、$\psi_0 = -\frac12 u_0\phi_0$ とする。
$0 < \beta < 1$, $t \ge 1$ に対し、$\xi$ によらない定数 $C$ が存在して (9.5)。 -/
theorem cor_cor5' {vp vm β : ℝ} (hv : vp < vm) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hint : Integrable u0) (h23 : ∫ ζ, u0 ζ = 0) :
    ∃ C, ∀ ξ t, 1 ≤ t →
      |solII vp vm (initPsi u0) ξ t|
        ≤ C * exp (-((vm - vp) ^ 2 / 16) * (1 - β) * t)
          + C * sSup ((fun η ↦ |∫ ζ in Iic η, u0 ζ|) '' {η | (vm - vp) / 4 * β * t < |η|}) := by
  set w := fun η ↦ ∫ ζ in Iic η, u0 ζ
  set φ0 := initPhi u0
  set ψ0 := initPsi u0
  set W := ∫ ζ, |u0 ζ|
  have hwb : ∀ η, |w η| ≤ W := abs_primitive_le hint
  have hφ1 : ∀ η, |φ0 η - 1| ≤ exp (W / 2) / 2 * |w η| := fun η ↦ by
    refine (abs_exp_sub_one_le_mul _).trans ?_
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    have : exp (1 / 2 * |w η|) ≤ exp (W / 2) := exp_le_exp.mpr (by linarith [hwb η])
    nlinarith [abs_nonneg (w η)]
  have hψi : Integrable ψ0 := integrable_initPsi hint
  have hI0 : ∫ ζ, ψ0 ζ = 0 := integral_initPsi hint h23
  have hPsi : Psi vp vm ψ0 = fun _ ↦ 0 := funext fun ξ ↦ by simp only [Psi, hI0, mul_zero]
  have hIic : ∀ η, ∫ ζ in Iic η, (ψ0 ζ - Psi vp vm ψ0 ζ) = φ0 η - 1 := fun η ↦ by
    simp only [hPsi, sub_zero]
    exact integral_initPsi_Iic hint η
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

end Nishihara
