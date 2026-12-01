module

public import Nishihara.Stationary

/-!
# 第 11 章 Theorem 2 の漸近評価

卒論 §8.3 の定理 `thm:asymp`（Nishihara 1985, Theorem 2 後半）、補題 `lem:diff`, `lem:center`,
`lem:tail`、命題 `prop:expdecay`、系 `cor:cor3`（Corollary 3）。

上限 $\sup_{\eta \in A}|f(\eta)|$ は `sSup ((fun η ↦ |f η|) '' A)` と書く。

すべて証明済み（`cor:cor3` の評価 (8.10) は連続性と (6.3) を使わずに成り立つ）。
-/

@[expose] public section

open Set Filter Topology Function Real MeasureTheory Asymptotics

namespace Nishihara

/-- $\tilde\Gamma(\xi, t; \cdot)$ は可積分（系 8.8 の分解から）。 -/
theorem integrable_modKernel {vp vm : ℝ} (hv : vp < vm) {ξ t : ℝ} (ht : 0 < t) :
    Integrable (fun η ↦ modKernel vp vm ξ t η) := by
  have hInt : ∀ c, Integrable (fun η ↦ heatKernel (c - η) t) :=
    fun c ↦ (integrable_heatKernel ht).comp_sub_left c
  have h := ((hInt (ξ + 2 * d vp vm * t)).const_mul
      (exp (d vp vm * ξ) / (2 * cosh (d vp vm * ξ)))).add
    ((hInt (ξ - 2 * d vp vm * t)).const_mul (exp (-(d vp vm * ξ)) / (2 * cosh (d vp vm * ξ))))
  exact h.congr (Eventually.of_forall fun η ↦ ((cor_decomp hv ht).1 η).symm)

/-- $U$ は連続。 -/
theorem continuous_coefU (vp vm : ℝ) : Continuous (coefU vp vm) :=
  continuous_const.mul (contDiff_tanh.continuous.comp (continuous_const.mul continuous_id))

/-- $\Phi$ は連続。 -/
theorem continuous_Phi (vp vm φp φm : ℝ) : Continuous (Phi vp vm φp φm) :=
  continuous_const.sub (continuous_const.mul (continuous_coefU vp vm))

/-- $|\Phi(\eta)| \le \left|\frac{\phi_+ + \phi_-}{2}\right| +
\left|\frac{\phi_+ - \phi_-}{v_- - v_+}\right||v_- - v_+|$（$|\tanh| < 1$ から）。 -/
theorem abs_Phi_le (vp vm φp φm η : ℝ) :
    |Phi vp vm φp φm η| ≤ |(φp + φm) / 2| + |(φp - φm) / (vm - vp)| * |vm - vp| := by
  have hU : |coefU vp vm η| ≤ |vm - vp| := by
    unfold coefU
    rw [abs_mul, abs_div, abs_neg, abs_two]
    have := abs_nonneg (vm - vp)
    nlinarith [(abs_tanh_lt_one ((vm - vp) / 4 * η)).le, abs_nonneg (tanh ((vm - vp) / 4 * η))]
  unfold Phi
  calc _ ≤ |(φp + φm) / 2| + |(φp - φm) / (vm - vp) * coefU vp vm η| := abs_sub _ _
    _ ≤ _ := by rw [abs_mul]; gcongr

/-- 平方完成: $\Gamma(z, t)\,e^{Dz} = e^{D^2 t}\,\Gamma(z - 2Dt, t)$。 -/
theorem heatKernel_mul_exp (z D : ℝ) {t : ℝ} (ht : 0 < t) :
    heatKernel z t * exp (D * z) = exp (D ^ 2 * t) * heatKernel (z - 2 * D * t) t := by
  have h : -(z ^ 2) / (4 * t) + D * z = D ^ 2 * t + -((z - 2 * D * t) ^ 2) / (4 * t) := by
    field_simp
    ring
  simp only [heatKernel]
  rw [mul_assoc, ← exp_add, h, exp_add]
  ring

/-- $0 \le K \le c\,g$（$A$ 上）、$g \ge 0$、$\int g = 1$、$f$ 有界なら
$\left|\int_A K f\right| \le c\,\sup_{A}|f|$。 -/
theorem abs_setIntegral_mul_le {K f g : ℝ → ℝ} {A : Set ℝ} {c : ℝ} (hA : MeasurableSet A)
    (hc : 0 ≤ c) (hK0 : ∀ η, 0 ≤ K η) (hKg : ∀ η ∈ A, K η ≤ c * g η) (hg : Integrable g)
    (hg0 : ∀ η, 0 ≤ g η) (hgI : ∫ η, g η = 1) (hfb : ∃ M, ∀ η, |f η| ≤ M) :
    |∫ η in A, K η * f η| ≤ c * sSup ((fun η ↦ |f η|) '' A) := by
  obtain ⟨M, hM⟩ := hfb
  set S := sSup ((fun η ↦ |f η|) '' A)
  have hS : ∀ η ∈ A, |f η| ≤ S := fun η hη ↦
    le_csSup ⟨M, by rintro _ ⟨y, -, rfl⟩; exact hM y⟩ ⟨η, hη, rfl⟩
  have hS0 : 0 ≤ S := Real.sSup_nonneg (by rintro _ ⟨y, -, rfl⟩; exact abs_nonneg _)
  calc |∫ η in A, K η * f η| ≤ ∫ η in A, c * S * g η := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hg.const_mul _).integrableOn ?_
        filter_upwards [ae_restrict_mem hA] with η hη
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK0 η)]
        calc K η * |f η| ≤ c * g η * S :=
              mul_le_mul (hKg η hη) (hS η hη) (abs_nonneg _) (mul_nonneg hc (hg0 η))
          _ = c * S * g η := by ring
    _ ≤ ∫ η, c * S * g η := setIntegral_le_integral (hg.const_mul _)
        (Eventually.of_forall fun η ↦ mul_nonneg (mul_nonneg hc hS0) (hg0 η))
    _ = c * S := by rw [integral_const_mul, hgI, mul_one]

/-- $\phi_0 - \Phi$ は有界。 -/
theorem bdd_sub_Phi {vp vm φp φm : ℝ} {φ0 : ℝ → ℝ} (hbdd : ∃ M, ∀ η, |φ0 η| ≤ M) :
    ∃ M, ∀ η, |φ0 η - Phi vp vm φp φm η| ≤ M := by
  obtain ⟨M, hM⟩ := hbdd
  exact ⟨M + (|(φp + φm) / 2| + |(φp - φm) / (vm - vp)| * |vm - vp|), fun η ↦
    (abs_sub _ _).trans (add_le_add (hM η) (abs_Phi_le vp vm φp φm η))⟩

/-- 補題 `lem:diff`. (8.6)
$\phi(\xi, t) - \Phi(\xi) = \int_{-\infty}^{\infty}\tilde\Gamma(\xi, t; \eta)
\bigl(\phi_0(\eta) - \Phi(\eta)\bigr)\,\dd\eta$。 -/
theorem lem_diff {vp vm φp φm : ℝ} (hv : vp < vm) {φ0 : ℝ → ℝ}
    (hmeas : Measurable φ0) (hbdd : ∃ M, ∀ η, |φ0 η| ≤ M) {ξ t : ℝ} (ht : 0 < t) :
    solI vp vm φ0 ξ t - Phi vp vm φp φm ξ
      = ∫ η, modKernel vp vm ξ t η * (φ0 η - Phi vp vm φp φm η) := by
  obtain ⟨M, hM⟩ := hbdd
  have hK := integrable_modKernel hv (ξ := ξ) ht
  -- $\tilde\Gamma\phi_0$, $\tilde\Gamma\Phi$ は可積分（$\phi_0$, $\Phi$ は有界）
  have h1 : Integrable (fun η ↦ modKernel vp vm ξ t η * φ0 η) :=
    hK.mul_bdd hmeas.aestronglyMeasurable
      (Eventually.of_forall fun η ↦ by rw [Real.norm_eq_abs]; exact hM η)
  have h2 : Integrable (fun η ↦ modKernel vp vm ξ t η * Phi vp vm φp φm η) :=
    hK.mul_bdd (continuous_Phi vp vm φp φm).aestronglyMeasurable
      (Eventually.of_forall fun η ↦ by rw [Real.norm_eq_abs]; exact abs_Phi_le vp vm φp φm η)
  -- 命題 8.7 $\Phi(\xi) = \int\tilde\Gamma\,\Phi\,\dd\eta$
  have he : (fun η ↦ modKernel vp vm ξ t η * (φ0 η - Phi vp vm φp φm η))
      = fun η ↦ modKernel vp vm ξ t η * φ0 η - modKernel vp vm ξ t η * Phi vp vm φp φm η :=
    funext fun η ↦ mul_sub _ _ _
  rw [he, integral_sub h1 h2, ← prop_reproduce hv φp φm ht]
  rfl

/-- 補題 `lem:center`. $|\eta| < d\beta t$ ならば
$\tilde\Gamma(\xi, t; \eta) \le e^{-d^2(1-\beta)t}\,\Gamma(\xi, t; \eta)$。したがって (8.7)。 -/
theorem lem_center {vp vm φp φm β : ℝ} (hv : vp < vm) {φ0 : ℝ → ℝ}
    (_hmeas : Measurable φ0) (hbdd : ∃ M, ∀ η, |φ0 η| ≤ M) (hβ0 : 0 < β) (hβ1 : β < 1)
    {t : ℝ} (ht : 0 < t) :
    (∀ ξ η, |η| < d vp vm * β * t →
      modKernel vp vm ξ t η ≤ exp (-(d vp vm ^ 2) * (1 - β) * t) * heatKernel (ξ - η) t) ∧
    (∀ ξ, |∫ η in {η | |η| < d vp vm * β * t},
        modKernel vp vm ξ t η * (φ0 η - Phi vp vm φp φm η)|
      ≤ sSup ((fun η ↦ |φ0 η - Phi vp vm φp φm η|) '' {η | |η| < d vp vm * β * t})
        * exp (-(d vp vm ^ 2) * (1 - β) * t)) := by
  have hd : 0 < d vp vm := by simp only [d]; linarith
  -- $|\eta| < d\beta t$ では
  -- $\frac{\cosh(d\eta)}{\cosh(d\xi)} \le \cosh(d\eta) \le e^{d|\eta|} \le e^{d^2\beta t}$
  have hpt : ∀ ξ η, |η| < d vp vm * β * t →
      modKernel vp vm ξ t η ≤ exp (-(d vp vm ^ 2) * (1 - β) * t) * heatKernel (ξ - η) t := by
    intro ξ η hη
    have hΓ := (prop_heat_basic 0).2.1 (ξ - η) t ht
    have h1 : cosh (d vp vm * η) / cosh (d vp vm * ξ) ≤ cosh (d vp vm * η) :=
      div_le_self (cosh_pos _).le (one_le_cosh _)
    have h2 : cosh (d vp vm * η) ≤ exp (d vp vm * |η|) := by
      rw [← cosh_abs, abs_mul, abs_of_pos hd, cosh_eq]
      have := exp_le_exp.mpr (show -(d vp vm * |η|) ≤ d vp vm * |η| by
        nlinarith [abs_nonneg η])
      linarith
    have h3 : exp (d vp vm * |η|) ≤ exp (d vp vm * (d vp vm * β * t)) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_left hη.le hd.le)
    have he : exp (-(d vp vm ^ 2) * t) * exp (d vp vm * (d vp vm * β * t))
        = exp (-(d vp vm ^ 2) * (1 - β) * t) := by
      rw [← exp_add]
      ring_nf
    rw [(cor_kernel hv ht).2.1]
    calc exp (-(d vp vm ^ 2) * t) * heatKernel (ξ - η) t
          * (cosh (d vp vm * η) / cosh (d vp vm * ξ))
        ≤ exp (-(d vp vm ^ 2) * t) * heatKernel (ξ - η) t * exp (d vp vm * (d vp vm * β * t)) :=
          mul_le_mul_of_nonneg_left (h1.trans (h2.trans h3)) (mul_pos (exp_pos _) hΓ).le
      _ = exp (-(d vp vm ^ 2) * (1 - β) * t) * heatKernel (ξ - η) t := by
          linear_combination heatKernel (ξ - η) t * he
  refine ⟨hpt, fun ξ ↦ ?_⟩
  -- (8.7): 命題 2.1 の $\int\Gamma = 1$
  refine (abs_setIntegral_mul_le (A := {η | |η| < d vp vm * β * t})
    (isOpen_lt continuous_abs continuous_const).measurableSet
    (exp_pos _).le (fun η ↦ (cor_kernel hv ht).2.2.le) (fun η hη ↦ hpt ξ η hη)
    ((integrable_heatKernel ht).comp_sub_left ξ)
    (fun η ↦ ((prop_heat_basic 0).2.1 _ t ht).le)
    (by rw [integral_sub_left_eq_self (fun x ↦ heatKernel x t) volume ξ]
        exact (prop_heat_basic 0).2.2 t ht)
    (bdd_sub_Phi hbdd)).trans_eq (mul_comm _ _)

/-- 補題 `lem:tail`. (8.8)
$\left|\int_{|\eta| > d\beta t}\tilde\Gamma(\xi, t; \eta)
\bigl(\phi_0(\eta) - \Phi(\eta)\bigr)\,\dd\eta\right|
\le \sup_{|\eta| > d\beta t}|\phi_0(\eta) - \Phi(\eta)|$。 -/
theorem lem_tail {vp vm φp φm β : ℝ} (hv : vp < vm) {φ0 : ℝ → ℝ}
    (hbdd : ∃ M, ∀ η, |φ0 η| ≤ M) {t : ℝ} (ht : 0 < t) (ξ : ℝ) :
    |∫ η in {η | d vp vm * β * t < |η|},
        modKernel vp vm ξ t η * (φ0 η - Phi vp vm φp φm η)|
      ≤ sSup ((fun η ↦ |φ0 η - Phi vp vm φp φm η|) '' {η | d vp vm * β * t < |η|}) := by
  -- 系 8.8 の $\int\tilde\Gamma = 1$
  have h := abs_setIntegral_mul_le (A := {η | d vp vm * β * t < |η|})
    (isOpen_lt continuous_const continuous_abs).measurableSet zero_le_one
    (fun η ↦ (cor_kernel hv ht).2.2.le) (fun η _ ↦ (one_mul _).ge)
    (integrable_modKernel hv (ξ := ξ) ht) (fun η ↦ (cor_kernel hv ht).2.2.le)
    (cor_decomp hv ht).2 (bdd_sub_Phi (vp := vp) (vm := vm) (φp := φp) (φm := φm) hbdd)
  rwa [one_mul] at h

/-- 定理 `thm:asymp`. $0 < \beta < 1$ のとき (8.5)
$|\phi(\xi, t) - \Phi(\xi)| \le \sup_{|\eta| > d\beta t}|\phi_0(\eta) - \Phi(\eta)| +
\sup_{\eta}|\phi_0(\eta) - \Phi(\eta)|\cdot e^{-d^2(1-\beta)t}$。
とくに (8.2) の下で $t \to \infty$ で $\phi(\xi, t) \to \Phi(\xi)$。 -/
theorem thm_asymp {vp vm φp φm β : ℝ} (hv : vp < vm) {φ0 : ℝ → ℝ}
    (hmeas : Measurable φ0) (hbdd : ∃ M, ∀ η, |φ0 η| ≤ M) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∀ ξ t, 0 < t →
      |solI vp vm φ0 ξ t - Phi vp vm φp φm ξ|
        ≤ sSup ((fun η ↦ |φ0 η - Phi vp vm φp φm η|) '' {η | d vp vm * β * t < |η|})
          + sSup (range fun η ↦ |φ0 η - Phi vp vm φp φm η|)
            * exp (-(d vp vm ^ 2) * (1 - β) * t)) ∧
    (Tendsto φ0 atTop (𝓝 φp) → Tendsto φ0 atBot (𝓝 φm) →
      ∀ ξ, Tendsto (fun t ↦ solI vp vm φ0 ξ t) atTop (𝓝 (Phi vp vm φp φm ξ))) := by
  have hd : 0 < d vp vm := by simp only [d]; linarith
  obtain ⟨M, hM⟩ := bdd_sub_Phi (vp := vp) (vm := vm) (φp := φp) (φm := φm) hbdd
  set f := fun η ↦ φ0 η - Phi vp vm φp φm η with hf
  have hB : ∀ A : Set ℝ, BddAbove ((fun η ↦ |f η|) '' A) :=
    fun A ↦ ⟨M, by rintro _ ⟨y, -, rfl⟩; exact hM y⟩
  have hS0 : ∀ A : Set ℝ, 0 ≤ sSup ((fun η ↦ |f η|) '' A) :=
    fun A ↦ Real.sSup_nonneg (by rintro _ ⟨y, -, rfl⟩; exact abs_nonneg _)
  have hmono : ∀ A B : Set ℝ, A.Nonempty → A ⊆ B →
      sSup ((fun η ↦ |f η|) '' A) ≤ sSup ((fun η ↦ |f η|) '' B) :=
    fun A B hA hAB ↦ csSup_le_csSup (hB B) (hA.image _) (image_mono hAB)
  have h1 : ∀ ξ t, 0 < t →
      |solI vp vm φ0 ξ t - Phi vp vm φp φm ξ|
        ≤ sSup ((fun η ↦ |f η|) '' {η | d vp vm * β * t < |η|})
          + sSup (range fun η ↦ |f η|) * exp (-(d vp vm ^ 2) * (1 - β) * t) := by
    intro ξ t ht
    set R := d vp vm * β * t with hR
    have hR0 : 0 < R := by positivity
    set g := fun η ↦ modKernel vp vm ξ t η * f η with hg
    have hgi : Integrable g :=
      (integrable_modKernel hv ht).mul_bdd
        (hmeas.sub (continuous_Phi vp vm φp φm).measurable).aestronglyMeasurable
        (Eventually.of_forall fun η ↦ by rw [Real.norm_eq_abs]; exact hM η)
    set C := {η : ℝ | |η| < R}
    set T := {η : ℝ | R < |η|}
    have hTm : MeasurableSet T := (isOpen_lt continuous_const continuous_abs).measurableSet
    have hCT : Disjoint C T := by
      rw [Set.disjoint_left]
      intro η h1 h2
      exact lt_asymm (show |η| < R from h1) h2
    have hae : (C ∪ T : Set ℝ) =ᵐ[volume] (univ : Set ℝ) := by
      rw [ae_eq_univ]
      refine measure_mono_null (t := ({-R, R} : Set ℝ)) ?_ ((Set.toFinite _).measure_zero _)
      intro η hη
      simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_lt, C, T] at hη
      obtain ⟨h1, h2⟩ := hη
      rcases le_or_gt 0 η with h | h
      · rw [abs_of_nonneg h] at h1 h2
        right; simp only [mem_singleton_iff]; linarith
      · rw [abs_of_neg h] at h1 h2
        left; linarith
    have hsplit : ∫ η, g η = (∫ η in C, g η) + ∫ η in T, g η := by
      rw [← setIntegral_univ, ← setIntegral_congr_set hae,
        setIntegral_union hCT hTm hgi.integrableOn hgi.integrableOn]
    have hc := (lem_center (φp := φp) (φm := φm) hv hmeas hbdd hβ0 hβ1 ht).2 ξ
    have htl := lem_tail (φp := φp) (φm := φm) (β := β) hv hbdd ht ξ
    have hsub : sSup ((fun η ↦ |f η|) '' C) ≤ sSup (range fun η ↦ |f η|) := by
      rw [← image_univ]
      exact hmono _ _ ⟨0, by simp only [C, mem_ofPred_eq, abs_zero]; exact hR0⟩ (subset_univ _)
    have he := (exp_pos (-(d vp vm ^ 2) * (1 - β) * t)).le
    rw [lem_diff hv hmeas hbdd ht]
    change |∫ η, g η| ≤ _
    rw [hsplit]
    calc |(∫ η in C, g η) + ∫ η in T, g η|
        ≤ |∫ η in C, g η| + |∫ η in T, g η| := abs_add_le _ _
      _ ≤ sSup ((fun η ↦ |f η|) '' C) * exp (-(d vp vm ^ 2) * (1 - β) * t)
          + sSup ((fun η ↦ |f η|) '' T) := add_le_add hc htl
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hsub he]
  refine ⟨h1, fun htop hbot ξ ↦ ?_⟩
  -- $\phi_0 - \Phi \to 0$ ($|\eta| \to \infty$)
  have hPhi := prop_Phi hv φp φm
  have ftop : Tendsto f atTop (𝓝 0) := by
    simpa using htop.sub hPhi.2.1
  have fbot : Tendsto f atBot (𝓝 0) := by
    simpa using hbot.sub hPhi.2.2.1
  have hsup : Tendsto (fun t ↦ sSup ((fun η ↦ |f η|) '' {η | d vp vm * β * t < |η|}))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨A, hA⟩ := eventually_atTop.mp (ftop.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
    obtain ⟨B, hB'⟩ := eventually_atBot.mp (fbot.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
    refine ⟨(max A (-B)) / (d vp vm * β) , fun t ht ↦ ?_⟩
    have hdβ : 0 < d vp vm * β := by positivity
    have hT : max A (-B) ≤ d vp vm * β * t := by
      rw [ge_iff_le, div_le_iff₀ hdβ] at ht; linarith
    have hle : sSup ((fun η ↦ |f η|) '' {η | d vp vm * β * t < |η|}) ≤ ε / 2 := by
      refine csSup_le ⟨_, ⟨|d vp vm * β * t| + 1, by
        change d vp vm * β * t < |(|d vp vm * β * t| + 1)|
        rw [abs_of_pos (by positivity)]; linarith [le_abs_self (d vp vm * β * t)], rfl⟩⟩ ?_
      rintro _ ⟨η, hη, rfl⟩
      have hη' : d vp vm * β * t < |η| := hη
      rcases le_or_gt 0 η with h | h
      · rw [abs_of_nonneg h] at hη'
        have := hA η (by linarith [le_max_left A (-B)])
        rw [Real.dist_eq, sub_zero] at this
        exact this.le
      · rw [abs_of_neg h] at hη'
        have := hB' η (by linarith [le_max_right A (-B)])
        rw [Real.dist_eq, sub_zero] at this
        exact this.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hS0 _)]
    linarith
  have hexp : Tendsto (fun t ↦ exp (-(d vp vm ^ 2) * (1 - β) * t)) atTop (𝓝 0) := by
    have hk : 0 < d vp vm ^ 2 * (1 - β) := by have : 0 < 1 - β := by linarith
                                              positivity
    refine tendsto_exp_atBot.comp ?_
    have := (tendsto_id (α := ℝ)).const_mul_atTop hk
    exact (tendsto_neg_atTop_atBot.comp this).congr fun t ↦ by simp only [comp_apply, id]; ring
  have hlim := hsup.add (hexp.const_mul (sSup (range fun η ↦ |f η|)))
  simp only [mul_zero, add_zero] at hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Real.norm_eq_abs]
  exact h1 ξ t ht

/-- 命題 `prop:expdecay`. $|\phi_0(\eta) - \Phi(\eta)| \le C\,e^{-d|\eta|}$ ならば
$|\phi(\xi, t) - \Phi(\xi)| \le \frac{C\,e^{-d^2 t}}{\cosh(d\xi)} \le C\,e^{-d^2 t}$、とくに (8.9)。 -/
theorem prop_expdecay {vp vm φp φm C : ℝ} (hv : vp < vm) {φ0 : ℝ → ℝ}
    (hmeas : Measurable φ0) (hbdd : ∃ M, ∀ η, |φ0 η| ≤ M)
    (hC : ∀ η, |φ0 η - Phi vp vm φp φm η| ≤ C * exp (-(d vp vm) * |η|)) :
    (∀ ξ t, 0 < t →
      |solI vp vm φ0 ξ t - Phi vp vm φp φm ξ|
        ≤ C * exp (-(d vp vm ^ 2) * t) / cosh (d vp vm * ξ) ∧
      C * exp (-(d vp vm ^ 2) * t) / cosh (d vp vm * ξ) ≤ C * exp (-(d vp vm ^ 2) * t)) ∧
    (∀ ξ, (fun t ↦ solI vp vm φ0 ξ t - Phi vp vm φp φm ξ)
      =O[atTop] fun t ↦ exp (-((vm - vp) ^ 2 / 16) * t)) := by
  have hd : 0 < d vp vm := by simp only [d]; linarith
  have hC0 : 0 ≤ C := by
    have h0 := (abs_nonneg _).trans (hC 0)
    rwa [abs_zero, mul_zero, exp_zero, mul_one] at h0
  -- $\cosh(d\eta)\,e^{-d|\eta|} = \frac{1 + e^{-2d|\eta|}}{2} \le 1$
  have hce : ∀ η, cosh (d vp vm * η) * exp (-(d vp vm) * |η|) ≤ 1 := by
    intro η
    have hx : 0 ≤ d vp vm * |η| := mul_nonneg hd.le (abs_nonneg η)
    have e1 : exp (d vp vm * |η|) * exp (-(d vp vm * |η|)) = 1 := by
      rw [← exp_add, add_neg_cancel, exp_zero]
    have e2 : exp (-(d vp vm * |η|)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have e3 := exp_pos (-(d vp vm * |η|))
    rw [← cosh_abs, abs_mul, abs_of_pos hd, cosh_eq, neg_mul]
    nlinarith
  have h1 : ∀ ξ t, 0 < t →
      |solI vp vm φ0 ξ t - Phi vp vm φp φm ξ|
        ≤ C * exp (-(d vp vm ^ 2) * t) / cosh (d vp vm * ξ) ∧
      C * exp (-(d vp vm ^ 2) * t) / cosh (d vp vm * ξ) ≤ C * exp (-(d vp vm ^ 2) * t) := by
    intro ξ t ht
    have hg : Integrable (fun η ↦ C * exp (-(d vp vm ^ 2) * t) / cosh (d vp vm * ξ)
        * heatKernel (ξ - η) t) :=
      ((integrable_heatKernel ht).comp_sub_left ξ).const_mul _
    have hb : ∀ η, ‖modKernel vp vm ξ t η * (φ0 η - Phi vp vm φp φm η)‖
        ≤ C * exp (-(d vp vm ^ 2) * t) / cosh (d vp vm * ξ) * heatKernel (ξ - η) t := by
      intro η
      have hK := (cor_kernel hv (η := η) (ξ := ξ) ht).2.2
      have hΓ := (prop_heat_basic 0).2.1 (ξ - η) t ht
      have hn : 0 ≤ C * exp (-(d vp vm ^ 2) * t) / cosh (d vp vm * ξ) * heatKernel (ξ - η) t :=
        mul_nonneg (div_nonneg (mul_nonneg hC0 (exp_pos _).le) (cosh_pos _).le) hΓ.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hK]
      calc modKernel vp vm ξ t η * |φ0 η - Phi vp vm φp φm η|
          ≤ modKernel vp vm ξ t η * (C * exp (-(d vp vm) * |η|)) :=
            mul_le_mul_of_nonneg_left (hC η) hK.le
        _ = C * exp (-(d vp vm ^ 2) * t) / cosh (d vp vm * ξ) * heatKernel (ξ - η) t
              * (cosh (d vp vm * η) * exp (-(d vp vm) * |η|)) := by
            rw [(cor_kernel hv ht).2.1]
            ring
        _ ≤ C * exp (-(d vp vm ^ 2) * t) / cosh (d vp vm * ξ) * heatKernel (ξ - η) t * 1 :=
            mul_le_mul_of_nonneg_left (hce η) hn
        _ = _ := mul_one _
    refine ⟨?_, div_le_self (mul_nonneg hC0 (exp_pos _).le) (one_le_cosh _)⟩
    -- 補題 8.10 と命題 2.1 の $\int\Gamma = 1$
    rw [lem_diff hv hmeas hbdd ht, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hg (Eventually.of_forall hb)).trans_eq ?_
    rw [integral_const_mul, integral_sub_left_eq_self (fun x ↦ heatKernel x t) volume ξ,
      (prop_heat_basic 0).2.2 t ht, mul_one]
  refine ⟨h1, fun ξ ↦ ?_⟩
  -- $\frac{(v_- - v_+)^2}{16} = d^2$
  have e : -((vm - vp) ^ 2 / 16) = -(d vp vm ^ 2) := by simp only [d]; ring
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _), e]
  exact (h1 ξ t ht).1.trans (h1 ξ t ht).2

/-- $|e^x - 1| \le |x|\,e^{|x|}$。 -/
theorem abs_exp_sub_one_le_mul (x : ℝ) : |exp x - 1| ≤ |x| * exp |x| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [add_one_le_exp x])]
    -- $e^{-x} \ge 1 - x$ より $e^x(1 - x) \le 1$
    have h1 := add_one_le_exp (-x)
    have h2 : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    nlinarith [exp_pos x, exp_pos (-x)]
  · have h0 := exp_lt_exp.mpr h
    rw [exp_zero] at h0
    rw [abs_of_neg h, abs_of_nonpos (by linarith)]
    have h1 := add_one_le_exp x
    have h2 : 1 ≤ exp (-x) := one_le_exp (by linarith)
    nlinarith

/-- 補題 `lem:init-bound`. $\phi_0$ が (7.3) で与えられているとき、
$C_1 := \frac12\sup_{\eta}\max\left\{\phi_0(\eta), \frac{1}{\phi_0(\eta)}\right\}$ は有限であり、
$|\phi_0(\eta) - 1| \le C_1\left|\int_{-\infty}^{\eta} u_0(\zeta)\,\dd\zeta\right|$。 -/
theorem lem_init_bound {u0 : ℝ → ℝ} (hint : Integrable u0) :
    let φ0 : ℝ → ℝ := fun ξ ↦ exp (-(1 / 2) * ∫ ζ in Iic ξ, u0 ζ)
    BddAbove (range fun η ↦ max (φ0 η) (1 / φ0 η)) ∧
    ∀ η, |φ0 η - 1| ≤
      1 / 2 * sSup (range fun η ↦ max (φ0 η) (1 / φ0 η)) * |∫ ζ in Iic η, u0 ζ| := by
  intro φ0
  -- $\max\{\phi_0, 1/\phi_0\} = \exp\left(\frac12\left|\int_{-\infty}^{\eta} u_0\right|\right)$
  have hmax : ∀ η, max (φ0 η) (1 / φ0 η) = exp |-(1 / 2) * ∫ ζ in Iic η, u0 ζ| := fun η ↦ by
    change max (exp _) (1 / exp _) = _
    rw [one_div (exp _), ← exp_neg, abs_eq_max_neg, exp_monotone.map_max]
  have hwb : ∀ η, |∫ ζ in Iic η, u0 ζ| ≤ ∫ ζ, |u0 ζ| := fun η ↦ by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral hint.norm (Eventually.of_forall fun ζ ↦ norm_nonneg _))
  have hbdd : BddAbove (range fun η ↦ max (φ0 η) (1 / φ0 η)) := by
    refine ⟨exp (1 / 2 * ∫ ζ, |u0 ζ|), ?_⟩
    rintro _ ⟨η, rfl⟩
    simp only [hmax]
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact exp_le_exp.mpr (by linarith [hwb η])
  refine ⟨hbdd, fun η ↦ ?_⟩
  -- $|e^x - 1| \le |x|\,e^{|x|}$ を $x = -\frac12\int_{-\infty}^{\eta} u_0$ に用いる
  have h1 := abs_exp_sub_one_le_mul (-(1 / 2) * ∫ ζ in Iic η, u0 ζ)
  have h2 : max (φ0 η) (1 / φ0 η) ≤ sSup (range fun η ↦ max (φ0 η) (1 / φ0 η)) :=
    le_csSup hbdd ⟨η, rfl⟩
  rw [← hmax η, abs_mul (-(1 / 2)), abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
  refine h1.trans ?_
  have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (∫ ζ in Iic η, u0 ζ))
  linarith

/-- 系 `cor:cor3`. $\phi_0$ が (7.3) で与えられているとき、
$\xi$ によらない定数 $C$ が存在して (8.10)
$|\phi(\xi, t) - 1| \le C\exp\left(-\frac{(v_- - v_+)^2}{16}(1-\beta)t\right) +
C\sup\left\{\left|\int_{-\infty}^{\eta} u_0(\zeta)\,\dd\zeta\right|;\
|\eta| > \frac{v_- - v_+}{4}\beta t\right\}$。 -/
theorem cor_cor3 {vp vm β : ℝ} (hv : vp < vm) (hβ0 : 0 < β) (hβ1 : β < 1) {u0 : ℝ → ℝ}
    (_hcont : Continuous u0) (hint : Integrable u0) (_h23 : ∫ ζ, u0 ζ = 0) :
    ∃ C, ∀ ξ t, 0 < t →
      |solI vp vm (fun ξ ↦ exp (-(1 / 2) * ∫ ζ in Iic ξ, u0 ζ)) ξ t - 1|
        ≤ C * exp (-((vm - vp) ^ 2 / 16) * (1 - β) * t)
          + C * sSup ((fun η ↦ |∫ ζ in Iic η, u0 ζ|) '' {η | (vm - vp) / 4 * β * t < |η|}) := by
  set w := fun η ↦ ∫ ζ in Iic η, u0 ζ
  set φ0 := fun ξ ↦ exp (-(1 / 2) * w ξ)
  set W := ∫ ζ, |u0 ζ|
  have hwb : ∀ η, |w η| ≤ W := fun η ↦ by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral hint.norm (Eventually.of_forall fun ζ ↦ norm_nonneg _))
  have hW : 0 ≤ W := (abs_nonneg _).trans (hwb 0)
  -- $\phi_0$ は連続で有界
  have hwc : Continuous w := by
    have hsplit : w = fun η ↦ (∫ ζ in Iic 0, u0 ζ) + ∫ ζ in (0 : ℝ)..η, u0 ζ := funext fun η ↦ by
      simp only [w]
      rw [← intervalIntegral.integral_Iic_sub_Iic hint.integrableOn hint.integrableOn]; ring
    rw [hsplit]
    exact continuous_const.add (intervalIntegral.continuous_primitive
      (fun a b ↦ hint.intervalIntegrable) 0)
  have hmeas : Measurable φ0 := (continuous_exp.comp (continuous_const.mul hwc)).measurable
  have hφb : ∀ η, |φ0 η| ≤ exp (W / 2) := fun η ↦ by
    rw [abs_of_pos (exp_pos _)]
    refine exp_le_exp.mpr ?_
    have := neg_abs_le (w η); have := hwb η
    linarith
  -- $|\phi_0(\eta) - 1| \le \frac{e^{W/2}}{2}|w(\eta)|$
  have hφ1 : ∀ η, |φ0 η - 1| ≤ exp (W / 2) / 2 * |w η| := fun η ↦ by
    refine (abs_exp_sub_one_le_mul _).trans ?_
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    have : exp (1 / 2 * |w η|) ≤ exp (W / 2) := exp_le_exp.mpr (by linarith [hwb η])
    nlinarith [abs_nonneg (w η)]
  have hPhi : ∀ ξ, Phi vp vm 1 1 ξ = 1 := fun ξ ↦ by simp only [Phi]; ring
  set S0 := sSup (range fun η ↦ |φ0 η - Phi vp vm 1 1 η|)
  have hS0 : 0 ≤ S0 := Real.sSup_nonneg (by rintro _ ⟨y, rfl⟩; exact abs_nonneg _)
  refine ⟨exp (W / 2) / 2 + S0, fun ξ t ht ↦ ?_⟩
  have h := (thm_asymp (φp := 1) (φm := 1) hv hmeas ⟨_, hφb⟩ hβ0 hβ1).1 ξ t ht
  rw [hPhi] at h
  set A := {η : ℝ | d vp vm * β * t < |η|}
  have hA : A.Nonempty := ⟨|d vp vm * β * t| + 1, by
    change d vp vm * β * t < |(|d vp vm * β * t| + 1)|
    rw [abs_of_pos (by positivity)]; linarith [le_abs_self (d vp vm * β * t)]⟩
  set Sw := sSup ((fun η ↦ |w η|) '' A)
  have hSw0 : 0 ≤ Sw := Real.sSup_nonneg (by rintro _ ⟨y, -, rfl⟩; exact abs_nonneg _)
  have hsup : sSup ((fun η ↦ |φ0 η - Phi vp vm 1 1 η|) '' A) ≤ exp (W / 2) / 2 * Sw := by
    refine csSup_le (hA.image _) ?_
    rintro _ ⟨η, hη, rfl⟩
    simp only [hPhi]
    refine (hφ1 η).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact le_csSup ⟨W, by rintro _ ⟨y, -, rfl⟩; exact hwb y⟩ ⟨η, hη, rfl⟩
  have e1 : -((vm - vp) ^ 2 / 16) = -(d vp vm ^ 2) := by simp only [d]; ring
  have e2 : (vm - vp) / 4 = d vp vm := rfl
  rw [e1, e2]
  have hE := (exp_pos (-(d vp vm ^ 2) * (1 - β) * t)).le
  have hexp := exp_pos (W / 2)
  nlinarith [mul_le_mul_of_nonneg_right (le_refl S0) hE]

end Nishihara
