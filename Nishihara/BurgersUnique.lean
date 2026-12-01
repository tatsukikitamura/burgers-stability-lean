module

public import Nishihara.BurgersExist
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Nishihara.Reduction
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# 主定理の解の一意性（$t > 0$）

二つの解 $v_1, v_2$ の差 $w = v_1 - v_2$ は $a = (v_1 + v_2)/2$ として
$w_t = \varepsilon w_{xx} - (aw)_x$ を満たす。
$\eta_\delta(w) = \sqrt{w^2 + \delta^2}$ と重み $\varphi \ge 0$（コンパクト台）について
$$\frac{\dd}{\dd t}\int\eta_\delta(w)\varphi
\le \int\eta_\delta(w)(\varepsilon|\varphi''| + |a||\varphi'|) + \delta\int|a_x|\varphi$$
を示し、$\delta \to 0$, 台を広げる極限、$t \to +0$（初期条件）、Gronwall で
$\int|w|\operatorname{sech} = 0$ を得る。
-/

@[expose] public section

open Set Filter Topology Function Real MeasureTheory
open scoped ContDiff

namespace Nishihara

/-- $\eta_\delta(r) = \sqrt{r^2 + \delta^2}$。 -/
noncomputable def etaS (δ r : ℝ) : ℝ := sqrt (r ^ 2 + δ ^ 2)

/-- $\eta_\delta'(r) = r/\eta_\delta(r)$。 -/
noncomputable def etaS1 (δ r : ℝ) : ℝ := r / etaS δ r

/-- $\eta_\delta''(r) = \delta^2/\eta_\delta(r)^3$。 -/
noncomputable def etaS2 (δ r : ℝ) : ℝ := δ ^ 2 / etaS δ r ^ 3

section
variable {δ : ℝ} (hδ : 0 < δ)
include hδ

theorem etaS_pos (r : ℝ) : 0 < etaS δ r := sqrt_pos.mpr (by positivity)

theorem etaS_sq (r : ℝ) : etaS δ r ^ 2 = r ^ 2 + δ ^ 2 := sq_sqrt (by positivity)

omit hδ in
theorem continuous_etaS : Continuous (etaS δ) := by unfold etaS; fun_prop

theorem continuous_etaS1 : Continuous (etaS1 δ) :=
  continuous_id.div (continuous_etaS (δ := δ)) fun r ↦ (etaS_pos hδ r).ne'

theorem continuous_etaS2 : Continuous (etaS2 δ) :=
  continuous_const.div ((continuous_etaS (δ := δ)).pow 3) fun r ↦ pow_ne_zero 3 (etaS_pos hδ r).ne'

theorem hasDerivAt_etaS (r : ℝ) : HasDerivAt (etaS δ) (etaS1 δ r) r := by
  have h0 : HasDerivAt (fun y : ℝ ↦ y ^ 2 + δ ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).add_const (δ ^ 2)
  have h := h0.sqrt (by positivity)
  change HasDerivAt (fun y ↦ sqrt (y ^ 2 + δ ^ 2)) _ r
  refine h.congr_deriv ?_
  have hp := etaS_pos hδ r
  simp only [etaS1, etaS] at hp ⊢
  field_simp

theorem hasDerivAt_etaS1 (r : ℝ) : HasDerivAt (etaS1 δ) (etaS2 δ r) r := by
  have := (hasDerivAt_id r).div (hasDerivAt_etaS hδ r) (etaS_pos hδ r).ne'
  refine this.congr_deriv ?_
  have hS := etaS_sq hδ r
  have hp := etaS_pos hδ r
  simp only [etaS2, etaS1, id]
  field_simp
  linear_combination hS

theorem etaS2_nonneg (r : ℝ) : 0 ≤ etaS2 δ r := by
  have := etaS_pos hδ r; unfold etaS2; positivity

theorem etaS_sub (r : ℝ) : etaS δ r - r * etaS1 δ r = δ ^ 2 / etaS δ r := by
  have hS := etaS_sq hδ r
  have hp := etaS_pos hδ r
  simp only [etaS1]
  field_simp
  linear_combination hS

theorem etaS_ge (r : ℝ) : δ ≤ etaS δ r :=
  (Real.le_sqrt hδ.le (by positivity)).mpr (by nlinarith [sq_nonneg r])

theorem etaS_sub_nonneg (r : ℝ) : 0 ≤ etaS δ r - r * etaS1 δ r := by
  rw [etaS_sub hδ]; have := etaS_pos hδ r; positivity

theorem etaS_sub_le (r : ℝ) : etaS δ r - r * etaS1 δ r ≤ δ := by
  rw [etaS_sub hδ, div_le_iff₀ (etaS_pos hδ r)]
  nlinarith [etaS_ge hδ r]

omit hδ in
theorem abs_le_etaS (r : ℝ) : |r| ≤ etaS δ r := Real.abs_le_sqrt (by nlinarith)

theorem etaS_le (r : ℝ) : etaS δ r ≤ |r| + δ :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [abs_nonneg r, sq_abs r]⟩

end

/-- 長方形 $[-L, L] \times [s, t]$ での基本不等式。 -/
theorem rect_ineq {ε δ Ma s t L : ℝ} {W W1 W2 Wt A A1 : ℝ → ℝ → ℝ} {φ φ1 φ2 : ℝ → ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hs : 0 < s) (hst : s ≤ t) (hL : 0 ≤ L)
    (cW : ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2) upperHalf)
    (cW1 : ContinuousOn (fun p : ℝ × ℝ ↦ W1 p.1 p.2) upperHalf)
    (cW2 : ContinuousOn (fun p : ℝ × ℝ ↦ W2 p.1 p.2) upperHalf)
    (cWt : ContinuousOn (fun p : ℝ × ℝ ↦ Wt p.1 p.2) upperHalf)
    (cA : ContinuousOn (fun p : ℝ × ℝ ↦ A p.1 p.2) upperHalf)
    (cA1 : ContinuousOn (fun p : ℝ × ℝ ↦ A1 p.1 p.2) upperHalf)
    (dWx : ∀ x τ, 0 < τ → HasDerivAt (fun x ↦ W x τ) (W1 x τ) x)
    (dW1x : ∀ x τ, 0 < τ → HasDerivAt (fun x ↦ W1 x τ) (W2 x τ) x)
    (dAx : ∀ x τ, 0 < τ → HasDerivAt (fun x ↦ A x τ) (A1 x τ) x)
    (dWt : ∀ x τ, 0 < τ → HasDerivAt (fun τ ↦ W x τ) (Wt x τ) τ)
    (pde : ∀ x τ, 0 < τ → Wt x τ = ε * W2 x τ - (A1 x τ * W x τ + A x τ * W1 x τ))
    (hA : ∀ x τ, 0 < τ → |A x τ| ≤ Ma)
    (dφ : ∀ x, HasDerivAt φ (φ1 x) x) (dφ1 : ∀ x, HasDerivAt φ1 (φ2 x) x) (cφ2 : Continuous φ2)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφL : φ L = 0) (hφL' : φ (-L) = 0) (hφ1L : φ1 L = 0)
    (hφ1L' : φ1 (-L) = 0) :
    (∫ x in Ioc (-L) L, etaS δ (W x t) * φ x) - ∫ x in Ioc (-L) L, etaS δ (W x s) * φ x
      ≤ ∫ τ in Ioc s t, ∫ x in Ioc (-L) L,
          (ε * etaS δ (W x τ) * |φ2 x| + Ma * etaS δ (W x τ) * |φ1 x| + δ * |A1 x τ| * φ x) := by
  have cφ1 : Continuous φ1 := continuous_iff_continuousAt.2 fun x ↦ (dφ1 x).continuousAt
  have cφ : Continuous φ := continuous_iff_continuousAt.2 fun x ↦ (dφ x).continuousAt
  have cS := continuous_etaS (δ := δ)
  have cS1 := continuous_etaS1 hδ
  have cS2 := continuous_etaS2 hδ
  have sx : ∀ {X : ℝ → ℝ → ℝ}, ContinuousOn (fun p : ℝ × ℝ ↦ X p.1 p.2) upperHalf →
      ∀ τ, 0 < τ → Continuous (fun x ↦ X x τ) := fun hX τ hτ ↦
    hX.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦ hτ
  have rect : Icc (-L) L ×ˢ Icc s t ⊆ upperHalf := fun p hp ↦
    show 0 < p.2 from hs.trans_le hp.2.1
  set F := fun x τ ↦ etaS1 δ (W x τ) * Wt x τ * φ x
  set P := fun x τ ↦
    ε * etaS δ (W x τ) * |φ2 x| + Ma * etaS δ (W x τ) * |φ1 x| + δ * |A1 x τ| * φ x
  have hFc : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Icc (-L) L ×ˢ Icc s t) := by
    have h1 := cW.mono rect
    have h2 := cWt.mono rect
    exact ((cS1.comp_continuousOn h1).mul h2).mul (cφ.comp continuous_fst).continuousOn
  have hPc : ContinuousOn (fun p : ℝ × ℝ ↦ P p.1 p.2) (Icc (-L) L ×ˢ Icc s t) := by
    have h1 := cS.comp_continuousOn (cW.mono rect)
    have h2 := cA1.mono rect
    have k1 := (continuous_abs.comp cφ2).comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
    have k2 := (continuous_abs.comp cφ1).comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
    have k3 := cφ.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
    exact (((continuousOn_const.mul h1).mul k1.continuousOn).add
      ((continuousOn_const.mul h1).mul k2.continuousOn)).add
      ((continuousOn_const.mul (continuous_abs.comp_continuousOn h2)).mul k3.continuousOn)
  have prodI : ∀ {G : ℝ → ℝ → ℝ},
      ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Icc (-L) L ×ˢ Icc s t) →
      Integrable (uncurry G) ((volume.restrict (Ioc (-L) L)).prod (volume.restrict (Ioc s t))) := by
    intro G hG
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hG.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  -- 各 $x$ で $\tau$ について微積分学の基本定理
  have step1 : ∀ x ∈ Ioc (-L) L,
      ∫ τ in Ioc s t, F x τ = etaS δ (W x t) * φ x - etaS δ (W x s) * φ x := by
    intro x _
    rw [← intervalIntegral.integral_of_le hst]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ ↦ etaS δ (W x τ) * φ x) (fun τ hτ ↦ ?_) ?_
    · rw [uIcc_of_le hst] at hτ
      exact ((hasDerivAt_etaS hδ _).comp τ (dWt x τ (hs.trans_le hτ.1))).mul_const (φ x)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hst]
      have hm : MapsTo (fun τ ↦ (x, τ)) (Icc s t) upperHalf := fun τ hτ ↦
        show 0 < τ from hs.trans_le hτ.1
      have h1 := cW.comp (continuous_const.prodMk continuous_id).continuousOn hm
      have h2 := cWt.comp (continuous_const.prodMk continuous_id).continuousOn hm
      exact ((cS1.comp_continuousOn h1).mul h2).mul continuousOn_const
  -- 各 $\tau$ で $x$ について部分積分
  have step3 : ∀ τ ∈ Ioc s t, ∫ x in Ioc (-L) L, F x τ ≤ ∫ x in Ioc (-L) L, P x τ := by
    intro τ hτ
    have hτ0 : 0 < τ := hs.trans hτ.1
    have cW' := sx cW τ hτ0
    have cW1' := sx cW1 τ hτ0
    have cW2' := sx cW2 τ hτ0
    have cA' := sx cA τ hτ0
    have cA1' := sx cA1 τ hτ0
    set B := fun x ↦ ε * etaS1 δ (W x τ) * W1 x τ * φ x - ε * etaS δ (W x τ) * φ1 x
      - A x τ * etaS δ (W x τ) * φ x
    set B' := fun x ↦
      ε * etaS2 δ (W x τ) * W1 x τ * W1 x τ * φ x + ε * etaS1 δ (W x τ) * W2 x τ * φ x
      - ε * etaS δ (W x τ) * φ2 x
      - (A1 x τ * etaS δ (W x τ) * φ x + A x τ * (etaS1 δ (W x τ) * W1 x τ) * φ x
        + A x τ * etaS δ (W x τ) * φ1 x)
    set Q := fun x ↦ -(ε * etaS2 δ (W x τ) * W1 x τ ^ 2 * φ x) + ε * etaS δ (W x τ) * φ2 x
      + A x τ * etaS δ (W x τ) * φ1 x + (etaS δ (W x τ) - W x τ * etaS1 δ (W x τ)) * A1 x τ * φ x
    have hB : ∀ x, HasDerivAt B (B' x) x := by
      intro x
      have hSW := (hasDerivAt_etaS hδ (W x τ)).comp x (dWx x τ hτ0)
      have hS1W := (hasDerivAt_etaS1 hδ (W x τ)).comp x (dWx x τ hτ0)
      have := ((((hS1W.const_mul ε).mul (dW1x x τ hτ0)).mul (dφ x)).sub
        ((hSW.const_mul ε).mul (dφ1 x))).sub (((dAx x τ hτ0).mul hSW).mul (dφ x))
      refine (this.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
      · simp only [B, Pi.mul_apply, Pi.sub_apply, comp_apply]
      · simp only [B', comp_apply, Pi.mul_apply]; ring
    have hFQ : ∀ x, F x τ = B' x + Q x := fun x ↦ by
      simp only [F, B', Q]; rw [pde x τ hτ0]; ring
    have cB' : Continuous B' := by
      have := cS.comp cW'; have := cS1.comp cW'; have := cS2.comp cW'
      simp only [B']; fun_prop
    have cQ : Continuous Q := by
      have := cS.comp cW'; have := cS1.comp cW'; have := cS2.comp cW'
      simp only [Q]; fun_prop
    have cP : Continuous (fun x ↦ P x τ) := by
      have := cS.comp cW'
      simp only [P]; fun_prop
    have hBint : ∫ x in (-L)..L, B' x = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hB x)
        (cB'.intervalIntegrable _ _)]
      simp only [B, hφL, hφL', hφ1L, hφ1L', mul_zero, sub_self]
    have hL' : -L ≤ L := by linarith
    rw [← intervalIntegral.integral_of_le hL', ← intervalIntegral.integral_of_le hL']
    calc ∫ x in (-L)..L, F x τ = ∫ x in (-L)..L, (B' x + Q x) :=
          intervalIntegral.integral_congr fun x _ ↦ hFQ x
      _ = ∫ x in (-L)..L, Q x := by
          rw [intervalIntegral.integral_add (cB'.intervalIntegrable _ _)
            (cQ.intervalIntegrable _ _), hBint, zero_add]
      _ ≤ ∫ x in (-L)..L, P x τ := by
          refine intervalIntegral.integral_mono_on hL' (cQ.intervalIntegrable _ _)
            (cP.intervalIntegrable _ _) fun x _ ↦ ?_
          simp only [Q, P]
          have hS := etaS_pos hδ (W x τ)
          have h0 := hφ0 x
          have h1 : 0 ≤ ε * etaS2 δ (W x τ) * W1 x τ ^ 2 * φ x := by
            have := etaS2_nonneg hδ (W x τ); positivity
          have h2 : ε * etaS δ (W x τ) * φ2 x ≤ ε * etaS δ (W x τ) * |φ2 x| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
          have h3 : A x τ * etaS δ (W x τ) * φ1 x ≤ Ma * etaS δ (W x τ) * |φ1 x| := by
            calc A x τ * etaS δ (W x τ) * φ1 x ≤ |A x τ * etaS δ (W x τ) * φ1 x| := le_abs_self _
              _ = |A x τ| * etaS δ (W x τ) * |φ1 x| := by
                  rw [abs_mul, abs_mul, abs_of_pos hS]
              _ ≤ Ma * etaS δ (W x τ) * |φ1 x| := by
                  gcongr; exact hA x τ hτ0
          have h4 : (etaS δ (W x τ) - W x τ * etaS1 δ (W x τ)) * A1 x τ * φ x
              ≤ δ * |A1 x τ| * φ x := by
            have e0 := etaS_sub_nonneg hδ (W x τ)
            have e1 := etaS_sub_le hδ (W x τ)
            calc (etaS δ (W x τ) - W x τ * etaS1 δ (W x τ)) * A1 x τ * φ x
                ≤ (etaS δ (W x τ) - W x τ * etaS1 δ (W x τ)) * |A1 x τ| * φ x := by
                  gcongr; exact le_abs_self _
              _ ≤ δ * |A1 x τ| * φ x := by gcongr
          linarith
  -- まとめ
  have hL' : -L ≤ L := by linarith
  have iS : ∀ τ, 0 < τ → IntegrableOn (fun x ↦ etaS δ (W x τ) * φ x) (Ioc (-L) L) := fun τ hτ ↦
    ((cS.comp (sx cW τ hτ)).mul cφ).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← integral_sub (iS t (hs.trans_le hst)) (iS s hs)]
  calc ∫ x in Ioc (-L) L, (etaS δ (W x t) * φ x - etaS δ (W x s) * φ x)
      = ∫ x in Ioc (-L) L, ∫ τ in Ioc s t, F x τ :=
        setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ (step1 x hx).symm
    _ = ∫ τ in Ioc s t, ∫ x in Ioc (-L) L, F x τ := integral_integral_swap (prodI hFc)
    _ ≤ ∫ τ in Ioc s t, ∫ x in Ioc (-L) L, P x τ :=
        setIntegral_mono_on (prodI hFc).integral_prod_right (prodI hPc).integral_prod_right
          measurableSet_Ioc step3

section dbl
variable {a b s t : ℝ}

theorem slice_integrableOn {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Icc a b ×ˢ Icc s t)) {τ : ℝ}
    (hτ : τ ∈ Icc s t) : IntegrableOn (fun x ↦ G x τ) (Ioc a b) :=
  (ContinuousOn.integrableOn_Icc (hG.comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ hx ↦ ⟨hx, hτ⟩)).mono_set Ioc_subset_Icc_self

theorem marg_integrableOn {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Icc a b ×ˢ Icc s t)) :
    IntegrableOn (fun τ ↦ ∫ x in Ioc a b, G x τ) (Ioc s t) := by
  have : Integrable (uncurry G) ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc s t))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hG.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact this.integral_prod_right

theorem dbl_mono {G H : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Icc a b ×ˢ Icc s t))
    (hH : ContinuousOn (fun p : ℝ × ℝ ↦ H p.1 p.2) (Icc a b ×ˢ Icc s t))
    (h : ∀ x ∈ Icc a b, ∀ τ ∈ Icc s t, G x τ ≤ H x τ) :
    ∫ τ in Ioc s t, ∫ x in Ioc a b, G x τ ≤ ∫ τ in Ioc s t, ∫ x in Ioc a b, H x τ :=
  setIntegral_mono_on (marg_integrableOn hG) (marg_integrableOn hH) measurableSet_Ioc
    fun τ hτ ↦ setIntegral_mono_on (slice_integrableOn hG (Ioc_subset_Icc_self hτ))
      (slice_integrableOn hH (Ioc_subset_Icc_self hτ)) measurableSet_Ioc
      fun x hx ↦ h x (Ioc_subset_Icc_self hx) τ (Ioc_subset_Icc_self hτ)

theorem dbl_add {G H : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Icc a b ×ˢ Icc s t))
    (hH : ContinuousOn (fun p : ℝ × ℝ ↦ H p.1 p.2) (Icc a b ×ˢ Icc s t)) :
    ∫ τ in Ioc s t, ∫ x in Ioc a b, (G x τ + H x τ)
      = (∫ τ in Ioc s t, ∫ x in Ioc a b, G x τ) + ∫ τ in Ioc s t, ∫ x in Ioc a b, H x τ := by
  rw [← integral_add (marg_integrableOn hG) (marg_integrableOn hH)]
  refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
  exact integral_add (slice_integrableOn hG (Ioc_subset_Icc_self hτ))
    (slice_integrableOn hH (Ioc_subset_Icc_self hτ))

theorem dbl_nonneg {G : ℝ → ℝ → ℝ} (h : ∀ x τ, 0 ≤ G x τ) :
    0 ≤ ∫ τ in Ioc s t, ∫ x in Ioc a b, G x τ :=
  integral_nonneg fun τ ↦ integral_nonneg fun x ↦ h x τ

end dbl

theorem le_of_forall_pos_le_add' {a b : ℝ} (h : ∀ e, 0 < e → a ≤ b + e) : a ≤ b := by
  by_contra hab
  push Not at hab
  have := h ((a - b) / 2) (by linarith)
  linarith

/-- `rect_ineq` で $\delta \to 0$。 -/
theorem rect_ineq_lim {ε Ma K s t L : ℝ} {W W1 W2 Wt A A1 : ℝ → ℝ → ℝ} {φ φ1 φ2 θ : ℝ → ℝ}
    (hε : 0 < ε) (hs : 0 < s) (hst : s ≤ t) (hL : 0 ≤ L)
    (cW : ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2) upperHalf)
    (cW1 : ContinuousOn (fun p : ℝ × ℝ ↦ W1 p.1 p.2) upperHalf)
    (cW2 : ContinuousOn (fun p : ℝ × ℝ ↦ W2 p.1 p.2) upperHalf)
    (cWt : ContinuousOn (fun p : ℝ × ℝ ↦ Wt p.1 p.2) upperHalf)
    (cA : ContinuousOn (fun p : ℝ × ℝ ↦ A p.1 p.2) upperHalf)
    (cA1 : ContinuousOn (fun p : ℝ × ℝ ↦ A1 p.1 p.2) upperHalf)
    (dWx : ∀ x τ, 0 < τ → HasDerivAt (fun x ↦ W x τ) (W1 x τ) x)
    (dW1x : ∀ x τ, 0 < τ → HasDerivAt (fun x ↦ W1 x τ) (W2 x τ) x)
    (dAx : ∀ x τ, 0 < τ → HasDerivAt (fun x ↦ A x τ) (A1 x τ) x)
    (dWt : ∀ x τ, 0 < τ → HasDerivAt (fun τ ↦ W x τ) (Wt x τ) τ)
    (pde : ∀ x τ, 0 < τ → Wt x τ = ε * W2 x τ - (A1 x τ * W x τ + A x τ * W1 x τ))
    (hA : ∀ x τ, 0 < τ → |A x τ| ≤ Ma)
    (dφ : ∀ x, HasDerivAt φ (φ1 x) x) (dφ1 : ∀ x, HasDerivAt φ1 (φ2 x) x) (cφ2 : Continuous φ2)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφL : φ L = 0) (hφL' : φ (-L) = 0) (hφ1L : φ1 L = 0)
    (hφ1L' : φ1 (-L) = 0) (cθ : Continuous θ) (hφθ : ∀ x, φ x ≤ θ x) (hK : 0 ≤ K)
    (hφ1 : ∀ x, |φ1 x| ≤ K * θ x) (hφ2 : ∀ x, |φ2 x| ≤ K * θ x) :
    (∫ x in Ioc (-L) L, |W x t| * φ x) - ∫ x in Ioc (-L) L, |W x s| * φ x
      ≤ (ε + Ma) * K * ∫ τ in Ioc s t, ∫ x in Ioc (-L) L, |W x τ| * θ x := by
  have hMa : 0 ≤ Ma := (abs_nonneg _).trans (hA 0 s hs)
  have cφ1 : Continuous φ1 := continuous_iff_continuousAt.2 fun x ↦ (dφ1 x).continuousAt
  have cφ : Continuous φ := continuous_iff_continuousAt.2 fun x ↦ (dφ x).continuousAt
  have hθ0 : ∀ x, 0 ≤ θ x := fun x ↦ (hφ0 x).trans (hφθ x)
  have rect : Icc (-L) L ×ˢ Icc s t ⊆ upperHalf := fun p hp ↦
    show 0 < p.2 from hs.trans_le hp.2.1
  have rW := cW.mono rect
  have rA1 := cA1.mono rect
  have sx : ∀ τ, 0 < τ → Continuous (fun x ↦ W x τ) := fun τ hτ ↦
    cW.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦ hτ
  set I1 := ∫ τ in Ioc s t, ∫ x in Ioc (-L) L, |W x τ| * θ x
  set Kδ := (∫ x in Ioc (-L) L, φ x) + (ε + Ma) * K * (∫ τ in Ioc s t, ∫ x in Ioc (-L) L, θ x)
    + ∫ τ in Ioc s t, ∫ x in Ioc (-L) L, |A1 x τ| * φ x
  have hKδ : 0 ≤ Kδ := by
    have h1 : 0 ≤ ∫ x in Ioc (-L) L, φ x := integral_nonneg hφ0
    have h2 : 0 ≤ ∫ τ in Ioc s t, ∫ x in Ioc (-L) L, θ x := dbl_nonneg fun x _ ↦ hθ0 x
    have h3 : 0 ≤ ∫ τ in Ioc s t, ∫ x in Ioc (-L) L, |A1 x τ| * φ x :=
      dbl_nonneg fun x τ ↦ mul_nonneg (abs_nonneg _) (hφ0 x)
    have : 0 ≤ (ε + Ma) * K := mul_nonneg (by linarith) hK
    positivity
  have cI1 : ContinuousOn (fun p : ℝ × ℝ ↦ |W p.1 p.2| * θ p.1) (Icc (-L) L ×ˢ Icc s t) :=
    (continuous_abs.comp_continuousOn rW).mul (cθ.comp continuous_fst).continuousOn
  have cθr : ContinuousOn (fun p : ℝ × ℝ ↦ θ p.1) (Icc (-L) L ×ˢ Icc s t) :=
    (cθ.comp continuous_fst).continuousOn
  have cAφ : ContinuousOn (fun p : ℝ × ℝ ↦ |A1 p.1 p.2| * φ p.1) (Icc (-L) L ×ˢ Icc s t) :=
    (continuous_abs.comp_continuousOn rA1).mul (cφ.comp continuous_fst).continuousOn
  have key : ∀ δ, 0 < δ →
      (∫ x in Ioc (-L) L, |W x t| * φ x) - ∫ x in Ioc (-L) L, |W x s| * φ x
        ≤ (ε + Ma) * K * I1 + δ * Kδ := by
    intro δ hδ
    have R := rect_ineq hε hδ hs hst hL cW cW1 cW2 cWt cA cA1 dWx dW1x dAx dWt pde hA dφ dφ1 cφ2
      hφ0 hφL hφL' hφ1L hφ1L'
    have cS := continuous_etaS (δ := δ)
    have iS : ∀ τ, 0 < τ → IntegrableOn (fun x ↦ etaS δ (W x τ) * φ x) (Ioc (-L) L) :=
      fun τ hτ ↦ ((cS.comp (sx τ hτ)).mul cφ).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have iA : ∀ τ, 0 < τ → IntegrableOn (fun x ↦ |W x τ| * φ x) (Ioc (-L) L) :=
      fun τ hτ ↦ ((continuous_abs.comp (sx τ hτ)).mul cφ).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have iφ : IntegrableOn φ (Ioc (-L) L) := cφ.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have e1 : ∫ x in Ioc (-L) L, |W x t| * φ x ≤ ∫ x in Ioc (-L) L, etaS δ (W x t) * φ x :=
      setIntegral_mono_on (iA t (hs.trans_le hst)) (iS t (hs.trans_le hst)) measurableSet_Ioc
        fun x _ ↦ mul_le_mul_of_nonneg_right (abs_le_etaS (δ := δ) _) (hφ0 x)
    have e2 : ∫ x in Ioc (-L) L, etaS δ (W x s) * φ x
        ≤ (∫ x in Ioc (-L) L, |W x s| * φ x) + δ * ∫ x in Ioc (-L) L, φ x := by
      rw [← integral_const_mul, ← integral_add (iA s hs) (iφ.const_mul δ)]
      exact setIntegral_mono_on (iS s hs) ((iA s hs).add (iφ.const_mul δ)) measurableSet_Ioc
        fun x _ ↦ by nlinarith [etaS_le hδ (W x s), hφ0 x]
    have cP : ContinuousOn (fun p : ℝ × ℝ ↦ ε * etaS δ (W p.1 p.2) * |φ2 p.1|
        + Ma * etaS δ (W p.1 p.2) * |φ1 p.1| + δ * |A1 p.1 p.2| * φ p.1)
        (Icc (-L) L ×ˢ Icc s t) := by
      have h1 := cS.comp_continuousOn rW
      have k1 := ((continuous_abs.comp cφ2).comp continuous_fst).continuousOn
        (s := Icc (-L) L ×ˢ Icc s t)
      have k2 := ((continuous_abs.comp cφ1).comp continuous_fst).continuousOn
        (s := Icc (-L) L ×ˢ Icc s t)
      exact (((continuousOn_const.mul h1).mul k1).add ((continuousOn_const.mul h1).mul k2)).add
        ((continuousOn_const.mul (continuous_abs.comp_continuousOn rA1)).mul
          (cφ.comp continuous_fst).continuousOn)
    have cQ : ContinuousOn (fun p : ℝ × ℝ ↦ (ε + Ma) * K * (|W p.1 p.2| * θ p.1)
        + δ * ((ε + Ma) * K * θ p.1 + |A1 p.1 p.2| * φ p.1)) (Icc (-L) L ×ˢ Icc s t) :=
      (continuousOn_const.mul cI1).add (continuousOn_const.mul
        ((continuousOn_const.mul cθr).add cAφ))
    have e3 := dbl_mono (G := fun x τ ↦ ε * etaS δ (W x τ) * |φ2 x|
        + Ma * etaS δ (W x τ) * |φ1 x| + δ * |A1 x τ| * φ x)
      (H := fun x τ ↦ (ε + Ma) * K * (|W x τ| * θ x)
        + δ * ((ε + Ma) * K * θ x + |A1 x τ| * φ x)) cP cQ fun x hx τ hτ ↦ by
      have hτ0 : 0 < τ := hs.trans_le hτ.1
      have hS := etaS_le hδ (W x τ)
      have hS0 := (etaS_pos hδ (W x τ)).le
      have h1 : ε * etaS δ (W x τ) * |φ2 x| ≤ ε * etaS δ (W x τ) * (K * θ x) :=
        mul_le_mul_of_nonneg_left (hφ2 x) (by positivity)
      have h2 : Ma * etaS δ (W x τ) * |φ1 x| ≤ Ma * etaS δ (W x τ) * (K * θ x) :=
        mul_le_mul_of_nonneg_left (hφ1 x) (by positivity)
      have h3 : (ε + Ma) * etaS δ (W x τ) * (K * θ x)
          ≤ (ε + Ma) * (|W x τ| + δ) * (K * θ x) := by
        have := hθ0 x
        gcongr
      have h4 : (ε + Ma) * (|W x τ| + δ) * (K * θ x)
          = (ε + Ma) * K * (|W x τ| * θ x) + δ * ((ε + Ma) * K * θ x) := by ring
      have h5 : ε * etaS δ (W x τ) * (K * θ x) + Ma * etaS δ (W x τ) * (K * θ x)
          = (ε + Ma) * etaS δ (W x τ) * (K * θ x) := by ring
      linarith
    have e4 : ∫ τ in Ioc s t, ∫ x in Ioc (-L) L, ((ε + Ma) * K * (|W x τ| * θ x)
        + δ * ((ε + Ma) * K * θ x + |A1 x τ| * φ x))
        = (ε + Ma) * K * I1 + δ * ((ε + Ma) * K * (∫ τ in Ioc s t, ∫ x in Ioc (-L) L, θ x)
          + ∫ τ in Ioc s t, ∫ x in Ioc (-L) L, |A1 x τ| * φ x) := by
      rw [dbl_add (continuousOn_const.mul cI1) (continuousOn_const.mul
        ((continuousOn_const.mul cθr).add cAφ))]
      simp only [integral_const_mul]
      rw [dbl_add (continuousOn_const.mul cθr) cAφ]
      simp only [integral_const_mul]
      rfl
    have : δ * Kδ = δ * (∫ x in Ioc (-L) L, φ x) + δ * ((ε + Ma) * K *
        (∫ τ in Ioc s t, ∫ x in Ioc (-L) L, θ x)
          + ∫ τ in Ioc s t, ∫ x in Ioc (-L) L, |A1 x τ| * φ x) := by simp only [Kδ]; ring
    linarith
  refine le_of_forall_pos_le_add' fun e he ↦ ?_
  have := key (e / (Kδ + 1)) (by positivity)
  have h2 : e / (Kδ + 1) * Kδ ≤ e := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  linarith

/-! ### 重み $\operatorname{sech}x\,\chi(x/R)$ -/

noncomputable def sechW (x : ℝ) : ℝ := (cosh x)⁻¹
noncomputable def sechW1 (x : ℝ) : ℝ := -sinh x / cosh x ^ 2
noncomputable def sechW2 (x : ℝ) : ℝ := (2 * sinh x ^ 2 - cosh x ^ 2) / cosh x ^ 3

theorem sechW_pos (x : ℝ) : 0 < sechW x := inv_pos.mpr (cosh_pos x)

theorem sechW_le_one (x : ℝ) : sechW x ≤ 1 := inv_le_one_of_one_le₀ (one_le_cosh x)

theorem continuous_sechW : Continuous sechW :=
  continuous_cosh.inv₀ fun x ↦ (cosh_pos x).ne'

theorem continuous_sechW2 : Continuous sechW2 :=
  (by fun_prop : Continuous fun x ↦ 2 * sinh x ^ 2 - cosh x ^ 2).div (by fun_prop)
    fun x ↦ pow_ne_zero 3 (cosh_pos x).ne'

theorem hasDerivAt_sechW (x : ℝ) : HasDerivAt sechW (sechW1 x) x := by
  have h := (Real.hasDerivAt_cosh x).inv (cosh_pos x).ne'
  have e : sechW = fun y ↦ (cosh y)⁻¹ := rfl
  rw [e]
  refine h.congr_deriv ?_
  simp [sechW1, neg_div]

theorem hasDerivAt_sechW1 (x : ℝ) : HasDerivAt sechW1 (sechW2 x) x := by
  have := (hasDerivAt_sinh x).neg.div ((hasDerivAt_cosh x).pow 2)
    (pow_ne_zero 2 (cosh_pos x).ne')
  refine this.congr_deriv ?_
  have := cosh_pos x
  simp only [sechW2, Nat.cast_ofNat, Pi.pow_apply, Pi.neg_apply]
  field_simp
  ring

theorem abs_sinh_le_cosh (x : ℝ) : |sinh x| ≤ cosh x := by
  refine abs_le.mpr ⟨?_, (sinh_lt_cosh (x := x)).le⟩
  have := sinh_lt_cosh (x := -x)
  rw [sinh_neg, cosh_neg] at this
  linarith

theorem abs_sechW1_le (x : ℝ) : |sechW1 x| ≤ sechW x := by
  have hc := cosh_pos x
  rw [sechW1, sechW, abs_div, abs_neg, abs_of_pos (pow_pos hc 2), div_le_iff₀ (by positivity)]
  calc |sinh x| ≤ cosh x := abs_sinh_le_cosh x
    _ = (cosh x)⁻¹ * cosh x ^ 2 := by field_simp

theorem abs_sechW2_le (x : ℝ) : |sechW2 x| ≤ sechW x := by
  have hc := cosh_pos x
  have hs := cosh_sq x
  rw [sechW2, sechW, abs_div, abs_of_pos (pow_pos hc 3), div_le_iff₀ (by positivity)]
  have : |2 * sinh x ^ 2 - cosh x ^ 2| ≤ cosh x ^ 2 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (sinh x)], by nlinarith⟩
  calc |2 * sinh x ^ 2 - cosh x ^ 2| ≤ cosh x ^ 2 := this
    _ = (cosh x)⁻¹ * cosh x ^ 3 := by field_simp

theorem integrable_sechW : Integrable sechW := by
  refine (integrable_inv_one_add_sq.const_mul 4).mono' continuous_sechW.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (sechW_pos x), sechW, ← one_div]
  have := inv_cosh_le x
  rwa [div_eq_mul_inv] at this

/-- 切り落とし関数 $\chi$（$|x| \le 1$ で 1、$|x| \ge 2$ で 0）。 -/
noncomputable def bumpC : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
noncomputable def chi (x : ℝ) : ℝ := bumpC x
noncomputable def chi1 : ℝ → ℝ := deriv chi
noncomputable def chi2 : ℝ → ℝ := deriv chi1

theorem chi_facts :
    (∀ x, HasDerivAt chi (chi1 x) x) ∧ (∀ x, HasDerivAt chi1 (chi2 x) x) ∧ Continuous chi ∧
    Continuous chi2 ∧ (∃ K1, 0 ≤ K1 ∧ ∀ x, |chi1 x| ≤ K1) ∧ (∃ K2, 0 ≤ K2 ∧ ∀ x, |chi2 x| ≤ K2) ∧
    (∀ x, 0 ≤ chi x) ∧ (∀ x, chi x ≤ 1) ∧ chi 0 = 1 ∧
    (∀ y, 2 < |y| → chi y = 0 ∧ chi1 y = 0) := by
  have h3 : ContDiff ℝ (2 + 1) chi := bumpC.contDiff
  obtain ⟨hd0, -, h2⟩ := contDiff_succ_iff_deriv.mp h3
  have h2' : ContDiff ℝ (1 + 1) chi1 := h2
  obtain ⟨hd1, -, h1⟩ := contDiff_succ_iff_deriv.mp h2'
  have hcs : HasCompactSupport chi := bumpC.hasCompactSupport
  have hcs1 : HasCompactSupport chi1 := hcs.deriv
  have hcs2 : HasCompactSupport chi2 := hcs1.deriv
  have c1 : Continuous chi1 := h2.continuous
  have c2 : Continuous chi2 := h1.continuous
  obtain ⟨K1, hK1⟩ := c1.bounded_above_of_compact_support hcs1
  obtain ⟨K2, hK2⟩ := c2.bounded_above_of_compact_support hcs2
  refine ⟨fun x ↦ (hd0 x).hasDerivAt, fun x ↦ (hd1 x).hasDerivAt, hd0.continuous, c2,
    ⟨K1, (norm_nonneg _).trans (hK1 0), fun x ↦ hK1 x⟩,
    ⟨K2, (norm_nonneg _).trans (hK2 0), fun x ↦ hK2 x⟩,
    fun x ↦ bumpC.nonneg, fun x ↦ bumpC.le_one,
    bumpC.one_of_mem_closedBall (by simp [bumpC]), fun y hy ↦ ⟨?_, ?_⟩⟩
  · change bumpC y = 0
    rw [← Function.notMem_support, bumpC.support_eq]
    simpa [bumpC, Real.dist_eq] using hy.le
  · refine deriv_of_notMem_tsupport ?_
    change y ∉ tsupport bumpC
    rw [bumpC.tsupport_eq]
    simpa [bumpC, Real.dist_eq] using hy

noncomputable def phiR (R x : ℝ) : ℝ := sechW x * chi (x / R)
noncomputable def phiR1 (R x : ℝ) : ℝ := sechW1 x * chi (x / R) + sechW x * (chi1 (x / R) / R)
noncomputable def phiR2 (R x : ℝ) : ℝ :=
  sechW2 x * chi (x / R) + 2 * (sechW1 x * (chi1 (x / R) / R)) + sechW x * (chi2 (x / R) / R ^ 2)

theorem phiR_facts : ∃ K, 0 ≤ K ∧ ∀ R : ℝ, 1 ≤ R →
      (∀ x, HasDerivAt (phiR R) (phiR1 R x) x) ∧
      (∀ x, HasDerivAt (phiR1 R) (phiR2 R x) x) ∧ Continuous (phiR2 R) ∧
      (∀ x, 0 ≤ phiR R x) ∧ (∀ x, phiR R x ≤ sechW x) ∧
      (∀ x, |phiR1 R x| ≤ K * sechW x) ∧ (∀ x, |phiR2 R x| ≤ K * sechW x) ∧
      phiR R (3 * R) = 0 ∧ phiR R (-(3 * R)) = 0 ∧ phiR1 R (3 * R) = 0 ∧
      phiR1 R (-(3 * R)) = 0 := by
  obtain ⟨d0, d1, c0, c2, ⟨K1, hK1, b1⟩, ⟨K2, hK2, b2⟩, n0, l1, -, z⟩ := chi_facts
  refine ⟨1 + 2 * K1 + K2, by positivity, fun R hR ↦ ?_⟩
  have hR0 : 0 < R := by linarith
  have hc : ∀ x, HasDerivAt (fun x ↦ chi (x / R)) (chi1 (x / R) * (1 / R)) x := fun x ↦
    (d0 (x / R)).comp x ((hasDerivAt_id x).div_const R)
  have hc1 : ∀ x, HasDerivAt (fun x ↦ chi1 (x / R)) (chi2 (x / R) * (1 / R)) x := fun x ↦
    (d1 (x / R)).comp x ((hasDerivAt_id x).div_const R)
  have hRi : 1 / R ≤ 1 := by rw [div_le_one hR0]; exact hR
  have hRi2 : 1 / R ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, ?_, fun x ↦ ?_, fun x ↦ ?_,
    fun x ↦ ?_, fun x ↦ ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hasDerivAt_sechW x).mul (hc x)).congr_deriv (by simp only [phiR1]; ring)
  · refine (((hasDerivAt_sechW1 x).mul (hc x)).add
      ((hasDerivAt_sechW x).mul ((hc1 x).div_const R))).congr_deriv ?_
    simp only [phiR2]; field_simp; ring
  · have := continuous_sechW2
    have := continuous_sechW
    have hs1 : Continuous sechW1 := continuous_iff_continuousAt.2 fun x ↦
      (hasDerivAt_sechW1 x).continuousAt
    have hch1 : Continuous chi1 := continuous_iff_continuousAt.2 fun x ↦ (d1 x).continuousAt
    unfold phiR2; fun_prop
  · exact mul_nonneg (sechW_pos x).le (n0 _)
  · exact mul_le_of_le_one_right (sechW_pos x).le (l1 _)
  · have hS := sechW_pos x
    have e1 : |chi (x / R)| ≤ 1 := by rw [abs_of_nonneg (n0 _)]; exact l1 _
    have e2 : |chi1 (x / R) / R| ≤ K1 := by
      rw [abs_div, abs_of_pos hR0, div_le_iff₀ hR0]; nlinarith [b1 (x / R)]
    calc |phiR1 R x| ≤ |sechW1 x| * |chi (x / R)| + sechW x * |chi1 (x / R) / R| := by
          unfold phiR1
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_of_pos hS]
      _ ≤ sechW x * 1 + sechW x * K1 := by
          gcongr
          exact abs_sechW1_le x
      _ ≤ (1 + 2 * K1 + K2) * sechW x := by nlinarith
  · have hS := sechW_pos x
    have e1 : |chi (x / R)| ≤ 1 := by rw [abs_of_nonneg (n0 _)]; exact l1 _
    have e2 : |chi1 (x / R) / R| ≤ K1 := by
      rw [abs_div, abs_of_pos hR0, div_le_iff₀ hR0]; nlinarith [b1 (x / R)]
    have e3 : |chi2 (x / R) / R ^ 2| ≤ K2 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < R ^ 2), div_le_iff₀ (by positivity)]
      have hR2 : 1 ≤ R ^ 2 := by nlinarith
      nlinarith [b2 (x / R), mul_le_mul_of_nonneg_left hR2 hK2]
    calc |phiR2 R x| ≤ |sechW2 x| * |chi (x / R)| + 2 * (|sechW1 x| * |chi1 (x / R) / R|)
          + sechW x * |chi2 (x / R) / R ^ 2| := by
          unfold phiR2
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (le_of_eq ?_))
            (le_of_eq ?_))
          · rw [abs_mul, abs_mul, abs_mul, abs_two]
          · rw [abs_mul, abs_of_pos hS]
      _ ≤ sechW x * 1 + 2 * (sechW x * K1) + sechW x * K2 := by
          gcongr
          · exact abs_sechW2_le x
          · exact abs_sechW1_le x
      _ = (1 + 2 * K1 + K2) * sechW x := by ring
  · simp only [phiR]; rw [show 3 * R / R = 3 by field_simp, (z 3 (by norm_num)).1, mul_zero]
  · simp only [phiR]
    rw [show -(3 * R) / R = -3 by field_simp, (z (-3) (by norm_num)).1, mul_zero]
  · simp only [phiR1]
    rw [show 3 * R / R = 3 by field_simp, (z 3 (by norm_num)).1, (z 3 (by norm_num)).2]
    simp
  · simp only [phiR1]
    rw [show -(3 * R) / R = -3 by field_simp, (z (-3) (by norm_num)).1, (z (-3) (by norm_num)).2]
    simp

/-- 一意性: 有界可測な $v_0$ に対し、(1.1), (1.2) の二つの解は $t > 0$ で一致する。 -/
theorem burgers_unique {ε : ℝ} {v0 : ℝ → ℝ} {v1 v2 : ℝ → ℝ → ℝ} (hε : 0 < ε)
    (hmeas : Measurable v0) (hbdd : ∃ M, ∀ x, |v0 x| ≤ M)
    (hv1 : IsBurgersSolution ε v0 v1) (hv2 : IsBurgersSolution ε v0 v2) :
    ∀ x t, 0 < t → v1 x t = v2 x t := by
  have hO := isOpen_upperHalf
  have sm1 := hv1.smooth
  have sm2 := hv2.smooth
  obtain ⟨M1, hM1⟩ := hv1.bdd
  obtain ⟨M2, hM2⟩ := hv2.bdd
  obtain ⟨M0, hM0⟩ := hbdd
  have mem : ∀ x τ : ℝ, 0 < τ → (x, τ) ∈ upperHalf := fun _ _ h ↦ h
  set W := fun x τ ↦ v1 x τ - v2 x τ with hWdef
  set W1 := fun x τ ↦ dξ v1 x τ - dξ v2 x τ
  set W2 := fun x τ ↦ dξ (dξ v1) x τ - dξ (dξ v2) x τ
  set Wt := fun x τ ↦ dt v1 x τ - dt v2 x τ
  set A := fun x τ ↦ (v1 x τ + v2 x τ) / 2
  set A1 := fun x τ ↦ (dξ v1 x τ + dξ v2 x τ) / 2
  have c1 : ContinuousOn (fun p : ℝ × ℝ ↦ v1 p.1 p.2) upperHalf := sm1.continuousOn
  have c2 : ContinuousOn (fun p : ℝ × ℝ ↦ v2 p.1 p.2) upperHalf := sm2.continuousOn
  have c1x : ContinuousOn (fun p : ℝ × ℝ ↦ dξ v1 p.1 p.2) upperHalf :=
    (contDiffOn_dξ sm1 hO).continuousOn
  have c2x : ContinuousOn (fun p : ℝ × ℝ ↦ dξ v2 p.1 p.2) upperHalf :=
    (contDiffOn_dξ sm2 hO).continuousOn
  have c1xx : ContinuousOn (fun p : ℝ × ℝ ↦ dξ (dξ v1) p.1 p.2) upperHalf :=
    (contDiffOn_dξ (contDiffOn_dξ sm1 hO) hO).continuousOn
  have c2xx : ContinuousOn (fun p : ℝ × ℝ ↦ dξ (dξ v2) p.1 p.2) upperHalf :=
    (contDiffOn_dξ (contDiffOn_dξ sm2 hO) hO).continuousOn
  have c1t : ContinuousOn (fun p : ℝ × ℝ ↦ dt v1 p.1 p.2) upperHalf :=
    (contDiffOn_dt sm1 hO).continuousOn
  have c2t : ContinuousOn (fun p : ℝ × ℝ ↦ dt v2 p.1 p.2) upperHalf :=
    (contDiffOn_dt sm2 hO).continuousOn
  have cW : ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2) upperHalf := c1.sub c2
  have cW1 : ContinuousOn (fun p : ℝ × ℝ ↦ W1 p.1 p.2) upperHalf := c1x.sub c2x
  have cW2 : ContinuousOn (fun p : ℝ × ℝ ↦ W2 p.1 p.2) upperHalf := c1xx.sub c2xx
  have cWt : ContinuousOn (fun p : ℝ × ℝ ↦ Wt p.1 p.2) upperHalf := c1t.sub c2t
  have cA : ContinuousOn (fun p : ℝ × ℝ ↦ A p.1 p.2) upperHalf := (c1.add c2).div_const 2
  have cA1 : ContinuousOn (fun p : ℝ × ℝ ↦ A1 p.1 p.2) upperHalf := (c1x.add c2x).div_const 2
  have dWx : ∀ x τ, 0 < τ → HasDerivAt (fun x ↦ W x τ) (W1 x τ) x := fun x τ h ↦
    (hasDerivAt_dξ sm1 hO (mem x τ h)).sub (hasDerivAt_dξ sm2 hO (mem x τ h))
  have dW1x : ∀ x τ, 0 < τ → HasDerivAt (fun x ↦ W1 x τ) (W2 x τ) x := fun x τ h ↦
    (hasDerivAt_dξ (contDiffOn_dξ sm1 hO) hO (mem x τ h)).sub
      (hasDerivAt_dξ (contDiffOn_dξ sm2 hO) hO (mem x τ h))
  have dAx : ∀ x τ, 0 < τ → HasDerivAt (fun x ↦ A x τ) (A1 x τ) x := fun x τ h ↦
    ((hasDerivAt_dξ sm1 hO (mem x τ h)).add (hasDerivAt_dξ sm2 hO (mem x τ h))).div_const 2
  have dWt : ∀ x τ, 0 < τ → HasDerivAt (fun τ ↦ W x τ) (Wt x τ) τ := fun x τ h ↦
    (hasDerivAt_dt sm1 hO (mem x τ h)).sub (hasDerivAt_dt sm2 hO (mem x τ h))
  have pdeI : ∀ {v : ℝ → ℝ → ℝ}, IsBurgersSolution ε v0 v → ∀ x τ, 0 < τ →
      dt v x τ = ε * dξ (dξ v) x τ - v x τ * dξ v x τ := by
    intro v hv x τ h
    have e := hv.eq x τ h
    have hd : dξ (fun x t ↦ v x t ^ 2 / 2) x τ = v x τ * dξ v x τ := by
      have h0 := hasDerivAt_dξ hv.smooth hO (mem x τ h)
      have : HasDerivAt (fun η ↦ v η τ ^ 2 / 2) (v x τ * dξ v x τ) x :=
        ((h0.pow 2).div_const 2).congr_deriv (by push_cast; ring)
      rw [dξ, this.deriv]
    rw [hd] at e; linarith
  have pde : ∀ x τ, 0 < τ → Wt x τ = ε * W2 x τ - (A1 x τ * W x τ + A x τ * W1 x τ) :=
    fun x τ h ↦ by
      simp only [Wt, W2, A1, W, A, W1]; rw [pdeI hv1 x τ h, pdeI hv2 x τ h]; ring
  set Ma := (M1 + M2) / 2
  have hA : ∀ x τ, 0 < τ → |A x τ| ≤ Ma := fun x τ h ↦ by
    simp only [A, Ma, abs_div, abs_two]
    have := abs_add_le (v1 x τ) (v2 x τ)
    have := hM1 x τ h
    have := hM2 x τ h
    rw [div_le_div_iff_of_pos_right two_pos]; linarith
  have hW : ∀ x τ, 0 < τ → |W x τ| ≤ M1 + M2 := fun x τ h ↦
    (abs_sub _ _).trans (add_le_add (hM1 x τ h) (hM2 x τ h))
  have sx : ∀ τ, 0 < τ → Continuous (fun x ↦ W x τ) := fun τ hτ ↦
    cW.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦ hτ
  have hsech0 : ∀ x, 0 ≤ sechW x := fun x ↦ (sechW_pos x).le
  -- $G(\tau) = \int|w|\operatorname{sech}$
  set G := fun τ ↦ ∫ x, |W x τ| * sechW x with hGdef
  have bW : ∀ τ, 0 < τ → ∀ x, |W x τ| * sechW x ≤ (M1 + M2) * sechW x := fun τ hτ x ↦
    mul_le_mul_of_nonneg_right (hW x τ hτ) (hsech0 x)
  have iWθ : ∀ τ, 0 < τ → Integrable (fun x ↦ |W x τ| * sechW x) := fun τ hτ ↦
    (integrable_sechW.const_mul (M1 + M2)).mono'
      ((continuous_abs.comp (sx τ hτ)).mul continuous_sechW).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hsech0 x))]
        exact bW τ hτ x)
  have hG0 : ∀ τ, 0 ≤ G τ := fun τ ↦ integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (hsech0 x)
  set B := (M1 + M2) * ∫ x, sechW x
  have hGB : ∀ τ, 0 < τ → G τ ≤ B := fun τ hτ ↦ by
    simp only [G, B]
    rw [← integral_const_mul]
    exact integral_mono (iWθ τ hτ) (integrable_sechW.const_mul _) (bW τ hτ)
  have hGc : ContinuousOn G (Ioi 0) := by
    refine continuousOn_of_dominated (bound := fun x ↦ (M1 + M2) * sechW x)
      (fun τ hτ ↦ ((continuous_abs.comp (sx τ hτ)).mul continuous_sechW).aestronglyMeasurable)
      (fun τ hτ ↦ Eventually.of_forall fun x ↦ ?_) (integrable_sechW.const_mul _)
      (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hsech0 x))]
      exact bW τ hτ x
    · have hm : MapsTo (fun τ ↦ (x, τ)) (Ioi 0) upperHalf := fun τ hτ ↦ hτ
      exact (continuous_abs.comp_continuousOn
        (cW.comp (continuous_const.prodMk continuous_id).continuousOn hm)).mul continuousOn_const
  have hGi : ∀ a b, 0 ≤ a → IntegrableOn G (Ioc a b) := fun a b ha ↦
    IntegrableOn.of_bound measure_Ioc_lt_top
      ((hGc.mono fun τ (hτ : τ ∈ Ioc a b) ↦
          (show (0 : ℝ) < τ from ha.trans_lt hτ.1)).aestronglyMeasurable
        measurableSet_Ioc) B
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun τ hτ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hG0 τ)]; exact hGB τ (ha.trans_lt hτ.1)))
  -- 長方形の不等式
  obtain ⟨K, hK, hφ⟩ := phiR_facts
  have hMa : 0 ≤ Ma := (abs_nonneg _).trans (hA 0 1 one_pos)
  set C := (ε + Ma) * K
  have hC : 0 ≤ C := mul_nonneg (by linarith) hK
  set GR := fun R τ ↦ ∫ x in Ioc (-(3 * R)) (3 * R), |W x τ| * phiR R x
  have step : ∀ s t R, 0 < s → s ≤ t → 1 ≤ R → GR R t - GR R s ≤ C * ∫ τ in Ioc s t, G τ := by
    intro s t R hs hst hR
    obtain ⟨dφ, dφ1, cφ2, hφ0, hφθ, hφ1, hφ2, e1, e2, e3, e4⟩ := hφ R hR
    have h := rect_ineq_lim (L := 3 * R) hε hs hst (by linarith) cW cW1 cW2 cWt cA cA1 dWx dW1x
      dAx dWt pde hA dφ dφ1 cφ2 hφ0 e1 e2 e3 e4 continuous_sechW hφθ hK hφ1 hφ2
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC)
    refine integral_mono_of_nonneg (Eventually.of_forall fun τ ↦ integral_nonneg fun x ↦
      mul_nonneg (abs_nonneg _) (hsech0 x)) (hGi s t hs.le)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun τ hτ ↦ ?_))
    exact setIntegral_le_integral (iWθ τ (hs.trans hτ.1))
      (Eventually.of_forall fun x ↦ mul_nonneg (abs_nonneg _) (hsech0 x))
  -- 台を広げる極限
  obtain ⟨-, -, c0, -, -, -, n0, l1, z0, -⟩ := chi_facts
  have hlim : ∀ τ, 0 < τ → Tendsto (fun R ↦ GR R τ) atTop (𝓝 (G τ)) := by
    intro τ hτ
    have := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop)
      (F := fun R x ↦ (Ioc (-(3 * R)) (3 * R)).indicator (fun x ↦ |W x τ| * phiR R x) x)
      (f := fun x ↦ |W x τ| * sechW x) (fun x ↦ |W x τ| * sechW x)
      (Eventually.of_forall fun R ↦ (((continuous_abs.comp (sx τ hτ)).mul
        (continuous_sechW.mul (c0.comp (continuous_id.div_const R)))).aestronglyMeasurable.indicator
          measurableSet_Ioc))
      (Eventually.of_forall fun R ↦ Eventually.of_forall fun x ↦ ?_) (iWθ τ hτ)
      (Eventually.of_forall fun x ↦ ?_)
    · exact this.congr fun R ↦ integral_indicator measurableSet_Ioc
    · rw [Real.norm_eq_abs]
      by_cases hx : x ∈ Ioc (-(3 * R)) (3 * R)
      · rw [indicator_of_mem hx, abs_mul, abs_abs,
          abs_of_nonneg (show 0 ≤ phiR R x from mul_nonneg (hsech0 x) (n0 _))]
        exact mul_le_mul_of_nonneg_left
          (show phiR R x ≤ sechW x from mul_le_of_le_one_right (hsech0 x) (l1 _)) (abs_nonneg _)
      · rw [indicator_of_notMem hx, abs_zero]
        exact mul_nonneg (abs_nonneg _) (hsech0 x)
    · have hc : Tendsto (fun R ↦ chi (x / R)) atTop (𝓝 1) := by
        rw [← z0]
        exact (c0.tendsto 0).comp (tendsto_const_nhds.div_atTop tendsto_id)
      have := (hc.const_mul (sechW x)).const_mul |W x τ|
      rw [mul_one] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop (|x| + 1)] with R hR
      have hx : x ∈ Ioc (-(3 * R)) (3 * R) := ⟨by linarith [neg_abs_le x, abs_nonneg x],
        by linarith [le_abs_self x, abs_nonneg x]⟩
      rw [indicator_of_mem hx]
      rfl
  have step2 : ∀ s t, 0 < s → s ≤ t → G t - G s ≤ C * ∫ τ in Ioc s t, G τ := fun s t hs hst ↦
    le_of_tendsto ((hlim t (hs.trans_le hst)).sub (hlim s hs))
      (eventually_atTop.2 ⟨1, fun R hR ↦ step s t R hs hst hR⟩)
  -- $t \to +0$ で $G \to 0$（初期条件）
  have iv0 : ∀ a b, IntegrableOn v0 (Icc a b) := fun a b ↦
    IntegrableOn.of_bound measure_Icc_lt_top hmeas.aestronglyMeasurable.restrict M0
      (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hM0 x))
  have hG0lim : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have htail : Tendsto (fun A : ℝ ↦ ∫ x, (Icc (-A) A)ᶜ.indicator sechW x) atTop (𝓝 0) := by
      have := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop)
        (F := fun A x ↦ (Icc (-A) A)ᶜ.indicator sechW x) (f := fun _ ↦ 0) sechW
        (Eventually.of_forall fun A ↦ continuous_sechW.aestronglyMeasurable.indicator
          measurableSet_Icc.compl)
        (Eventually.of_forall fun A ↦ Eventually.of_forall fun x ↦ ?_) integrable_sechW
        (Eventually.of_forall fun x ↦ ?_)
      · simpa using this
      · rw [Real.norm_eq_abs]
        by_cases hx : x ∈ (Icc (-A) A)ᶜ
        · rw [indicator_of_mem hx, abs_of_pos (sechW_pos x)]
        · rw [indicator_of_notMem hx, abs_zero]; exact hsech0 x
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop |x|] with A hA
        rw [indicator_of_notMem]
        simp only [mem_compl_iff, not_not]
        exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    rw [Metric.tendsto_nhds]
    intro e he
    obtain ⟨A, hAt, hA0⟩ :
        ∃ A, (M1 + M2) * ∫ x, (Icc (-A) A)ᶜ.indicator sechW x < e / 2 ∧ 0 ≤ A := by
      have := htail.const_mul (M1 + M2)
      rw [mul_zero] at this
      obtain ⟨A, hA⟩ := eventually_atTop.mp
        ((this.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < e / 2))).and
          (eventually_ge_atTop 0))
      exact ⟨A, hA A le_rfl⟩
    have hsum := (hv1.init (-A) A).add (hv2.init (-A) A)
    rw [add_zero] at hsum
    filter_upwards [hsum.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < e / 2)),
      self_mem_nhdsWithin] with s hs (hs0 : 0 < s)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hG0 s)]
    have hint := iWθ s hs0
    have sv : ∀ {v : ℝ → ℝ → ℝ}, IsBurgersSolution ε v0 v → Continuous (fun x ↦ v x s) :=
      fun hv ↦ hv.smooth.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        fun _ ↦ hs0
    have int1 : IntegrableOn (fun x ↦ |v1 x s - v0 x|) (Icc (-A) A) :=
      ((sv hv1).integrableOn_Icc.sub (iv0 _ _)).abs
    have int2 : IntegrableOn (fun x ↦ |v2 x s - v0 x|) (Icc (-A) A) :=
      ((sv hv2).integrableOn_Icc.sub (iv0 _ _)).abs
    have b1 : ∫ x in Icc (-A) A, |W x s| * sechW x
        ≤ (∫ x in (-A)..A, |v1 x s - v0 x|) + ∫ x in (-A)..A, |v2 x s - v0 x| := by
      rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le
        (by linarith), ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
        ← integral_add int1 int2]
      refine setIntegral_mono_on hint.integrableOn (int1.add int2) measurableSet_Icc
        fun x _ ↦ ?_
      calc |W x s| * sechW x ≤ |W x s| := mul_le_of_le_one_right (abs_nonneg _) (sechW_le_one x)
        _ ≤ |v1 x s - v0 x| + |v2 x s - v0 x| := by
            simp only [W]
            rw [abs_sub_comm (v2 x s)]
            exact abs_sub_le _ _ _
    have b2 : ∫ x in (Icc (-A) A)ᶜ, |W x s| * sechW x
        ≤ (M1 + M2) * ∫ x, (Icc (-A) A)ᶜ.indicator sechW x := by
      rw [integral_indicator measurableSet_Icc.compl, ← integral_const_mul]
      exact setIntegral_mono_on hint.integrableOn (integrable_sechW.const_mul _).integrableOn
        measurableSet_Icc.compl fun x _ ↦ bW s hs0 x
    have hsplit := integral_add_compl (s := Icc (-A) A) measurableSet_Icc hint
    simp only [G]
    rw [← hsplit]
    linarith
  -- $G(t) \le C\int_0^t G$
  have hGI : ∀ t, 0 < t → G t ≤ C * ∫ τ in Ioc 0 t, G τ := by
    intro t ht
    have hmono : ∀ s, 0 < s → s ≤ t → G t ≤ G s + C * ∫ τ in Ioc 0 t, G τ := by
      intro s hs hst
      have h1 := step2 s t hs hst
      have h2 : ∫ τ in Ioc s t, G τ ≤ ∫ τ in Ioc 0 t, G τ :=
        setIntegral_mono_set (hGi 0 t le_rfl) (Eventually.of_forall hG0)
          (Eventually.of_forall (Ioc_subset_Ioc_left hs.le))
      nlinarith
    have hT := hG0lim.add_const (C * ∫ τ in Ioc 0 t, G τ)
    rw [zero_add] at hT
    refine ge_of_tendsto hT ?_
    filter_upwards [Ioc_mem_nhdsGT ht] with s hs using hmono s hs.1 hs.2
  -- Gronwall
  have hpow : ∀ n : ℕ, ∀ t, 0 < t → G t ≤ B * (C * t) ^ n / n.factorial := by
    intro n
    induction n with
    | zero => intro t ht; simpa using hGB t ht
    | succ n ih =>
      intro t ht
      refine (hGI t ht).trans ?_
      have hbc : Continuous (fun τ : ℝ ↦ B * (C * τ) ^ n / n.factorial) := by fun_prop
      have h1 : ∫ τ in Ioc 0 t, G τ ≤ ∫ τ in Ioc 0 t, B * (C * τ) ^ n / n.factorial :=
        integral_mono_of_nonneg (Eventually.of_forall hG0)
          (hbc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          ((ae_restrict_iff' measurableSet_Ioc).mpr
            (Eventually.of_forall fun τ hτ ↦ ih τ hτ.1))
      have h2 : ∫ τ in Ioc 0 t, B * (C * τ) ^ n / n.factorial
          = B * C ^ n / n.factorial * (t ^ (n + 1) / (n + 1)) := by
        rw [← intervalIntegral.integral_of_le ht.le]
        have e : (fun τ : ℝ ↦ B * (C * τ) ^ n / n.factorial)
            = fun τ ↦ B * C ^ n / n.factorial * τ ^ n := by funext τ; ring
        rw [e, intervalIntegral.integral_const_mul, integral_pow]
        simp
      calc C * ∫ τ in Ioc 0 t, G τ
          ≤ C * (B * C ^ n / n.factorial * (t ^ (n + 1) / (n + 1))) := by
            rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hC
        _ = B * (C * t) ^ (n + 1) / (n + 1).factorial := by
            rw [Nat.factorial_succ]; push_cast; field_simp; ring
  have hGz : ∀ t, 0 < t → G t = 0 := by
    intro t ht
    have hl := (FloorSemiring.tendsto_pow_div_factorial_atTop (C * t)).const_mul B
    rw [mul_zero] at hl
    exact le_antisymm (ge_of_tendsto' hl fun n ↦ (hpow n t ht).trans_eq (by ring))
      (hG0 t)
  -- 結論
  intro x t ht
  have hc : Continuous (fun x ↦ |W x t| * sechW x) :=
    (continuous_abs.comp (sx t ht)).mul continuous_sechW
  have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_nonneg (abs_nonneg _) (hsech0 x))
    (iWθ t ht)).mp (hGz t ht)
  have heq := (hc.ae_eq_iff_eq volume continuous_zero).mp hae
  have h0 := congrFun heq x
  simp only [Pi.zero_apply] at h0
  rcases mul_eq_zero.mp h0 with h | h
  · have := abs_eq_zero.mp h
    simp only [W] at this
    linarith
  · exact absurd h (sechW_pos x).ne'

end Nishihara
