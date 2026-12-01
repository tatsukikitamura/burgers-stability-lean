module

public import Nishihara.Normalized

/-!
# 正規化した Hopf–Cole 解の減衰評価

正規化 $\varepsilon = 1$, $x_0 = 0$ の下で、主恒等式
$\tilde v - V = -2\psi/\phi$（`burgersSol_one_sub`）、下界 $\phi \ge e^{-W/2}$ と
系 `cor:cor5`（`cor_cor5'`）・命題 `prop:expdecay2` から (5.1), (5.2) の正規化版を導く。
(5.1) では $\beta = \frac13$ とし、$\int_{-\infty}^{\eta}(v_0 - V)$ と
$\int_{-\infty}^{\eta}(v_0 - v_-)$, $\int_{\eta}^{\infty}(v_0 - v_+)$ の差（進行波の裾
$\int_{-\infty}^{\eta}(v_- - V) \le 2e^{2d\eta}$, $\int_{\eta}^{\infty}(V - v_+) \le 2e^{-2d\eta}$）
を指数項に繰り込む。
-/

@[expose] public section

open Set Filter Topology Function Real MeasureTheory

namespace Nishihara

theorem one_add_tanh_le (z : ℝ) : 0 ≤ 1 + tanh z ∧ 1 + tanh z ≤ 2 * exp (2 * z) := by
  have hc := cosh_pos z
  have e : 1 + tanh z = exp z / cosh z := by
    rw [tanh_eq_sinh_div_cosh, ← cosh_add_sinh]; field_simp
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hc, cosh_eq]
  have h1 : exp (2 * z) * exp (-z) = exp z := by rw [← exp_add]; ring_nf
  nlinarith [exp_pos (2 * z), exp_pos z]

theorem one_sub_tanh_le (z : ℝ) : 0 ≤ 1 - tanh z ∧ 1 - tanh z ≤ 2 * exp (-(2 * z)) := by
  have h := one_add_tanh_le (-z)
  rw [tanh_neg, ← sub_eq_add_neg, mul_neg] at h
  exact h

section
variable {vp vm : ℝ}

/-- 左の裾 $0 \le \int_{-\infty}^{\eta}(v_- - V) \le 2e^{2d\eta}$。 -/
theorem tail_left (hv : vp < vm) (η : ℝ) :
    IntegrableOn (fun ζ ↦ vm - travelingWave vp vm 1 0 ζ) (Iic η) ∧
    0 ≤ ∫ ζ in Iic η, (vm - travelingWave vp vm 1 0 ζ) ∧
    ∫ ζ in Iic η, (vm - travelingWave vp vm 1 0 ζ) ≤ 2 * exp (2 * d vp vm * η) := by
  set D := d vp vm
  have hD : 0 < D := by simp only [D, d]; linarith
  have e : ∀ ζ, vm - travelingWave vp vm 1 0 ζ = 2 * D * (1 + tanh (D * ζ)) := fun ζ ↦ by
    simp only [travelingWave, D, d, mul_one, sub_zero]; ring
  have hb : ∀ ζ, 0 ≤ vm - travelingWave vp vm 1 0 ζ ∧
      vm - travelingWave vp vm 1 0 ζ ≤ 4 * D * exp (2 * D * ζ) := fun ζ ↦ by
    rw [e]
    obtain ⟨h1, h2⟩ := one_add_tanh_le (D * ζ)
    rw [← mul_assoc] at h2
    constructor <;> nlinarith
  have hcont : Continuous (fun ζ ↦ vm - travelingWave vp vm 1 0 ζ) := by
    simp_rw [e]
    exact continuous_const.mul (continuous_const.add
      (contDiff_tanh.continuous.comp (continuous_const.mul continuous_id)))
  have hI : IntegrableOn (fun ζ ↦ 4 * D * exp (2 * D * ζ)) (Iic η) :=
    (integrableOn_exp_mul_Iic (by positivity) η).const_mul _
  have hf : IntegrableOn (fun ζ ↦ vm - travelingWave vp vm 1 0 ζ) (Iic η) :=
    hI.mono' hcont.aestronglyMeasurable.restrict (Eventually.of_forall fun ζ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb ζ).1]; exact (hb ζ).2)
  refine ⟨hf, setIntegral_nonneg measurableSet_Iic fun ζ _ ↦ (hb ζ).1, ?_⟩
  calc _ ≤ ∫ ζ in Iic η, 4 * D * exp (2 * D * ζ) :=
        setIntegral_mono hf hI fun ζ ↦ (hb ζ).2
    _ = 2 * exp (2 * D * η) := by
        rw [integral_const_mul, integral_exp_mul_Iic (by positivity)]
        field_simp
        ring

/-- 右の裾 $0 \le \int_{\eta}^{\infty}(V - v_+) \le 2e^{-2d\eta}$。 -/
theorem tail_right (hv : vp < vm) (η : ℝ) :
    IntegrableOn (fun ζ ↦ travelingWave vp vm 1 0 ζ - vp) (Ioi η) ∧
    0 ≤ ∫ ζ in Ioi η, (travelingWave vp vm 1 0 ζ - vp) ∧
    ∫ ζ in Ioi η, (travelingWave vp vm 1 0 ζ - vp) ≤ 2 * exp (-(2 * d vp vm * η)) := by
  set D := d vp vm
  have hD : 0 < D := by simp only [D, d]; linarith
  have e : ∀ ζ, travelingWave vp vm 1 0 ζ - vp = 2 * D * (1 - tanh (D * ζ)) := fun ζ ↦ by
    simp only [travelingWave, D, d, mul_one, sub_zero]; ring
  have hb : ∀ ζ, 0 ≤ travelingWave vp vm 1 0 ζ - vp ∧
      travelingWave vp vm 1 0 ζ - vp ≤ 4 * D * exp (-(2 * D) * ζ) := fun ζ ↦ by
    rw [e]
    obtain ⟨h1, h2⟩ := one_sub_tanh_le (D * ζ)
    rw [show -(2 * (D * ζ)) = -(2 * D) * ζ by ring] at h2
    constructor <;> nlinarith
  have hcont : Continuous (fun ζ ↦ travelingWave vp vm 1 0 ζ - vp) := by
    simp_rw [e]
    exact continuous_const.mul (continuous_const.sub
      (contDiff_tanh.continuous.comp (continuous_const.mul continuous_id)))
  have hI : IntegrableOn (fun ζ ↦ 4 * D * exp (-(2 * D) * ζ)) (Ioi η) :=
    (integrableOn_exp_mul_Ioi (by linarith) η).const_mul _
  have hf : IntegrableOn (fun ζ ↦ travelingWave vp vm 1 0 ζ - vp) (Ioi η) :=
    hI.mono' hcont.aestronglyMeasurable.restrict (Eventually.of_forall fun ζ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb ζ).1]; exact (hb ζ).2)
  refine ⟨hf, setIntegral_nonneg measurableSet_Ioi fun ζ _ ↦ (hb ζ).1, ?_⟩
  calc _ ≤ ∫ ζ in Ioi η, 4 * D * exp (-(2 * D) * ζ) :=
        setIntegral_mono hf hI fun ζ ↦ (hb ζ).2
    _ = 2 * exp (-(2 * D * η)) := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
        field_simp
        ring_nf

theorem abs_setIntegral_le_L1 {u0 : ℝ → ℝ} (hint : Integrable u0) (A : Set ℝ) :
    |∫ ζ in A, u0 ζ| ≤ ∫ ζ, |u0 ζ| := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral hint.norm (Eventually.of_forall fun ζ ↦ norm_nonneg _))

theorem abs_initPhi_sub_one_le {u0 : ℝ → ℝ} (hint : Integrable u0) (η : ℝ) :
    |initPhi u0 η - 1| ≤ exp ((∫ ζ, |u0 ζ|) / 2) / 2 * |∫ ζ in Iic η, u0 ζ| := by
  have hwb := abs_primitive_le hint η
  refine (abs_exp_sub_one_le_mul _).trans ?_
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  have : exp (1 / 2 * |∫ ζ in Iic η, u0 ζ|) ≤ exp ((∫ ζ, |u0 ζ|) / 2) :=
    exp_le_exp.mpr (by linarith)
  nlinarith [abs_nonneg (∫ ζ in Iic η, u0 ζ)]

variable {M : ℝ} {w0 : ℝ → ℝ}

/-- $|V| \le |v_+| + |v_-|$。 -/
theorem abs_travelingWave_le (hv : vp < vm) (ε x0 z : ℝ) :
    |travelingWave vp vm ε x0 z| ≤ |vp| + |vm| := by
  unfold travelingWave
  have h1 := tanh_lt_one ((vm - vp) / (4 * ε) * (z - x0))
  have h2 := neg_one_lt_tanh ((vm - vp) / (4 * ε) * (z - x0))
  have h3 := sub_pos.mpr hv
  rw [abs_le]
  constructor <;> nlinarith [le_abs_self vp, neg_abs_le vp, le_abs_self vm, neg_abs_le vm]

/-- $y \le 0$ で $\left|\int_{-\infty}^{y}(\tilde v_0 - v_-)\right| \le W + 2$。 -/
theorem abs_integral_Iic_sub_vm_le (hv : vp < vm)
    (hint : Integrable (fun η ↦ w0 η - travelingWave vp vm 1 0 η)) {y : ℝ} (hy : y ≤ 0) :
    |∫ η in Iic y, (w0 η - vm)| ≤ (∫ ζ, |w0 ζ - travelingWave vp vm 1 0 ζ|) + 2 := by
  obtain ⟨h1, h2, h3⟩ := tail_left hv y
  have hD : 0 < d vp vm := by simp only [d]; linarith
  have hi : IntegrableOn (fun ζ ↦ w0 ζ - vm) (Iic y) :=
    (hint.integrableOn.sub h1).congr_fun (fun ζ _ ↦ by simp only [Pi.sub_apply]; ring)
      measurableSet_Iic
  have e : ∫ η in Iic y, (w0 η - vm)
      = (∫ ζ in Iic y, (w0 ζ - travelingWave vp vm 1 0 ζ))
        - ∫ ζ in Iic y, (vm - travelingWave vp vm 1 0 ζ) := by
    rw [← integral_sub hint.integrableOn h1]; congr 1; funext ζ; ring
  have := abs_setIntegral_le_L1 hint (Iic y)
  have : exp (2 * d vp vm * y) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg h2]
  linarith

/-- $y \ge 0$ で $\left|\int_{y}^{\infty}(\tilde v_0 - v_+)\right| \le W + 2$。 -/
theorem abs_integral_Ioi_sub_vp_le (hv : vp < vm)
    (hint : Integrable (fun η ↦ w0 η - travelingWave vp vm 1 0 η)) {y : ℝ} (hy : 0 ≤ y) :
    |∫ η in Ioi y, (w0 η - vp)| ≤ (∫ ζ, |w0 ζ - travelingWave vp vm 1 0 ζ|) + 2 := by
  obtain ⟨h1, h2, h3⟩ := tail_right hv y
  have hD : 0 < d vp vm := by simp only [d]; linarith
  have e : ∫ η in Ioi y, (w0 η - vp)
      = (∫ ζ in Ioi y, (w0 ζ - travelingWave vp vm 1 0 ζ))
        + ∫ ζ in Ioi y, (travelingWave vp vm 1 0 ζ - vp) := by
    rw [← integral_add hint.integrableOn h1]; congr 1; funext ζ; ring
  have := abs_setIntegral_le_L1 hint (Ioi y)
  have : exp (-(2 * d vp vm * y)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg h2]
  linarith

/-- $|\tilde v - V| \le 2e^{W/2}|\psi|$。 -/
theorem abs_burgersSol_one_sub_le (hv : vp < vm) (hmeas : Measurable w0) (hM : ∀ x, |w0 x| ≤ M)
    (hint : Integrable (fun η ↦ w0 η - travelingWave vp vm 1 0 η)) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    |burgersSol 1 w0 x t - travelingWave vp vm 1 0 (x - (vp + vm) / 2 * t)|
      ≤ 2 * exp ((∫ ζ, |w0 ζ - travelingWave vp vm 1 0 ζ|) / 2)
        * |solII vp vm (initPsi (fun η ↦ w0 η - travelingWave vp vm 1 0 η))
            (x - (vp + vm) / 2 * t) t| := by
  rw [burgersSol_one_sub hv hmeas hM hint x ht]
  have hS := solI_initPhi_ge hv hint (x - (vp + vm) / 2 * t) ht
  set S := solI vp vm (initPhi (fun η ↦ w0 η - travelingWave vp vm 1 0 η)) (x - (vp + vm) / 2 * t) t
  set P := solII vp vm (initPsi (fun η ↦ w0 η - travelingWave vp vm 1 0 η))
    (x - (vp + vm) / 2 * t) t
  set W := ∫ ζ, |w0 ζ - travelingWave vp vm 1 0 ζ|
  have hSp : 0 < S := (exp_pos _).trans_le hS
  rw [abs_div, abs_mul, abs_of_pos hSp, div_le_iff₀ hSp]
  have h1 : 1 ≤ exp (W / 2) * S := by
    have := mul_le_mul_of_nonneg_left hS (exp_pos (W / 2)).le
    rwa [← exp_add, show W / 2 + -W / 2 = 0 by ring, exp_zero] at this
  have := abs_nonneg P
  norm_num
  nlinarith

/-- (5.1) の正規化版。 -/
theorem est_norm (hv : vp < vm) (hmeas : Measurable w0) (hM : ∀ x, |w0 x| ≤ M)
    (hint : Integrable (fun η ↦ w0 η - travelingWave vp vm 1 0 η))
    (h23 : ∫ η, (w0 η - travelingWave vp vm 1 0 η) = 0) :
    ∃ C, 0 ≤ C ∧ ∀ x t, 1 ≤ t →
      |burgersSol 1 w0 x t - travelingWave vp vm 1 0 (x - (vp + vm) / 2 * t)|
        ≤ C * exp (-((vm - vp) ^ 2 / 24) * t)
          + C * sSup ((fun y ↦ |∫ η in Iic y, (w0 η - vm)|) '' {y | y < -((vm - vp) / 12 * t)})
          + C * sSup ((fun y ↦ |∫ η in Ioi y, (w0 η - vp)|) '' {y | (vm - vp) / 12 * t < y}) := by
  set u0 := fun η ↦ w0 η - travelingWave vp vm 1 0 η
  set V1 := travelingWave vp vm 1 0
  obtain ⟨C0, hC0⟩ := cor_cor5' hv (β := 1 / 3) (by norm_num) (by norm_num) hint h23
  set C1 := max C0 0
  have hC1 : 0 ≤ C1 := le_max_right _ _
  set W := ∫ ζ, |u0 ζ|
  have hW : 0 ≤ W := integral_nonneg fun _ ↦ abs_nonneg _
  set K := 2 * exp (W / 2)
  have hK : 0 ≤ K := by positivity
  set D := d vp vm
  have hD : 0 < D := by simp only [D, d]; linarith
  refine ⟨K * C1 * 3, by positivity, fun x t ht ↦ ?_⟩
  set c := (vm - vp) / 12 * t
  have hc : 0 ≤ c := by simp only [c]; have := sub_pos.mpr hv; positivity
  set r := (vm - vp) ^ 2 / 24
  set Er := exp (-r * t)
  have hEr : 0 ≤ Er := (exp_pos _).le
  have h2D : 2 * D * c = r * t := by simp only [D, d, c, r]; ring
  set SL := sSup ((fun y ↦ |∫ η in Iic y, (w0 η - vm)|) '' {y | y < -c})
  set SR := sSup ((fun y ↦ |∫ η in Ioi y, (w0 η - vp)|) '' {y | c < y})
  have hSL0 : 0 ≤ SL := Real.sSup_nonneg (by rintro _ ⟨y, -, rfl⟩; exact abs_nonneg _)
  have hSR0 : 0 ≤ SR := Real.sSup_nonneg (by rintro _ ⟨y, -, rfl⟩; exact abs_nonneg _)
  -- 左右の可積分性と分解
  have hIL : ∀ η, IntegrableOn (fun ζ ↦ w0 ζ - vm) (Iic η) ∧
      ∫ ζ in Iic η, u0 ζ = (∫ ζ in Iic η, (w0 ζ - vm)) + ∫ ζ in Iic η, (vm - V1 ζ) := fun η ↦ by
    have h1 := (tail_left hv η).1
    have hi : IntegrableOn (fun ζ ↦ w0 ζ - vm) (Iic η) :=
      (hint.integrableOn.sub h1).congr_fun (fun ζ _ ↦ by simp only [u0, Pi.sub_apply]; ring)
        measurableSet_Iic
    refine ⟨hi, ?_⟩
    rw [← integral_add hi h1]
    congr 1; funext ζ; simp only [u0]; ring
  have hIR : ∀ η, IntegrableOn (fun ζ ↦ w0 ζ - vp) (Ioi η) ∧
      ∫ ζ in Ioi η, u0 ζ = (∫ ζ in Ioi η, (w0 ζ - vp)) - ∫ ζ in Ioi η, (V1 ζ - vp) := fun η ↦ by
    have h1 := (tail_right hv η).1
    have hi : IntegrableOn (fun ζ ↦ w0 ζ - vp) (Ioi η) :=
      (hint.integrableOn.add h1).congr_fun (fun ζ _ ↦ by simp only [u0, Pi.add_apply]; ring)
        measurableSet_Ioi
    refine ⟨hi, ?_⟩
    rw [← integral_sub hi h1]
    congr 1; funext ζ; simp only [u0]; ring
  have hIicIoi : ∀ η, ∫ ζ in Iic η, u0 ζ = -∫ ζ in Ioi η, u0 ζ := fun η ↦ by
    have := intervalIntegral.integral_Iic_add_Ioi (b := η) hint.integrableOn hint.integrableOn
    rw [h23] at this
    linarith
  have hBL : BddAbove ((fun y ↦ |∫ η in Iic y, (w0 η - vm)|) '' {y | y < -c}) := by
    refine ⟨W + 2, ?_⟩
    rintro _ ⟨y, (hy : y < -c), rfl⟩
    have e := (hIL y).2
    have h1 := abs_setIntegral_le_L1 hint (Iic y)
    obtain ⟨-, h2, h3⟩ := tail_left hv y
    have : exp (2 * D * y) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    dsimp only
    rw [show ∫ η in Iic y, (w0 η - vm) = (∫ ζ in Iic y, u0 ζ) - ∫ ζ in Iic y, (vm - V1 ζ) by
      linarith]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg h2]
    linarith
  have hBR : BddAbove ((fun y ↦ |∫ η in Ioi y, (w0 η - vp)|) '' {y | c < y}) := by
    refine ⟨W + 2, ?_⟩
    rintro _ ⟨y, (hy : c < y), rfl⟩
    have e := (hIR y).2
    have h1 := abs_setIntegral_le_L1 hint (Ioi y)
    obtain ⟨-, h2, h3⟩ := tail_right hv y
    have : exp (-(2 * D * y)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    dsimp only
    rw [show ∫ η in Ioi y, (w0 η - vp) = (∫ ζ in Ioi y, u0 ζ) + ∫ ζ in Ioi y, (V1 ζ - vp) by
      linarith]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg h2]
    linarith
  have hSup : sSup ((fun η ↦ |∫ ζ in Iic η, u0 ζ|) '' {η | (vm - vp) / 4 * (1 / 3) * t < |η|})
      ≤ SL + SR + 2 * Er := by
    have ec : (vm - vp) / 4 * (1 / 3) * t = c := by simp only [c]; ring
    rw [ec]
    refine csSup_le ⟨_, ⟨c + 1, show c < |c + 1| by rw [abs_of_pos (by linarith)]; linarith, rfl⟩⟩
      ?_
    rintro _ ⟨η, (hη : c < |η|), rfl⟩
    rcases lt_or_ge η 0 with hneg | hnn
    · rw [abs_of_neg hneg] at hη
      have hη' : η < -c := by linarith
      obtain ⟨-, h2, h3⟩ := tail_left hv η
      have hE : exp (2 * D * η) ≤ Er := exp_le_exp.mpr (by nlinarith)
      have hle : |∫ η in Iic η, (w0 η - vm)| ≤ SL := le_csSup hBL ⟨η, hη', rfl⟩
      dsimp only
      rw [(hIL η).2]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg h2]
      linarith
    · rw [abs_of_nonneg hnn] at hη
      obtain ⟨-, h2, h3⟩ := tail_right hv η
      have hE : exp (-(2 * D * η)) ≤ Er := exp_le_exp.mpr (by nlinarith)
      have hle : |∫ η in Ioi η, (w0 η - vp)| ≤ SR := le_csSup hBR ⟨η, hη, rfl⟩
      dsimp only
      rw [hIicIoi, abs_neg, (hIR η).2]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg h2]
      linarith
  have hmain := abs_burgersSol_one_sub_le hv hmeas hM hint x (by linarith : (0:ℝ) < t)
  have h5 := hC0 (x - (vp + vm) / 2 * t) t ht
  have ee : exp (-((vm - vp) ^ 2 / 16) * (1 - 1 / 3) * t) = Er := by
    simp only [Er, r]; congr 1; ring
  rw [ee] at h5
  set Sp := sSup ((fun η ↦ |∫ ζ in Iic η, u0 ζ|) '' {η | (vm - vp) / 4 * (1 / 3) * t < |η|})
  have hSp0 : 0 ≤ Sp := Real.sSup_nonneg (by rintro _ ⟨y, -, rfl⟩; exact abs_nonneg _)
  have h6 : C0 * Er ≤ C1 * Er := mul_le_mul_of_nonneg_right (le_max_left _ _) hEr
  have h7 : C0 * Sp ≤ C1 * (SL + SR + 2 * Er) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hSp0).trans
      (mul_le_mul_of_nonneg_left hSup hC1)
  have h8 := mul_le_mul_of_nonneg_left (h5.trans (add_le_add h6 h7)) hK
  refine hmain.trans (h8.trans ?_)
  nlinarith [mul_nonneg (mul_nonneg hK hC1) hSL0, mul_nonneg (mul_nonneg hK hC1) hSR0,
    mul_nonneg (mul_nonneg hK hC1) hEr]

/-- (5.2) の正規化版。 -/
theorem est_norm_compact (hv : vp < vm) (hmeas : Measurable w0) (hM : ∀ x, |w0 x| ≤ M)
    (hint : Integrable (fun η ↦ w0 η - travelingWave vp vm 1 0 η))
    (h23 : ∫ η, (w0 η - travelingWave vp vm 1 0 η) = 0) {K : ℝ} (hK : 0 ≤ K)
    (hR : ∀ η, K < η → w0 η = vp) (hL : ∀ η, η < -K → w0 η = vm) :
    ∃ C, ∀ x t, 1 ≤ t →
      |burgersSol 1 w0 x t - travelingWave vp vm 1 0 (x - (vp + vm) / 2 * t)|
        ≤ C * exp (-((vm - vp) ^ 2 / 16) * t) := by
  set u0 := fun η ↦ w0 η - travelingWave vp vm 1 0 η
  set V1 := travelingWave vp vm 1 0
  set W := ∫ ζ, |u0 ζ|
  have hW : 0 ≤ W := integral_nonneg fun _ ↦ abs_nonneg _
  set D := d vp vm
  have hD : 0 < D := by simp only [D, d]; linarith
  set C2 := 2 + W * exp (D * K)
  have hw : ∀ η, |∫ ζ in Iic η, u0 ζ| ≤ C2 * exp (-D * |η|) := by
    intro η
    have hE1 : exp (-(2 * D * |η|)) ≤ exp (-D * |η|) :=
      exp_le_exp.mpr (by nlinarith [abs_nonneg η])
    have hWE : 0 ≤ W * exp (D * K) * exp (-D * |η|) := by positivity
    rcases lt_or_ge η (-K) with hη | hη
    · have e : ∫ ζ in Iic η, u0 ζ = ∫ ζ in Iic η, (vm - V1 ζ) :=
        setIntegral_congr_fun measurableSet_Iic fun ζ hζ ↦ by
          simp only [u0, V1, hL ζ (lt_of_le_of_lt hζ hη)]
      obtain ⟨-, h2, h3⟩ := tail_left hv η
      have hη0 : |η| = -η := abs_of_neg (by linarith)
      rw [e, abs_of_nonneg h2]
      rw [hη0] at hE1 hWE ⊢
      rw [show 2 * D * η = -(2 * D * -η) by ring] at h3
      nlinarith
    rcases lt_or_ge K η with hη' | hη'
    · have e : ∫ ζ in Iic η, u0 ζ = ∫ ζ in Ioi η, (V1 ζ - vp) := by
        have := intervalIntegral.integral_Iic_add_Ioi (b := η) hint.integrableOn hint.integrableOn
        rw [h23] at this
        have e2 : ∫ ζ in Ioi η, u0 ζ = ∫ ζ in Ioi η, -(V1 ζ - vp) :=
          setIntegral_congr_fun measurableSet_Ioi fun ζ hζ ↦ by
            simp only [u0, V1, hR ζ (lt_trans hη' hζ)]; ring
        rw [integral_neg] at e2
        linarith
      obtain ⟨-, h2, h3⟩ := tail_right hv η
      have hη0 : |η| = η := abs_of_pos (by linarith)
      rw [e, abs_of_nonneg h2]
      rw [hη0] at hE1 hWE ⊢
      nlinarith
    · have h1 := abs_primitive_le hint η
      have habs : |η| ≤ K := abs_le.mpr ⟨hη, hη'⟩
      have : 1 ≤ exp (D * K) * exp (-D * |η|) := by
        rw [← exp_add]; exact one_le_exp (by nlinarith)
      nlinarith [exp_pos (-D * |η|)]
  set ψ0 := initPsi u0
  have hI0 : ∫ ζ, ψ0 ζ = 0 := integral_initPsi hint h23
  have hPsi : Psi vp vm ψ0 = fun _ ↦ 0 := funext fun ξ ↦ by simp only [Psi, hI0, mul_zero]
  set C3 := exp (W / 2) / 2 * C2
  have hC : ∀ η, |∫ ζ in Iic η, (ψ0 ζ - Psi vp vm ψ0 ζ)| ≤ C3 * exp (-(d vp vm) * |η|) := by
    intro η
    simp only [hPsi, sub_zero]
    rw [integral_initPsi_Iic hint]
    refine (abs_initPhi_sub_one_le hint η).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw η) (by positivity)
  refine ⟨2 * exp (W / 2) * (C3 * (D + 1)), fun x t ht ↦ ?_⟩
  have h := (prop_expdecay2 hv (integrable_initPsi hint) hC).1 (x - (vp + vm) / 2 * t) t ht
  rw [hPsi, sub_zero] at h
  have hmain := abs_burgersSol_one_sub_le hv hmeas hM hint x (by linarith : (0:ℝ) < t)
  have ee : -(d vp vm ^ 2) * t = -((vm - vp) ^ 2 / 16) * t := by simp only [d]; ring
  rw [ee] at h
  refine hmain.trans ?_
  rw [mul_assoc (2 * exp (W / 2))]
  exact mul_le_mul_of_nonneg_left (h.1.trans h.2) (by positivity)

end

end Nishihara
