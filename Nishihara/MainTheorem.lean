module

public import Nishihara.Estimate
public import Nishihara.BurgersUnique

/-!
# 第 6 章 主結果（Nishihara 1985, Theorem 1）

卒論 §5 の定理 `thm:main`。

(1.1), (1.2) の「解」は次の意味の古典解とする:
$\mathbb{R} \times (0, \infty)$ 上 $C^\infty$ 級で (1.1) を満たし、有界で、
$t \to +0$ で $v_0$ に局所 $L^1$ の意味で近づく（`IsBurgersSolution`）。

証明の流れ:
* 存在: Hopf–Cole 解 `burgersSol`（`burgersSol_isSolution`）。
* 一意性: 重み付き $L^1$ 縮小（`burgers_unique`）。解は $t > 0$ で一致する。
* 評価: 正規化 $\frac{x - x_0}{\varepsilon} \rightsquigarrow x$,
  $\frac{t}{\varepsilon} \rightsquigarrow t$
  （`burgersSol_scale`）の下で、$\tilde v - V = -2\psi/\phi$（`burgersSol_one_sub`）と
  系 `cor:cor5`（$\beta = \frac13$）・命題 `prop:expdecay2` から（`est_norm`, `est_norm_compact`）。

卒論の主張との違い:
* 一意性は「$t > 0$ で一致する」の意味（$t = 0$ での値は解の定義に入らない）。
* (5.1) の右辺第 2・第 3 項にも定数 $C$ を掛ける（正規化で $1/\varepsilon$ 倍、
  $\psi$ から $u = -2\psi/\phi$ への換算で $2/\phi$ 倍がかかるため）。
-/

@[expose] public section

open Set Filter Topology Function Real MeasureTheory
open scoped ContDiff

namespace Nishihara

theorem setIntegral_comp_affine_Iic {ε : ℝ} (hε : 0 < ε) (f : ℝ → ℝ) (a y : ℝ) :
    ∫ η in Iic y, f (a + ε * η) = ε⁻¹ * ∫ z in Iic (a + ε * y), f z := by
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
    ← integral_comp_affine hε _ a]
  congr 1
  funext η
  have h' : a + ε * η ≤ a + ε * y ↔ η ≤ y :=
    ⟨fun h ↦ le_of_mul_le_mul_left (by linarith) hε, fun h ↦ by nlinarith⟩
  by_cases h : η ≤ y <;> simp [h, h']

theorem setIntegral_comp_affine_Ioi {ε : ℝ} (hε : 0 < ε) (f : ℝ → ℝ) (a y : ℝ) :
    ∫ η in Ioi y, f (a + ε * η) = ε⁻¹ * ∫ z in Ioi (a + ε * y), f z := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_comp_affine hε _ a]
  congr 1
  funext η
  have h' : a + ε * y < a + ε * η ↔ y < η :=
    ⟨fun h ↦ lt_of_mul_lt_mul_left (by linarith) hε.le, fun h ↦ by nlinarith⟩
  by_cases h : y < η <;> simp [h, h']

/-- 定理 `thm:main`（漸近安定性と減衰評価）.
$v_0$ が (1.3) を満たし、$V(x - st)$ が (3.5) と (4.3) で定まる進行波解であるとする
（(4.3) のための可積分性を仮定する; 注意 `rem:integ`）。このとき (1.1), (1.2) の解 $v$ が
存在して $t > 0$ で一意であり、(5.1) が成り立つ。さらに初期擾乱が両端でコンパクトに台を
もつならば (5.2)。 -/
theorem thm_main {vp vm ε x0 : ℝ} {v0 : ℝ → ℝ} (hε : 0 < ε) (hv : vp < vm)
    (hmeas : Measurable v0) (hbdd : ∃ M, ∀ x, |v0 x| ≤ M)
    (_htop : Tendsto v0 atTop (𝓝 vp)) (_hbot : Tendsto v0 atBot (𝓝 vm))
    (hint : Integrable fun x ↦ v0 x - travelingWave vp vm ε x0 x)
    (h111 : ∫ x, (v0 x - travelingWave vp vm ε x0 x) = 0) :
    (∃ v, IsBurgersSolution ε v0 v ∧
      ∀ w, IsBurgersSolution ε v0 w → ∀ x t, 0 < t → w x t = v x t) ∧
    (∀ v, IsBurgersSolution ε v0 v → ∃ C, ∀ x t, 0 < t →
      |v x t - travelingWave vp vm ε x0 (x - (vp + vm) / 2 * t)|
        ≤ C * exp (-((vm - vp) ^ 2 / (24 * ε)) * t)
          + C * sSup ((fun y ↦ |∫ η in Iic y, (v0 η - vm)|)
              '' {y | y - x0 < -((vm - vp) / 12 * t)})
          + C * sSup ((fun y ↦ |∫ η in Ioi y, (v0 η - vp)|)
              '' {y | (vm - vp) / 12 * t < y - x0})) ∧
    ((∃ Kp Km, 0 < Kp ∧ 0 < Km ∧ (∀ x, Kp < x → v0 x = vp) ∧ (∀ x, x < -Km → v0 x = vm)) →
      ∀ v, IsBurgersSolution ε v0 v → ∃ C T, ∀ x t, T ≤ t →
        |v x t - travelingWave vp vm ε x0 (x - (vp + vm) / 2 * t)|
          ≤ C * exp (-((vm - vp) ^ 2 / (16 * ε)) * t)) := by
  obtain ⟨M, hM⟩ := hbdd
  have hsol := burgersSol_isSolution hε hmeas hM
  have huniq : ∀ w, IsBurgersSolution ε v0 w → ∀ x t, 0 < t → w x t = burgersSol ε v0 x t :=
    fun w hw ↦ burgers_unique hε hmeas ⟨M, hM⟩ hw hsol
  -- 正規化
  set w0 := fun η ↦ v0 (x0 + ε * η)
  set V1 := travelingWave vp vm 1 0
  set s := (vp + vm) / 2
  have hmeas' : Measurable w0 := measurable_scale hmeas x0
  have hM' : ∀ x, |w0 x| ≤ M := fun x ↦ hM _
  have hV1 : ∀ η, travelingWave vp vm ε x0 (x0 + ε * η) = V1 η := fun η ↦ by
    simp only [V1, travelingWave]
    rw [show (vm - vp) / (4 * ε) * (x0 + ε * η - x0) = (vm - vp) / (4 * 1) * (η - 0) by
      field_simp; ring]
  have hint' : Integrable (fun η ↦ w0 η - V1 η) := by
    have := (hint.comp_add_left x0).comp_mul_left' hε.ne'
    refine this.congr (Eventually.of_forall fun η ↦ ?_)
    simp only [w0, hV1]
  have h23' : ∫ η, (w0 η - V1 η) = 0 := by
    have e : (fun η ↦ w0 η - V1 η)
        = fun η ↦ (fun x ↦ v0 x - travelingWave vp vm ε x0 x) (x0 + ε * η) :=
      funext fun η ↦ by simp only [w0, hV1]
    rw [e]
    exact (integral_comp_affine hε (fun x ↦ v0 x - travelingWave vp vm ε x0 x) x0).trans
      (by rw [h111, mul_zero])
  have hrel : ∀ x t, 0 < t →
      burgersSol ε v0 x t - travelingWave vp vm ε x0 (x - s * t)
        = burgersSol 1 w0 ((x - x0) / ε) (t / ε) - V1 ((x - x0) / ε - s * (t / ε)) := by
    intro x t ht
    have := burgersSol_scale hε hmeas hM x0 ((x - x0) / ε) (t := t / ε) (by positivity)
    rw [show x0 + ε * ((x - x0) / ε) = x by field_simp; ring,
      show ε * (t / ε) = t by field_simp] at this
    have hVeq : travelingWave vp vm ε x0 (x - s * t) = V1 ((x - x0) / ε - s * (t / ε)) := by
      simp only [V1, travelingWave]
      rw [show (vm - vp) / (4 * ε) * (x - s * t - x0)
          = (vm - vp) / (4 * 1) * ((x - x0) / ε - s * (t / ε) - 0) by field_simp; ring]
    rw [this, hVeq]
  refine ⟨⟨burgersSol ε v0, hsol, huniq⟩, fun v hv' ↦ ?_, ?_⟩
  · -- (5.1)
    obtain ⟨Cn, hCn0, hCn⟩ := est_norm hv hmeas' hM' hint' h23'
    have hM0 : 0 ≤ M := M_nonneg hM
    set B := M + (|vp| + |vm|)
    have hB : 0 ≤ B := by positivity
    set r := (vm - vp) ^ 2 / 24
    set Cf := Cn * (1 + ε⁻¹) + B * exp r
    have hεi : 0 < ε⁻¹ := inv_pos.mpr hε
    have hCf : 0 ≤ Cf := by positivity
    refine ⟨Cf, fun x t ht ↦ ?_⟩
    rw [huniq v hv' x t ht, hrel x t ht]
    set SLo := sSup ((fun y ↦ |∫ η in Iic y, (v0 η - vm)|)
      '' {y | y - x0 < -((vm - vp) / 12 * t)})
    set SRo := sSup ((fun y ↦ |∫ η in Ioi y, (v0 η - vp)|)
      '' {y | (vm - vp) / 12 * t < y - x0})
    have hSL0 : 0 ≤ SLo := Real.sSup_nonneg (by rintro _ ⟨y, -, rfl⟩; exact abs_nonneg _)
    have hSR0 : 0 ≤ SRo := Real.sSup_nonneg (by rintro _ ⟨y, -, rfl⟩; exact abs_nonneg _)
    set E := exp (-((vm - vp) ^ 2 / (24 * ε)) * t)
    have hE0 : 0 ≤ E := (exp_pos _).le
    set W := ∫ ζ, |w0 ζ - V1 ζ|
    have hc0 : 0 ≤ (vm - vp) / 12 * t := by have := sub_pos.mpr hv; positivity
    rcases le_or_gt ε t with hεt | hεt
    · have ht1 : 1 ≤ t / ε := by rw [le_div_iff₀ hε]; linarith
      have h := hCn ((x - x0) / ε) (t / ε) ht1
      have ee : exp (-((vm - vp) ^ 2 / 24) * (t / ε)) = E := by
        simp only [E]; congr 1; field_simp
      rw [ee] at h
      have ec : (vm - vp) / 12 * (t / ε) = (vm - vp) / 12 * t / ε := by ring
      rw [ec] at h
      -- 左の sup の換算
      have hBL : BddAbove ((fun y ↦ |∫ η in Iic y, (v0 η - vm)|)
          '' {y | y - x0 < -((vm - vp) / 12 * t)}) := by
        refine ⟨ε * (W + 2), ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        have hy : y - x0 < -((vm - vp) / 12 * t) := hy
        have hy' : (y - x0) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
        have h1 := abs_integral_Iic_sub_vm_le hv hint' hy'
        have h2 := setIntegral_comp_affine_Iic hε (fun z ↦ v0 z - vm) x0 ((y - x0) / ε)
        rw [show x0 + ε * ((y - x0) / ε) = y by field_simp; ring] at h2
        dsimp only
        have : ∫ η in Iic y, (v0 η - vm) = ε * ∫ η in Iic ((y - x0) / ε), (w0 η - vm) := by
          rw [h2]; field_simp
        rw [this, abs_mul, abs_of_pos hε]
        exact mul_le_mul_of_nonneg_left h1 hε.le
      have hBR : BddAbove ((fun y ↦ |∫ η in Ioi y, (v0 η - vp)|)
          '' {y | (vm - vp) / 12 * t < y - x0}) := by
        refine ⟨ε * (W + 2), ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        have hy : (vm - vp) / 12 * t < y - x0 := hy
        have hy' : 0 ≤ (y - x0) / ε := div_nonneg (by linarith) hε.le
        have h1 := abs_integral_Ioi_sub_vp_le hv hint' hy'
        have h2 := setIntegral_comp_affine_Ioi hε (fun z ↦ v0 z - vp) x0 ((y - x0) / ε)
        rw [show x0 + ε * ((y - x0) / ε) = y by field_simp; ring] at h2
        dsimp only
        have : ∫ η in Ioi y, (v0 η - vp) = ε * ∫ η in Ioi ((y - x0) / ε), (w0 η - vp) := by
          rw [h2]; field_simp
        rw [this, abs_mul, abs_of_pos hε]
        exact mul_le_mul_of_nonneg_left h1 hε.le
      have hSL : sSup ((fun y ↦ |∫ η in Iic y, (w0 η - vm)|)
          '' {y | y < -((vm - vp) / 12 * t / ε)}) ≤ ε⁻¹ * SLo := by
        refine csSup_le ⟨_, ⟨-((vm - vp) / 12 * t / ε) - 1,
          show -((vm - vp) / 12 * t / ε) - 1 < -((vm - vp) / 12 * t / ε) by linarith, rfl⟩⟩ ?_
        rintro _ ⟨y, hy, rfl⟩
        have hy : y < -((vm - vp) / 12 * t / ε) := hy
        have h2 := setIntegral_comp_affine_Iic hε (fun z ↦ v0 z - vm) x0 y
        dsimp only
        rw [h2, abs_mul, abs_of_pos hεi]
        refine mul_le_mul_of_nonneg_left (le_csSup hBL ⟨x0 + ε * y, ?_, rfl⟩) hεi.le
        change x0 + ε * y - x0 < -((vm - vp) / 12 * t)
        have := (lt_div_iff₀' hε).mp (show y < -((vm - vp) / 12 * t) / ε by rw [neg_div]; exact hy)
        linarith
      have hSR : sSup ((fun y ↦ |∫ η in Ioi y, (w0 η - vp)|)
          '' {y | (vm - vp) / 12 * t / ε < y}) ≤ ε⁻¹ * SRo := by
        refine csSup_le ⟨_, ⟨(vm - vp) / 12 * t / ε + 1,
          show (vm - vp) / 12 * t / ε < (vm - vp) / 12 * t / ε + 1 by linarith, rfl⟩⟩ ?_
        rintro _ ⟨y, hy, rfl⟩
        have hy : (vm - vp) / 12 * t / ε < y := hy
        have h2 := setIntegral_comp_affine_Ioi hε (fun z ↦ v0 z - vp) x0 y
        dsimp only
        rw [h2, abs_mul, abs_of_pos hεi]
        refine mul_le_mul_of_nonneg_left (le_csSup hBR ⟨x0 + ε * y, ?_, rfl⟩) hεi.le
        change (vm - vp) / 12 * t < x0 + ε * y - x0
        have := (div_lt_iff₀' hε).mp hy
        linarith
      refine h.trans ?_
      have h3 := mul_le_mul_of_nonneg_left hSL hCn0
      have h4 := mul_le_mul_of_nonneg_left hSR hCn0
      have h5 : Cn ≤ Cf := by
        have : 0 ≤ Cn * ε⁻¹ := by positivity
        have : 0 ≤ B * exp r := by positivity
        simp only [Cf]; nlinarith
      have h6 : Cn * ε⁻¹ ≤ Cf := by
        have : 0 ≤ B * exp r := by positivity
        simp only [Cf]; nlinarith
      have := mul_le_mul_of_nonneg_right h5 hE0
      have := mul_le_mul_of_nonneg_right h6 hSL0
      have := mul_le_mul_of_nonneg_right h6 hSR0
      nlinarith
    · -- $t < \varepsilon$: 有界性から
      have h1 := burgersSol_bound one_pos hmeas' hM' (x := (x - x0) / ε) (t := t / ε)
        (by positivity)
      have h2 := abs_travelingWave_le hv 1 0 ((x - x0) / ε - s * (t / ε))
      have hB' : |burgersSol 1 w0 ((x - x0) / ε) (t / ε) - V1 ((x - x0) / ε - s * (t / ε))| ≤ B :=
        (abs_sub _ _).trans (add_le_add h1 h2)
      have hEr : 1 ≤ exp r * E := by
        rw [← exp_add]
        refine one_le_exp ?_
        have : (vm - vp) ^ 2 / (24 * ε) * t ≤ r := by
          simp only [r]
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          have := sq_nonneg (vm - vp)
          nlinarith
        linarith [show -((vm - vp) ^ 2 / (24 * ε)) * t = -((vm - vp) ^ 2 / (24 * ε) * t) by ring]
      refine hB'.trans ?_
      have : B ≤ B * exp r * E := by nlinarith
      have : 0 ≤ Cn * (1 + ε⁻¹) * E := by positivity
      nlinarith [mul_nonneg hCf hSL0, mul_nonneg hCf hSR0]
  · -- (5.2)
    rintro ⟨Kp, Km, hKp, hKm, hR, hL⟩ v hv'
    set K := (Kp + Km + |x0|) / ε
    have hK : 0 ≤ K := by positivity
    have hεK : ε * K = Kp + Km + |x0| := by simp only [K]; field_simp
    have hR' : ∀ η, K < η → w0 η = vp := fun η hη ↦ by
      refine hR _ ?_
      have := mul_lt_mul_of_pos_left hη hε
      have := neg_abs_le x0
      linarith
    have hL' : ∀ η, η < -K → w0 η = vm := fun η hη ↦ by
      refine hL _ ?_
      have := mul_lt_mul_of_pos_left hη hε
      have := le_abs_self x0
      linarith
    obtain ⟨C, hC⟩ := est_norm_compact hv hmeas' hM' hint' h23' hK hR' hL'
    refine ⟨C, ε, fun x t ht ↦ ?_⟩
    rw [huniq v hv' x t (by linarith), hrel x t (by linarith)]
    have ht1 : 1 ≤ t / ε := by rw [le_div_iff₀ hε]; linarith
    have h := hC ((x - x0) / ε) (t / ε) ht1
    have ee : exp (-((vm - vp) ^ 2 / 16) * (t / ε)) = exp (-((vm - vp) ^ 2 / (16 * ε)) * t) := by
      congr 1; field_simp
    rwa [ee] at h

end Nishihara
