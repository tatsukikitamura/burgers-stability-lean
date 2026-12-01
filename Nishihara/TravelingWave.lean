module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Nishihara.Tanh

/-!
# 第 4 章 進行波解の構成

卒論 §3 の命題 `prop:speed`（速度 (3.3) と第一積分 (3.4)）、`prop:explicit`（明示形 (3.5)）、
`prop:verify`（明示形が仮定 `as:tw` を満たすこと）。

記号の対応: `vp` = $v_+$, `vm` = $v_-$, `ε` = $\varepsilon$, `deriv V` = $V'$。
-/

@[expose] public section

open Real Filter Topology Set
open scoped ContDiff

namespace Nishihara

/-- 明示形 (3.5):
$V(\xi) = \frac{v_+ + v_-}{2}
  - \frac{v_- - v_+}{2}\tanh\left(\frac{v_- - v_+}{4\varepsilon}(\xi - x_0)\right)$。 -/
noncomputable def travelingWave (vp vm ε x0 : ℝ) (ξ : ℝ) : ℝ :=
  (vp + vm) / 2 - (vm - vp) / 2 * tanh ((vm - vp) / (4 * ε) * (ξ - x0))

/-- 命題 `prop:speed`. 仮定 `as:tw` (a)(b)(c) の下で (3.2) を満たす進行波の速度は
$s = (v_+ + v_-)/2$ (3.3) に限り、$V$ は第一積分 $2\varepsilon V' = (V - v_+)(V - v_-)$ (3.4)
を満たし、$V' < 0$ である。

(3.2) を各点で考えるため、$V$ は 2 回連続微分可能とする。 -/
theorem prop_speed {vp vm ε s : ℝ} {V : ℝ → ℝ}
    (hε : 0 < ε) (hv : vp < vm)
    (hV : ContDiff ℝ 2 V)
    (hb : ∀ ξ, vp < V ξ ∧ V ξ < vm)
    (htop : Tendsto V atTop (𝓝 vp)) (hbot : Tendsto V atBot (𝓝 vm))
    (hode : ∀ ξ, -s * deriv V ξ + deriv (fun η ↦ V η ^ 2 / 2) ξ = ε * deriv (deriv V) ξ) :
    s = (vp + vm) / 2 ∧
      (∀ ξ, 2 * ε * deriv V ξ = (V ξ - vp) * (V ξ - vm)) ∧
      (∀ ξ, deriv V ξ < 0) := by
  -- 微分可能性
  obtain ⟨hV1, -, hV2⟩ := contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) V from hV)
  have hV'd : Differentiable ℝ (deriv V) := hV2.differentiable one_ne_zero
  have hsq : ∀ ξ, HasDerivAt (fun η ↦ V η ^ 2 / 2) (V ξ * deriv V ξ) ξ := by
    intro ξ
    have := ((hV1 ξ).hasDerivAt.pow 2).div_const 2
    convert this using 1
    push_cast
    ring
  -- (3.2) を $\left(\frac12 V^2 - sV - \varepsilon V'\right)' = 0$ と書き直す
  have hode' : ∀ ξ, -s * deriv V ξ + V ξ * deriv V ξ - ε * deriv (deriv V) ξ = 0 := by
    intro ξ
    have := hode ξ
    rw [(hsq ξ).deriv] at this
    linarith
  set G : ℝ → ℝ := fun ξ ↦ V ξ ^ 2 / 2 - s * V ξ - ε * deriv V ξ with hGdef
  have hG : ∀ ξ, HasDerivAt G (-s * deriv V ξ + V ξ * deriv V ξ - ε * deriv (deriv V) ξ) ξ := by
    intro ξ
    have := ((hsq ξ).sub ((hV1 ξ).hasDerivAt.const_mul s)).sub
      ((hV'd ξ).hasDerivAt.const_mul ε)
    convert this using 1
    ring
  -- (∗) $\frac12 V^2 - sV - \varepsilon V' = C$
  have hGc : ∀ ξ, G ξ = G 0 :=
    fun ξ ↦ is_const_of_deriv_eq_zero (fun η ↦ (hG η).differentiableAt)
      (fun η ↦ by rw [(hG η).deriv, hode' η]) ξ 0
  set C := G 0 with hCdef
  have hV'eq : ∀ ξ, deriv V ξ = (V ξ ^ 2 / 2 - s * V ξ - C) / ε := by
    intro ξ
    have := hGc ξ
    simp only [hGdef] at this
    field_simp
    linarith
  -- $V'$ は $\xi \to +\infty$ で極限をもつ
  have hlim : Tendsto (deriv V) atTop (𝓝 ((vp ^ 2 / 2 - s * vp - C) / ε)) := by
    have := (((htop.pow 2).div_const 2).sub (htop.const_mul s)).sub_const C |>.div_const ε
    exact this.congr fun ξ ↦ (hV'eq ξ).symm
  -- 平均値の定理: $V'(\theta_\xi) = V(\xi + 1) - V(\xi)$, $\theta_\xi \in (\xi, \xi + 1)$
  have hmvt : ∀ ξ : ℝ, ∃ θ ∈ Ioo ξ (ξ + 1), deriv V θ = V (ξ + 1) - V ξ := by
    intro ξ
    obtain ⟨θ, hθ, h⟩ := exists_deriv_eq_slope V (lt_add_one ξ)
      hV1.continuous.continuousOn hV1.differentiableOn
    exact ⟨θ, hθ, by rw [h]; ring⟩
  choose θ hθ hθeq using hmvt
  have hθtop : Tendsto θ atTop atTop :=
    tendsto_atTop_mono (fun ξ ↦ (hθ ξ).1.le) tendsto_id
  have hdiff : Tendsto (fun ξ ↦ V (ξ + 1) - V ξ) atTop (𝓝 0) := by
    have := (htop.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub htop
    simpa using this
  have hzero : (vp ^ 2 / 2 - s * vp - C) / ε = 0 :=
    tendsto_nhds_unique (hlim.comp hθtop) (hdiff.congr fun ξ ↦ (hθeq ξ).symm)
  -- $\frac12 v_+^2 - s v_+ = C$。$\xi \to -\infty$ でも同様に $\frac12 v_-^2 - s v_- = C$
  have hCp : vp ^ 2 / 2 - s * vp = C := by
    rw [div_eq_zero_iff] at hzero
    rcases hzero with h | h
    · linarith
    · exact absurd h hε.ne'
  have hlim' : Tendsto (deriv V) atBot (𝓝 ((vm ^ 2 / 2 - s * vm - C) / ε)) := by
    have := (((hbot.pow 2).div_const 2).sub (hbot.const_mul s)).sub_const C |>.div_const ε
    exact this.congr fun ξ ↦ (hV'eq ξ).symm
  have hθbot : Tendsto θ atBot atBot :=
    tendsto_atBot_mono (fun ξ ↦ (hθ ξ).2.le) (tendsto_atBot_add_const_right _ 1 tendsto_id)
  have hdiff' : Tendsto (fun ξ ↦ V (ξ + 1) - V ξ) atBot (𝓝 0) := by
    have := (hbot.comp (tendsto_atBot_add_const_right _ 1 tendsto_id)).sub hbot
    simpa using this
  have hzero' : (vm ^ 2 / 2 - s * vm - C) / ε = 0 :=
    tendsto_nhds_unique (hlim'.comp hθbot) (hdiff'.congr fun ξ ↦ (hθeq ξ).symm)
  have hCm : vm ^ 2 / 2 - s * vm = C := by
    rw [div_eq_zero_iff] at hzero'
    rcases hzero' with h | h
    · linarith
    · exact absurd h hε.ne'
  -- $s(v_- - v_+) = \frac12(v_- - v_+)(v_- + v_+)$ を $v_- - v_+ > 0$ で割る
  have hs : s = (vp + vm) / 2 := by
    have h : (vm - vp) * (s - (vp + vm) / 2) = 0 := by linear_combination hCp - hCm
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h (sub_ne_zero.mpr hv.ne')
    · linarith
  -- (3.4)
  have h17 : ∀ ξ, 2 * ε * deriv V ξ = (V ξ - vp) * (V ξ - vm) := by
    intro ξ
    have := hGc ξ
    simp only [hGdef] at this
    rw [hs] at this hCp
    linear_combination (-2) * this + 2 * hCp
  refine ⟨hs, h17, fun ξ ↦ ?_⟩
  have hneg : (V ξ - vp) * (V ξ - vm) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr (hb ξ).1) (sub_neg.mpr (hb ξ).2)
  have := h17 ξ
  nlinarith

/-- 命題 `prop:explicit`. 第一積分 (3.4) を満たし $v_+ < V < v_-$ である $V$ は、
ある定数 $x_0$ を用いて明示形 (3.5) で表される。 -/
theorem prop_explicit {vp vm ε : ℝ} {V : ℝ → ℝ}
    (hε : 0 < ε) (hv : vp < vm)
    (hV : Differentiable ℝ V)
    (hb : ∀ ξ, vp < V ξ ∧ V ξ < vm)
    (h17 : ∀ ξ, 2 * ε * deriv V ξ = (V ξ - vp) * (V ξ - vm)) :
    ∃ x0 : ℝ, ∀ ξ, V ξ = travelingWave vp vm ε x0 ξ := by
  have hd : vm - vp ≠ 0 := sub_ne_zero.mpr hv.ne'
  -- $\frac{\dd}{\dd\xi}\log\left(\frac{v_- - V}{V - v_+}\right) = \frac{v_- - v_+}{2\varepsilon}$
  have hlog : ∀ ξ, HasDerivAt (fun η ↦ log ((vm - V η) / (V η - vp)))
      ((vm - vp) / (2 * ε)) ξ := by
    intro ξ
    have h1 : 0 < V ξ - vp := sub_pos.mpr (hb ξ).1
    have h2 : 0 < vm - V ξ := sub_pos.mpr (hb ξ).2
    have hq := ((hasDerivAt_const ξ vm).sub (hV ξ).hasDerivAt).div
      ((hV ξ).hasDerivAt.sub (hasDerivAt_const ξ vp)) h1.ne'
    have hl := hq.log (div_pos h2 h1).ne'
    convert hl using 1
    simp only [Pi.sub_apply, Pi.div_apply, zero_sub, sub_zero]
    have := h17 ξ
    field_simp
    linear_combination (vm - vp) * this
  -- 積分定数を $-x_0$ と書く
  set x0 := -(2 * ε / (vm - vp)) * log ((vm - V 0) / (V 0 - vp)) with hx0
  refine ⟨x0, fun ξ ↦ ?_⟩
  have hconst : log ((vm - V ξ) / (V ξ - vp)) - (vm - vp) / (2 * ε) * ξ
      = log ((vm - V 0) / (V 0 - vp)) - (vm - vp) / (2 * ε) * 0 := by
    have hk : ∀ η, HasDerivAt
        (fun η ↦ log ((vm - V η) / (V η - vp)) - (vm - vp) / (2 * ε) * η) 0 η := by
      intro η
      convert (hlog η).sub ((hasDerivAt_id' η).const_mul ((vm - vp) / (2 * ε))) using 1
      ring
    exact is_const_of_deriv_eq_zero (fun η ↦ (hk η).differentiableAt)
      (fun η ↦ (hk η).deriv) ξ 0
  -- $\xi - x_0 = \frac{2\varepsilon}{v_- - v_+}\log\left(\frac{v_- - V}{V - v_+}\right)$
  have hξ : log ((vm - V ξ) / (V ξ - vp)) = 2 * ((vm - vp) / (4 * ε) * (ξ - x0)) := by
    have hε0 : ε ≠ 0 := hε.ne'
    have e : 2 * ((vm - vp) / (4 * ε) * (ξ - x0))
        = (vm - vp) / (2 * ε) * ξ + log ((vm - V 0) / (V 0 - vp)) := by
      rw [hx0]
      field_simp
      ring
    rw [e]
    linarith
  have h1 : 0 < V ξ - vp := sub_pos.mpr (hb ξ).1
  have h2 : 0 < vm - V ξ := sub_pos.mpr (hb ξ).2
  -- $\frac{v_- - V}{V - v_+} = e^{2z}$, $z = \frac{v_- - v_+}{4\varepsilon}(\xi - x_0)$
  have hexp : (vm - V ξ) / (V ξ - vp) = exp (2 * ((vm - vp) / (4 * ε) * (ξ - x0))) := by
    rw [← hξ, exp_log (div_pos h2 h1)]
  unfold travelingWave
  rw [tanh_eq_exp_two]
  set e := exp (2 * ((vm - vp) / (4 * ε) * (ξ - x0)))
  have he : 0 < e := exp_pos _
  have hq : vm - V ξ = e * (V ξ - vp) := by
    rw [← hexp]
    field_simp
  field_simp
  linear_combination (-2) * hq

/-- 命題 `prop:verify`. 明示形 (3.5) の $V$ は、(a) $C^\infty$ 級で、(b) $v_+ < V(\xi) < v_-$、
(c) $\xi \to \pm\infty$ のとき $V(\xi) \to v_\pm$ を満たす。さらに $V$ は可測かつ有界である。 -/
theorem prop_verify {vp vm ε : ℝ} (x0 : ℝ) (hε : 0 < ε) (hv : vp < vm) :
    ContDiff ℝ ∞ (travelingWave vp vm ε x0) ∧
      (∀ ξ, vp < travelingWave vp vm ε x0 ξ ∧ travelingWave vp vm ε x0 ξ < vm) ∧
      Tendsto (travelingWave vp vm ε x0) atTop (𝓝 vp) ∧
      Tendsto (travelingWave vp vm ε x0) atBot (𝓝 vm) ∧
      Measurable (travelingWave vp vm ε x0) ∧
      (∃ M, ∀ ξ, |travelingWave vp vm ε x0 ξ| ≤ M) := by
  have hk : 0 < (vm - vp) / (4 * ε) := div_pos (sub_pos.mpr hv) (by positivity)
  have hw : 0 < (vm - vp) / 2 := by linarith
  -- (a)
  have ha : ContDiff ℝ ∞ (travelingWave vp vm ε x0) := by
    unfold travelingWave
    exact contDiff_const.sub (contDiff_const.mul
      (contDiff_tanh.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  -- (b) $-1 < \tanh < 1$
  have hb : ∀ ξ, vp < travelingWave vp vm ε x0 ξ ∧ travelingWave vp vm ε x0 ξ < vm := by
    intro ξ
    have h1 := tanh_lt_one ((vm - vp) / (4 * ε) * (ξ - x0))
    have h2 := neg_one_lt_tanh ((vm - vp) / (4 * ε) * (ξ - x0))
    unfold travelingWave
    constructor <;> nlinarith
  -- (c) $\tanh(\pm\infty) = \pm 1$
  have harg_top : Tendsto (fun ξ : ℝ ↦ (vm - vp) / (4 * ε) * (ξ - x0)) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-x0) tendsto_id).const_mul_atTop hk
  have harg_bot : Tendsto (fun ξ : ℝ ↦ (vm - vp) / (4 * ε) * (ξ - x0)) atBot atBot :=
    (tendsto_atBot_add_const_right _ (-x0) tendsto_id).const_mul_atBot hk
  have hctop : Tendsto (travelingWave vp vm ε x0) atTop (𝓝 vp) := by
    have h := (tendsto_tanh_atTop.comp harg_top).const_mul ((vm - vp) / 2) |>.const_sub
      ((vp + vm) / 2)
    have e : (vp + vm) / 2 - (vm - vp) / 2 * 1 = vp := by ring
    rw [e] at h
    exact h
  have hcbot : Tendsto (travelingWave vp vm ε x0) atBot (𝓝 vm) := by
    have h := (tendsto_tanh_atBot.comp harg_bot).const_mul ((vm - vp) / 2) |>.const_sub
      ((vp + vm) / 2)
    have e : (vp + vm) / 2 - (vm - vp) / 2 * (-1) = vm := by ring
    rw [e] at h
    exact h
  refine ⟨ha, hb, hctop, hcbot, ha.continuous.measurable, max |vp| |vm|, fun ξ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hb ξ
  rw [abs_le]
  constructor
  · have := neg_abs_le vp
    have := le_max_left |vp| |vm|
    linarith
  · have := le_abs_self vm
    have := le_max_right |vp| |vm|
    linarith

end Nishihara
