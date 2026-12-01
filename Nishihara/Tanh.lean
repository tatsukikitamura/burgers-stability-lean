module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar

/-!
# tanh の補助事実

Mathlib には実数 `Real.tanh` の滑らかさと `±∞` での極限が直接は用意されていないので、
`tanh = sinh / cosh` と指数関数による表示から導く。
-/

@[expose] public section

open Real Filter Topology
open scoped ContDiff

namespace Nishihara

theorem tanh_eq_exp_two (z : ℝ) : tanh z = (exp (2 * z) - 1) / (exp (2 * z) + 1) := by
  have h1 : exp (2 * z) = exp z * exp z := by rw [← exp_add]; ring_nf
  have h2 : exp (-z) = (exp z)⁻¹ := exp_neg z
  have hz : exp z ≠ 0 := (exp_pos z).ne'
  have hd : exp z * exp z + 1 ≠ 0 := by positivity
  rw [tanh_eq, h1, h2]
  field_simp

theorem contDiff_tanh : ContDiff ℝ ∞ tanh := by
  have : tanh = fun x ↦ sinh x / cosh x := funext fun x ↦ tanh_eq_sinh_div_cosh x
  rw [this]
  exact contDiff_sinh.div contDiff_cosh fun x ↦ (cosh_pos x).ne'

/-- $\tanh' = 1 - \tanh^2$。 -/
theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt tanh (1 - tanh x ^ 2) x := by
  have e : tanh = fun y ↦ sinh y / cosh y := funext fun y ↦ tanh_eq_sinh_div_cosh y
  have hc : cosh x ≠ 0 := (cosh_pos x).ne'
  have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) hc
  rw [e]
  convert h using 1
  field_simp

theorem tendsto_tanh_atTop : Tendsto tanh atTop (𝓝 1) := by
  have hrepr : ∀ z, tanh z = (1 - exp (-(2 * z))) / (1 + exp (-(2 * z))) := by
    intro z
    have hz : exp (2 * z) ≠ 0 := (exp_pos _).ne'
    rw [tanh_eq_exp_two, exp_neg]
    field_simp
  have he : Tendsto (fun z : ℝ ↦ exp (-(2 * z))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have := ((tendsto_const_nhds (x := (1 : ℝ))).sub he).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add he) (by norm_num)
  norm_num at this
  exact this.congr fun z ↦ (hrepr z).symm

theorem tendsto_tanh_atBot : Tendsto tanh atBot (𝓝 (-1)) := by
  have h := (tendsto_tanh_atTop.comp tendsto_neg_atBot_atTop).neg
  refine h.congr fun x ↦ ?_
  simp [tanh_neg]

end Nishihara
