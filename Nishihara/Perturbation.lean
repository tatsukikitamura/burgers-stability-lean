module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Tactic.Polynomial.Basic
public import Nishihara.Partial

/-!
# 第 5 章 摂動方程式

卒論 §4 の命題 `prop:pert`: 擾乱 $u(\xi, t) := v(x, t) - V(x - st)$（$\xi = x - st$）の満たす
摂動方程式 (4.1) と初期条件 (4.2)。

$v$ は $\mathbb{R} \times (0, \infty)$ 上で $C^\infty$ 級の (1.1) の解、$V$ は (3.2) を満たす
2 回連続微分可能な関数とする。
-/

@[expose] public section

open Set Filter Topology Function
open scoped ContDiff

namespace Nishihara

/-- 上半平面 $\mathbb{R} \times (0, \infty)$。 -/
def upperHalf : Set (ℝ × ℝ) := {p | 0 < p.2}

theorem isOpen_upperHalf : IsOpen upperHalf := isOpen_lt continuous_const continuous_snd

/-- 命題 `prop:pert`. -/
theorem prop_pert {s ε : ℝ} {V : ℝ → ℝ} {v : ℝ → ℝ → ℝ} {v0 : ℝ → ℝ}
    (hV : ContDiff ℝ 2 V)
    (hv : ContDiffOn ℝ ∞ (uncurry v) upperHalf)
    (h15 : ∀ ξ, -s * deriv V ξ + deriv (fun η ↦ V η ^ 2 / 2) ξ = ε * deriv (deriv V) ξ)
    (h11 : ∀ x t, 0 < t →
      dt v x t + dξ (fun x t ↦ v x t ^ 2 / 2) x t = ε * dξ (dξ v) x t)
    (h12 : ∀ x, v x 0 = v0 x) :
    let u : ℝ → ℝ → ℝ := fun ξ t ↦ v (ξ + s * t) t - V ξ
    (∀ ξ t, 0 < t →
      dt u ξ t - s * dξ u ξ t + dξ (fun ξ t ↦ u ξ t ^ 2 / 2 + V ξ * u ξ t) ξ t
        = ε * dξ (dξ u) ξ t) ∧
    (∀ x, u x 0 = v0 x - V x) := by
  intro u
  refine ⟨fun ξ t ht ↦ ?_, fun x ↦ by simp [u, h12]⟩
  obtain ⟨hV1, -, hV2⟩ := contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) V from hV)
  have hV'd : Differentiable ℝ (deriv V) := hV2.differentiable one_ne_zero
  have hΩ := isOpen_upperHalf
  have hvξ := contDiffOn_dξ hv hΩ
  have hp : ∀ η : ℝ, (η, t) ∈ upperHalf := fun _ ↦ ht
  -- $u_\xi = v_x(\xi + st, t) - V'(\xi)$
  have hu1 : ∀ η, HasDerivAt (fun η ↦ u η t) (dξ v (η + s * t) t - deriv V η) η :=
    fun η ↦ ((hasDerivAt_dξ hv hΩ (hp (η + s * t))).comp_add_const η (s * t)).sub
      (hV1 η).hasDerivAt
  have hu1' : (fun η ↦ dξ u η t) = fun η ↦ dξ v (η + s * t) t - deriv V η :=
    funext fun η ↦ (hu1 η).deriv
  -- $u_{\xi\xi} = v_{xx}(\xi + st, t) - V''(\xi)$
  have hu2 : dξ (dξ u) ξ t = dξ (dξ v) (ξ + s * t) t - deriv (deriv V) ξ := by
    have h := ((hasDerivAt_dξ hvξ hΩ (hp (ξ + s * t))).comp_add_const ξ (s * t)).sub
      (hV'd ξ).hasDerivAt
    change deriv (fun η ↦ dξ u η t) ξ = _
    rw [hu1']
    exact h.deriv
  -- 連鎖律 $u_t = s\,v_x + v_t$
  have hut : dt u ξ t = s * dξ v (ξ + s * t) t + dt v (ξ + s * t) t := by
    have hF := (differentiableAt_of_contDiffOn hv hΩ (hp (ξ + s * t))).hasFDerivAt
    have hpath : HasDerivAt (fun τ ↦ (ξ + s * τ, τ)) ((s * 1, 1) : ℝ × ℝ) t :=
      (((hasDerivAt_id' t).const_mul s).const_add ξ).prodMk (hasDerivAt_id' t)
    have h := (HasFDerivAt.comp_hasDerivAt (f := fun τ ↦ (ξ + s * τ, τ)) t hF hpath).sub_const (V ξ)
    have hw : ((s * 1, 1) : ℝ × ℝ) = s • ((1, 0) : ℝ × ℝ) + ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    change deriv (fun τ ↦ u ξ τ) t = _
    refine h.deriv.trans ?_
    rw [hw, map_add, map_smul, smul_eq_mul,
      ← dξ_eq_fderiv hv hΩ (hp _), ← dt_eq_fderiv hv hΩ (hp _)]
  -- $\left(\frac{u^2}{2} + Vu\right)_\xi = u u_\xi + V' u + V u_\xi$
  have hflux : dξ (fun ξ t ↦ u ξ t ^ 2 / 2 + V ξ * u ξ t) ξ t
      = u ξ t * (dξ v (ξ + s * t) t - deriv V ξ) + deriv V ξ * u ξ t
        + V ξ * (dξ v (ξ + s * t) t - deriv V ξ) := by
    have h := (((hu1 ξ).pow 2).div_const 2).add ((hV1 ξ).hasDerivAt.mul (hu1 ξ))
    change deriv (fun η ↦ u η t ^ 2 / 2 + V η * u η t) ξ = _
    refine h.deriv.trans ?_
    push_cast
    ring
  -- (1.1) の移流項 $\left(\frac{v^2}{2}\right)_x = v\,v_x$
  have hvflux : dξ (fun x t ↦ v x t ^ 2 / 2) (ξ + s * t) t
      = v (ξ + s * t) t * dξ v (ξ + s * t) t := by
    have h := ((hasDerivAt_dξ hv hΩ (hp (ξ + s * t))).pow 2).div_const 2
    change deriv (fun x ↦ v x t ^ 2 / 2) (ξ + s * t) = _
    refine h.deriv.trans ?_
    push_cast
    ring
  have h11' := h11 (ξ + s * t) t ht
  rw [hvflux] at h11'
  have h15' := h15 ξ
  have hsq : HasDerivAt (fun η ↦ V η ^ 2 / 2) (V ξ * deriv V ξ) ξ := by
    have := ((hV1 ξ).hasDerivAt.pow 2).div_const 2
    convert this using 1
    push_cast
    ring
  rw [hsq.deriv] at h15'
  have hu1ξ : dξ u ξ t = dξ v (ξ + s * t) t - deriv V ξ := (hu1 ξ).deriv
  rw [hut, hflux, hu2, hu1ξ]
  simp only [u]
  linear_combination h11' - h15'

end Nishihara
