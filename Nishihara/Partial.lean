module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Presheaf

/-!
# 偏導関数

二変数関数 `f : ℝ → ℝ → ℝ`（`f ξ t`）の偏導関数を `deriv` で表す:

* `dξ f ξ t` = $f_\xi(\xi, t)$ = `deriv (fun η ↦ f η t) ξ`
* `dt f ξ t` = $f_t(\xi, t)$ = `deriv (fun τ ↦ f ξ τ) t`

開集合 `Ω ⊆ ℝ × ℝ` 上で `uncurry f` が $C^\infty$ 級であるとき、
偏導関数も $C^\infty$ 級であり、混合偏導関数が交換すること $f_{\xi t} = f_{t\xi}$ を示す。
-/

@[expose] public section

open Set Filter Topology Function
open scoped ContDiff

namespace Nishihara

/-- $f_\xi(\xi, t)$ -/
noncomputable def dξ (f : ℝ → ℝ → ℝ) (ξ t : ℝ) : ℝ := deriv (fun η ↦ f η t) ξ

/-- $f_t(\xi, t)$ -/
noncomputable def dt (f : ℝ → ℝ → ℝ) (ξ t : ℝ) : ℝ := deriv (fun τ ↦ f ξ τ) t

theorem hasDerivAt_slice_fst {G : ℝ × ℝ → ℝ} {ξ t : ℝ} (hG : DifferentiableAt ℝ G (ξ, t)) :
    HasDerivAt (fun η ↦ G (η, t)) (fderiv ℝ G (ξ, t) (1, 0)) ξ :=
  hG.hasFDerivAt.comp_hasDerivAt ξ ((hasDerivAt_id' ξ).prodMk (hasDerivAt_const ξ t))

theorem hasDerivAt_slice_snd {G : ℝ × ℝ → ℝ} {ξ t : ℝ} (hG : DifferentiableAt ℝ G (ξ, t)) :
    HasDerivAt (fun τ ↦ G (ξ, τ)) (fderiv ℝ G (ξ, t) (0, 1)) t :=
  hG.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t ξ).prodMk (hasDerivAt_id' t))

variable {f : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}

theorem le_infty_succ : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by
  exact_mod_cast le_top

theorem differentiableAt_of_contDiffOn (hf : ContDiffOn ℝ ∞ (uncurry f) Ω) (hΩ : IsOpen Ω)
    {ξ t : ℝ} (hp : (ξ, t) ∈ Ω) : DifferentiableAt ℝ (uncurry f) (ξ, t) :=
  (hf.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)

theorem hasDerivAt_dξ (hf : ContDiffOn ℝ ∞ (uncurry f) Ω) (hΩ : IsOpen Ω)
    {ξ t : ℝ} (hp : (ξ, t) ∈ Ω) : HasDerivAt (fun η ↦ f η t) (dξ f ξ t) ξ := by
  have h := hasDerivAt_slice_fst (differentiableAt_of_contDiffOn hf hΩ hp)
  exact h.differentiableAt.hasDerivAt

theorem hasDerivAt_dt (hf : ContDiffOn ℝ ∞ (uncurry f) Ω) (hΩ : IsOpen Ω)
    {ξ t : ℝ} (hp : (ξ, t) ∈ Ω) : HasDerivAt (fun τ ↦ f ξ τ) (dt f ξ t) t := by
  have h := hasDerivAt_slice_snd (differentiableAt_of_contDiffOn hf hΩ hp)
  exact h.differentiableAt.hasDerivAt

theorem dξ_eq_fderiv (hf : ContDiffOn ℝ ∞ (uncurry f) Ω) (hΩ : IsOpen Ω)
    {ξ t : ℝ} (hp : (ξ, t) ∈ Ω) : dξ f ξ t = fderiv ℝ (uncurry f) (ξ, t) (1, 0) :=
  (hasDerivAt_slice_fst (differentiableAt_of_contDiffOn hf hΩ hp)).deriv

theorem dt_eq_fderiv (hf : ContDiffOn ℝ ∞ (uncurry f) Ω) (hΩ : IsOpen Ω)
    {ξ t : ℝ} (hp : (ξ, t) ∈ Ω) : dt f ξ t = fderiv ℝ (uncurry f) (ξ, t) (0, 1) :=
  (hasDerivAt_slice_snd (differentiableAt_of_contDiffOn hf hΩ hp)).deriv

theorem contDiffOn_fderiv_apply (hf : ContDiffOn ℝ ∞ (uncurry f) Ω) (hΩ : IsOpen Ω)
    (w : ℝ × ℝ) : ContDiffOn ℝ ∞ (fun p ↦ fderiv ℝ (uncurry f) p w) Ω :=
  (hf.fderiv_of_isOpen hΩ le_infty_succ).clm_apply contDiffOn_const

theorem contDiffOn_dξ (hf : ContDiffOn ℝ ∞ (uncurry f) Ω) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ ∞ (uncurry (dξ f)) Ω :=
  (contDiffOn_fderiv_apply hf hΩ (1, 0)).congr fun _p hp ↦ dξ_eq_fderiv hf hΩ hp

theorem contDiffOn_dt (hf : ContDiffOn ℝ ∞ (uncurry f) Ω) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ ∞ (uncurry (dt f)) Ω :=
  (contDiffOn_fderiv_apply hf hΩ (0, 1)).congr fun _p hp ↦ dt_eq_fderiv hf hΩ hp

/-- 混合偏導関数の交換 $(f_\xi)_t = (f_t)_\xi$。 -/
theorem dt_dξ (hf : ContDiffOn ℝ ∞ (uncurry f) Ω) (hΩ : IsOpen Ω)
    {ξ t : ℝ} (hp : (ξ, t) ∈ Ω) : dt (dξ f) ξ t = dξ (dt f) ξ t := by
  set F := uncurry f
  have hF : ContDiffAt ℝ ∞ F (ξ, t) := hf.contDiffAt (hΩ.mem_nhds hp)
  have hsymm : IsSymmSndFDerivAt ℝ F (ξ, t) := hF.isSymmSndFDerivAt (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ F) (ξ, t) :=
    (hF.fderiv_right (m := ∞) le_infty_succ).differentiableAt (by simp)
  -- $q \mapsto F'(q)\,w$ の微分は $v \mapsto F''(\xi,t)\,v\,w$
  have happly : ∀ w v : ℝ × ℝ,
      fderiv ℝ (fun q ↦ fderiv ℝ F q w) (ξ, t) v = fderiv ℝ (fderiv ℝ F) (ξ, t) v w := by
    intro w v
    have h := hD.hasFDerivAt.clm_apply (hasFDerivAt_const w (ξ, t))
    rw [h.fderiv]
    simp
  have hDw : ∀ w : ℝ × ℝ, DifferentiableAt ℝ (fun q ↦ fderiv ℝ F q w) (ξ, t) :=
    fun w ↦ (hD.hasFDerivAt.clm_apply (hasFDerivAt_const w (ξ, t))).differentiableAt
  -- 近くの点でも $\Omega$ に属する
  have hevt : ∀ᶠ τ in 𝓝 t, (ξ, τ) ∈ Ω :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
  have hevx : ∀ᶠ η in 𝓝 ξ, (η, t) ∈ Ω :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
  have h1 : dt (dξ f) ξ t = fderiv ℝ (fderiv ℝ F) (ξ, t) (0, 1) (1, 0) := by
    have he : (fun τ ↦ dξ f ξ τ) =ᶠ[𝓝 t] fun τ ↦ fderiv ℝ F (ξ, τ) (1, 0) :=
      hevt.mono fun τ hτ ↦ dξ_eq_fderiv hf hΩ hτ
    rw [dt, he.deriv_eq, (hasDerivAt_slice_snd (hDw (1, 0))).deriv, happly]
  have h2 : dξ (dt f) ξ t = fderiv ℝ (fderiv ℝ F) (ξ, t) (1, 0) (0, 1) := by
    have he : (fun η ↦ dt f η t) =ᶠ[𝓝 ξ] fun η ↦ fderiv ℝ F (η, t) (0, 1) :=
      hevx.mono fun η hη ↦ dt_eq_fderiv hf hΩ hη
    rw [dξ, he.deriv_eq, (hasDerivAt_slice_fst (hDw (0, 1))).deriv, happly]
  rw [h1, h2, hsymm.eq]

end Nishihara
