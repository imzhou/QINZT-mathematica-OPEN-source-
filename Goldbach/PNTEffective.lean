import Goldbach.ZetaVKBounds
import Goldbach.Definitions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Effective Prime Number Theorem (0 custom axioms)

Proves `pnt_effective` (the effective error term `O(x * exp(-c * √(log x)))` for
`chebyshevPsi`, `chebyshevTheta`, and `mertensM`) from the Vinogradov–Korobov
zero-free region `Goldbach.ZetaVK.zeta_zero_VK_region_proved` and
`Goldbach.ZetaVKBounds.zeta_VK_region_bounds_proved`, using a smoothed Perron
contour-shift argument.
-/

open Complex Real Filter Topology Set MeasureTheory
open scoped BigOperators

namespace Goldbach.PNTEffective

open Goldbach Goldbach.ZetaVK Goldbach.ZetaVKBounds

/-! ## Section 1: VK zero-free region and `1/ζ` bound -/

/-- The proved VK zero-free region witness. -/
lemma hVK_proved : ZetaZeroVKRegion :=
  Goldbach.ZetaVK.zeta_zero_VK_region_proved

/-- Half-width VK zero-free region width at height `t`. -/
noncomputable def vkHalfWidth (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * min (delta0 hVK_proved) (cVK hVK_proved / vkF (|t| + 3))

lemma vkHalfWidth_pos (t : ℝ) : 0 < vkHalfWidth t := by
  unfold vkHalfWidth
  have h1 : 0 < delta0 hVK_proved := hdelta0 hVK_proved
  have h2 : 0 < cVK hVK_proved / vkF (|t| + 3) :=
    div_pos (hcVK hVK_proved) (vkF_pos (by linarith [abs_nonneg t]))
  positivity

lemma vkHalfWidth_le_quarter (t : ℝ) : vkHalfWidth t ≤ 1 / 4 := by
  unfold vkHalfWidth
  have h1 : min (delta0 hVK_proved) (cVK hVK_proved / vkF (|t| + 3)) ≤ 1 / 2 :=
    le_trans (min_le_left _ _) (hdelta0_le_half hVK_proved)
  linarith

lemma vkHalfWidth_anti {t₁ t₂ : ℝ} (h : |t₁| ≤ |t₂|) :
    vkHalfWidth t₂ ≤ vkHalfWidth t₁ := by
  unfold vkHalfWidth
  have hvk : vkF (|t₁| + 3) ≤ vkF (|t₂| + 3) :=
    vkF_mono (by linarith [abs_nonneg t₁]) (by linarith)
  have hdiv : cVK hVK_proved / vkF (|t₂| + 3) ≤ cVK hVK_proved / vkF (|t₁| + 3) :=
    div_le_div_of_nonneg_left (le_of_lt (hcVK hVK_proved)) (vkF_pos (by linarith [abs_nonneg t₁])) hvk
  linarith [min_le_min_left (delta0 hVK_proved) hdiv]

/-- Nonvanishing of `riemannZeta` in the half-width VK region. -/
lemma riemannZeta_ne_zero_in_vkHalf {w : ℂ} (hw : 1 - vkHalfWidth w.im ≤ w.re) :
    riemannZeta w ≠ 0 := by
  by_cases hre1 : 1 ≤ w.re
  · exact riemannZeta_ne_zero_of_one_le_re hre1
  · push Not at hre1
    have hq := vkHalfWidth_le_quarter w.im
    have hre_pos : 0 < w.re := by linarith
    intro h0
    have hmem : w ∈ zetaZerosUpTo (|w.im| + 3) :=
      mem_zetaZerosUpTo.mpr ⟨h0, ⟨by linarith, by linarith⟩, abs_le.mp (by linarith)⟩
    have hbd := hVK_spec hVK_proved (|w.im| + 3) (by linarith [abs_nonneg w.im]) w hmem
    have hpos := vkHalfWidth_pos w.im
    unfold vkHalfWidth at hw hpos
    linarith

/-- Lower bound `vkHalfWidth t ≥ c / Real.log (|t| + 3)` for a uniform constant `c > 0`. -/
lemma vkHalfWidth_ge_div_log :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, c / Real.log (|t| + 3) ≤ vkHalfWidth t := by
  have hlog3_gt1 : 1 < Real.log 3 := by
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) this
  refine ⟨(1 / 2 : ℝ) * min (delta0 hVK_proved) (cVK hVK_proved), by
    have := hdelta0 hVK_proved; have := hcVK hVK_proved; positivity, fun t => ?_⟩
  have ht3 : (3 : ℝ) ≤ |t| + 3 := by linarith [abs_nonneg t]
  have hlog_gt1 : 1 < Real.log (|t| + 3) :=
    lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) ht3)
  have hlog_pos : 0 < Real.log (|t| + 3) := by linarith
  have hvk_le : vkF (|t| + 3) ≤ Real.log (|t| + 3) := by
    unfold vkF
    have hll_le : Real.log (Real.log (|t| + 3)) ≤ Real.log (|t| + 3) := by
      have := Real.log_le_sub_one_of_pos hlog_pos
      linarith
    have hll_pos : 0 < Real.log (Real.log (|t| + 3)) := Real.log_pos hlog_gt1
    have h1 : (Real.log (Real.log (|t| + 3))) ^ ((1 : ℝ) / 3) ≤
        (Real.log (|t| + 3)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (le_of_lt hll_pos) hll_le (by norm_num)
    calc (Real.log (|t| + 3)) ^ ((2 : ℝ) / 3) * (Real.log (Real.log (|t| + 3))) ^ ((1 : ℝ) / 3)
        ≤ (Real.log (|t| + 3)) ^ ((2 : ℝ) / 3) * (Real.log (|t| + 3)) ^ ((1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (le_of_lt hlog_pos) _)
      _ = (Real.log (|t| + 3)) ^ (((2 : ℝ) / 3) + ((1 : ℝ) / 3)) :=
          (Real.rpow_add hlog_pos _ _).symm
      _ = Real.log (|t| + 3) := by norm_num
  unfold vkHalfWidth
  have hmin1 : min (delta0 hVK_proved) (cVK hVK_proved) / Real.log (|t| + 3) ≤ delta0 hVK_proved := by
    calc min (delta0 hVK_proved) (cVK hVK_proved) / Real.log (|t| + 3)
        ≤ delta0 hVK_proved / Real.log (|t| + 3) :=
          div_le_div_of_nonneg_right (min_le_left _ _) (le_of_lt hlog_pos)
      _ ≤ delta0 hVK_proved / 1 :=
          div_le_div_of_nonneg_left (le_of_lt (hdelta0 hVK_proved)) (by norm_num) (le_of_lt hlog_gt1)
      _ = delta0 hVK_proved := div_one _
  have hmin2 : min (delta0 hVK_proved) (cVK hVK_proved) / Real.log (|t| + 3) ≤
      cVK hVK_proved / vkF (|t| + 3) := by
    calc min (delta0 hVK_proved) (cVK hVK_proved) / Real.log (|t| + 3)
        ≤ cVK hVK_proved / Real.log (|t| + 3) :=
          div_le_div_of_nonneg_right (min_le_right _ _) (le_of_lt hlog_pos)
      _ ≤ cVK hVK_proved / vkF (|t| + 3) :=
          div_le_div_of_nonneg_left (le_of_lt (hcVK hVK_proved)) (vkF_pos ht3) hvk_le
  have hmin : min (delta0 hVK_proved) (cVK hVK_proved) / Real.log (|t| + 3) ≤
      min (delta0 hVK_proved) (cVK hVK_proved / vkF (|t| + 3)) := le_min hmin1 hmin2
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hmin (by norm_num)

/-- Holomorphic `1/ζ` in the half-width VK region (with removable singularity `0` at `s = 1`). -/
noncomputable def invZeta (w : ℂ) : ℂ :=
  if w = 1 then 0 else (riemannZeta w)⁻¹

lemma invZeta_eq_inv {w : ℂ} (hw : w ≠ 1) : invZeta w = (riemannZeta w)⁻¹ :=
  if_neg hw

lemma invZeta_one : invZeta 1 = 0 := if_pos rfl

/-- `invZeta` is differentiable at every point in the open half-width VK region, including `1`. -/
lemma differentiableAt_invZeta {w : ℂ} (hw : 1 - vkHalfWidth w.im < w.re) :
    DifferentiableAt ℂ invZeta w := by
  by_cases hw1 : w = 1
  · subst hw1
    -- Near 1, `invZeta z = (z - 1) / ((z - 1) * riemannZeta z)` where `(z - 1) * riemannZeta z → 1`.
    have hres : Tendsto (fun z : ℂ => (z - 1) * riemannZeta z) (𝓝[≠] 1) (𝓝 1) :=
      riemannZeta_residue_one
    have hinv_tendsto : Tendsto invZeta (𝓝[≠] 1) (𝓝 0) := by
      have h1 : Tendsto (fun z : ℂ => (z - 1) / ((z - 1) * riemannZeta z)) (𝓝[≠] 1) (𝓝 (0 / 1)) := by
        refine Tendsto.div ?_ hres one_ne_zero
        have : Tendsto (fun z : ℂ => z - 1) (𝓝 1) (𝓝 (1 - 1)) :=
          (continuous_id.sub continuous_const).continuousAt
        simpa using this.mono_left nhdsWithin_le_nhds
      rw [zero_div] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [invZeta_eq_inv hz]
      have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
      field_simp [hz1]
    have hcont : ContinuousAt invZeta 1 := by
      rw [ContinuousAt, Metric.tendsto_nhds_nhds]
      intro ε hε
      obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp hinv_tendsto ε hε
      refine ⟨δ, hδ, fun z hz => ?_⟩
      by_cases hz1 : z = 1
      · subst hz1; simpa [invZeta_one] using hε
      · simpa [invZeta_one] using h hz1 hz
    let U : Set ℂ := {z : ℂ | 1 - vkHalfWidth 1 < z.re ∧ |z.im| < 1}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    have h1U : (1 : ℂ) ∈ U := by
      simp [U, vkHalfWidth_pos 1]
    have hdiff_on : DifferentiableOn ℂ invZeta (U \ {1}) := by
      intro z ⟨⟨hre, him⟩, hz1⟩
      have hz1' : z ≠ 1 := by simpa using hz1
      have hvk_le : vkHalfWidth 1 ≤ vkHalfWidth z.im :=
        vkHalfWidth_anti (by simpa using le_of_lt him)
      have hne0 : riemannZeta z ≠ 0 := riemannZeta_ne_zero_in_vkHalf (by linarith)
      have hEq : invZeta =ᶠ[𝓝 z] fun s => (riemannZeta s)⁻¹ := by
        filter_upwards [isOpen_ne.mem_nhds hz1'] with s hs
        exact invZeta_eq_inv hs
      exact (((differentiableAt_riemannZeta hz1').inv hne0).congr_of_eventuallyEq hEq).differentiableWithinAt
    have hdiff_U : DifferentiableOn ℂ invZeta U :=
      (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (hU_open.mem_nhds h1U)).mp
        ⟨hdiff_on, hcont⟩
    exact hdiff_U.differentiableAt (hU_open.mem_nhds h1U)
  · have hne0 : riemannZeta w ≠ 0 := riemannZeta_ne_zero_in_vkHalf (le_of_lt hw)
    have hEq : invZeta =ᶠ[𝓝 w] fun s => (riemannZeta s)⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hw1] with s hs
      exact invZeta_eq_inv hs
    exact ((differentiableAt_riemannZeta hw1).inv hne0).congr_of_eventuallyEq hEq

/-- Derivative of `u ↦ Real.log ‖g u‖` for a complex-differentiable nonvanishing `g : ℝ → ℂ`. -/
lemma hasDerivAt_log_norm_of_hasDerivAt {g : ℝ → ℂ} {g' : ℂ} {u : ℝ}
    (hg : HasDerivAt g g' u) (hne : g u ≠ 0) :
    HasDerivAt (fun x => Real.log ‖g x‖) (g' / g u).re u := by
  have hnorm_pos : 0 < ‖g u‖ := norm_pos_iff.mpr hne
  have hsq_pos : 0 < ‖g u‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hre : HasDerivAt (fun x => (g x).re) g'.re u := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hg
  have him : HasDerivAt (fun x => (g x).im) g'.im u := Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hg
  have hsq : HasDerivAt (fun x => (g x).re ^ 2 + (g x).im ^ 2)
      (2 * (g u).re * g'.re + 2 * (g u).im * g'.im) u := by
    have h1 := hre.pow 2
    have h2 := him.pow 2
    have h3 : HasDerivAt (fun x => (g x).re ^ 2 + (g x).im ^ 2)
        (2 * (g u).re ^ 1 * g'.re + 2 * (g u).im ^ 1 * g'.im) u := h1.add h2
    convert h3 using 1
    ring
  have hsq_eq : (fun x => (g x).re ^ 2 + (g x).im ^ 2) = (fun x => ‖g x‖ ^ 2) := by
    ext x; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hsq_eq] at hsq
  have hlog := hsq.log hsq_pos.ne'
  have hhalf := hlog.const_mul (1 / 2 : ℝ)
  have hfn_eq : (fun x => (1 / 2 : ℝ) * Real.log (‖g x‖ ^ 2)) =ᶠ[𝓝 u] (fun x => Real.log ‖g x‖) := by
    filter_upwards [hg.continuousAt.eventually_ne hne] with x hx
    rw [Real.log_pow]; ring
  have hval : (1 / 2 : ℝ) * ((2 * (g u).re * g'.re + 2 * (g u).im * g'.im) / ‖g u‖ ^ 2) =
      (g' / g u).re := by
    rw [Complex.div_re, ← Complex.sq_norm]
    field_simp [hsq_pos.ne']
  rw [hval] at hhalf
  exact hhalf.congr_of_eventuallyEq hfn_eq.symm

/-- Half-width VK region bound for `invZeta`:
`‖invZeta w‖ ≤ C₁ * exp(C₁ * (log(|w.im| + 2))^(1/2))` for `1 - vkHalfWidth w.im ≤ w.re ≤ 4`. -/
theorem invZeta_VK_bound :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ w : ℂ,
      1 - vkHalfWidth w.im ≤ w.re → w.re ≤ 4 →
      ‖invZeta w‖ ≤ C₁ * Real.exp (C₁ * (Real.log (|w.im| + 2)) ^ ((1 : ℝ) / 2)) := by
  obtain ⟨C, hC_pos, hB⟩ := Goldbach.ZetaVKBounds.zeta_VK_region_bounds_proved hVK_proved
  -- Compact set `K = {z | 1 - vkHalfWidth z.im ≤ z.re ≤ 4 ∧ |z.im| ≤ 1}`: `invZeta` is continuous hence bounded.
  have hcont_vkHalf : Continuous vkHalfWidth := by
    unfold vkHalfWidth
    refine continuous_const.mul (continuous_const.min (continuous_const.div ?_ (fun t => (vkF_pos (by linarith [abs_nonneg t])).ne')))
    unfold vkF
    have hlog_pos : ∀ t : ℝ, 0 < Real.log (|t| + 3) := fun t =>
      Real.log_pos (by linarith [abs_nonneg t])
    have hlog_gt1 : ∀ t : ℝ, 1 < Real.log (|t| + 3) := fun t => by
      have : Real.exp 1 < |t| + 3 :=
        lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3))
          (by linarith [abs_nonneg t])
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) this
    have h1 : Continuous (fun t : ℝ => Real.log (|t| + 3)) :=
      (continuous_abs.add continuous_const).log (fun t => by change |t| + 3 ≠ 0; linarith [abs_nonneg t])
    have h2 : Continuous (fun t : ℝ => Real.log (Real.log (|t| + 3))) :=
      h1.log (fun t => (hlog_pos t).ne')
    exact (h1.rpow_const (fun t => Or.inl (hlog_pos t).ne')).mul
      (h2.rpow_const (fun t => Or.inl (Real.log_pos (hlog_gt1 t)).ne'))
  let K : Set ℂ := {z : ℂ | 1 - vkHalfWidth z.im ≤ z.re ∧ z.re ≤ 4 ∧ |z.im| ≤ 1}
  have hK_compact : IsCompact K := by
    let B : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I) ''
      (Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc (-1 : ℝ) 1)
    have hB_compact : IsCompact B :=
      (isCompact_Icc.prod isCompact_Icc).image
        ((Complex.continuous_ofReal.comp continuous_fst).add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
    have hK_sub : K ⊆ B := by
      intro z ⟨h1, h2, h3⟩
      refine ⟨(z.re, z.im), ⟨⟨?_, h2⟩, abs_le.mp h3⟩, Complex.re_add_im z⟩
      have := vkHalfWidth_le_quarter z.im; linarith
    have hK_closed : IsClosed K :=
      (isClosed_le (continuous_const.sub (hcont_vkHalf.comp Complex.continuous_im)) Complex.continuous_re).inter
        ((isClosed_le Complex.continuous_re continuous_const).inter
          (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))
    exact hB_compact.of_isClosed_subset hK_closed hK_sub
  have hK_cont : ContinuousOn invZeta K := by
    intro z hz
    by_cases hz1 : z = 1
    · subst hz1
      exact (differentiableAt_invZeta (by simp [vkHalfWidth_pos 0])).continuousAt.continuousWithinAt
    · have hne0 : riemannZeta z ≠ 0 := riemannZeta_ne_zero_in_vkHalf hz.1
      have hEq : invZeta =ᶠ[𝓝 z] fun s => (riemannZeta s)⁻¹ := by
        filter_upwards [isOpen_ne.mem_nhds hz1] with s hs
        exact invZeta_eq_inv hs
      exact (((differentiableAt_riemannZeta hz1).inv hne0).congr_of_eventuallyEq hEq).continuousAt.continuousWithinAt
  obtain ⟨M_box, hM_box⟩ := hK_compact.exists_bound_of_continuousOn hK_cont
  have hinv_right : ∀ w : ℂ, 1 < w.re → ‖(riemannZeta w)⁻¹‖ ≤ 2 + 1 / (w.re - 1) := by
    intro w hw
    have h1 := Goldbach.ZetaVK.inv_norm_riemannZeta_le hw
    rw [norm_inv]
    linarith [h1]
  have hll4_pos : 0 < (Real.log (Real.log 4)) ^ ((1 : ℝ) / 3) := by
    have hlog4_gt1 : 1 < Real.log 4 := by
      have : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) this
    exact Real.rpow_pos_of_pos (Real.log_pos hlog4_gt1) _
  set K_ll := 2 * cVK hVK_proved / (Real.log (Real.log 4)) ^ ((1 : ℝ) / 3)
  set C₁ := max (max 4 |M_box|) (10 * C * (1 + K_ll) + 10)
  refine ⟨C₁, by positivity, fun w hlo hhi => ?_⟩
  have hC₁_ge4 : 4 ≤ C₁ := le_trans (le_max_left 4 |M_box|) (le_max_left _ _)
  have hC₁_geM : |M_box| ≤ C₁ := le_trans (le_max_right 4 |M_box|) (le_max_left _ _)
  have hC₁_pos : 0 < C₁ := by linarith
  have hlog2_pos : 0 < Real.log (|w.im| + 2) :=
    Real.log_pos (by linarith [abs_nonneg w.im])
  have hexp_ge1 : 1 ≤ Real.exp (C₁ * (Real.log (|w.im| + 2)) ^ ((1 : ℝ) / 2)) :=
    Real.one_le_exp (by positivity)
  by_cases ht1 : |w.im| ≤ 1
  · have hmemK : w ∈ K := ⟨hlo, hhi, ht1⟩
    calc ‖invZeta w‖ ≤ M_box := hM_box w hmemK
      _ ≤ |M_box| := le_abs_self _
      _ ≤ C₁ := hC₁_geM
      _ ≤ C₁ * Real.exp (C₁ * (Real.log (|w.im| + 2)) ^ ((1 : ℝ) / 2)) :=
          le_mul_of_one_le_right hC₁_pos.le hexp_ge1
  · push Not at ht1
    set t := w.im
    set σ₀ := 1 + 1 / Real.log (|t| + 2)
    have hσ₀_gt1 : 1 < σ₀ := by linarith [div_pos one_pos hlog2_pos]
    have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log (|t| + 2) := by
      have h2 : Real.exp (1 / 2) ≤ |t| + 2 := by
        have : Real.exp (1 / 2 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
        linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h2
    have hσ₀_le4 : σ₀ ≤ 4 := by
      have : 1 / Real.log (|t| + 2) ≤ 2 := by rw [div_le_iff₀ hlog2_pos]; linarith
      linarith
    have hw1 : w ≠ 1 := by
      intro h; have : t = 0 := by change w.im = 0; rw [h]; simp
      rw [this] at ht1; norm_num at ht1
    rw [invZeta_eq_inv hw1]
    set u := (Real.log (|t| + 2)) ^ ((1 : ℝ) / 2)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hlog2_pos _
    have hu_sq : u ^ 2 = Real.log (|t| + 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hlog2_pos)]; norm_num
    by_cases hre_ge : σ₀ ≤ w.re
    · have hgt1 : 1 < w.re := lt_of_lt_of_le hσ₀_gt1 hre_ge
      have hbd := hinv_right w hgt1
      have hinv_le : 1 / (w.re - 1) ≤ Real.log (|t| + 2) := by
        have hsub : 1 / Real.log (|t| + 2) ≤ w.re - 1 := by linarith
        have h1 := one_div_le_one_div_of_le (div_pos one_pos hlog2_pos) hsub
        rwa [one_div_one_div] at h1
      have hexp : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
        have h3 := Real.sum_le_exp_of_nonneg (le_of_lt hu_pos) 3
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h3
        simp only [Nat.factorial, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at h3
        linarith only [h3]
      have hexp2 : Real.exp u ≤ Real.exp (C₁ * u) :=
        Real.exp_le_exp.mpr (by nlinarith)
      nlinarith
    · push Not at hre_ge
      let g : ℝ → ℂ := fun x => (x : ℂ) + (t : ℂ) * I
      have hg_ne1 : ∀ x : ℝ, g x ≠ 1 := by
        intro x h
        have h1 := congrArg Complex.im h
        simp [g] at h1
        rw [h1] at ht1; norm_num at ht1
      have hg_deriv : ∀ x : ℝ, HasDerivAt (fun y => riemannZeta (g y))
          (deriv riemannZeta (g x)) x := by
        intro x
        have hd1 : HasDerivAt g 1 x := by
          have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
          have h2 := h1.add (hasDerivAt_const x ((t : ℂ) * I))
          rw [add_zero] at h2
          exact h2
        have hcomp := ((differentiableAt_riemannZeta (hg_ne1 x)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x hd1
        simpa [Function.comp_def] using hcomp
      have hderiv_bd : ∀ x ∈ Set.Icc w.re σ₀,
          ‖(deriv riemannZeta (g x) / riemannZeta (g x)).re‖ ≤ 3 * C * Real.log (|t| + 2) := by
        intro x hx
        have hgx_re : (g x).re = x := by simp [g]
        have hgx_im : (g x).im = t := by simp [g]
        have hB_x := (hB (g x) (by rw [hgx_re, hgx_im]; unfold vkHalfWidth at hlo; linarith [hx.1])
          (by rw [hgx_re]; linarith [hx.2]) (hg_ne1 x)).2
        rw [hgx_im] at hB_x
        have hnorm_ge1 : 1 ≤ ‖g x - 1‖ := by
          have h1 : |t| ≤ ‖g x - 1‖ := by
            have := Complex.abs_im_le_norm (g x - 1)
            simpa [g] using this
          linarith
        have hinv_le1 : 1 / ‖g x - 1‖ ≤ 1 := div_le_one_of_le₀ hnorm_ge1 (by positivity)
        calc ‖(deriv riemannZeta (g x) / riemannZeta (g x)).re‖
            ≤ ‖deriv riemannZeta (g x) / riemannZeta (g x)‖ := Complex.abs_re_le_norm _
          _ ≤ C * (Real.log (|t| + 2) + 1 / ‖g x - 1‖) := hB_x
          _ ≤ C * (Real.log (|t| + 2) + 1) := by nlinarith
          _ ≤ 3 * C * Real.log (|t| + 2) := by nlinarith
      have hmvt : ‖Real.log ‖riemannZeta (g σ₀)‖ - Real.log ‖riemannZeta (g w.re)‖‖ ≤
          (3 * C * Real.log (|t| + 2)) * ‖σ₀ - w.re‖ := by
        refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun x => Real.log ‖riemannZeta (g x)‖)
          (f' := fun x => (deriv riemannZeta (g x) / riemannZeta (g x)).re)
          (s := Set.Icc w.re σ₀) (C := 3 * C * Real.log (|t| + 2)) ?_ ?_ (convex_Icc _ _)
          ⟨le_refl _, le_of_lt hre_ge⟩ ⟨le_of_lt hre_ge, le_refl _⟩
        · intro x hx
          have hne : riemannZeta (g x) ≠ 0 :=
            riemannZeta_ne_zero_in_vkHalf (by simp [g]; linarith [hx.1])
          exact (hasDerivAt_log_norm_of_hasDerivAt (hg_deriv x) hne).hasDerivWithinAt
        · intro x hx
          exact hderiv_bd x hx
      have hgw : g w.re = w := Complex.re_add_im w
      rw [hgw] at hmvt
      have hdiff_nn : 0 ≤ σ₀ - w.re := by linarith
      rw [Real.norm_of_nonneg hdiff_nn, Real.norm_eq_abs] at hmvt
      have hlog_sub : -Real.log ‖riemannZeta w‖ ≤
          -Real.log ‖riemannZeta (g σ₀)‖ + (3 * C * Real.log (|t| + 2)) * (σ₀ - w.re) := by
        linarith [(abs_le.mp hmvt).2]
      have hσ₀_inv : ‖(riemannZeta (g σ₀))⁻¹‖ ≤ 2 + Real.log (|t| + 2) := by
        have h1 := hinv_right (g σ₀) (by simp [g, hσ₀_gt1])
        have hre : (g σ₀).re - 1 = 1 / Real.log (|t| + 2) := by simp [g, σ₀]
        rw [hre, one_div_one_div] at h1
        exact h1
      have hζσ₀_pos : 0 < ‖riemannZeta (g σ₀)‖ :=
        norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by simp [g, hσ₀_gt1]))
      have hζw_pos : 0 < ‖riemannZeta w‖ :=
        norm_pos_iff.mpr (riemannZeta_ne_zero_in_vkHalf hlo)
      have hlog_σ₀ : -Real.log ‖riemannZeta (g σ₀)‖ ≤ Real.log (2 + Real.log (|t| + 2)) := by
        rw [← Real.log_inv, ← norm_inv]
        exact Real.log_le_log (inv_pos.mpr hζσ₀_pos |> fun h => by rwa [norm_inv]) hσ₀_inv
      have hlen : (σ₀ - w.re) * Real.log (|t| + 2) ≤ 1 + K_ll * u := by
        have hσ_sub : σ₀ - w.re ≤ 1 / Real.log (|t| + 2) + (1 / 2 : ℝ) * (cVK hVK_proved / vkF (|t| + 3)) := by
          have h1 : vkHalfWidth t ≤ (1 / 2 : ℝ) * (cVK hVK_proved / vkF (|t| + 3)) := by
            unfold vkHalfWidth; linarith [min_le_right (delta0 hVK_proved) (cVK hVK_proved / vkF (|t| + 3))]
          linarith
        have hterm1 : (1 / Real.log (|t| + 2)) * Real.log (|t| + 2) = 1 :=
          one_div_mul_cancel hlog2_pos.ne'
        have hlog3_le : Real.log (|t| + 3) ≤ 2 * Real.log (|t| + 2) := by
          have hsq : |t| + 3 ≤ (|t| + 2) ^ 2 := by nlinarith [abs_nonneg t]
          calc Real.log (|t| + 3) ≤ Real.log ((|t| + 2) ^ 2) :=
                Real.log_le_log (by linarith [abs_nonneg t]) hsq
            _ = 2 * Real.log (|t| + 2) := by rw [Real.log_pow]; ring
        have hlog3_ge : Real.log (|t| + 2) ≤ Real.log (|t| + 3) :=
          Real.log_le_log (by linarith [abs_nonneg t]) (by linarith)
        have hll_ge : (Real.log (Real.log 4)) ^ ((1 : ℝ) / 3) ≤
            (Real.log (Real.log (|t| + 3))) ^ ((1 : ℝ) / 3) := by
          refine Real.rpow_le_rpow (le_of_lt (Real.log_pos (by
            have : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
            simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) this))) ?_ (by norm_num)
          exact Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by linarith))
        have hdiv_le : Real.log (|t| + 2) / vkF (|t| + 3) ≤
            (Real.log (|t| + 2)) ^ ((1 : ℝ) / 3) / (Real.log (Real.log 4)) ^ ((1 : ℝ) / 3) := by
          unfold vkF
          have h1 : (Real.log (|t| + 2)) ^ ((2 : ℝ) / 3) * (Real.log (Real.log 4)) ^ ((1 : ℝ) / 3) ≤
              (Real.log (|t| + 3)) ^ ((2 : ℝ) / 3) * (Real.log (Real.log (|t| + 3))) ^ ((1 : ℝ) / 3) :=
            mul_le_mul (Real.rpow_le_rpow hlog2_pos.le hlog3_ge (by norm_num)) hll_ge hll4_pos.le
              (Real.rpow_nonneg (by linarith) _)
          have h2 : Real.log (|t| + 2) / ((Real.log (|t| + 2)) ^ ((2 : ℝ) / 3) * (Real.log (Real.log 4)) ^ ((1 : ℝ) / 3))
              = (Real.log (|t| + 2)) ^ ((1 : ℝ) / 3) / (Real.log (Real.log 4)) ^ ((1 : ℝ) / 3) := by
            rw [div_mul_eq_div_div, ← Real.rpow_one_sub' hlog2_pos.le (by norm_num : (1 : ℝ) - 2 / 3 ≠ 0)]
            norm_num
          rw [← h2]
          exact div_le_div_of_nonneg_left hlog2_pos.le (by positivity) h1
        have hrpow_le : (Real.log (|t| + 2)) ^ ((1 : ℝ) / 3) ≤ 2 * u := by
          by_cases h1 : 1 ≤ Real.log (|t| + 2)
          · calc (Real.log (|t| + 2)) ^ ((1 : ℝ) / 3) ≤ u :=
                  Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
              _ ≤ 2 * u := by linarith
          · push Not at h1
            have hle1 : (Real.log (|t| + 2)) ^ ((1 : ℝ) / 3) ≤ 1 :=
              Real.rpow_le_one hlog2_pos.le h1.le (by norm_num)
            have hu_ge : (1 / 2 : ℝ) ≤ u := by
              have hsq' : (1 / 2 : ℝ) ^ 2 ≤ u ^ 2 := by rw [hu_sq]; linarith
              nlinarith
            linarith
        have hterm2 : (1 / 2 : ℝ) * (cVK hVK_proved / vkF (|t| + 3)) * Real.log (|t| + 2) ≤ K_ll * u := by
          have hc_pos := hcVK hVK_proved
          calc (1 / 2 : ℝ) * (cVK hVK_proved / vkF (|t| + 3)) * Real.log (|t| + 2)
              = (cVK hVK_proved / 2) * (Real.log (|t| + 2) / vkF (|t| + 3)) := by ring
            _ ≤ (cVK hVK_proved / 2) * ((Real.log (|t| + 2)) ^ ((1 : ℝ) / 3) / (Real.log (Real.log 4)) ^ ((1 : ℝ) / 3)) :=
                mul_le_mul_of_nonneg_left hdiv_le (by positivity)
            _ ≤ (cVK hVK_proved / 2) * (2 * u / (Real.log (Real.log 4)) ^ ((1 : ℝ) / 3)) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrpow_le hll4_pos.le) (by positivity)
            _ ≤ K_ll * u := by
                have : (cVK hVK_proved / 2) * (2 * u / (Real.log (Real.log 4)) ^ ((1 : ℝ) / 3)) =
                    (cVK hVK_proved / (Real.log (Real.log 4)) ^ ((1 : ℝ) / 3)) * u := by ring
                rw [this]
                have : cVK hVK_proved / (Real.log (Real.log 4)) ^ ((1 : ℝ) / 3) ≤ K_ll := by
                  unfold K_ll
                  exact div_le_div_of_nonneg_right (by linarith) hll4_pos.le
                exact mul_le_mul_of_nonneg_right this hu_pos.le
        calc (σ₀ - w.re) * Real.log (|t| + 2)
            ≤ (1 / Real.log (|t| + 2) + (1 / 2 : ℝ) * (cVK hVK_proved / vkF (|t| + 3))) * Real.log (|t| + 2) :=
              mul_le_mul_of_nonneg_right hσ_sub hlog2_pos.le
          _ = (1 / Real.log (|t| + 2)) * Real.log (|t| + 2) +
                (1 / 2 : ℝ) * (cVK hVK_proved / vkF (|t| + 3)) * Real.log (|t| + 2) := by ring
          _ ≤ 1 + K_ll * u := by linarith
      have hu_ge_half : (1 / 2 : ℝ) ≤ u := by
        have : (1 / 2 : ℝ) ^ 2 ≤ u ^ 2 := by rw [hu_sq]; linarith
        nlinarith
      have hlog_bd : Real.log (2 + Real.log (|t| + 2)) ≤ 6 * u := by
        have h2 : 2 + Real.log (|t| + 2) ≤ (2 + u) ^ 2 := by rw [← hu_sq]; nlinarith
        calc Real.log (2 + Real.log (|t| + 2)) ≤ Real.log ((2 + u) ^ 2) :=
              Real.log_le_log (by linarith) h2
          _ = 2 * Real.log (2 + u) := by rw [Real.log_pow]; ring
          _ ≤ 2 * (2 + u - 1) := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 2 + u)]
          _ ≤ 6 * u := by linarith
      have hfinal_log : Real.log ‖(riemannZeta w)⁻¹‖ ≤ C₁ * u := by
        rw [norm_inv, Real.log_inv]
        have hC₁_big : 10 * C * (1 + K_ll) + 10 ≤ C₁ := le_max_right _ _
        have h1 : (3 * C * Real.log (|t| + 2)) * (σ₀ - w.re) ≤ 3 * C * (1 + K_ll * u) := by
          have : (3 * C * Real.log (|t| + 2)) * (σ₀ - w.re) = 3 * C * ((σ₀ - w.re) * Real.log (|t| + 2)) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hlen (by positivity)
        have h2 : 3 * C * (1 + K_ll * u) ≤ (6 * C + 3 * C * K_ll) * u := by
          nlinarith only [hC_pos, hu_ge_half]
        have hK_nn : 0 ≤ K_ll := by unfold K_ll; exact div_nonneg (by linarith [hcVK hVK_proved]) hll4_pos.le
        have h3 : (6 * C + 3 * C * K_ll + 6) * u ≤ C₁ * u :=
          mul_le_mul_of_nonneg_right (by nlinarith only [hC₁_big, hC_pos, hK_nn]) hu_pos.le
        linarith only [hlog_sub, hlog_σ₀, hlog_bd, h1, h2, h3]
      calc ‖(riemannZeta w)⁻¹‖ = Real.exp (Real.log ‖(riemannZeta w)⁻¹‖) :=
            (Real.exp_log (by rw [norm_inv]; exact inv_pos.mpr hζw_pos)).symm
        _ ≤ Real.exp (C₁ * u) := Real.exp_le_exp.mpr hfinal_log
        _ ≤ C₁ * Real.exp (C₁ * u) :=
            le_mul_of_one_le_left (Real.exp_pos _).le (le_trans (by norm_num) hC₁_ge4)

/-! ## Section 2: Rectangle Cauchy Residue and Smoothed Perron Kernel -/

/-- Counterclockwise boundary integral of `f` around the rectangle `[a, b] × [-T, T]`. -/
noncomputable def rectBoundary (f : ℂ → ℂ) (a b T : ℝ) : ℂ :=
  (∫ x in a..b, f ((x : ℂ) - T * I)) - (∫ x in a..b, f ((x : ℂ) + T * I)) +
    I * (∫ y in (-T)..T, f ((b : ℂ) + y * I)) - I * (∫ y in (-T)..T, f ((a : ℂ) + y * I))

lemma rectBoundary_eq_zero_of_differentiableOn {f : ℂ → ℂ} {a b T : ℝ}
    (hf : DifferentiableOn ℂ f (Set.uIcc a b ×ℂ Set.uIcc (-T) T)) :
    rectBoundary f a b T = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (a - T * I) (b + T * I)
    (by simpa [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im] using hf)
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, zero_sub, add_zero, zero_add, smul_eq_mul,
    Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at h
  unfold rectBoundary
  linear_combination h

/-- Elementary integral `∫_{-T}^T 1 / (r + y * I) dy = 2 * arctan(T / r)` for `r > 0`. -/
lemma integral_inv_add_mul_I {r T : ℝ} (hr : 0 < r) :
    ∫ y in (-T)..T, (1 : ℂ) / ((r : ℂ) + (y : ℂ) * I) = ((2 * Real.arctan (T / r) : ℝ) : ℂ) := by
  have h1 : ∀ y : ℝ, (1 : ℂ) / ((r : ℂ) + (y : ℂ) * I) =
      ((r / (r ^ 2 + y ^ 2) : ℝ) : ℂ) + (((-y / (r ^ 2 + y ^ 2) : ℝ) : ℂ) * I) := by
    intro y
    have hden : (r : ℂ) + (y : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hden_r : (r ^ 2 + y ^ 2 : ℝ) ≠ 0 := by positivity
    have hden_c : ((r ^ 2 + y ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_r
    rw [div_eq_iff hden]
    push_cast
    field_simp [hden_c]
    ring_nf
    simp [Complex.I_sq]
    rw [← add_mul, mul_inv_cancel₀ (by exact_mod_cast hden_r)]
  simp_rw [h1]
  have hre_cont : Continuous (fun y : ℝ => r / (r ^ 2 + y ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun y => by positivity)
  have him_cont : Continuous (fun y : ℝ => -y / (r ^ 2 + y ^ 2)) :=
    continuous_neg.div (continuous_const.add (continuous_id.pow 2)) (fun y => by positivity)
  rw [intervalIntegral.integral_add
    (f := fun y : ℝ => ((r / (r ^ 2 + y ^ 2) : ℝ) : ℂ))
    (g := fun y : ℝ => (((-y / (r ^ 2 + y ^ 2) : ℝ) : ℂ) * I))
    ((Complex.continuous_ofReal.comp hre_cont).intervalIntegrable _ _)
    (((Complex.continuous_ofReal.comp him_cont).mul continuous_const).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
  have him_zero : ∫ y in (-T)..T, -y / (r ^ 2 + y ^ 2) = 0 := by
    have hodd : ∀ y : ℝ, -(-y) / (r ^ 2 + (-y) ^ 2) = -(-y / (r ^ 2 + y ^ 2)) := by
      intro y; ring
    have hsub := intervalIntegral.integral_comp_neg (f := fun y : ℝ => -y / (r ^ 2 + y ^ 2)) (a := -T) (b := T)
    simp_rw [hodd, intervalIntegral.integral_neg] at hsub
    rw [neg_neg] at hsub
    linarith
  have hre_val : ∫ y in (-T)..T, r / (r ^ 2 + y ^ 2) = 2 * Real.arctan (T / r) := by
    have hderiv : ∀ y ∈ Set.uIcc (-T) T,
        HasDerivAt (fun x : ℝ => Real.arctan (x / r)) (r / (r ^ 2 + y ^ 2)) y := by
      intro y _
      have hd := (Real.hasDerivAt_arctan (y / r)).comp y ((hasDerivAt_id y).div_const r)
      have hval : 1 / (1 + (y / r) ^ 2) * (1 / r) = r / (r ^ 2 + y ^ 2) := by
        have hden : r ^ 2 + y ^ 2 ≠ 0 := by positivity
        field_simp [hr.ne', hden]
      rw [hval] at hd
      exact hd
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hre_cont.intervalIntegrable _ _)]
    rw [neg_div, Real.arctan_neg]
    ring
  rw [him_zero, hre_val]
  simp

/-- Elementary integral `∫_a^b (1/(x - c - T*I) - 1/(x - c + T*I)) dx = 2 * I * (arctan((b-c)/T) + arctan((c-a)/T))`. -/
lemma integral_horiz_pole {a b c T : ℝ} (hT : 0 < T) :
    (∫ x in a..b, (1 : ℂ) / ((x : ℂ) - c - T * I)) - (∫ x in a..b, (1 : ℂ) / ((x : ℂ) - c + T * I)) =
      2 * I * ((Real.arctan ((b - c) / T) + Real.arctan ((c - a) / T) : ℝ) : ℂ) := by
  have hc1 : Continuous (fun x : ℝ => (1 : ℂ) / ((x : ℂ) - c - T * I)) :=
    continuous_const.div
      ((Complex.continuous_ofReal.sub continuous_const).sub continuous_const)
      (fun x h => by have := congrArg Complex.im h; simp at this; linarith)
  have hc2 : Continuous (fun x : ℝ => (1 : ℂ) / ((x : ℂ) - c + T * I)) :=
    continuous_const.div
      ((Complex.continuous_ofReal.sub continuous_const).add continuous_const)
      (fun x h => by have := congrArg Complex.im h; simp at this; linarith)
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  have hpt : ∀ x : ℝ, (1 : ℂ) / ((x : ℂ) - c - T * I) - (1 : ℂ) / ((x : ℂ) - c + T * I) =
      2 * I * (((T / ((x - c) ^ 2 + T ^ 2) : ℝ) : ℂ)) := by
    intro x
    have h1 : (x : ℂ) - c - T * I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have h2 : (x : ℂ) - c + T * I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have h3 : ((x - c) ^ 2 + T ^ 2 : ℝ) ≠ 0 := by positivity
    rw [div_sub_div _ _ h1 h2]
    have hprod : ((x : ℂ) - c - T * I) * ((x : ℂ) - c + T * I) = (((x - c) ^ 2 + T ^ 2 : ℝ) : ℂ) := by
      push_cast; ring_nf; simp [Complex.I_sq]
    rw [hprod]
    push_cast
    field_simp [show ((x - c) ^ 2 + T ^ 2 : ℂ) ≠ 0 from by exact_mod_cast h3]
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  congr 1
  have hre_cont : Continuous (fun x : ℝ => T / ((x - c) ^ 2 + T ^ 2)) :=
    continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const)
      (fun x => by positivity)
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ => Real.arctan ((y - c) / T)) (T / ((x - c) ^ 2 + T ^ 2)) x := by
    intro x _
    have hd := (Real.hasDerivAt_arctan ((x - c) / T)).comp x
      (((hasDerivAt_id x).sub_const c).div_const T)
    have hval : 1 / (1 + ((x - c) / T) ^ 2) * (1 / T) = T / ((x - c) ^ 2 + T ^ 2) := by
      have hden : (x - c) ^ 2 + T ^ 2 ≠ 0 := by positivity
      field_simp [hT.ne', hden]
      ring
    rw [hval] at hd
    exact hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hre_cont.intervalIntegrable _ _)]
  have hneg : -Real.arctan ((a - c) / T) = Real.arctan ((c - a) / T) := by
    rw [← Real.arctan_neg]; congr 1; ring
  rw [sub_eq_add_neg, hneg]

/-- Boundary integral of `1 / (s - c)` around `[a, b] × [-T, T]` for `a < c < b` and `T > 0`
equals `2 * π * I`. -/
lemma rectBoundary_inv_sub_real {a b c T : ℝ} (hac : a < c) (hcb : c < b) (hT : 0 < T) :
    rectBoundary (fun s : ℂ => (1 : ℂ) / (s - (c : ℂ))) a b T = 2 * Real.pi * I := by
  unfold rectBoundary
  dsimp only
  have h1 : ∀ x : ℝ, (x : ℂ) - T * I - c = (x : ℂ) - c - T * I := fun x => by ring
  have h2 : ∀ x : ℝ, (x : ℂ) + T * I - c = (x : ℂ) - c + T * I := fun x => by ring
  simp_rw [h1, h2]
  rw [integral_horiz_pole hT]
  have hright : ∫ y in (-T)..T, (1 : ℂ) / ((b : ℂ) + y * I - c) =
      ((2 * Real.arctan (T / (b - c)) : ℝ) : ℂ) := by
    have h := integral_inv_add_mul_I (r := b - c) (T := T) (by linarith)
    convert h using 2
    ext y; push_cast; ring
  have hleft : ∫ y in (-T)..T, (1 : ℂ) / ((a : ℂ) + y * I - c) =
      -((2 * Real.arctan (T / (c - a)) : ℝ) : ℂ) := by
    have h := integral_inv_add_mul_I (r := c - a) (T := T) (by linarith)
    have hneg : ∀ y : ℝ, (1 : ℂ) / ((a : ℂ) + y * I - c) =
        -((1 : ℂ) / (((c - a : ℝ) : ℂ) + (-y : ℂ) * I)) := by
      intro y
      simp only [one_div, Complex.ofReal_sub, Complex.ofReal_neg]
      rw [← inv_neg]
      congr 1
      ring
    simp_rw [hneg, intervalIntegral.integral_neg]
    congr 1
    have hsub := intervalIntegral.integral_comp_neg
      (f := fun y : ℝ => (1 : ℂ) / (((c - a : ℝ) : ℂ) + (y : ℂ) * I)) (a := -T) (b := T)
    simp_rw [neg_neg] at hsub
    simpa using hsub.trans h
  rw [hright, hleft]
  have h1 : Real.arctan ((b - c) / T) + Real.arctan (T / (b - c)) = Real.pi / 2 := by
    have hpos : 0 < (b - c) / T := div_pos (by linarith) hT
    have h := Real.arctan_inv_of_pos hpos
    rw [inv_div] at h
    linarith
  have h2 : Real.arctan ((c - a) / T) + Real.arctan (T / (c - a)) = Real.pi / 2 := by
    have hpos : 0 < (c - a) / T := div_pos (by linarith) hT
    have h := Real.arctan_inv_of_pos hpos
    rw [inv_div] at h
    linarith
  have hsum : 2 * (Real.arctan ((b - c) / T) + Real.arctan ((c - a) / T)) +
      2 * Real.arctan (T / (b - c)) + 2 * Real.arctan (T / (c - a)) = 2 * Real.pi := by
    linarith
  have hsum_c : ((2 * (Real.arctan ((b - c) / T) + Real.arctan ((c - a) / T)) +
      2 * Real.arctan (T / (b - c)) + 2 * Real.arctan (T / (c - a)) : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) :=
    congrArg (fun r : ℝ => (r : ℂ)) hsum
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] at hsum_c ⊢
  linear_combination (I : ℂ) * hsum_c

/-- Smoothed Perron kernel `u^{s+1} / (s(s+1))` written via `Complex.exp` for `u > 0`. -/
noncomputable def smoothKernel (u : ℝ) (s : ℂ) : ℂ :=
  Complex.exp ((s + 1) * Real.log u) / (s * (s + 1))

lemma norm_smoothKernel_eq (u : ℝ) (s : ℂ) :
    ‖smoothKernel u s‖ = Real.exp ((s.re + 1) * Real.log u) / (‖s‖ * ‖s + 1‖) := by
  unfold smoothKernel
  rw [norm_div, norm_mul, Complex.norm_exp]
  congr 1
  simp [Complex.add_re, Complex.mul_re]

lemma norm_smoothKernel_le_pos {u σ t : ℝ} (hσ : 0 < σ) :
    ‖smoothKernel u ((σ : ℂ) + t * I)‖ ≤ Real.exp ((σ + 1) * Real.log u) / (σ ^ 2 + t ^ 2) := by
  rw [norm_smoothKernel_eq]
  have hre : ((σ : ℂ) + t * I).re = σ := by simp
  rw [hre]
  refine div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) ?_
  have h1 : Real.sqrt (σ ^ 2 + t ^ 2) ≤ ‖(σ : ℂ) + t * I‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [pow_two]
  have h2 : Real.sqrt (σ ^ 2 + t ^ 2) ≤ ‖(σ : ℂ) + t * I + 1‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]
    refine Real.sqrt_le_sqrt ?_
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.one_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add]
    nlinarith
  have hmul := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg _)
  rwa [Real.mul_self_sqrt (by positivity)] at hmul

lemma norm_smoothKernel_le_neg {u R t : ℝ} (hR : 1 < R) :
    ‖smoothKernel u (((-R : ℝ) : ℂ) + t * I)‖ ≤
      Real.exp ((1 - R) * Real.log u) / ((R - 1) ^ 2 + t ^ 2) := by
  rw [norm_smoothKernel_eq]
  have hre : (((-R : ℝ) : ℂ) + t * I).re + 1 = 1 - R := by simp; ring
  rw [hre]
  refine div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) ?_
  have h1 : Real.sqrt ((R - 1) ^ 2 + t ^ 2) ≤ ‖((-R : ℝ) : ℂ) + t * I‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]
    refine Real.sqrt_le_sqrt ?_
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero,
      zero_add]
    nlinarith
  have h2 : Real.sqrt ((R - 1) ^ 2 + t ^ 2) ≤ ‖((-R : ℝ) : ℂ) + t * I + 1‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]
    refine Real.sqrt_le_sqrt ?_
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.one_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add]
    nlinarith
  have hmul := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg _)
  rwa [Real.mul_self_sqrt (by positivity)] at hmul

lemma integrable_inv_sq_add_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => (1 : ℝ) / (a ^ 2 + t ^ 2)) := by
  have h1 : Integrable (fun t : ℝ => (1 + (t / a) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div ha.ne'
  have h2 : (fun t : ℝ => (1 : ℝ) / (a ^ 2 + t ^ 2)) = fun t => a⁻¹ ^ 2 * (1 + (t / a) ^ 2)⁻¹ := by
    ext t; field_simp [ha.ne']
  rw [h2]
  exact h1.const_mul _

lemma integral_inv_sq_add_sq {a : ℝ} (ha : 0 < a) :
    ∫ t : ℝ, (1 : ℝ) / (a ^ 2 + t ^ 2) = Real.pi / a := by
  have h2 : (fun t : ℝ => (1 : ℝ) / (a ^ 2 + t ^ 2)) = fun t => a⁻¹ ^ 2 * (1 + (t / a) ^ 2)⁻¹ := by
    ext t; field_simp [ha.ne']
  rw [h2, integral_const_mul]
  have hsub : ∫ t : ℝ, (1 + (t / a) ^ 2)⁻¹ = |a| * ∫ t : ℝ, (1 + t ^ 2)⁻¹ := by
    have h := Measure.integral_comp_div (fun t : ℝ => (1 + t ^ 2)⁻¹) a
    simpa [smul_eq_mul] using h
  rw [hsub, abs_of_pos ha, integral_univ_inv_one_add_sq]
  field_simp [ha.ne']

lemma integrable_smoothKernel_pos {u σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun t : ℝ => smoothKernel u ((σ : ℂ) + t * I)) := by
  have hcont : Continuous (fun t : ℝ => smoothKernel u ((σ : ℂ) + t * I)) := by
    unfold smoothKernel
    refine (Complex.continuous_exp.comp (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const).mul continuous_const)).div ?_ ?_
    · exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const)
    · intro t
      refine mul_ne_zero ?_ ?_
      · intro h; have := congrArg Complex.re h; simp at this; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
  refine ((integrable_inv_sq_add_sq hσ).const_mul (Real.exp ((σ + 1) * Real.log u))).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  simpa [div_eq_mul_inv] using norm_smoothKernel_le_pos (u := u) (t := t) hσ

lemma integrable_smoothKernel_neg {u R : ℝ} (hR : 1 < R) :
    Integrable (fun t : ℝ => smoothKernel u (((-R : ℝ) : ℂ) + t * I)) := by
  have hcont : Continuous (fun t : ℝ => smoothKernel u (((-R : ℝ) : ℂ) + t * I)) := by
    unfold smoothKernel
    refine (Complex.continuous_exp.comp (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const).mul continuous_const)).div ?_ ?_
    · exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const)
    · intro t
      refine mul_ne_zero ?_ ?_
      · intro h; have := congrArg Complex.re h; simp at this; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
  refine ((integrable_inv_sq_add_sq (by linarith : 0 < R - 1)).const_mul
    (Real.exp ((1 - R) * Real.log u))).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  simpa [div_eq_mul_inv] using norm_smoothKernel_le_neg (u := u) (t := t) hR

/-- Pointwise bound on `smoothKernel u` on horizontal lines `Im s = ±T` (`T > 0`). -/
lemma norm_smoothKernel_horiz_le {u x T : ℝ} (hT : 0 < T) :
    ‖smoothKernel u ((x : ℂ) + T * I)‖ ≤ Real.exp ((x + 1) * Real.log u) / T ^ 2 ∧
    ‖smoothKernel u ((x : ℂ) - T * I)‖ ≤ Real.exp ((x + 1) * Real.log u) / T ^ 2 := by
  constructor
  · rw [norm_smoothKernel_eq]
    have hre : ((x : ℂ) + T * I).re = x := by simp
    rw [hre]
    refine div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) ?_
    have h1 : T ≤ ‖(x : ℂ) + T * I‖ := by
      have := Complex.abs_im_le_norm ((x : ℂ) + T * I); simpa [abs_of_pos hT] using this
    have h2 : T ≤ ‖(x : ℂ) + T * I + 1‖ := by
      have := Complex.abs_im_le_norm ((x : ℂ) + T * I + 1); simpa [abs_of_pos hT] using this
    nlinarith
  · rw [norm_smoothKernel_eq]
    have hre : ((x : ℂ) - T * I).re = x := by simp
    rw [hre]
    refine div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) ?_
    have h1 : T ≤ ‖(x : ℂ) - T * I‖ := by
      have := Complex.abs_im_le_norm ((x : ℂ) - T * I); simpa [abs_of_pos hT] using this
    have h2 : T ≤ ‖(x : ℂ) - T * I + 1‖ := by
      have := Complex.abs_im_le_norm ((x : ℂ) - T * I + 1); simpa [abs_of_pos hT] using this
    nlinarith

/-- Smoothed Perron kernel identity: for `u > 0` and `σ₁ > 1`,
`∫_{-∞}^∞ smoothKernel u (σ₁ + t*I) dt = 2 * π * max (u - 1) 0`. -/
theorem integral_smoothKernel {u σ₁ : ℝ} (hu : 0 < u) (hσ₁ : 1 < σ₁) :
    ∫ t : ℝ, smoothKernel u ((σ₁ : ℂ) + t * I) =
      2 * Real.pi * (if 1 ≤ u then ((u - 1 : ℝ) : ℂ) else 0) := by
  by_cases hu1 : 1 ≤ u
  · rw [if_pos hu1]
    have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu1
    have hshift : ∀ R : ℝ, 2 < R →
        (∫ t : ℝ, smoothKernel u ((σ₁ : ℂ) + t * I)) -
          (∫ t : ℝ, smoothKernel u (((-R : ℝ) : ℂ) + t * I)) =
        2 * Real.pi * ((u - 1 : ℝ) : ℂ) := by
      intro R hR
      let g : ℂ → ℂ := fun s =>
        if s = 0 then ((u * Real.log u - u + 1 : ℝ) : ℂ)
        else if s = -1 then ((u - 1 - Real.log u : ℝ) : ℂ)
        else smoothKernel u s - (u : ℂ) / s + 1 / (s + 1)
      have hrect : ∀ T : ℝ, 0 < T →
          rectBoundary (smoothKernel u) (-R) σ₁ T = ((u - 1 : ℝ) : ℂ) * (2 * Real.pi * I) := by
        intro T hT
        have hg_diff : DifferentiableOn ℂ g (Set.uIcc (-R) σ₁ ×ℂ Set.uIcc (-T) T) := by
          have hdiff_ne : ∀ z : ℂ, z ≠ 0 → z ≠ -1 → DifferentiableAt ℂ g z := by
            intro z hz0 hz1
            have hEq : g =ᶠ[𝓝 z] fun s => smoothKernel u s - (u : ℂ) / s + 1 / (s + 1) := by
              filter_upwards [Filter.inter_mem (isOpen_ne.mem_nhds hz0) (isOpen_ne.mem_nhds hz1)] with s hs
              have h1 : s ≠ 0 := hs.1
              have h2 : s ≠ -1 := hs.2
              simp [g, h1, h2]
            have hsk : DifferentiableAt ℂ (smoothKernel u) z := by
              unfold smoothKernel
              refine (Complex.differentiableAt_exp.comp z
                (((differentiableAt_id.add (differentiableAt_const _)).mul (differentiableAt_const _)))).div
                (differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const _)))
                (mul_ne_zero hz0 (by intro h; apply hz1; linear_combination h))
            have h1 : DifferentiableAt ℂ (fun s : ℂ => (u : ℂ) / s) z :=
              (differentiableAt_const _).div differentiableAt_id hz0
            have h2 : DifferentiableAt ℂ (fun s : ℂ => (1 : ℂ) / (s + 1)) z :=
              (differentiableAt_const _).div (differentiableAt_id.add (differentiableAt_const _))
                (by intro h; apply hz1; linear_combination h)
            exact ((hsk.sub h1).add h2).congr_of_eventuallyEq hEq
          have hcont0 : ContinuousAt g 0 := by
            have hlim : Tendsto (fun s : ℂ => (Complex.exp ((s + 1) * Real.log u) - (u : ℂ) * (s + 1) + s) / (s * (s + 1)))
                (𝓝[≠] 0) (𝓝 ((u * Real.log u - u + 1 : ℝ) : ℂ)) := by
              have hnum_deriv : HasDerivAt (fun s : ℂ => Complex.exp ((s + 1) * Real.log u) - (u : ℂ) * (s + 1) + s)
                  ((u : ℂ) * Real.log u - (u : ℂ) + 1) 0 := by
                have h1 : HasDerivAt (fun s : ℂ => Complex.exp ((s + 1) * Real.log u))
                    (Complex.exp ((0 + 1) * Real.log u) * Real.log u) 0 := by
                  simpa [Function.comp_def] using (Complex.hasDerivAt_exp ((0 + 1) * (Real.log u : ℂ))).comp 0
                    (((hasDerivAt_id (0 : ℂ)).add_const (1 : ℂ)).mul_const (Real.log u : ℂ))
                have hexp0 : Complex.exp ((0 + 1) * (Real.log u : ℂ)) = (u : ℂ) := by
                  rw [zero_add, one_mul, ← Complex.ofReal_exp, Real.exp_log hu]
                rw [hexp0] at h1
                have h2 : HasDerivAt (fun s : ℂ => (u : ℂ) * (s + 1)) (u : ℂ) 0 := by
                  simpa using ((hasDerivAt_id (0 : ℂ)).add_const 1).const_mul (u : ℂ)
                exact (h1.sub h2).add (hasDerivAt_id 0)
              have hnum0 : Complex.exp (((0 : ℂ) + 1) * Real.log u) - (u : ℂ) * (0 + 1) + 0 = 0 := by
                rw [zero_add, one_mul, ← Complex.ofReal_exp, Real.exp_log hu]; ring
              have hq : Tendsto (fun s : ℂ => (Complex.exp ((s + 1) * Real.log u) - (u : ℂ) * (s + 1) + s) / s)
                  (𝓝[≠] 0) (𝓝 ((u : ℂ) * Real.log u - (u : ℂ) + 1)) := by
                have hs := hnum_deriv.tendsto_slope_zero
                refine hs.congr' ?_
                filter_upwards [self_mem_nhdsWithin] with s _
                simp only [zero_add, smul_eq_mul, div_eq_inv_mul, one_mul, mul_one, add_zero]
                rw [show Complex.exp (Real.log u : ℂ) - (u : ℂ) = 0 by
                  rw [← Complex.ofReal_exp, Real.exp_log hu]; ring, sub_zero]
              have hden : Tendsto (fun s : ℂ => s + (1 : ℂ)) (𝓝[≠] 0) (𝓝 1) := by
                have h : Tendsto (fun s : ℂ => s + (1 : ℂ)) (𝓝 0) (𝓝 1) := by
                  simpa using (tendsto_id (x := 𝓝 (0 : ℂ))).add (tendsto_const_nhds (x := (1 : ℂ)))
                exact h.mono_left nhdsWithin_le_nhds
              have hdiv := hq.div hden one_ne_zero
              rw [div_one] at hdiv
              have hval : (u : ℂ) * Real.log u - (u : ℂ) + 1 = ((u * Real.log u - u + 1 : ℝ) : ℂ) := by
                push_cast; ring
              rw [hval] at hdiv
              refine hdiv.congr' ?_
              filter_upwards [self_mem_nhdsWithin] with s _
              simp only [Pi.div_apply, div_div]
            rw [ContinuousAt, Metric.tendsto_nhds_nhds]
            intro ε hε
            obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
            refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), fun s hs => ?_⟩
            by_cases hs0 : s = 0
            · subst hs0; simpa [g] using hε
            · have hs1 : s ≠ -1 := by
                intro h1; subst h1
                have : dist (-1 : ℂ) 0 < 1 / 2 := lt_of_lt_of_le hs (min_le_right _ _)
                simp at this; norm_num at this
              have hgs : g s = (Complex.exp ((s + 1) * Real.log u) - (u : ℂ) * (s + 1) + s) / (s * (s + 1)) := by
                simp only [g, hs0, hs1, ↓reduceIte, smoothKernel]
                field_simp [hs0, show s + 1 ≠ 0 from by intro h1; apply hs1; linear_combination h1]
              rw [hgs]
              simpa [g] using h hs0 (lt_of_lt_of_le hs (min_le_left _ _))
          have hcont1 : ContinuousAt g (-1) := by
            have hlim : Tendsto (fun s : ℂ => (Complex.exp ((s + 1) * Real.log u) - (u : ℂ) * (s + 1) + s) / (s * (s + 1)))
                (𝓝[≠] (-1)) (𝓝 ((u - 1 - Real.log u : ℝ) : ℂ)) := by
              have hnum_deriv : HasDerivAt (fun s : ℂ => Complex.exp ((s + 1) * Real.log u) - (u : ℂ) * (s + 1) + s)
                  ((Real.log u : ℂ) - (u : ℂ) + 1) (-1) := by
                have h1 : HasDerivAt (fun s : ℂ => Complex.exp ((s + 1) * Real.log u))
                    (Complex.exp (((-1 : ℂ) + 1) * Real.log u) * Real.log u) (-1) := by
                  simpa [Function.comp_def] using (Complex.hasDerivAt_exp (((-1 : ℂ) + 1) * (Real.log u : ℂ))).comp (-1)
                    (((hasDerivAt_id (-1 : ℂ)).add_const (1 : ℂ)).mul_const (Real.log u : ℂ))
                have hexp1 : Complex.exp (((-1 : ℂ) + 1) * (Real.log u : ℂ)) = 1 := by simp
                rw [hexp1, one_mul] at h1
                have h2 : HasDerivAt (fun s : ℂ => (u : ℂ) * (s + 1)) (u : ℂ) (-1) := by
                  simpa using ((hasDerivAt_id (-1 : ℂ)).add_const 1).const_mul (u : ℂ)
                exact (h1.sub h2).add (hasDerivAt_id (-1 : ℂ))
              have hnum1 : Complex.exp (((-1 : ℂ) + 1) * Real.log u) - (u : ℂ) * (-1 + 1) + (-1) = 0 := by simp
              have hq : Tendsto (fun s : ℂ => (Complex.exp ((s + 1) * Real.log u) - (u : ℂ) * (s + 1) + s) / (s + 1))
                  (𝓝[≠] (-1)) (𝓝 ((Real.log u : ℂ) - (u : ℂ) + 1)) := by
                have hslope := hnum_deriv.tendsto_slope
                refine hslope.congr' ?_
                filter_upwards [self_mem_nhdsWithin] with s _
                rw [slope_def_field, hnum1, sub_zero, sub_neg_eq_add]
              have hden : Tendsto (fun s : ℂ => s) (𝓝[≠] (-1)) (𝓝 (-1)) :=
                continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
              have hdiv := hq.div hden (by norm_num)
              have hval : ((Real.log u : ℂ) - (u : ℂ) + 1) / (-1) = ((u - 1 - Real.log u : ℝ) : ℂ) := by
                push_cast; ring
              rw [hval] at hdiv
              refine hdiv.congr' ?_
              filter_upwards [self_mem_nhdsWithin] with s _
              simp only [Pi.div_apply, div_div, mul_comm (s + 1) s]
            rw [ContinuousAt, Metric.tendsto_nhds_nhds]
            intro ε hε
            obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
            refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), fun s hs => ?_⟩
            by_cases hs1 : s = -1
            · subst hs1; simpa [g] using hε
            · have hs0 : s ≠ 0 := by
                intro h0; subst h0
                have : dist (0 : ℂ) (-1) < 1 / 2 := lt_of_lt_of_le hs (min_le_right _ _)
                simp at this; norm_num at this
              have hgs : g s = (Complex.exp ((s + 1) * Real.log u) - (u : ℂ) * (s + 1) + s) / (s * (s + 1)) := by
                simp only [g, hs0, hs1, ↓reduceIte, smoothKernel]
                field_simp [hs0, show s + 1 ≠ 0 from by intro h1; apply hs1; linear_combination h1]
              rw [hgs]
              simpa [g] using h hs1 (lt_of_lt_of_le hs (min_le_left _ _))
          have hdiff0 : DifferentiableAt ℂ g 0 := by
            have h1 : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) (1 / 2) \ {0}) := by
              intro z ⟨hzb, hz0⟩
              have hz0' : z ≠ 0 := by simpa using hz0
              have hz1' : z ≠ -1 := by
                intro h; subst h; simp at hzb; norm_num at hzb
              exact (hdiff_ne z hz0' hz1').differentiableWithinAt
            exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff
              (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)))).mp
              ⟨h1, hcont0⟩).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
          have hdiff1 : DifferentiableAt ℂ g (-1) := by
            have h1 : DifferentiableOn ℂ g (Metric.ball (-1 : ℂ) (1 / 2) \ {-1}) := by
              intro z ⟨hzb, hz1⟩
              have hz1' : z ≠ -1 := by simpa using hz1
              have hz0' : z ≠ 0 := by
                intro h; subst h; simp at hzb; norm_num at hzb
              exact (hdiff_ne z hz0' hz1').differentiableWithinAt
            exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff
              (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)))).mp
              ⟨h1, hcont1⟩).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
          intro z _
          by_cases hz0 : z = 0
          · subst hz0; exact hdiff0.differentiableWithinAt
          · by_cases hz1 : z = -1
            · subst hz1; exact hdiff1.differentiableWithinAt
            · exact (hdiff_ne z hz0 hz1).differentiableWithinAt
        have hgb : rectBoundary g (-R) σ₁ T = 0 := rectBoundary_eq_zero_of_differentiableOn hg_diff
        have hp0 : rectBoundary (fun s => (1 : ℂ) / (s - (0 : ℝ))) (-R) σ₁ T = 2 * Real.pi * I :=
          rectBoundary_inv_sub_real (by linarith) (by linarith) hT
        have hp1 : rectBoundary (fun s => (1 : ℂ) / (s - ((-1 : ℝ) : ℂ))) (-R) σ₁ T = 2 * Real.pi * I :=
          rectBoundary_inv_sub_real (by linarith) (by linarith) hT
        have hbd_eq : ∀ s : ℂ, s ≠ 0 → s ≠ -1 →
            smoothKernel u s = g s + (u : ℂ) * ((1 : ℂ) / (s - (0 : ℝ))) - (1 : ℂ) / (s - ((-1 : ℝ) : ℂ)) := by
          intro s hs0 hs1
          simp only [g, hs0, hs1, ↓reduceIte, Complex.ofReal_zero, sub_zero, Complex.ofReal_neg,
            Complex.ofReal_one, sub_neg_eq_add]
          ring
        have hlin : rectBoundary (smoothKernel u) (-R) σ₁ T =
            rectBoundary g (-R) σ₁ T + (u : ℂ) * rectBoundary (fun s => (1 : ℂ) / (s - (0 : ℝ))) (-R) σ₁ T -
              rectBoundary (fun s => (1 : ℂ) / (s - ((-1 : ℝ) : ℂ))) (-R) σ₁ T := by
          have hseg_eq : ∀ (γ : ℝ → ℂ) (a b : ℝ),
              (∀ t ∈ Set.uIcc a b, γ t ∈ Set.uIcc (-R) σ₁ ×ℂ Set.uIcc (-T) T) →
              (∀ t ∈ Set.uIcc a b, γ t ≠ 0 ∧ γ t ≠ -1) →
              ContinuousOn γ (Set.uIcc a b) →
              ∫ t in a..b, smoothKernel u (γ t) =
                (∫ t in a..b, g (γ t)) + (u : ℂ) * (∫ t in a..b, (1 : ℂ) / (γ t - (0 : ℝ))) -
                  (∫ t in a..b, (1 : ℂ) / (γ t - ((-1 : ℝ) : ℂ))) := by
            intro γ a b hmem hne hγc
            have hcongr : Set.EqOn (fun t => smoothKernel u (γ t))
                (fun t => g (γ t) + (u : ℂ) * ((1 : ℂ) / (γ t - (0 : ℝ))) - (1 : ℂ) / (γ t - ((-1 : ℝ) : ℂ)))
                (Set.uIcc a b) := fun t ht => hbd_eq (γ t) (hne t ht).1 (hne t ht).2
            rw [intervalIntegral.integral_congr hcongr]
            have hi1 : IntervalIntegrable (fun t => g (γ t)) volume a b :=
              (hg_diff.continuousOn.comp hγc hmem).intervalIntegrable
            have hi2 : IntervalIntegrable (fun t => (1 : ℂ) / (γ t - (0 : ℝ))) volume a b :=
              (continuousOn_const.div (hγc.sub continuousOn_const) (fun t ht => by
                simpa using (hne t ht).1)).intervalIntegrable
            have hi3 : IntervalIntegrable (fun t => (1 : ℂ) / (γ t - ((-1 : ℝ) : ℂ))) volume a b :=
              (continuousOn_const.div (hγc.sub continuousOn_const) (fun t ht => by
                intro h
                simp only [Pi.sub_apply, Complex.ofReal_neg, Complex.ofReal_one] at h
                apply (hne t ht).2; linear_combination h)).intervalIntegrable
            rw [intervalIntegral.integral_sub (hi1.add (hi2.const_mul _)) hi3,
              intervalIntegral.integral_add hi1 (hi2.const_mul _),
              intervalIntegral.integral_const_mul]
          unfold rectBoundary
          rw [hseg_eq (fun x => (x : ℂ) - T * I) (-R) σ₁
                (fun x hx => ⟨by simpa using hx, by simp⟩)
                (fun x _ => ⟨fun h => by have := congrArg Complex.im h; simp at this; linarith,
                  fun h => by have := congrArg Complex.im h; simp at this; linarith⟩)
                (Complex.continuous_ofReal.sub continuous_const).continuousOn,
              hseg_eq (fun x => (x : ℂ) + T * I) (-R) σ₁
                (fun x hx => ⟨by simpa using hx, by simp⟩)
                (fun x _ => ⟨fun h => by have := congrArg Complex.im h; simp at this; linarith,
                  fun h => by have := congrArg Complex.im h; simp at this; linarith⟩)
                (Complex.continuous_ofReal.add continuous_const).continuousOn,
              hseg_eq (fun y => (σ₁ : ℂ) + y * I) (-T) T
                (fun y hy => ⟨by simp, by simpa using hy⟩)
                (fun y _ => ⟨fun h => by have := congrArg Complex.re h; simp at this; linarith,
                  fun h => by have := congrArg Complex.re h; simp at this; linarith⟩)
                (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn,
              hseg_eq (fun y => ((-R : ℝ) : ℂ) + y * I) (-T) T
                (fun y hy => ⟨by simp, by simpa using hy⟩)
                (fun y _ => ⟨fun h => by have := congrArg Complex.re h; simp at this; linarith,
                  fun h => by have := congrArg Complex.re h; simp at this; linarith⟩)
                (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn]
          ring
        rw [hlin, hgb, hp0, hp1]
        push_cast; ring
      -- Take `T → ∞` in `hrect`.
      have hhor_bot : Tendsto (fun T : ℝ => ∫ x in (-R)..σ₁, smoothKernel u ((x : ℂ) - T * I)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' (a := fun T => (σ₁ + R) * (Real.exp ((σ₁ + 1) * Real.log u) / T ^ 2)) ?_ ?_
        · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          have hle : ∀ x ∈ Set.uIoc (-R) σ₁,
              ‖smoothKernel u ((x : ℂ) - T * I)‖ ≤ Real.exp ((σ₁ + 1) * Real.log u) / T ^ 2 := by
            intro x hx
            rw [Set.uIoc_of_le (by linarith)] at hx
            calc ‖smoothKernel u ((x : ℂ) - T * I)‖
                ≤ Real.exp ((x + 1) * Real.log u) / T ^ 2 := (norm_smoothKernel_horiz_le hT).2
              _ ≤ Real.exp ((σ₁ + 1) * Real.log u) / T ^ 2 :=
                  div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hx.2])) (by positivity)
          have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hle
          simpa [sub_neg_eq_add, abs_of_pos (by linarith : 0 < σ₁ + R), mul_comm] using hbd
        · have h1 : Tendsto (fun T : ℝ => (σ₁ + R) * Real.exp ((σ₁ + 1) * Real.log u) * (T ^ 2)⁻¹) atTop (𝓝 0) := by
            simpa using ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).inv_tendsto_atTop).const_mul
              ((σ₁ + R) * Real.exp ((σ₁ + 1) * Real.log u))
          exact h1.congr (fun T => by ring)
      have hhor_top : Tendsto (fun T : ℝ => ∫ x in (-R)..σ₁, smoothKernel u ((x : ℂ) + T * I)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' (a := fun T => (σ₁ + R) * (Real.exp ((σ₁ + 1) * Real.log u) / T ^ 2)) ?_ ?_
        · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          have hle : ∀ x ∈ Set.uIoc (-R) σ₁,
              ‖smoothKernel u ((x : ℂ) + T * I)‖ ≤ Real.exp ((σ₁ + 1) * Real.log u) / T ^ 2 := by
            intro x hx
            rw [Set.uIoc_of_le (by linarith)] at hx
            calc ‖smoothKernel u ((x : ℂ) + T * I)‖
                ≤ Real.exp ((x + 1) * Real.log u) / T ^ 2 := (norm_smoothKernel_horiz_le hT).1
              _ ≤ Real.exp ((σ₁ + 1) * Real.log u) / T ^ 2 :=
                  div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hx.2])) (by positivity)
          have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hle
          simpa [sub_neg_eq_add, abs_of_pos (by linarith : 0 < σ₁ + R), mul_comm] using hbd
        · have h1 : Tendsto (fun T : ℝ => (σ₁ + R) * Real.exp ((σ₁ + 1) * Real.log u) * (T ^ 2)⁻¹) atTop (𝓝 0) := by
            simpa using ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).inv_tendsto_atTop).const_mul
              ((σ₁ + R) * Real.exp ((σ₁ + 1) * Real.log u))
          exact h1.congr (fun T => by ring)
      have hvert_r : Tendsto (fun T : ℝ => ∫ y in (-T)..T, smoothKernel u ((σ₁ : ℂ) + y * I)) atTop
          (𝓝 (∫ y : ℝ, smoothKernel u ((σ₁ : ℂ) + y * I))) :=
        intervalIntegral_tendsto_integral (integrable_smoothKernel_pos (by linarith))
          tendsto_neg_atTop_atBot tendsto_id
      have hvert_l : Tendsto (fun T : ℝ => ∫ y in (-T)..T, smoothKernel u (((-R : ℝ) : ℂ) + y * I)) atTop
          (𝓝 (∫ y : ℝ, smoothKernel u (((-R : ℝ) : ℂ) + y * I))) :=
        intervalIntegral_tendsto_integral (integrable_smoothKernel_neg (by linarith))
          tendsto_neg_atTop_atBot tendsto_id
      have hlim := ((hhor_bot.sub hhor_top).add (hvert_r.const_mul I)).sub (hvert_l.const_mul I)
      have hconst : Tendsto (fun T : ℝ => rectBoundary (smoothKernel u) (-R) σ₁ T) atTop
          (𝓝 (((u - 1 : ℝ) : ℂ) * (2 * Real.pi * I))) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
        exact (hrect T hT).symm
      have heq := tendsto_nhds_unique hlim hconst
      simp only [sub_zero, zero_add] at heq
      have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
      apply mul_left_cancel₀ hI
      linear_combination heq
    -- Now take `R → ∞`: `∫ smoothKernel u (-R + t*I) → 0`.
    have hleft_zero : Tendsto (fun R : ℝ => ∫ t : ℝ, smoothKernel u (((-R : ℝ) : ℂ) + t * I)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' (a := fun R => Real.pi / (R - 1)) ?_ ?_
      · filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with R hR
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        have hexp1 : Real.exp ((1 - R) * Real.log u) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        calc ‖∫ t : ℝ, smoothKernel u (((-R : ℝ) : ℂ) + t * I)‖
            ≤ ∫ t : ℝ, ‖smoothKernel u (((-R : ℝ) : ℂ) + t * I)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ t : ℝ, (1 : ℝ) / ((R - 1) ^ 2 + t ^ 2) := by
              refine integral_mono (integrable_smoothKernel_neg (by linarith)).norm
                (integrable_inv_sq_add_sq (by linarith)) (fun t => ?_)
              calc ‖smoothKernel u (((-R : ℝ) : ℂ) + t * I)‖
                  ≤ Real.exp ((1 - R) * Real.log u) / ((R - 1) ^ 2 + t ^ 2) :=
                    norm_smoothKernel_le_neg (by linarith)
                _ ≤ 1 / ((R - 1) ^ 2 + t ^ 2) :=
                    div_le_div_of_nonneg_right hexp1 (by positivity)
          _ = Real.pi / (R - 1) := integral_inv_sq_add_sq (by linarith)
      · simpa [div_eq_mul_inv, sub_eq_add_neg] using
          ((tendsto_id.atTop_add tendsto_const_nhds).inv_tendsto_atTop).const_mul Real.pi
    have hlim2 : Tendsto (fun R : ℝ =>
        (∫ t : ℝ, smoothKernel u ((σ₁ : ℂ) + t * I)) -
          (∫ t : ℝ, smoothKernel u (((-R : ℝ) : ℂ) + t * I))) atTop
        (𝓝 (∫ t : ℝ, smoothKernel u ((σ₁ : ℂ) + t * I))) := by
      simpa using tendsto_const_nhds.sub hleft_zero
    have hconst2 : Tendsto (fun R : ℝ =>
        (∫ t : ℝ, smoothKernel u ((σ₁ : ℂ) + t * I)) -
          (∫ t : ℝ, smoothKernel u (((-R : ℝ) : ℂ) + t * I))) atTop
        (𝓝 (2 * Real.pi * ((u - 1 : ℝ) : ℂ))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with R hR
      exact (hshift R hR).symm
    exact tendsto_nhds_unique hlim2 hconst2
  · rw [if_neg hu1, mul_zero]
    push Not at hu1
    have hlog_neg : Real.log u < 0 := Real.log_neg hu hu1
    have hshift : ∀ R : ℝ, σ₁ < R →
        (∫ t : ℝ, smoothKernel u ((R : ℂ) + t * I)) -
          (∫ t : ℝ, smoothKernel u ((σ₁ : ℂ) + t * I)) = 0 := by
      intro R hR
      have hrect : ∀ T : ℝ, 0 < T → rectBoundary (smoothKernel u) σ₁ R T = 0 := by
        intro T hT
        refine rectBoundary_eq_zero_of_differentiableOn ?_
        intro z hz
        have hre : σ₁ ≤ z.re := by
          have := hz.1; rw [Set.uIcc_of_le (le_of_lt hR)] at this; exact this.1
        unfold smoothKernel
        refine ((Complex.differentiableAt_exp.comp z
          (((differentiableAt_id.add (differentiableAt_const _)).mul (differentiableAt_const _)))).div
          (differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const _)))
          (mul_ne_zero (fun h => by rw [h] at hre; simp at hre; linarith)
            (fun h => by have := congrArg Complex.re h; simp at this; linarith))).differentiableWithinAt
      have hhor_bot : Tendsto (fun T : ℝ => ∫ x in σ₁..R, smoothKernel u ((x : ℂ) - T * I)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' (a := fun T => (R - σ₁) * (1 / T ^ 2)) ?_ ?_
        · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          have hle : ∀ x ∈ Set.uIoc σ₁ R, ‖smoothKernel u ((x : ℂ) - T * I)‖ ≤ 1 / T ^ 2 := by
            intro x hx
            rw [Set.uIoc_of_le (le_of_lt hR)] at hx
            have hexp1 : Real.exp ((x + 1) * Real.log u) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
            exact (norm_smoothKernel_horiz_le hT).2.trans (div_le_div_of_nonneg_right hexp1 (by positivity))
          have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hle
          simpa [abs_of_pos (by linarith : 0 < R - σ₁), mul_comm] using hbd
        · have h1 : Tendsto (fun T : ℝ => (R - σ₁) * (T ^ 2)⁻¹) atTop (𝓝 0) := by
            simpa using ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).inv_tendsto_atTop).const_mul (R - σ₁)
          exact h1.congr (fun T => by ring)
      have hhor_top : Tendsto (fun T : ℝ => ∫ x in σ₁..R, smoothKernel u ((x : ℂ) + T * I)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' (a := fun T => (R - σ₁) * (1 / T ^ 2)) ?_ ?_
        · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          have hle : ∀ x ∈ Set.uIoc σ₁ R, ‖smoothKernel u ((x : ℂ) + T * I)‖ ≤ 1 / T ^ 2 := by
            intro x hx
            rw [Set.uIoc_of_le (le_of_lt hR)] at hx
            have hexp1 : Real.exp ((x + 1) * Real.log u) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
            exact (norm_smoothKernel_horiz_le hT).1.trans (div_le_div_of_nonneg_right hexp1 (by positivity))
          have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hle
          simpa [abs_of_pos (by linarith : 0 < R - σ₁), mul_comm] using hbd
        · have h1 : Tendsto (fun T : ℝ => (R - σ₁) * (T ^ 2)⁻¹) atTop (𝓝 0) := by
            simpa using ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).inv_tendsto_atTop).const_mul (R - σ₁)
          exact h1.congr (fun T => by ring)
      have hvert_r : Tendsto (fun T : ℝ => ∫ y in (-T)..T, smoothKernel u ((R : ℂ) + y * I)) atTop
          (𝓝 (∫ y : ℝ, smoothKernel u ((R : ℂ) + y * I))) :=
        intervalIntegral_tendsto_integral (integrable_smoothKernel_pos (by linarith))
          tendsto_neg_atTop_atBot tendsto_id
      have hvert_l : Tendsto (fun T : ℝ => ∫ y in (-T)..T, smoothKernel u ((σ₁ : ℂ) + y * I)) atTop
          (𝓝 (∫ y : ℝ, smoothKernel u ((σ₁ : ℂ) + y * I))) :=
        intervalIntegral_tendsto_integral (integrable_smoothKernel_pos (by linarith))
          tendsto_neg_atTop_atBot tendsto_id
      have hlim := ((hhor_bot.sub hhor_top).add (hvert_r.const_mul I)).sub (hvert_l.const_mul I)
      have hconst : Tendsto (fun T : ℝ => rectBoundary (smoothKernel u) σ₁ R T) atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
        exact (hrect T hT).symm
      have heq := tendsto_nhds_unique hlim hconst
      simp only [sub_zero, zero_add] at heq
      apply mul_left_cancel₀ Complex.I_ne_zero
      linear_combination heq
    have hright_zero : Tendsto (fun R : ℝ => ∫ t : ℝ, smoothKernel u ((R : ℂ) + t * I)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' (a := fun R => Real.pi / R) ?_ ?_
      · filter_upwards [Filter.eventually_gt_atTop σ₁] with R hR
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        have hexp1 : Real.exp ((R + 1) * Real.log u) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        calc ‖∫ t : ℝ, smoothKernel u ((R : ℂ) + t * I)‖
            ≤ ∫ t : ℝ, ‖smoothKernel u ((R : ℂ) + t * I)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ t : ℝ, (1 : ℝ) / (R ^ 2 + t ^ 2) := by
              refine integral_mono (integrable_smoothKernel_pos (by linarith)).norm
                (integrable_inv_sq_add_sq (by linarith)) (fun t => ?_)
              calc ‖smoothKernel u ((R : ℂ) + t * I)‖
                  ≤ Real.exp ((R + 1) * Real.log u) / (R ^ 2 + t ^ 2) :=
                    norm_smoothKernel_le_pos (by linarith)
                _ ≤ 1 / (R ^ 2 + t ^ 2) :=
                    div_le_div_of_nonneg_right hexp1 (by positivity)
          _ = Real.pi / R := integral_inv_sq_add_sq (by linarith)
      · simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul Real.pi
    have hlim2 : Tendsto (fun R : ℝ =>
        (∫ t : ℝ, smoothKernel u ((R : ℂ) + t * I)) -
          (∫ t : ℝ, smoothKernel u ((σ₁ : ℂ) + t * I))) atTop
        (𝓝 (0 - ∫ t : ℝ, smoothKernel u ((σ₁ : ℂ) + t * I))) :=
      hright_zero.sub tendsto_const_nhds
    have hconst2 : Tendsto (fun R : ℝ =>
        (∫ t : ℝ, smoothKernel u ((R : ℂ) + t * I)) -
          (∫ t : ℝ, smoothKernel u ((σ₁ : ℂ) + t * I))) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop σ₁] with R hR
      exact (hshift R hR).symm
    have heq := tendsto_nhds_unique hlim2 hconst2
    linear_combination -heq

/-- Smoothed Perron formula for any `LSeries a` absolutely convergent at `σ₁ > 1`. -/
theorem smoothed_perron_LSeries {a : ℕ → ℂ} {x σ₁ : ℝ} (hx : 1 ≤ x) (hσ₁ : 1 < σ₁)
    (ha0 : a 0 = 0) (hsum : LSeriesSummable a (σ₁ : ℂ)) :
    ∫ t : ℝ, LSeries a ((σ₁ : ℂ) + t * I) * smoothKernel x ((σ₁ : ℂ) + t * I) =
      2 * Real.pi * ∑ n ∈ Finset.range (⌊x⌋₊ + 1), a n * ((x - (n : ℝ) : ℝ) : ℂ) := by
  have hx_pos : 0 < x := by linarith
  have hσ₁_pos : 0 < σ₁ := by linarith
  -- Termwise identity for `n ≥ 1`:
  have hterm : ∀ (n : ℕ) (t : ℝ),
      LSeries.term a ((σ₁ : ℂ) + t * I) n * smoothKernel x ((σ₁ : ℂ) + t * I) =
        if n = 0 then 0 else a n * (n : ℂ) * smoothKernel (x / n) ((σ₁ : ℂ) + t * I) := by
    intro n t
    by_cases hn : n = 0
    · simp [hn, LSeries.term]
    · simp only [hn, ↓reduceIte, LSeries.term]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      unfold smoothKernel
      set s : ℂ := (σ₁ : ℂ) + t * I
      have hcpow : (n : ℂ) ^ s = Complex.exp (s * Real.log n) := by
        rw [Complex.cpow_def_of_ne_zero hn_ne, Complex.ofReal_log hn_pos.le, mul_comm]; simp
      have hlog_div : ((Real.log (x / n) : ℝ) : ℂ) = (Real.log x : ℂ) - (Real.log n : ℂ) := by
        rw [Real.log_div hx_pos.ne' hn_pos.ne', Complex.ofReal_sub]
      have hexp_eq : (n : ℂ) * Complex.exp ((s + 1) * Real.log (x / n)) =
          Complex.exp ((s + 1) * Real.log x) / (n : ℂ) ^ s := by
        rw [hcpow, hlog_div, eq_div_iff (Complex.exp_ne_zero _)]
        have hn_exp : (n : ℂ) = Complex.exp (Real.log n : ℂ) := by
          rw [← Complex.ofReal_exp, Real.exp_log hn_pos]; simp
        conv_lhs => rw [hn_exp]
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; ring
      calc a n / (n : ℂ) ^ s * (Complex.exp ((s + 1) * Real.log x) / (s * (s + 1)))
          = a n * (Complex.exp ((s + 1) * Real.log x) / (n : ℂ) ^ s) / (s * (s + 1)) := by ring
        _ = a n * ((n : ℂ) * Complex.exp ((s + 1) * Real.log (x / n))) / (s * (s + 1)) := by rw [hexp_eq]
        _ = a n * (n : ℂ) * (Complex.exp ((s + 1) * Real.log (x / n)) / (s * (s + 1))) := by ring
  -- Rewrite integrand as `∑' n, f n t` and swap `∫` and `∑'` via `MeasureTheory.integral_tsum`.
  let f : ℕ → ℝ → ℂ := fun n t => LSeries.term a ((σ₁ : ℂ) + t * I) n * smoothKernel x ((σ₁ : ℂ) + t * I)
  have hsum_t : ∀ t : ℝ, LSeries a ((σ₁ : ℂ) + t * I) * smoothKernel x ((σ₁ : ℂ) + t * I) = ∑' n, f n t := by
    intro t
    have hs : Summable (fun n => LSeries.term a ((σ₁ : ℂ) + t * I) n) :=
      LSeriesSummable.of_re_le_re (s' := (σ₁ : ℂ) + t * I) (by simp) hsum
    rw [LSeries, ← hs.tsum_mul_right]
  simp_rw [hsum_t]
  have hmeas : ∀ n, AEStronglyMeasurable (f n) volume := by
    intro n
    have hcont : Continuous (f n) := by
      have heq : f n = fun t : ℝ => if n = 0 then 0 else a n * (n : ℂ) * smoothKernel (x / n) ((σ₁ : ℂ) + (t : ℂ) * I) :=
        funext (hterm n)
      rw [heq]
      by_cases hn : n = 0
      · simp [hn]; exact continuous_const
      · simp only [hn, ↓reduceIte]
        unfold smoothKernel
        refine continuous_const.mul ((Complex.continuous_exp.comp
          (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const).mul continuous_const)).div ?_ ?_)
        · exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul
            ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const)
        · intro t
          refine mul_ne_zero ?_ ?_
          · intro h; have := congrArg Complex.re h; simp at this; linarith
          · intro h; have := congrArg Complex.re h; simp at this; linarith
    exact hcont.aestronglyMeasurable
  have hlintegral_bound : ∀ n, ∫⁻ t : ℝ, ‖f n t‖ₑ ≤
      ENNReal.ofReal (‖LSeries.term a (σ₁ : ℂ) n‖ * (Real.exp ((σ₁ + 1) * Real.log x) * (Real.pi / σ₁))) := by
    intro n
    have hpt : ∀ t : ℝ, ‖f n t‖ ≤
        ‖LSeries.term a (σ₁ : ℂ) n‖ * (Real.exp ((σ₁ + 1) * Real.log x) / (σ₁ ^ 2 + t ^ 2)) := by
      intro t
      dsimp only [f]
      rw [norm_mul]
      have htnorm : ‖LSeries.term a ((σ₁ : ℂ) + t * I) n‖ = ‖LSeries.term a (σ₁ : ℂ) n‖ := by
        by_cases hn : n = 0
        · simp [hn, LSeries.term]
        · simp only [LSeries.term, hn, ↓reduceIte, norm_div]
          congr 1
          rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
          simp
      rw [htnorm]
      exact mul_le_mul_of_nonneg_left (norm_smoothKernel_le_pos hσ₁_pos) (norm_nonneg _)
    have hint : Integrable (fun t : ℝ =>
        ‖LSeries.term a (σ₁ : ℂ) n‖ * (Real.exp ((σ₁ + 1) * Real.log x) / (σ₁ ^ 2 + t ^ 2))) := by
      have h1 := ((integrable_inv_sq_add_sq hσ₁_pos).const_mul (Real.exp ((σ₁ + 1) * Real.log x))).const_mul
        ‖LSeries.term a (σ₁ : ℂ) n‖
      exact h1.congr (Filter.Eventually.of_forall fun t => by ring)
    calc ∫⁻ t : ℝ, ‖f n t‖ₑ
        ≤ ∫⁻ t : ℝ, ENNReal.ofReal (‖LSeries.term a (σ₁ : ℂ) n‖ *
            (Real.exp ((σ₁ + 1) * Real.log x) / (σ₁ ^ 2 + t ^ 2))) := by
          refine lintegral_mono fun t => ?_
          rw [← ofReal_norm_eq_enorm]
          exact ENNReal.ofReal_le_ofReal (hpt t)
      _ = ENNReal.ofReal (∫ t : ℝ, ‖LSeries.term a (σ₁ : ℂ) n‖ *
            (Real.exp ((σ₁ + 1) * Real.log x) / (σ₁ ^ 2 + t ^ 2))) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall fun t => by positivity)]
      _ = ENNReal.ofReal (‖LSeries.term a (σ₁ : ℂ) n‖ *
            (Real.exp ((σ₁ + 1) * Real.log x) * (Real.pi / σ₁))) := by
          congr 1
          have h1 : (fun t : ℝ => ‖LSeries.term a (σ₁ : ℂ) n‖ *
              (Real.exp ((σ₁ + 1) * Real.log x) / (σ₁ ^ 2 + t ^ 2))) =
              fun t => (‖LSeries.term a (σ₁ : ℂ) n‖ * Real.exp ((σ₁ + 1) * Real.log x)) *
                ((1 : ℝ) / (σ₁ ^ 2 + t ^ 2)) := by
            ext t; ring
          rw [h1, integral_const_mul, integral_inv_sq_add_sq hσ₁_pos]
          ring
  have htsum_ne_top : (∑' n, ∫⁻ t : ℝ, ‖f n t‖ₑ) ≠ ⊤ := by
    have hsumm : Summable (fun n => ‖LSeries.term a (σ₁ : ℂ) n‖ *
        (Real.exp ((σ₁ + 1) * Real.log x) * (Real.pi / σ₁))) :=
      hsum.norm.mul_right _
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' n, ‖LSeries.term a (σ₁ : ℂ) n‖ *
        (Real.exp ((σ₁ + 1) * Real.log x) * (Real.pi / σ₁)))) ?_
    calc ∑' n, ∫⁻ t : ℝ, ‖f n t‖ₑ
        ≤ ∑' n, ENNReal.ofReal (‖LSeries.term a (σ₁ : ℂ) n‖ *
            (Real.exp ((σ₁ + 1) * Real.log x) * (Real.pi / σ₁))) :=
          ENNReal.tsum_le_tsum hlintegral_bound
      _ = ENNReal.ofReal (∑' n, ‖LSeries.term a (σ₁ : ℂ) n‖ *
            (Real.exp ((σ₁ + 1) * Real.log x) * (Real.pi / σ₁))) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsumm).symm
  rw [MeasureTheory.integral_tsum hmeas htsum_ne_top]
  -- Evaluate each term `∫ t, f n t` using `integral_smoothKernel`.
  have heval : ∀ n : ℕ, ∫ t : ℝ, f n t =
      if n ≤ ⌊x⌋₊ then 2 * Real.pi * (a n * ((x - (n : ℝ) : ℝ) : ℂ)) else 0 := by
    intro n
    simp_rw [f, hterm n]
    by_cases hn : n = 0
    · subst hn; simp [ha0]
    · simp only [hn, ↓reduceIte]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [integral_const_mul, integral_smoothKernel (div_pos hx_pos hn_pos) hσ₁]
      by_cases hnx : n ≤ ⌊x⌋₊
      · have hle : (n : ℝ) ≤ x := (Nat.le_floor_iff hx_pos.le).mp hnx
        have h1 : 1 ≤ x / n := (one_le_div hn_pos).mpr hle
        rw [if_pos hnx, if_pos h1]
        have hmul : (n : ℂ) * ((x / n - 1 : ℝ) : ℂ) = ((x - (n : ℝ) : ℝ) : ℂ) := by
          push_cast; field_simp [show (n : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hn]
        linear_combination 2 * Real.pi * a n * hmul
      · have hgt : x < n := lt_of_not_ge (fun h => hnx ((Nat.le_floor_iff hx_pos.le).mpr h))
        have h1 : ¬ (1 ≤ x / n) := by rw [one_le_div hn_pos]; linarith
        rw [if_neg hnx, if_neg h1]; ring
  simp_rw [heval]
  rw [tsum_eq_sum (s := Finset.range (⌊x⌋₊ + 1)) (fun n hn => by
    have : ¬ (n ≤ ⌊x⌋₊) := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hn
    rw [if_neg this])]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hle : n ≤ ⌊x⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [if_pos hle]

/-! ## Section 3: Unified Contour Shift in the VK Zero-Free Region -/

/-- Tail integral bound `∫_{|t| > T} 1 / (σ^2 + t^2) dt ≤ 2 / T` for `T > 0` and `σ > 0`. -/
lemma integral_compl_Icc_inv_sq_add_sq_le {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    ∫ t in (Set.Icc (-T) T)ᶜ, (1 : ℝ) / (σ ^ 2 + t ^ 2) ≤ 2 / T := by
  have hint : Integrable (fun t : ℝ => (1 : ℝ) / (σ ^ 2 + t ^ 2)) := integrable_inv_sq_add_sq hσ
  have hcompl : (Set.Icc (-T) T)ᶜ = Set.Iio (-T) ∪ Set.Ioi T := by
    ext t; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    constructor
    · intro h; by_cases h1 : t < -T; exact Or.inl h1; exact Or.inr (by push_neg at h1; by_contra h2; exact h ⟨h1, le_of_not_gt h2⟩)
    · rintro (h | h) ⟨h1, h2⟩ <;> linarith
  have hdisj : Disjoint (Set.Iio (-T)) (Set.Ioi T) :=
    Set.disjoint_left.mpr fun t ht1 ht2 => by linarith [Set.mem_Iio.mp ht1, Set.mem_Ioi.mp ht2]
  rw [hcompl, setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn]
  have hIoi : ∫ t in Set.Ioi T, (1 : ℝ) / (σ ^ 2 + t ^ 2) ≤ 1 / T := by
    have hinv2 : IntegrableOn (fun t : ℝ => (1 : ℝ) / t ^ 2) (Set.Ioi T) := by
      simpa [one_div, Real.rpow_neg (by positivity : (0 : ℝ) ≤ _)] using
        integrableOn_Ioi_rpow_of_lt (a := -2) (c := T) (by norm_num) hT
    have hval : ∫ t in Set.Ioi T, (1 : ℝ) / t ^ 2 = 1 / T := by
      have h1 := integral_Ioi_rpow_of_lt (a := -2) (c := T) (by norm_num) hT
      have heq : Set.EqOn (fun t : ℝ => (1 : ℝ) / t ^ 2) (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioi T) := by
        intro t ht
        have ht_pos : 0 < t := lt_trans hT ht
        dsimp only
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le, Real.rpow_natCast, one_div]
      rw [setIntegral_congr_fun measurableSet_Ioi heq, h1]
      have : T ^ ((-2 : ℝ) + 1) = T⁻¹ := by
        rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
      rw [this]; ring
    rw [← hval]
    refine setIntegral_mono_on hint.integrableOn hinv2 measurableSet_Ioi fun t ht => ?_
    have ht_pos : 0 < t := lt_trans hT ht
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have hIio : ∫ t in Set.Iio (-T), (1 : ℝ) / (σ ^ 2 + t ^ 2) ≤ 1 / T := by
    have heq : ∫ t in Set.Iio (-T), (1 : ℝ) / (σ ^ 2 + t ^ 2) =
        ∫ t in Set.Ioi T, (1 : ℝ) / (σ ^ 2 + t ^ 2) := by
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
      rw [← integral_neg_eq_self (fun t : ℝ => (Set.Iio (-T)).indicator (fun x => (1 : ℝ) / (σ ^ 2 + x ^ 2)) t)]
      congr 1; ext t
      by_cases ht : T < t
      · have h1 : -t < -T := by linarith
        simp [Set.indicator_of_mem, Set.mem_Ioi.mpr ht, Set.mem_Iio.mpr h1]
      · have h1 : ¬ (-t < -T) := by linarith
        simp [Set.indicator_of_notMem, ht, h1]
    rw [heq]; exact hIoi
  have hsum : 1 / T + 1 / T = 2 / T := by ring
  linarith

set_option maxHeartbeats 800000 in
/-- Master contour-shift estimate for a meromorphic function `F` in the half-width VK region
with at most a simple pole of residue `r` at `s = 1`. -/
theorem contour_shift_VK_bound {F : ℂ → ℂ} {r : ℂ} {B : ℝ} (hB_pos : 0 < B)
    (hF_holo : ∀ w : ℂ, 1 - vkHalfWidth w.im ≤ w.re → w.re ≤ 3 → w ≠ 1 → DifferentiableAt ℂ F w)
    (hF_res : ContinuousAt (fun w : ℂ => if w = 1 then 0 else F w - r / (w - 1)) 1 ∨
      ∃ c₀ : ℂ, ContinuousAt (fun w : ℂ => if w = 1 then c₀ else F w - r / (w - 1)) 1)
    (hF_vk : ∀ w : ℂ, 1 - vkHalfWidth w.im ≤ w.re → w.re ≤ 2 → (w ≠ 1 →
      ‖F w‖ ≤ B * Real.exp (B * (Real.log (|w.im| + 2)) ^ ((1 : ℝ) / 2)) * (1 + 1 / ‖w - 1‖)))
    (hF_right : ∀ σ t : ℝ, 1 < σ → σ ≤ 2 →
      ‖F ((σ : ℂ) + t * I)‖ ≤ B * (1 + 1 / (σ - 1))) :
    ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ 10 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      ‖(1 / (2 * Real.pi)) * (∫ t : ℝ, F (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I) *
          smoothKernel x (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I)) - r * ((x ^ 2 / 2 : ℝ) : ℂ)‖
        ≤ C * (x ^ 2 * Real.exp (-c * Real.sqrt (Real.log x))) := by
  obtain ⟨c_vk, hc_vk_pos, hvk_ge⟩ := vkHalfWidth_ge_div_log
  -- Choose `c = min (1 / 4) (c_vk / 8)` and `x₀` large enough so `log x ≥ max 16 ...`.
  set c : ℝ := min (1 / 4 : ℝ) (c_vk / 8)
  have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
  -- Helper: `(2 * √L)^{1/2} = √2 * L^{1/4}` is dominated by `c * √L` for large `L`.
  set L₀ : ℝ := max 16 (((4 * B + 8) / c) ^ 4)
  have hL₀_ge16 : 16 ≤ L₀ := le_max_left _ _
  refine ⟨c, 100 * B * (1 + 1 / (c_vk * c)) + 100, Real.exp L₀, hc_pos, by positivity, ?_, fun x hx => ?_⟩
  · have : (10 : ℝ) ≤ Real.exp 16 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : (2 : ℝ) ^ 16 ≤ (Real.exp 1) ^ 16 := pow_le_pow_left₀ (by norm_num) h1 16
      rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith
    exact le_trans this (Real.exp_le_exp.mpr hL₀_ge16)
  · set L := Real.log x
    have hL_ge : L₀ ≤ L := by
      simpa [L, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
    have hL_ge16 : 16 ≤ L := le_trans hL₀_ge16 hL_ge
    have hL_pos : 0 < L := by linarith
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
    have hx_ge1 : 1 ≤ x := by
      have := Real.one_le_exp (by linarith : (0 : ℝ) ≤ L₀)
      linarith
    set σ₁ : ℝ := 1 + 1 / L
    have hσ₁_gt1 : 1 < σ₁ := by linarith [div_pos one_pos hL_pos]
    have hσ₁_le2 : σ₁ ≤ 2 := by
      have : 1 / L ≤ 1 := div_le_one_of_le₀ (by linarith) hL_pos.le
      linarith
    set sL : ℝ := Real.sqrt L
    have hsL_ge4 : 4 ≤ sL := by
      have : (4 : ℝ) = Real.sqrt 16 := by norm_num
      rw [this]; exact Real.sqrt_le_sqrt hL_ge16
    have hsL_pos : 0 < sL := by linarith
    have hsL_sq : sL ^ 2 = L := Real.sq_sqrt hL_pos.le
    set T : ℝ := Real.exp sL
    have hT_gt10 : 10 < T := by
      have h1 : (2 : ℝ) ^ 4 ≤ Real.exp 4 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h3 := pow_le_pow_left₀ (by norm_num) h2 4
        rw [← Real.exp_nat_mul] at h3; norm_num at h3 ⊢; exact h3
      have h4 : Real.exp 4 ≤ T := Real.exp_le_exp.mpr hsL_ge4
      linarith
    have hT_pos : 0 < T := by linarith
    set σ₀ : ℝ := 1 - vkHalfWidth T
    have hσ₀_lt1 : σ₀ < 1 := by linarith [vkHalfWidth_pos T]
    have hσ₀_ge : 3 / 4 ≤ σ₀ := by linarith [vkHalfWidth_le_quarter T]
    -- Integrability of `t ↦ F (σ₁ + t*I) * smoothKernel x (σ₁ + t*I)` on `ℝ`:
    have hF_cont_σ₁ : Continuous (fun t : ℝ => F ((σ₁ : ℂ) + t * I)) := by
      rw [continuous_iff_continuousAt]
      intro t
      have hre : 1 - vkHalfWidth (((σ₁ : ℂ) + t * I).im) ≤ ((σ₁ : ℂ) + t * I).re := by
        simp; linarith [vkHalfWidth_pos t]
      have hne1 : ((σ₁ : ℂ) + t * I) ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      exact ContinuousAt.comp (g := F) (f := fun t : ℝ => (σ₁ : ℂ) + t * I)
        (hF_holo _ hre (by simp; linarith) hne1).continuousAt
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
    have hInt_σ₁ : Integrable (fun t : ℝ => F ((σ₁ : ℂ) + t * I) * smoothKernel x ((σ₁ : ℂ) + t * I)) := by
      have hsk_cont : Continuous (fun t : ℝ => smoothKernel x ((σ₁ : ℂ) + t * I)) := by
        unfold smoothKernel
        refine (Complex.continuous_exp.comp (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const).mul continuous_const)).div ?_ ?_
        · exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul
            ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const)
        · intro t; refine mul_ne_zero ?_ ?_ <;> (intro h; have := congrArg Complex.re h; simp at this; linarith)
      refine ((integrable_inv_sq_add_sq (by linarith : 0 < σ₁)).const_mul
        (B * (1 + L) * Real.exp ((σ₁ + 1) * L))).mono'
        (hF_cont_σ₁.mul hsk_cont).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
      rw [norm_mul]
      have h1 := hF_right σ₁ t hσ₁_gt1 hσ₁_le2
      have hσ₁_sub : 1 / (σ₁ - 1) = L := by
        have : σ₁ - 1 = 1 / L := by ring
        rw [this, one_div_one_div]
      rw [hσ₁_sub] at h1
      have h2 := norm_smoothKernel_le_pos (u := x) (σ := σ₁) (t := t) (by linarith)
      calc ‖F ((σ₁ : ℂ) + t * I)‖ * ‖smoothKernel x ((σ₁ : ℂ) + t * I)‖
          ≤ (B * (1 + L)) * (Real.exp ((σ₁ + 1) * L) / (σ₁ ^ 2 + t ^ 2)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = B * (1 + L) * Real.exp ((σ₁ + 1) * L) * (1 / (σ₁ ^ 2 + t ^ 2)) := by ring
    -- Split `∫_{-∞}^∞ = ∫_{-T}^T + ∫_{|t|>T}`:
    have hsplit : ∫ t : ℝ, F ((σ₁ : ℂ) + t * I) * smoothKernel x ((σ₁ : ℂ) + t * I) =
        (∫ t in (-T)..T, F ((σ₁ : ℂ) + t * I) * smoothKernel x ((σ₁ : ℂ) + t * I)) +
        (∫ t in (Set.Icc (-T) T)ᶜ, F ((σ₁ : ℂ) + t * I) * smoothKernel x ((σ₁ : ℂ) + t * I)) := by
      have h1 := MeasureTheory.integral_add_compl (measurableSet_Icc (a := -T) (b := T)) hInt_σ₁
      rw [← h1]
      congr 1
      rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc]
    -- Apply Cauchy's residue theorem on `[σ₀, σ₁] × [-T, T]` to `G(s) = F(s) * smoothKernel x s`:
    -- At `s = 1`, `G(s) - (r * x^2 / 2) / (s - 1)` is holomorphic!
    have hrect_G : rectBoundary (fun s => F s * smoothKernel x s) σ₀ σ₁ T =
        (r * ((x ^ 2 / 2 : ℝ) : ℂ)) * (2 * Real.pi * I) := by
      obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℂ, ContinuousAt (fun w : ℂ => if w = 1 then c₀ else F w - r / (w - 1)) 1 :=
        hF_res.elim (fun h => ⟨0, h⟩) id
      let F₀ : ℂ → ℂ := fun w => if w = 1 then c₀ else F w - r / (w - 1)
      have hF₀_diff : DifferentiableOn ℂ F₀ (Set.uIcc σ₀ σ₁ ×ℂ Set.uIcc (-T) T) := by
        have hopen : IsOpen {w : ℂ | 1 - vkHalfWidth T < w.re ∧ w.re < 3 ∧ |w.im| < T} :=
          (isOpen_lt continuous_const Complex.continuous_re).inter
            ((isOpen_lt Complex.continuous_re continuous_const).inter
              (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
        have h1_mem : (1 : ℂ) ∈ {w : ℂ | 1 - vkHalfWidth T < w.re ∧ w.re < 3 ∧ |w.im| < T} := by
          simp [vkHalfWidth_pos T, hT_pos]
        have hdiff_ne : ∀ w ∈ Set.uIcc σ₀ σ₁ ×ℂ Set.uIcc (-T) T, w ≠ 1 → DifferentiableAt ℂ F₀ w := by
          intro w hw hw1
          have hre_lo : σ₀ ≤ w.re := by have := hw.1; rw [Set.uIcc_of_le (by linarith)] at this; exact this.1
          have hre_hi : w.re ≤ σ₁ := by have := hw.1; rw [Set.uIcc_of_le (by linarith)] at this; exact this.2
          have him_le : |w.im| ≤ T := by
            have := hw.2; rw [Set.uIcc_of_le (by linarith)] at this; exact abs_le.mpr this
          have hvk : vkHalfWidth T ≤ vkHalfWidth w.im := vkHalfWidth_anti (by rwa [abs_of_pos hT_pos])
          have hF_w : DifferentiableAt ℂ F w := hF_holo w (by linarith) (by linarith) hw1
          have hEq : F₀ =ᶠ[𝓝 w] fun s => F s - r / (s - 1) := by
            filter_upwards [isOpen_ne.mem_nhds hw1] with s hs
            simp [F₀, hs]
          exact (hF_w.sub ((differentiableAt_const r).div (differentiableAt_id.sub (differentiableAt_const 1))
            (sub_ne_zero.mpr hw1))).congr_of_eventuallyEq hEq
        have hdiff_1 : DifferentiableAt ℂ F₀ 1 := by
          have hsub : {w : ℂ | 1 - vkHalfWidth T < w.re ∧ w.re < 3 ∧ |w.im| < T} ∩
              (Set.uIcc σ₀ σ₁ ×ℂ Set.uIcc (-T) T) ∈ 𝓝 (1 : ℂ) := by
            have hopen2 : IsOpen {w : ℂ | σ₀ < w.re ∧ w.re < σ₁ ∧ |w.im| < T} :=
              (isOpen_lt continuous_const Complex.continuous_re).inter
                ((isOpen_lt Complex.continuous_re continuous_const).inter
                  (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
            refine Filter.mem_of_superset (hopen2.mem_nhds (by simp [hσ₀_lt1, hσ₁_gt1, hT_pos])) ?_
            intro w ⟨h1, h2, h3⟩
            refine ⟨⟨h1, by linarith, h3⟩, ?_, ?_⟩
            · rw [Set.uIcc_of_le (by linarith)]; exact ⟨h1.le, h2.le⟩
            · rw [Set.uIcc_of_le (by linarith)]; exact abs_le.mp h3.le
          let V := {w : ℂ | σ₀ < w.re ∧ w.re < σ₁ ∧ |w.im| < T}
          have hV_open : IsOpen V :=
            (isOpen_lt continuous_const Complex.continuous_re).inter
              ((isOpen_lt Complex.continuous_re continuous_const).inter
                (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
          have h1V : (1 : ℂ) ∈ V := by simp [V, hσ₀_lt1, hσ₁_gt1, hT_pos]
          have hdiffV : DifferentiableOn ℂ F₀ (V \ {1}) := by
            intro w ⟨hwV, hw1⟩
            have hw1' : w ≠ 1 := by simpa using hw1
            have hwR : w ∈ Set.uIcc σ₀ σ₁ ×ℂ Set.uIcc (-T) T := by
              refine ⟨?_, ?_⟩
              · rw [Set.uIcc_of_le (by linarith)]; exact ⟨hwV.1.le, hwV.2.1.le⟩
              · rw [Set.uIcc_of_le (by linarith)]; exact abs_le.mp hwV.2.2.le
            exact (hdiff_ne w hwR hw1').differentiableWithinAt
          exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff
            (hV_open.mem_nhds h1V)).mp ⟨hdiffV, hc₀⟩).differentiableAt (hV_open.mem_nhds h1V)
        intro w hw
        by_cases hw1 : w = 1
        · subst hw1; exact hdiff_1.differentiableWithinAt
        · exact (hdiff_ne w hw hw1).differentiableWithinAt
      -- Also `h(s) = (smoothKernel x s - x^2 / 2) / (s - 1)` is holomorphic on `[σ₀, σ₁] × [-T, T]`.
      have hsk1 : smoothKernel x 1 = ((x ^ 2 / 2 : ℝ) : ℂ) := by
        unfold smoothKernel
        have : Complex.exp (((1 : ℂ) + 1) * Real.log x) = ((x ^ 2 : ℝ) : ℂ) := by
          rw [show ((1 : ℂ) + 1) * (Real.log x : ℂ) = ((((2 : ℕ) * Real.log x : ℝ) : ℂ)) by push_cast; ring]
          rw [← Complex.ofReal_exp, Real.exp_nat_mul, Real.exp_log hx_pos]
        rw [this]; push_cast; ring
      let K₁ : ℂ → ℂ := fun s => if s = 1 then deriv (smoothKernel x) 1 else (smoothKernel x s - smoothKernel x 1) / (s - 1)
      have hsk_diff : DifferentiableOn ℂ (smoothKernel x) (Set.uIcc σ₀ σ₁ ×ℂ Set.uIcc (-T) T) := by
        intro w hw
        have hre : σ₀ ≤ w.re := by have := hw.1; rw [Set.uIcc_of_le (by linarith)] at this; exact this.1
        unfold smoothKernel
        exact ((Complex.differentiableAt_exp.comp w
          (((differentiableAt_id.add (differentiableAt_const _)).mul (differentiableAt_const _)))).div
          (differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const _)))
          (mul_ne_zero (fun h => by rw [h] at hre; simp at hre; linarith)
            (fun h => by have := congrArg Complex.re h; simp at this; linarith))).differentiableWithinAt
      have hK₁_diff : DifferentiableOn ℂ K₁ (Set.uIcc σ₀ σ₁ ×ℂ Set.uIcc (-T) T) := by
        have hdiff_ne : ∀ w ∈ Set.uIcc σ₀ σ₁ ×ℂ Set.uIcc (-T) T, w ≠ 1 → DifferentiableAt ℂ K₁ w := by
          intro w hw hw1
          have hre : σ₀ ≤ w.re := by have := hw.1; rw [Set.uIcc_of_le (by linarith)] at this; exact this.1
          have hsk_w : DifferentiableAt ℂ (smoothKernel x) w := by
            unfold smoothKernel
            exact (Complex.differentiableAt_exp.comp w
              (((differentiableAt_id.add (differentiableAt_const _)).mul (differentiableAt_const _)))).div
              (differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const _)))
              (mul_ne_zero (fun h => by rw [h] at hre; simp at hre; linarith)
                (fun h => by have := congrArg Complex.re h; simp at this; linarith))
          have hEq : K₁ =ᶠ[𝓝 w] fun s => (smoothKernel x s - smoothKernel x 1) / (s - 1) := by
            filter_upwards [isOpen_ne.mem_nhds hw1] with s hs
            simp [K₁, hs]
          exact ((hsk_w.sub (differentiableAt_const _)).div
            (differentiableAt_id.sub (differentiableAt_const 1)) (sub_ne_zero.mpr hw1)).congr_of_eventuallyEq hEq
        have hsk_1 : DifferentiableAt ℂ (smoothKernel x) 1 := by
          unfold smoothKernel
          exact (Complex.differentiableAt_exp.comp (1 : ℂ)
            (((differentiableAt_id.add (differentiableAt_const _)).mul (differentiableAt_const _)))).div
            (differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const _)))
            (by norm_num)
        have hcont1 : ContinuousAt K₁ 1 := by
          have hslope := hsk_1.hasDerivAt.tendsto_slope
          rw [ContinuousAt, Metric.tendsto_nhds_nhds]
          intro ε hε
          obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope ε hε
          refine ⟨δ, hδ, fun s hs => ?_⟩
          by_cases hs1 : s = 1
          · subst hs1; simpa [K₁] using hε
          · have : K₁ s = slope (smoothKernel x) 1 s := by
              simp [K₁, hs1, slope_def_field]
            rw [this]; simpa [K₁] using h hs1 hs
        let V := {w : ℂ | σ₀ < w.re ∧ w.re < σ₁ ∧ |w.im| < T}
        have hV_open : IsOpen V :=
          (isOpen_lt continuous_const Complex.continuous_re).inter
            ((isOpen_lt Complex.continuous_re continuous_const).inter
              (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
        have h1V : (1 : ℂ) ∈ V := by simp [V, hσ₀_lt1, hσ₁_gt1, hT_pos]
        have hdiffV : DifferentiableOn ℂ K₁ (V \ {1}) := by
          intro w ⟨hwV, hw1⟩
          have hw1' : w ≠ 1 := by simpa using hw1
          have hwR : w ∈ Set.uIcc σ₀ σ₁ ×ℂ Set.uIcc (-T) T := by
            refine ⟨?_, ?_⟩
            · rw [Set.uIcc_of_le (by linarith)]; exact ⟨hwV.1.le, hwV.2.1.le⟩
            · rw [Set.uIcc_of_le (by linarith)]; exact abs_le.mp hwV.2.2.le
          exact (hdiff_ne w hwR hw1').differentiableWithinAt
        have hdiff_1 : DifferentiableAt ℂ K₁ 1 :=
          ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff
            (hV_open.mem_nhds h1V)).mp ⟨hdiffV, hcont1⟩).differentiableAt (hV_open.mem_nhds h1V)
        intro w hw
        by_cases hw1 : w = 1
        · subst hw1; exact hdiff_1.differentiableWithinAt
        · exact (hdiff_ne w hw hw1).differentiableWithinAt
      -- Now `H(s) = F₀(s) * smoothKernel x s + r * K₁(s)` is holomorphic on `[σ₀, σ₁] × [-T, T]`,
      -- and for `s ≠ 1`, `F(s) * smoothKernel x s = H(s) + (r * x^2 / 2) * (1 / (s - 1))`!
      let H : ℂ → ℂ := fun s => F₀ s * smoothKernel x s + r * K₁ s
      have hH_diff : DifferentiableOn ℂ H (Set.uIcc σ₀ σ₁ ×ℂ Set.uIcc (-T) T) :=
        (hF₀_diff.mul hsk_diff).add (hK₁_diff.const_mul r)
      have hHb : rectBoundary H σ₀ σ₁ T = 0 := rectBoundary_eq_zero_of_differentiableOn hH_diff
      have hp1 : rectBoundary (fun s => (1 : ℂ) / (s - (1 : ℝ))) σ₀ σ₁ T = 2 * Real.pi * I :=
        rectBoundary_inv_sub_real hσ₀_lt1 hσ₁_gt1 hT_pos
      have hbd_eq : ∀ s : ℂ, s ≠ 1 →
          F s * smoothKernel x s = H s + (r * ((x ^ 2 / 2 : ℝ) : ℂ)) * ((1 : ℂ) / (s - (1 : ℝ))) := by
        intro s hs1
        simp only [H, F₀, K₁, hs1, ↓reduceIte, Complex.ofReal_one, ← hsk1]
        field_simp [sub_ne_zero.mpr hs1]
        ring
      have hseg_eq : ∀ (γ : ℝ → ℂ) (a b : ℝ),
          (∀ t ∈ Set.uIcc a b, γ t ∈ Set.uIcc σ₀ σ₁ ×ℂ Set.uIcc (-T) T) →
          (∀ t ∈ Set.uIcc a b, γ t ≠ 1) →
          ContinuousOn γ (Set.uIcc a b) →
          ∫ t in a..b, F (γ t) * smoothKernel x (γ t) =
            (∫ t in a..b, H (γ t)) + (r * ((x ^ 2 / 2 : ℝ) : ℂ)) * (∫ t in a..b, (1 : ℂ) / (γ t - (1 : ℝ))) := by
        intro γ a b hmem hne hγc
        have hcongr : Set.EqOn (fun t => F (γ t) * smoothKernel x (γ t))
            (fun t => H (γ t) + (r * ((x ^ 2 / 2 : ℝ) : ℂ)) * ((1 : ℂ) / (γ t - (1 : ℝ))))
            (Set.uIcc a b) := fun t ht => hbd_eq (γ t) (hne t ht)
        rw [intervalIntegral.integral_congr hcongr]
        have hi1 : IntervalIntegrable (fun t => H (γ t)) volume a b :=
          (hH_diff.continuousOn.comp hγc hmem).intervalIntegrable
        have hi2 : IntervalIntegrable (fun t => (1 : ℂ) / (γ t - (1 : ℝ))) volume a b :=
          (continuousOn_const.div (hγc.sub continuousOn_const) (fun t ht => by
            simpa [sub_eq_zero] using hne t ht)).intervalIntegrable
        rw [intervalIntegral.integral_add hi1 (hi2.const_mul _), intervalIntegral.integral_const_mul]
      have hlin : rectBoundary (fun s => F s * smoothKernel x s) σ₀ σ₁ T =
          rectBoundary H σ₀ σ₁ T + (r * ((x ^ 2 / 2 : ℝ) : ℂ)) * rectBoundary (fun s => (1 : ℂ) / (s - (1 : ℝ))) σ₀ σ₁ T := by
        unfold rectBoundary
        rw [hseg_eq (fun u => (u : ℂ) - T * I) σ₀ σ₁
              (fun u hu => ⟨by simpa using hu, by simp⟩)
              (fun u _ h => by have := congrArg Complex.im h; simp at this; linarith)
              (Complex.continuous_ofReal.sub continuous_const).continuousOn,
            hseg_eq (fun u => (u : ℂ) + T * I) σ₀ σ₁
              (fun u hu => ⟨by simpa using hu, by simp⟩)
              (fun u _ h => by have := congrArg Complex.im h; simp at this; linarith)
              (Complex.continuous_ofReal.add continuous_const).continuousOn,
            hseg_eq (fun y => (σ₁ : ℂ) + y * I) (-T) T
              (fun y hy => ⟨by simp, by simpa using hy⟩)
              (fun y _ h => by have := congrArg Complex.re h; simp at this; linarith)
              (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn,
            hseg_eq (fun y => (σ₀ : ℂ) + y * I) (-T) T
              (fun y hy => ⟨by simp, by simpa using hy⟩)
              (fun y _ h => by have := congrArg Complex.re h; simp at this; linarith)
              (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn]
        ring
      rw [hlin, hHb, hp1]; ring
    -- Express the difference as `(1/(2π)) * (tail + left_vert + I * (top_horiz - bot_horiz))`:
    have hdiff_eq : (1 / (2 * Real.pi)) * (∫ t : ℝ, F ((σ₁ : ℂ) + t * I) * smoothKernel x ((σ₁ : ℂ) + t * I)) -
        r * ((x ^ 2 / 2 : ℝ) : ℂ) =
        (1 / (2 * Real.pi)) * (
          (∫ t in (Set.Icc (-T) T)ᶜ, F ((σ₁ : ℂ) + t * I) * smoothKernel x ((σ₁ : ℂ) + t * I)) +
          (∫ y in (-T)..T, F ((σ₀ : ℂ) + y * I) * smoothKernel x ((σ₀ : ℂ) + y * I)) +
          I * (∫ u in σ₀..σ₁, F ((u : ℂ) - T * I) * smoothKernel x ((u : ℂ) - T * I)) -
          I * (∫ u in σ₀..σ₁, F ((u : ℂ) + T * I) * smoothKernel x ((u : ℂ) + T * I))) := by
      rw [hsplit]
      unfold rectBoundary at hrect_G
      have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
        exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).ne'
      have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
      apply mul_left_cancel₀ (mul_ne_zero h2pi hI)
      have hI2 : (I : ℂ) * I = -1 := Complex.I_mul_I
      have h2pi_inv : (2 * Real.pi : ℂ) * (1 / (2 * Real.pi)) = 1 := mul_one_div_cancel h2pi
      linear_combination hrect_G +
        ((∫ t in (-T)..T, F ((σ₁ : ℂ) + t * I) * smoothKernel x ((σ₁ : ℂ) + t * I)) -
         (∫ y in (-T)..T, F ((σ₀ : ℂ) + y * I) * smoothKernel x ((σ₀ : ℂ) + y * I)) -
         I * (∫ u in σ₀..σ₁, F ((u : ℂ) - T * I) * smoothKernel x ((u : ℂ) - T * I)) +
         I * (∫ u in σ₀..σ₁, F ((u : ℂ) + T * I) * smoothKernel x ((u : ℂ) + T * I))) * I * h2pi_inv -
        (∫ u in σ₀..σ₁, F ((u : ℂ) - T * I) * smoothKernel x ((u : ℂ) - T * I)) * hI2 +
        (∫ u in σ₀..σ₁, F ((u : ℂ) + T * I) * smoothKernel x ((u : ℂ) + T * I)) * hI2
    -- Now bound each of the 4 integrals by `const * x^2 * exp(-c * √L)`!
    have hx_exp : Real.exp ((σ₁ + 1) * L) = Real.exp 1 * x ^ 2 := by
      have h1 : (σ₁ + 1) * L = 1 + (2 : ℕ) * L := by
        dsimp only [σ₁]; push_cast; field_simp [hL_pos.ne']; ring
      rw [h1, Real.exp_add, Real.exp_nat_mul, Real.exp_log hx_pos]
    have hexp1_le3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    -- 1. Tail bound: `≤ B * (1 + L) * (3 * x^2) * (2 / T)`
    have htail_bd : ‖∫ t in (Set.Icc (-T) T)ᶜ, F ((σ₁ : ℂ) + t * I) * smoothKernel x ((σ₁ : ℂ) + t * I)‖ ≤
        6 * B * (1 + L) * x ^ 2 / T := by
      calc ‖∫ t in (Set.Icc (-T) T)ᶜ, F ((σ₁ : ℂ) + t * I) * smoothKernel x ((σ₁ : ℂ) + t * I)‖
          ≤ ∫ t in (Set.Icc (-T) T)ᶜ, ‖F ((σ₁ : ℂ) + t * I) * smoothKernel x ((σ₁ : ℂ) + t * I)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t in (Set.Icc (-T) T)ᶜ, (B * (1 + L) * (3 * x ^ 2)) * ((1 : ℝ) / (σ₁ ^ 2 + t ^ 2)) := by
            refine setIntegral_mono_on hInt_σ₁.norm.integrableOn
              (((integrable_inv_sq_add_sq (by linarith)).const_mul _).integrableOn)
              measurableSet_Icc.compl fun t _ => ?_
            rw [norm_mul]
            have h1 := hF_right σ₁ t hσ₁_gt1 hσ₁_le2
            have hσ₁_sub : 1 / (σ₁ - 1) = L := by
              have : σ₁ - 1 = 1 / L := by ring
              rw [this, one_div_one_div]
            rw [hσ₁_sub] at h1
            have h2 := norm_smoothKernel_le_pos (u := x) (σ := σ₁) (t := t) (by linarith)
            calc ‖F ((σ₁ : ℂ) + t * I)‖ * ‖smoothKernel x ((σ₁ : ℂ) + t * I)‖
                ≤ (B * (1 + L)) * (Real.exp ((σ₁ + 1) * L) / (σ₁ ^ 2 + t ^ 2)) :=
                  mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
              _ ≤ (B * (1 + L)) * ((3 * x ^ 2) / (σ₁ ^ 2 + t ^ 2)) := by
                  rw [hx_exp]
                  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity)
                  nlinarith
              _ = B * (1 + L) * (3 * x ^ 2) * (1 / (σ₁ ^ 2 + t ^ 2)) := by ring
        _ = (B * (1 + L) * (3 * x ^ 2)) * ∫ t in (Set.Icc (-T) T)ᶜ, (1 : ℝ) / (σ₁ ^ 2 + t ^ 2) :=
            integral_const_mul _ _
        _ ≤ (B * (1 + L) * (3 * x ^ 2)) * (2 / T) :=
            mul_le_mul_of_nonneg_left (integral_compl_Icc_inv_sq_add_sq_le (by linarith) hT_pos) (by positivity)
        _ = 6 * B * (1 + L) * x ^ 2 / T := by ring
    -- Key exponential domination lemma: for `L ≥ L₀`, `log(T + 3) ≤ 2 * sL`, and `B * √(2 * sL) ≤ (c / 2) * sL`...
    have hlogT3_le : Real.log (T + 3) ≤ 2 * sL := by
      have h1 : T + 3 ≤ T ^ 2 := by nlinarith
      calc Real.log (T + 3) ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) h1
        _ = 2 * Real.log T := by rw [Real.log_pow]; ring
        _ = 2 * sL := by rw [Real.log_exp]
    have hlogT2_le : Real.log (T + 2) ≤ 2 * sL :=
      le_trans (Real.log_le_log (by linarith) (by linarith)) hlogT3_le
    -- `B * (log(T + 2))^(1/2) ≤ (c / 2) * sL`? Wait: `sL ≥ ((4B + 4)/c)^2`, so `√(2 * sL) ≤ 2 * sL^{1/2}`,
    -- hence `(B + 2) * √(2 * sL) ≤ (2B + 4) * sL^{1/2} ≤ (c / 2) * sL`!
    have hsL_big : (4 * B + 8) / c ≤ Real.sqrt sL := by
      have h1 : ((4 * B + 8) / c) ^ 4 ≤ L := le_trans (le_max_right _ _) hL_ge
      have h2 : ((4 * B + 8) / c) ^ 2 ≤ sL := by
        have hsq : (((4 * B + 8) / c) ^ 2) ^ 2 ≤ sL ^ 2 := by rw [hsL_sq]; linarith
        nlinarith [sq_nonneg ((4 * B + 8) / c)]
      have h3 : ((4 * B + 8) / c) ^ 2 ≤ (Real.sqrt sL) ^ 2 := by
        rwa [Real.sq_sqrt hsL_pos.le]
      nlinarith [Real.sqrt_nonneg sL, div_nonneg (by positivity : (0 : ℝ) ≤ 4 * B + 8) hc_pos.le]
    have hB_dom : (B + 2) * (Real.log (T + 2)) ^ ((1 : ℝ) / 2) ≤ (c / 2) * sL := by
      have h1 : (Real.log (T + 2)) ^ ((1 : ℝ) / 2) ≤ 2 * Real.sqrt sL := by
        have h2 : Real.sqrt (Real.log (T + 2)) ≤ Real.sqrt (2 * sL) := Real.sqrt_le_sqrt hlogT2_le
        rw [← Real.sqrt_eq_rpow]
        calc Real.sqrt (Real.log (T + 2)) ≤ Real.sqrt (2 * sL) := h2
          _ = Real.sqrt 2 * Real.sqrt sL := Real.sqrt_mul (by norm_num) sL
          _ ≤ 2 * Real.sqrt sL := mul_le_mul_of_nonneg_right (by
              have : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
              linarith [show Real.sqrt 4 = 2 by norm_num]) (Real.sqrt_nonneg _)
      have h2 : (B + 2) * (2 * Real.sqrt sL) ≤ (c / 2) * sL := by
        have h3 : 4 * B + 8 ≤ c * Real.sqrt sL := by
          have := (div_le_iff₀ hc_pos).mp hsL_big; linarith
        have h4 : (2 * B + 4) * Real.sqrt sL ≤ (c / 2) * (Real.sqrt sL) ^ 2 := by
          nlinarith [Real.sqrt_nonneg sL]
        rw [Real.sq_sqrt hsL_pos.le] at h4
        linarith
      exact le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
    -- Also `1 + L ≤ 8 * exp((1/2) * sL)` (from `1 + (sL/2)^2 / 2 ≤ exp(sL/2)`):
    have h1L_le_exp : 1 + L ≤ 8 * Real.exp ((1 / 2 : ℝ) * sL) := by
      have h1 := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * sL) 3
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h1
      simp only [Nat.factorial, Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at h1
      have h2 : ((1 / 2 : ℝ) * sL) ^ 2 / 2 = L / 8 := by rw [mul_pow, hsL_sq]; ring
      linarith
    have htail_final : 6 * B * (1 + L) * x ^ 2 / T ≤ 48 * B * (x ^ 2 * Real.exp (-c * sL)) := by
      have hc_le_half : c ≤ 1 / 2 := le_trans (min_le_left _ _) (by norm_num)
      have hexp_ratio : Real.exp ((1 / 2 : ℝ) * sL) / T ≤ Real.exp (-c * sL) := by
        dsimp only [T]
        rw [← Real.exp_sub]
        exact Real.exp_le_exp.mpr (by nlinarith)
      calc 6 * B * (1 + L) * x ^ 2 / T
          ≤ 6 * B * (8 * Real.exp ((1 / 2 : ℝ) * sL)) * x ^ 2 / T := by
            gcongr
        _ = 48 * B * x ^ 2 * (Real.exp ((1 / 2 : ℝ) * sL) / T) := by ring
        _ ≤ 48 * B * (x ^ 2 * Real.exp (-c * sL)) := by
            have := mul_le_mul_of_nonneg_left hexp_ratio (by positivity : (0 : ℝ) ≤ 48 * B * x ^ 2)
            linarith
    -- 2. Horizontal segment bounds (`Im s = ±T`, `σ₀ ≤ u ≤ σ₁`):
    have hhoriz_bd : ∀ sgn : ℝ, |sgn| = 1 →
        ‖∫ u in σ₀..σ₁, F ((u : ℂ) + (sgn * T : ℝ) * I) * smoothKernel x ((u : ℂ) + (sgn * T : ℝ) * I)‖ ≤
          12 * B * (x ^ 2 * Real.exp (-c * sL)) := by
      intro sgn hsgn
      have hle : ∀ u ∈ Set.uIoc σ₀ σ₁,
          ‖F ((u : ℂ) + (sgn * T : ℝ) * I) * smoothKernel x ((u : ℂ) + (sgn * T : ℝ) * I)‖ ≤
            6 * B * (x ^ 2 * Real.exp (-c * sL)) := by
        intro u hu
        rw [Set.uIoc_of_le (by linarith)] at hu
        rw [norm_mul]
        set w : ℂ := (u : ℂ) + (sgn * T : ℝ) * I
        have hw_re : w.re = u := by simp [w]
        have hw_im : |w.im| = T := by
          have : w.im = sgn * T := by simp [w]
          rw [this, abs_mul, hsgn, one_mul, abs_of_pos hT_pos]
        have hw_ne1 : w ≠ 1 := by
          intro h; have := congrArg Complex.im h; simp [w] at this
          rcases this with h0 | h0
          · rw [h0, abs_zero] at hsgn; norm_num at hsgn
          · linarith
        have hvk_eq : vkHalfWidth w.im = vkHalfWidth T := by
          unfold vkHalfWidth; rw [hw_im, abs_of_pos hT_pos]
        have hF_w := hF_vk w (by rw [hw_re, hvk_eq]; exact le_of_lt hu.1) (by rw [hw_re]; linarith [hu.2]) hw_ne1
        rw [hw_im] at hF_w
        have hnorm_geT : T ≤ ‖w - 1‖ := by
          have := Complex.abs_im_le_norm (w - 1)
          have him1 : (w - 1).im = w.im := by simp
          rw [him1, hw_im] at this; exact this
        have h1inv : 1 + 1 / ‖w - 1‖ ≤ 2 := by
          have : 1 / ‖w - 1‖ ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
          linarith
        have hF_bd : ‖F w‖ ≤ 2 * B * Real.exp ((c / 2) * sL) := by
          have hexp_le : Real.exp (B * (Real.log (T + 2)) ^ ((1 : ℝ) / 2)) ≤ Real.exp ((c / 2) * sL) := by
            refine Real.exp_le_exp.mpr (le_trans ?_ hB_dom)
            exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
          calc ‖F w‖ ≤ B * Real.exp (B * (Real.log (T + 2)) ^ ((1 : ℝ) / 2)) * 2 :=
                le_trans hF_w (mul_le_mul_of_nonneg_left h1inv (by positivity))
            _ ≤ 2 * B * Real.exp ((c / 2) * sL) := by nlinarith
        have hsk_bd : ‖smoothKernel x w‖ ≤ 3 * x ^ 2 / T ^ 2 := by
          rw [norm_smoothKernel_eq, hw_re]
          have hnum : Real.exp ((u + 1) * L) ≤ 3 * x ^ 2 := by
            calc Real.exp ((u + 1) * L) ≤ Real.exp ((σ₁ + 1) * L) :=
                  Real.exp_le_exp.mpr (by nlinarith [hu.2])
              _ = Real.exp 1 * x ^ 2 := hx_exp
              _ ≤ 3 * x ^ 2 := by nlinarith
          have hden : T ^ 2 ≤ ‖w‖ * ‖w + 1‖ := by
            have h1 : T ≤ ‖w‖ := by have := Complex.abs_im_le_norm w; rwa [hw_im] at this
            have h2 : T ≤ ‖w + 1‖ := by
              have hle := Complex.abs_im_le_norm (w + 1)
              have him1 : (w + 1).im = w.im := by simp
              rwa [him1, hw_im] at hle
            nlinarith
          exact div_le_div₀ (by positivity) hnum (by positivity) hden
        have hexp_comb : Real.exp ((c / 2) * sL) / T ^ 2 ≤ Real.exp (-c * sL) := by
          have hT2 : T ^ 2 = Real.exp (2 * sL) := by
            dsimp only [T]; rw [← Real.exp_nat_mul]; push_cast; ring_nf
          rw [hT2, ← Real.exp_sub]
          have hc_le : c ≤ 1 / 4 := min_le_left _ _
          exact Real.exp_le_exp.mpr (by nlinarith)
        calc ‖F w‖ * ‖smoothKernel x w‖
            ≤ (2 * B * Real.exp ((c / 2) * sL)) * (3 * x ^ 2 / T ^ 2) :=
              mul_le_mul hF_bd hsk_bd (norm_nonneg _) (by positivity)
          _ = 6 * B * x ^ 2 * (Real.exp ((c / 2) * sL) / T ^ 2) := by ring
          _ ≤ 6 * B * (x ^ 2 * Real.exp (-c * sL)) := by
              have := mul_le_mul_of_nonneg_left hexp_comb (by positivity : (0 : ℝ) ≤ 6 * B * x ^ 2)
              linarith
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hle
      have hlen : |σ₁ - σ₀| ≤ 2 := by
        rw [abs_of_pos (by linarith)]
        linarith
      calc ‖∫ u in σ₀..σ₁, F ((u : ℂ) + (sgn * T : ℝ) * I) * smoothKernel x ((u : ℂ) + (sgn * T : ℝ) * I)‖
          ≤ 6 * B * (x ^ 2 * Real.exp (-c * sL)) * |σ₁ - σ₀| := hbd
        _ ≤ 6 * B * (x ^ 2 * Real.exp (-c * sL)) * 2 :=
            mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = 12 * B * (x ^ 2 * Real.exp (-c * sL)) := by ring
    have hbot_bd : ‖∫ u in σ₀..σ₁, F ((u : ℂ) - T * I) * smoothKernel x ((u : ℂ) - T * I)‖ ≤
        12 * B * (x ^ 2 * Real.exp (-c * sL)) := by
      have h := hhoriz_bd (-1) (by norm_num)
      have heq : (∫ u in σ₀..σ₁, F ((u : ℂ) - T * I) * smoothKernel x ((u : ℂ) - T * I)) =
          ∫ u in σ₀..σ₁, F ((u : ℂ) + ((-1 : ℝ) * T : ℝ) * I) * smoothKernel x ((u : ℂ) + ((-1 : ℝ) * T : ℝ) * I) := by
        refine intervalIntegral.integral_congr fun u _ => ?_
        have h1 : (u : ℂ) - T * I = (u : ℂ) + (((-1 : ℝ) * T : ℝ) : ℂ) * I := by push_cast; ring
        rw [h1]
      rw [heq]; exact h
    have htop_bd : ‖∫ u in σ₀..σ₁, F ((u : ℂ) + T * I) * smoothKernel x ((u : ℂ) + T * I)‖ ≤
        12 * B * (x ^ 2 * Real.exp (-c * sL)) := by
      have h := hhoriz_bd 1 (by norm_num)
      have heq : (∫ u in σ₀..σ₁, F ((u : ℂ) + T * I) * smoothKernel x ((u : ℂ) + T * I)) =
          ∫ u in σ₀..σ₁, F ((u : ℂ) + ((1 : ℝ) * T : ℝ) * I) * smoothKernel x ((u : ℂ) + ((1 : ℝ) * T : ℝ) * I) := by
        refine intervalIntegral.integral_congr fun u _ => ?_
        have h1 : (u : ℂ) + T * I = (u : ℂ) + (((1 : ℝ) * T : ℝ) : ℂ) * I := by push_cast; ring
        rw [h1]
      rw [heq]; exact h
    -- 3. Left vertical segment bound (`Re s = σ₀`, `-T ≤ y ≤ T`):
    have hleft_bd : ‖∫ y in (-T)..T, F ((σ₀ : ℂ) + y * I) * smoothKernel x ((σ₀ : ℂ) + y * I)‖ ≤
        5 * B * (1 + 2 / (c_vk * c)) * (x ^ 2 * Real.exp (-c * sL)) * Real.pi := by
      -- First bound `x^{σ₀ + 1} = x^2 * exp(-vkHalfWidth T * L) ≤ x^2 * exp(-4 * c * sL)`.
      have hvk_T : 4 * c * sL ≤ vkHalfWidth T * L := by
        have h1 : c_vk / (2 * sL) ≤ vkHalfWidth T := by
          have h2 := hvk_ge T
          rw [abs_of_pos hT_pos] at h2
          exact le_trans (div_le_div_of_nonneg_left hc_vk_pos.le (Real.log_pos (by linarith)) hlogT3_le) h2
        have h3 : c_vk / 2 * sL ≤ vkHalfWidth T * L := by
          calc c_vk / 2 * sL = (c_vk / (2 * sL)) * L := by
                rw [← hsL_sq]; field_simp [hsL_pos.ne']
            _ ≤ vkHalfWidth T * L := mul_le_mul_of_nonneg_right h1 hL_pos.le
        have h4 : 4 * c ≤ c_vk / 2 := by
          have := min_le_right (1 / 4 : ℝ) (c_vk / 8); linarith
        nlinarith
      have hx_σ₀ : Real.exp ((σ₀ + 1) * L) ≤ x ^ 2 * Real.exp (-4 * c * sL) := by
        have h1 : (σ₀ + 1) * L = (2 : ℕ) * L - vkHalfWidth T * L := by dsimp only [σ₀]; push_cast; ring
        rw [h1, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hx_pos]
        rw [div_eq_mul_inv, ← Real.exp_neg]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg x)
      -- Pointwise bound on `F(σ₀ + y*I)` for `|y| ≤ T`:
      have hF_left : ∀ y : ℝ, |y| ≤ T →
          ‖F ((σ₀ : ℂ) + y * I)‖ ≤ B * (1 + 2 / (c_vk * c)) * Real.exp ((3 * c / 2) * sL) := by
        intro y hy
        set w : ℂ := (σ₀ : ℂ) + y * I
        have hw_re : w.re = σ₀ := by simp [w]
        have hw_im : w.im = y := by simp [w]
        have hw_ne1 : w ≠ 1 := by intro h; have := congrArg Complex.re h; simp [w] at this; linarith
        have hvk_y : vkHalfWidth T ≤ vkHalfWidth y := vkHalfWidth_anti (by rwa [abs_of_pos hT_pos])
        have hF_w := hF_vk w (by rw [hw_re, hw_im]; linarith) (by rw [hw_re]; linarith) hw_ne1
        rw [hw_im] at hF_w
        have hnorm_ge : c_vk / (2 * sL) ≤ ‖w - 1‖ := by
          have h1 : |w.re - 1| ≤ ‖w - 1‖ := by
            have := Complex.abs_re_le_norm (w - 1); simpa using this
          rw [hw_re, abs_of_neg (by linarith)] at h1
          have h2 : c_vk / (2 * sL) ≤ vkHalfWidth T := by
            have h3 := hvk_ge T; rw [abs_of_pos hT_pos] at h3
            exact le_trans (div_le_div_of_nonneg_left hc_vk_pos.le (Real.log_pos (by linarith)) hlogT3_le) h3
          linarith
        have hinv_le : 1 + 1 / ‖w - 1‖ ≤ (1 + 2 / (c_vk * c)) * Real.exp (c * sL) := by
          have h1 : 1 / ‖w - 1‖ ≤ 2 * sL / c_vk := by
            have h2 := one_div_le_one_div_of_le (by positivity) hnorm_ge
            rwa [one_div_div] at h2
          have h2 : sL ≤ Real.exp (c * sL) / c := by
            rw [le_div_iff₀ hc_pos]
            linarith [Real.add_one_le_exp (c * sL)]
          have h3 : 2 * sL / c_vk ≤ (2 / (c_vk * c)) * Real.exp (c * sL) := by
            calc 2 * sL / c_vk ≤ 2 * (Real.exp (c * sL) / c) / c_vk := by gcongr
              _ = (2 / (c_vk * c)) * Real.exp (c * sL) := by ring
          have h4 : 1 ≤ Real.exp (c * sL) := Real.one_le_exp (by positivity)
          linarith
        have hexp_y : Real.exp (B * (Real.log (|y| + 2)) ^ ((1 : ℝ) / 2)) ≤ Real.exp ((c / 2) * sL) := by
          refine Real.exp_le_exp.mpr (le_trans ?_ hB_dom)
          have hlog_le : Real.log (|y| + 2) ≤ Real.log (T + 2) :=
            Real.log_le_log (by linarith [abs_nonneg y]) (by linarith)
          have hrpow_le : (Real.log (|y| + 2)) ^ ((1 : ℝ) / 2) ≤ (Real.log (T + 2)) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (Real.log_nonneg (by linarith [abs_nonneg y])) hlog_le (by norm_num)
          calc B * (Real.log (|y| + 2)) ^ ((1 : ℝ) / 2)
              ≤ B * (Real.log (T + 2)) ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hrpow_le hB_pos.le
            _ ≤ (B + 2) * (Real.log (T + 2)) ^ ((1 : ℝ) / 2) :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
        calc ‖F w‖ ≤ B * Real.exp ((c / 2) * sL) * ((1 + 2 / (c_vk * c)) * Real.exp (c * sL)) :=
              le_trans hF_w (mul_le_mul (mul_le_mul_of_nonneg_left hexp_y hB_pos.le) hinv_le
                (by positivity) (by positivity))
          _ = B * (1 + 2 / (c_vk * c)) * (Real.exp ((c / 2) * sL) * Real.exp (c * sL)) := by ring
          _ = B * (1 + 2 / (c_vk * c)) * Real.exp ((3 * c / 2) * sL) := by
              rw [← Real.exp_add]; congr 2; ring
      -- Integrate over `[-T, T]`:
      have hcont_left : ContinuousOn (fun y : ℝ => F ((σ₀ : ℂ) + y * I) * smoothKernel x ((σ₀ : ℂ) + y * I))
          (Set.Icc (-T) T) := by
        intro y hy
        have hvk_y : vkHalfWidth T ≤ vkHalfWidth y :=
          vkHalfWidth_anti (by rw [abs_of_pos hT_pos]; exact abs_le.mpr hy)
        have hne1 : ((σ₀ : ℂ) + y * I) ≠ 1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
        have hFc : ContinuousAt (fun t : ℝ => F ((σ₀ : ℂ) + t * I)) y :=
          ContinuousAt.comp (g := F) (f := fun t : ℝ => (σ₀ : ℂ) + t * I)
            (hF_holo _ (by simp; linarith) (by simp; linarith) hne1).continuousAt
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
        have hskc : ContinuousAt (fun t : ℝ => smoothKernel x ((σ₀ : ℂ) + t * I)) y := by
          have hcont : Continuous (fun t : ℝ => smoothKernel x ((σ₀ : ℂ) + t * I)) := by
            unfold smoothKernel
            refine (Complex.continuous_exp.comp (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const).mul continuous_const)).div ?_ ?_
            · exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul
                ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const)
            · intro t; refine mul_ne_zero ?_ ?_ <;> (intro h; have := congrArg Complex.re h; simp at this; linarith)
          exact hcont.continuousAt
        exact (hFc.mul hskc).continuousWithinAt
      set M_L : ℝ := B * (1 + 2 / (c_vk * c)) * (x ^ 2 * Real.exp (-c * sL))
      have hpt_left : ∀ y ∈ Set.Icc (-T) T,
          ‖F ((σ₀ : ℂ) + y * I) * smoothKernel x ((σ₀ : ℂ) + y * I)‖ ≤ M_L * (1 / (σ₀ ^ 2 + y ^ 2)) := by
        intro y hy
        rw [norm_mul]
        have h1 := hF_left y (abs_le.mpr hy)
        have h2 := norm_smoothKernel_le_pos (u := x) (σ := σ₀) (t := y) (by linarith)
        have hexp_comb : Real.exp ((3 * c / 2) * sL) * Real.exp (-4 * c * sL) ≤ Real.exp (-c * sL) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
        calc ‖F ((σ₀ : ℂ) + y * I)‖ * ‖smoothKernel x ((σ₀ : ℂ) + y * I)‖
            ≤ (B * (1 + 2 / (c_vk * c)) * Real.exp ((3 * c / 2) * sL)) *
                (x ^ 2 * Real.exp (-4 * c * sL) / (σ₀ ^ 2 + y ^ 2)) :=
              mul_le_mul h1 (le_trans h2 (div_le_div_of_nonneg_right hx_σ₀ (by positivity)))
                (norm_nonneg _) (by positivity)
          _ = B * (1 + 2 / (c_vk * c)) * x ^ 2 * (Real.exp ((3 * c / 2) * sL) * Real.exp (-4 * c * sL)) *
                (1 / (σ₀ ^ 2 + y ^ 2)) := by ring
          _ ≤ M_L * (1 / (σ₀ ^ 2 + y ^ 2)) := by
              dsimp only [M_L]
              have hM : B * (1 + 2 / (c_vk * c)) * x ^ 2 * (Real.exp ((3 * c / 2) * sL) * Real.exp (-4 * c * sL)) ≤
                  B * (1 + 2 / (c_vk * c)) * (x ^ 2 * Real.exp (-c * sL)) := by
                rw [← mul_assoc (B * (1 + 2 / (c_vk * c))) (x ^ 2)]
                exact mul_le_mul_of_nonneg_left hexp_comb (by positivity)
              exact mul_le_mul_of_nonneg_right hM (by positivity)
      rw [intervalIntegral.integral_of_le (by linarith)]
      calc ‖∫ y in Set.Ioc (-T) T, F ((σ₀ : ℂ) + y * I) * smoothKernel x ((σ₀ : ℂ) + y * I)‖
          ≤ ∫ y in Set.Ioc (-T) T, ‖F ((σ₀ : ℂ) + y * I) * smoothKernel x ((σ₀ : ℂ) + y * I)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y in Set.Ioc (-T) T, M_L * (1 / (σ₀ ^ 2 + y ^ 2)) := by
            refine setIntegral_mono_on ?_ (((integrable_inv_sq_add_sq (by linarith)).const_mul M_L).integrableOn)
              measurableSet_Ioc (fun y hy => hpt_left y ⟨hy.1.le, hy.2⟩)
            exact (hcont_left.norm.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
        _ ≤ ∫ y : ℝ, M_L * (1 / (σ₀ ^ 2 + y ^ 2)) :=
            setIntegral_le_integral ((integrable_inv_sq_add_sq (by linarith)).const_mul M_L)
              (Filter.Eventually.of_forall fun y => by positivity)
        _ = M_L * (Real.pi / σ₀) := by rw [integral_const_mul, integral_inv_sq_add_sq (by linarith)]
        _ ≤ 5 * M_L * Real.pi := by
            have hσ_inv : 1 / σ₀ ≤ 5 := by rw [div_le_iff₀ (by linarith)]; linarith
            have : M_L * (Real.pi / σ₀) = M_L * Real.pi * (1 / σ₀) := by ring
            rw [this]
            have := mul_le_mul_of_nonneg_left hσ_inv (by positivity : (0 : ℝ) ≤ M_L * Real.pi)
            linarith
        _ = 5 * B * (1 + 2 / (c_vk * c)) * (x ^ 2 * Real.exp (-c * sL)) * Real.pi := by
            dsimp only [M_L]; ring
    -- Combine all 4 bounds via triangle inequality!
    rw [hdiff_eq, norm_mul]
    have hinv2pi : ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    rw [hinv2pi]
    have htri : ‖(∫ t in (Set.Icc (-T) T)ᶜ, F ((σ₁ : ℂ) + t * I) * smoothKernel x ((σ₁ : ℂ) + t * I)) +
          (∫ y in (-T)..T, F ((σ₀ : ℂ) + y * I) * smoothKernel x ((σ₀ : ℂ) + y * I)) +
          I * (∫ u in σ₀..σ₁, F ((u : ℂ) - T * I) * smoothKernel x ((u : ℂ) - T * I)) -
          I * (∫ u in σ₀..σ₁, F ((u : ℂ) + T * I) * smoothKernel x ((u : ℂ) + T * I))‖
        ≤ ‖∫ t in (Set.Icc (-T) T)ᶜ, F ((σ₁ : ℂ) + t * I) * smoothKernel x ((σ₁ : ℂ) + t * I)‖ +
          ‖∫ y in (-T)..T, F ((σ₀ : ℂ) + y * I) * smoothKernel x ((σ₀ : ℂ) + y * I)‖ +
          ‖∫ u in σ₀..σ₁, F ((u : ℂ) - T * I) * smoothKernel x ((u : ℂ) - T * I)‖ +
          ‖∫ u in σ₀..σ₁, F ((u : ℂ) + T * I) * smoothKernel x ((u : ℂ) + T * I)‖ := by
      have h1 := norm_sub_le ((∫ t in (Set.Icc (-T) T)ᶜ, F ((σ₁ : ℂ) + t * I) * smoothKernel x ((σ₁ : ℂ) + t * I)) +
          (∫ y in (-T)..T, F ((σ₀ : ℂ) + y * I) * smoothKernel x ((σ₀ : ℂ) + y * I)) +
          I * (∫ u in σ₀..σ₁, F ((u : ℂ) - T * I) * smoothKernel x ((u : ℂ) - T * I)))
          (I * (∫ u in σ₀..σ₁, F ((u : ℂ) + T * I) * smoothKernel x ((u : ℂ) + T * I)))
      have h2 := norm_add_le ((∫ t in (Set.Icc (-T) T)ᶜ, F ((σ₁ : ℂ) + t * I) * smoothKernel x ((σ₁ : ℂ) + t * I)) +
          (∫ y in (-T)..T, F ((σ₀ : ℂ) + y * I) * smoothKernel x ((σ₀ : ℂ) + y * I)))
          (I * (∫ u in σ₀..σ₁, F ((u : ℂ) - T * I) * smoothKernel x ((u : ℂ) - T * I)))
      have h3 := norm_add_le (∫ t in (Set.Icc (-T) T)ᶜ, F ((σ₁ : ℂ) + t * I) * smoothKernel x ((σ₁ : ℂ) + t * I))
          (∫ y in (-T)..T, F ((σ₀ : ℂ) + y * I) * smoothKernel x ((σ₀ : ℂ) + y * I))
      simp only [norm_mul, Complex.norm_I, one_mul] at h1 h2
      linarith
    have hpi_ge : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hpi_div : 1 / (2 * Real.pi) ≤ 1 := div_le_one_of_le₀ hpi_ge (by positivity)
    have hsum_bd : ‖∫ t in (Set.Icc (-T) T)ᶜ, F ((σ₁ : ℂ) + t * I) * smoothKernel x ((σ₁ : ℂ) + t * I)‖ +
          ‖∫ y in (-T)..T, F ((σ₀ : ℂ) + y * I) * smoothKernel x ((σ₀ : ℂ) + y * I)‖ +
          ‖∫ u in σ₀..σ₁, F ((u : ℂ) - T * I) * smoothKernel x ((u : ℂ) - T * I)‖ +
          ‖∫ u in σ₀..σ₁, F ((u : ℂ) + T * I) * smoothKernel x ((u : ℂ) + T * I)‖ ≤
        (100 * B * (1 + 1 / (c_vk * c)) + 100) * (x ^ 2 * Real.exp (-c * sL)) * (2 * Real.pi) := by
      have hpi_le : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
      have hA : (0 : ℝ) ≤ x ^ 2 * Real.exp (-c * sL) := by positivity
      have htail' := le_trans htail_bd htail_final
      have h1 : 48 * B + 12 * B + 12 * B + 5 * B * (1 + 2 / (c_vk * c)) * Real.pi ≤
          (100 * B * (1 + 1 / (c_vk * c)) + 100) * (2 * Real.pi) := by
        have hpi3 : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
        have hpos1 : 0 < 1 / (c_vk * c) := by positivity
        have hBpi : 0 < B * Real.pi := by positivity
        have h2 : 2 / (c_vk * c) = 2 * (1 / (c_vk * c)) := by ring
        rw [h2]
        nlinarith only [hB_pos, hpi3, hpi_le, hpos1, hBpi]
      calc _ ≤ (48 * B + 12 * B + 12 * B + 5 * B * (1 + 2 / (c_vk * c)) * Real.pi) * (x ^ 2 * Real.exp (-c * sL)) := by
            linarith only [htail', hleft_bd, hbot_bd, htop_bd]
        _ ≤ (100 * B * (1 + 1 / (c_vk * c)) + 100) * (2 * Real.pi) * (x ^ 2 * Real.exp (-c * sL)) :=
            mul_le_mul_of_nonneg_right h1 hA
        _ = (100 * B * (1 + 1 / (c_vk * c)) + 100) * (x ^ 2 * Real.exp (-c * sL)) * (2 * Real.pi) := by ring
    calc 1 / (2 * Real.pi) * _
        ≤ 1 / (2 * Real.pi) * ((100 * B * (1 + 1 / (c_vk * c)) + 100) * (x ^ 2 * Real.exp (-c * sL)) * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left (le_trans htri hsum_bd) (by positivity)
      _ = (100 * B * (1 + 1 / (c_vk * c)) + 100) * (x ^ 2 * Real.exp (-c * sL)) := by
          field_simp [Real.pi_pos.ne']

end Goldbach.PNTEffective
