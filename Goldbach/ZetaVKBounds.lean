import Mathlib
import Goldbach.ZetaVK

/-!
# Phase 3: Bounds for `ζ` and `ζ'/ζ` in the half-width VK zero-free region

This file proves `Goldbach.ZetaVKBounds.zeta_VK_region_bounds_proved : ZetaVKRegionBounds hVK_ax`
for any `hVK_ax : ZetaZeroVKRegion` (in particular for `Goldbach.ZetaVK.zeta_zero_VK_region_proved`),
with **zero custom axioms** and **zero `sorry`**.
-/

open Complex Real Filter Topology Set MeasureTheory

namespace Goldbach.ZetaVKBounds

open Goldbach Goldbach.ZetaRichert Goldbach.ZetaVK

/-- Nonvanishing of `ζ` in the VK zero-free region `Re w > 1 - min δ₀ (c₀ / vkF (|Im w| + 3))`. -/
private lemma vk_zero_free (hVK_ax : ZetaZeroVKRegion) (w : ℂ)
    (hw_lo : 1 - min (delta0 hVK_ax) (cVK hVK_ax / vkF (|w.im| + 3)) < w.re) :
    riemannZeta w ≠ 0 := by
  by_cases hre1 : 1 ≤ w.re
  · exact riemannZeta_ne_zero_of_one_le_re hre1
  · push Not at hre1
    have hδ_le : min (delta0 hVK_ax) (cVK hVK_ax / vkF (|w.im| + 3)) ≤ 1 / 2 :=
      le_trans (min_le_left _ _) (hdelta0_le_half hVK_ax)
    have hre_pos : 0 < w.re := by linarith
    intro h0
    have hmem : w ∈ zetaZerosUpTo (|w.im| + 3) :=
      mem_zetaZerosUpTo.mpr ⟨h0, ⟨by linarith, by linarith⟩, abs_le.mp (by linarith)⟩
    have hbd := hVK_spec hVK_ax (|w.im| + 3) (by linarith [abs_nonneg w.im]) w hmem
    linarith

/-- Continuity of `vkF` on `[3, ∞)`. -/
private lemma continuousOn_vkF : ContinuousOn vkF (Set.Ici (3 : ℝ)) := by
  unfold vkF
  have hlog_pos : ∀ x ∈ Set.Ici (3 : ℝ), Real.log x ≠ 0 := fun x hx => by
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h1 : 1 < Real.log x := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le this hx)
    linarith
  have hll_pos : ∀ x ∈ Set.Ici (3 : ℝ), Real.log (Real.log x) ≠ 0 := fun x hx => by
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h1 : 1 < Real.log x := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le this hx)
    exact ne_of_gt (Real.log_pos h1)
  have hcont_log : ContinuousOn Real.log (Set.Ici (3 : ℝ)) :=
    Real.continuousOn_log.mono (fun x hx => ne_of_gt (lt_of_lt_of_le (by norm_num) hx))
  have hcont_ll : ContinuousOn (fun x => Real.log (Real.log x)) (Set.Ici (3 : ℝ)) :=
    Real.continuousOn_log.comp hcont_log (fun x hx => hlog_pos x hx)
  exact (hcont_log.rpow_const (fun x hx => Or.inl (hlog_pos x hx))).mul
    (hcont_ll.rpow_const (fun x hx => Or.inl (hll_pos x hx)))

/-- For `t ≥ 100`, `vkF (t + 4) ≤ 1.01 * vkF (t + 3)`. -/
private lemma vkF_shift_le {t : ℝ} (ht : 100 ≤ t) :
    vkF (t + 4) ≤ (1.01 : ℝ) * vkF (t + 3) := by
  have ht3 : 103 ≤ t + 3 := by linarith
  have hlog3_gt4 : 4 < Real.log (t + 3) := by
    have h1 : Real.exp 4 < 103 := by
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      calc (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 := by gcongr
        _ < 103 := by norm_num
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 4) (lt_of_lt_of_le h1 ht3)
  have hll3_gt1 : 1 < Real.log (Real.log (t + 3)) := by
    have : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) (lt_trans this hlog3_gt4)
  have hlog4_ge : Real.log (t + 3) ≤ Real.log (t + 4) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog4_nn : 0 ≤ Real.log (t + 4) := by linarith
  have hll4_nn : 0 ≤ Real.log (Real.log (t + 4)) := by
    have := Real.log_le_log (by linarith) hlog4_ge
    linarith
  have hlog_ratio : Real.log (t + 4) ≤ (1.01 : ℝ) * Real.log (t + 3) := by
    have h1 : Real.log (t + 4) = Real.log (t + 3) + Real.log ((t + 4) / (t + 3)) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      congr 1; field_simp
    have h2 : Real.log ((t + 4) / (t + 3)) ≤ (t + 4) / (t + 3) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h3 : (t + 4) / (t + 3) - 1 = 1 / (t + 3) := by field_simp; ring
    have h4 : 1 / (t + 3) ≤ 1 / 103 := one_div_le_one_div_of_le (by norm_num) ht3
    nlinarith
  have hll_ratio : Real.log (Real.log (t + 4)) ≤ (1.01 : ℝ) * Real.log (Real.log (t + 3)) := by
    have h1 : Real.log (Real.log (t + 4)) ≤ Real.log ((1.01 : ℝ) * Real.log (t + 3)) :=
      Real.log_le_log (by linarith) hlog_ratio
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have h2 : Real.log (1.01 : ℝ) ≤ 0.01 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1.01 by norm_num)]
    nlinarith
  unfold vkF
  have hlog3_nn : 0 ≤ Real.log (t + 3) := by linarith
  have hll3_nn : 0 ≤ Real.log (Real.log (t + 3)) := by linarith
  calc (Real.log (t + 4)) ^ ((2 : ℝ) / 3) * (Real.log (Real.log (t + 4))) ^ ((1 : ℝ) / 3)
      ≤ ((1.01 : ℝ) * Real.log (t + 3)) ^ ((2 : ℝ) / 3) *
        ((1.01 : ℝ) * Real.log (Real.log (t + 3))) ^ ((1 : ℝ) / 3) :=
          mul_le_mul
            (Real.rpow_le_rpow hlog4_nn hlog_ratio (by norm_num))
            (Real.rpow_le_rpow hll4_nn hll_ratio (by norm_num))
            (Real.rpow_nonneg hll4_nn _)
            (Real.rpow_nonneg (by positivity) _)
    _ = ((1.01 : ℝ) ^ ((2 : ℝ) / 3) * (1.01 : ℝ) ^ ((1 : ℝ) / 3)) *
        ((Real.log (t + 3)) ^ ((2 : ℝ) / 3) * (Real.log (Real.log (t + 3))) ^ ((1 : ℝ) / 3)) := by
          rw [Real.mul_rpow (by norm_num) hlog3_nn, Real.mul_rpow (by norm_num) hll3_nn]; ring
    _ = (1.01 : ℝ) * ((Real.log (t + 3)) ^ ((2 : ℝ) / 3) * (Real.log (Real.log (t + 3))) ^ ((1 : ℝ) / 3)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1.01)]; norm_num

/-- Elementary inequality: for `x ≥ 4`, `x^(2/3) * (log x)^(4/3) ≤ 7 * x`. -/
private lemma rpow_two_thirds_mul_log_four_thirds_le {x : ℝ} (hx : 4 ≤ x) :
    x ^ ((2 : ℝ) / 3) * (Real.log x) ^ ((4 : ℝ) / 3) ≤ 7 * x := by
  have hxpos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog_le : Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
    have h1 : Real.log (x ^ ((1 : ℝ) / 4)) = (1 / 4 : ℝ) * Real.log x := by
      rw [Real.log_rpow hxpos]
    have h2 : Real.log (x ^ ((1 : ℝ) / 4)) ≤ x ^ ((1 : ℝ) / 4) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos _)
    linarith
  have hpow : (Real.log x) ^ ((4 : ℝ) / 3) ≤ (4 * x ^ ((1 : ℝ) / 4)) ^ ((4 : ℝ) / 3) :=
    Real.rpow_le_rpow (le_of_lt hlog_pos) hlog_le (by norm_num)
  have h4pow : (4 : ℝ) ^ ((4 : ℝ) / 3) ≤ 7 := by
    have h1 : ((4 : ℝ) ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) = 256 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    have h2 : ((4 : ℝ) ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) ≤ (7 : ℝ) ^ (3 : ℕ) := by
      rw [h1]; norm_num
    nlinarith [sq_nonneg ((4 : ℝ) ^ ((4 : ℝ) / 3) - 7),
               Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) ((4 : ℝ) / 3)]
  have hmul : (4 * x ^ ((1 : ℝ) / 4)) ^ ((4 : ℝ) / 3) =
      (4 : ℝ) ^ ((4 : ℝ) / 3) * x ^ ((1 : ℝ) / 3) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (le_of_lt hxpos) _),
        ← Real.rpow_mul (le_of_lt hxpos)]
    norm_num
  calc x ^ ((2 : ℝ) / 3) * (Real.log x) ^ ((4 : ℝ) / 3)
      ≤ x ^ ((2 : ℝ) / 3) * ((4 : ℝ) ^ ((4 : ℝ) / 3) * x ^ ((1 : ℝ) / 3)) := by
        rw [← hmul]
        exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (le_of_lt hxpos) _)
    _ = (4 : ℝ) ^ ((4 : ℝ) / 3) * (x ^ ((2 : ℝ) / 3) * x ^ ((1 : ℝ) / 3)) := by ring
    _ = (4 : ℝ) ^ ((4 : ℝ) / 3) * x := by
        rw [← Real.rpow_add hxpos]; norm_num
    _ ≤ 7 * x := by nlinarith

/-- For `Re(w) ≥ 3/2`, `‖ζ(w)‖ ≤ C`. -/
private lemma norm_riemannZeta_le_of_re_ge_three_halves :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, (3 / 2 : ℝ) ≤ w.re → ‖riemannZeta w‖ ≤ C := by
  have hsum : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
    have h1 := Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 3 / 2 by norm_num)
    have h2 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
      h1.comp_injective Nat.succ_injective
    refine h2.congr (fun n => ?_)
    push_cast
    rw [Real.rpow_neg (by positivity)]
  refine ⟨∑' n : ℕ, ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) + 1, ?_, fun w hw => ?_⟩
  · have hnn : 0 ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) :=
      tsum_nonneg (fun n => Real.rpow_nonneg (by positivity) _)
    linarith
  · rw [zeta_eq_tsum_one_div_nat_add_one_cpow (lt_of_lt_of_le (by norm_num) hw)]
    have hterm : ∀ n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ w‖ ≤ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
      intro n
      rw [norm_div, norm_one]
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hn, one_div, ← Real.rpow_neg (le_of_lt hn)]
      have hre_neg : -w.re ≤ -(3 / 2 : ℝ) := neg_le_neg hw
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hre_neg
    have hsumm_w : Summable (fun n : ℕ => ‖(1 : ℂ) / ((n : ℂ) + 1) ^ w‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum
    have hle : ‖∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ w‖ ≤
        ∑' n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ w‖ := norm_tsum_le_tsum_norm hsumm_w
    have hle2 : ∑' n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ w‖ ≤
        ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) :=
      Summable.tsum_le_tsum hterm hsumm_w hsum
    linarith

/-- For `Re(w) > 1`, `‖ζ'(w) / ζ(w)‖ ≤ (-ζ'(Re w) / ζ(Re w)).re`. -/
private lemma norm_logDeriv_zeta_le_real {w : ℂ} (hw : 1 < w.re) :
    ‖deriv riemannZeta w / riemannZeta w‖ ≤
      (-deriv riemannZeta (w.re : ℂ) / riemannZeta (w.re : ℂ)).re := by
  have hL_w : LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) w =
      -deriv riemannZeta w / riemannZeta w :=
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hw
  have hL_r : LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (w.re : ℂ) =
      -deriv riemannZeta (w.re : ℂ) / riemannZeta (w.re : ℂ) :=
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simpa using hw)
  have hnorm_eq : ‖deriv riemannZeta w / riemannZeta w‖ =
      ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) w‖ := by
    rw [hL_w, neg_div, norm_neg]
  rw [hnorm_eq, ← hL_r]
  have habs : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (w.re : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hw)
  have hsumm_norm : Summable (fun n : ℕ =>
      ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) w n‖) := by
    refine habs.norm.congr (fun n => ?_)
    by_cases hn : n = 0
    · simp [hn, LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real]
      rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.ofReal_re]
  have hterm_eq : ∀ n : ℕ,
      ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) w n‖ =
      (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (w.re : ℂ) n).re := by
    intro n
    by_cases hn : n = 0
    · simp [hn, LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      have hcpow : ((n : ℂ) ^ (w.re : ℂ)) = (((n : ℝ) ^ w.re : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (le_of_lt hn_pos)]
      rw [hcpow, ← Complex.ofReal_div, Complex.ofReal_re]
  calc ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) w‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) w n‖ :=
        norm_tsum_le_tsum_norm hsumm_norm
    _ = ∑' n : ℕ, (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (w.re : ℂ) n).re := by
        congr 1; ext n; exact hterm_eq n
    _ = (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (w.re : ℂ)).re := by
        rw [LSeries, Complex.re_tsum habs]

/-- Compactness bound for bounded height `|w.im| ≤ T₁`. -/
private lemma bounded_height_bounds (hVK_ax : ZetaZeroVKRegion) (T₁ : ℝ) (hT₁ : 1 ≤ T₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ,
      1 - (1 / 2 : ℝ) * min (delta0 hVK_ax) (cVK hVK_ax / vkF (|w.im| + 3)) ≤ w.re →
      w.re ≤ 4 → |w.im| ≤ T₁ → w ≠ 1 →
      ‖riemannZeta w‖ ≤ C * (Real.log (|w.im| + 2) + 1 / ‖w - 1‖) ∧
      ‖deriv riemannZeta w / riemannZeta w‖ ≤ C * (Real.log (|w.im| + 2) + 1 / ‖w - 1‖) := by
  let g : ℂ → ℂ := fun z => if z = 1 then 1 else (z - 1) * riemannZeta z
  have hg_cont_at_1 : ContinuousAt g 1 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hres := Metric.tendsto_nhdsWithin_nhds.mp riemannZeta_residue_one ε hε
    obtain ⟨δ, hδ, hball⟩ := hres
    refine ⟨δ, hδ, fun z hz => ?_⟩
    by_cases hz1 : z = 1
    · simp [g, hz1, hε]
    · have hmem : z ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := hz1
      simpa [g, hz1] using hball hmem hz
  have hg_diff_compl : DifferentiableOn ℂ g (Set.univ \ {(1 : ℂ)}) := by
    intro z hz
    have hz1 : z ≠ 1 := Set.mem_compl_singleton_iff.mp hz.2
    have hdiff_mul : DifferentiableAt ℂ (fun s => (s - 1) * riemannZeta s) z :=
      (differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hz1)
    have heq : g =ᶠ[nhds z] (fun s => (s - 1) * riemannZeta s) := by
      filter_upwards [isOpen_ne.mem_nhds hz1] with s hs
      exact if_neg hs
    exact (hdiff_mul.congr_of_eventuallyEq heq).differentiableWithinAt
  have hg_diff : Differentiable ℂ g := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (Filter.univ_mem)).mp ⟨hg_diff_compl, hg_cont_at_1⟩
  have hg_cont : Continuous g := hg_diff.continuous
  have hg'_cont : Continuous (deriv g) :=
    (hg_diff.contDiff (n := 2)).continuous_deriv (by norm_num)
  let K : Set ℂ := {w : ℂ |
    1 - (1 / 2 : ℝ) * min (delta0 hVK_ax) (cVK hVK_ax / vkF (|w.im| + 3)) ≤ w.re ∧
    w.re ≤ 4 ∧ |w.im| ≤ T₁}
  have hK_compact : IsCompact K := by
    let box : Set ℂ :=
      (Complex.equivRealProdCLM.toHomeomorph) ⁻¹' (Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc (-T₁) T₁)
    have hbox : IsCompact box :=
      (Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage).mpr
        (isCompact_Icc.prod isCompact_Icc)
    have hK_sub : K ⊆ box := by
      intro w hw
      refine ⟨⟨?_, hw.2.1⟩, abs_le.mp hw.2.2⟩
      have hδle : min (delta0 hVK_ax) (cVK hVK_ax / vkF (|w.im| + 3)) ≤ 1 / 2 :=
        le_trans (min_le_left _ _) (hdelta0_le_half hVK_ax)
      change (0 : ℝ) ≤ w.re
      linarith [hw.1]
    have hK_closed : IsClosed K := by
      have hcont_bd : Continuous (fun w : ℂ =>
          1 - (1 / 2 : ℝ) * min (delta0 hVK_ax) (cVK hVK_ax / vkF (|w.im| + 3))) := by
        have hcont_vkF : Continuous (fun w : ℂ => vkF (|w.im| + 3)) :=
          continuousOn_vkF.comp_continuous (continuous_abs.comp Complex.continuous_im |>.add continuous_const)
            (fun w => show (3 : ℝ) ≤ |w.im| + 3 by linarith [abs_nonneg w.im])
        have hne : ∀ w : ℂ, vkF (|w.im| + 3) ≠ 0 := fun w =>
          ne_of_gt (vkF_pos (by linarith [abs_nonneg w.im]))
        exact continuous_const.sub (continuous_const.mul
          (continuous_const.min (continuous_const.div hcont_vkF hne)))
      have h1 : IsClosed {w : ℂ |
          1 - (1 / 2 : ℝ) * min (delta0 hVK_ax) (cVK hVK_ax / vkF (|w.im| + 3)) ≤ w.re} :=
        isClosed_le hcont_bd Complex.continuous_re
      have h2 : IsClosed {w : ℂ | w.re ≤ 4} := isClosed_le Complex.continuous_re continuous_const
      have h3 : IsClosed {w : ℂ | |w.im| ≤ T₁} :=
        isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
      exact h1.inter (h2.inter h3)
    exact hbox.of_isClosed_subset hK_closed hK_sub
  have h1_mem_K : (1 : ℂ) ∈ K := by
    refine ⟨?_, by norm_num, by simp; linarith⟩
    have hmin_nn : 0 ≤ min (delta0 hVK_ax) (cVK hVK_ax / vkF (|(1 : ℂ).im| + 3)) := by
      refine le_min (le_of_lt (hdelta0 hVK_ax)) ?_
      exact le_of_lt (div_pos (hcVK hVK_ax) (vkF_pos (by simp)))
    simp only [Complex.one_re]; linarith
  have hK_ne : K.Nonempty := ⟨1, h1_mem_K⟩
  have hg_ne_zero : ∀ w ∈ K, g w ≠ 0 := by
    intro w hw
    by_cases hw1 : w = 1
    · simp [g, hw1]
    · simp only [g, hw1, ↓reduceIte]
      refine mul_ne_zero (sub_ne_zero.mpr hw1) ?_
      have hδpos : 0 < min (delta0 hVK_ax) (cVK hVK_ax / vkF (|w.im| + 3)) :=
        lt_min (hdelta0 hVK_ax) (div_pos (hcVK hVK_ax) (vkF_pos (by linarith [abs_nonneg w.im])))
      exact vk_zero_free hVK_ax w (by linarith [hw.1])
  obtain ⟨w_max, -, hw_max⟩ := hK_compact.exists_isMaxOn hK_ne (hg_cont.norm.continuousOn)
  obtain ⟨w'_max, -, hw'_max⟩ := hK_compact.exists_isMaxOn hK_ne (hg'_cont.norm.continuousOn)
  obtain ⟨w_min, hw_min_mem, hw_min⟩ := hK_compact.exists_isMinOn hK_ne (hg_cont.norm.continuousOn)
  set M_g := ‖g w_max‖
  set M_g' := ‖deriv g w'_max‖
  set m_g := ‖g w_min‖
  have hm_g_pos : 0 < m_g := norm_pos_iff.mpr (hg_ne_zero w_min hw_min_mem)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨max (M_g + 1) (M_g' / m_g / Real.log 2 + 1), by positivity, fun w hre_lo hre_hi him hw1 => ?_⟩
  have hwK : w ∈ K := ⟨hre_lo, hre_hi, him⟩
  have hgw_eq : g w = (w - 1) * riemannZeta w := if_neg hw1
  have hgw_le : ‖g w‖ ≤ M_g := hw_max hwK
  have hgw'_le : ‖deriv g w‖ ≤ M_g' := hw'_max hwK
  have hgw_ge : m_g ≤ ‖g w‖ := hw_min hwK
  have hlog_ge : Real.log 2 ≤ Real.log (|w.im| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg w.im])
  have hw1_pos : 0 < ‖w - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw1)
  have hlog_nn : 0 ≤ Real.log (|w.im| + 2) := le_trans (le_of_lt hlog2_pos) hlog_ge
  have hC1 : M_g + 1 ≤ max (M_g + 1) (M_g' / m_g / Real.log 2 + 1) := le_max_left _ _
  have hC2 : M_g' / m_g / Real.log 2 + 1 ≤ max (M_g + 1) (M_g' / m_g / Real.log 2 + 1) := le_max_right _ _
  constructor
  · have hζ_norm : ‖riemannZeta w‖ = ‖g w‖ / ‖w - 1‖ := by
      rw [hgw_eq, norm_mul, mul_div_cancel_left₀ _ (ne_of_gt hw1_pos)]
    rw [hζ_norm]
    calc ‖g w‖ / ‖w - 1‖ ≤ M_g * (1 / ‖w - 1‖) := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right hgw_le (le_of_lt hw1_pos)
      _ ≤ (M_g + 1) * (Real.log (|w.im| + 2) + 1 / ‖w - 1‖) := by
          nlinarith [div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) (le_of_lt hw1_pos)]
      _ ≤ max (M_g + 1) (M_g' / m_g / Real.log 2 + 1) * (Real.log (|w.im| + 2) + 1 / ‖w - 1‖) :=
          mul_le_mul_of_nonneg_right hC1 (by positivity)
  · have hderiv_g : deriv g w = riemannZeta w + (w - 1) * deriv riemannZeta w := by
      have heq : g =ᶠ[nhds w] (fun s => (s - 1) * riemannZeta s) := by
        filter_upwards [isOpen_ne.mem_nhds hw1] with s hs
        exact if_neg hs
      rw [heq.deriv_eq]
      have h1 : HasDerivAt (fun s : ℂ => s - 1) 1 w := (hasDerivAt_id w).sub_const 1
      have h2 : HasDerivAt riemannZeta (deriv riemannZeta w) w :=
        (differentiableAt_riemannZeta hw1).hasDerivAt
      have hm := (h1.mul h2).deriv
      simpa [Pi.mul_def, one_mul] using hm
    have hζ_ne : riemannZeta w ≠ 0 := by
      intro h0
      exact hg_ne_zero w hwK (by simp [hgw_eq, h0])
    have hld_eq : deriv riemannZeta w / riemannZeta w =
        deriv g w / g w - 1 / (w - 1) := by
      rw [hderiv_g, hgw_eq]
      field_simp [sub_ne_zero.mpr hw1, hζ_ne]
      ring
    rw [hld_eq]
    have htri : ‖deriv g w / g w - 1 / (w - 1)‖ ≤ ‖deriv g w‖ / ‖g w‖ + 1 / ‖w - 1‖ := by
      calc ‖deriv g w / g w - 1 / (w - 1)‖
          ≤ ‖deriv g w / g w‖ + ‖(1 : ℂ) / (w - 1)‖ := norm_sub_le _ _
        _ = ‖deriv g w‖ / ‖g w‖ + 1 / ‖w - 1‖ := by rw [norm_div, norm_div, norm_one]
    have hratio : ‖deriv g w‖ / ‖g w‖ ≤ M_g' / m_g :=
      div_le_div₀ (norm_nonneg _) hgw'_le hm_g_pos hgw_ge
    have hratio2 : M_g' / m_g ≤ (M_g' / m_g / Real.log 2 + 1) * Real.log (|w.im| + 2) := by
      have h1 : M_g' / m_g = (M_g' / m_g / Real.log 2) * Real.log 2 := by
        field_simp [ne_of_gt hlog2_pos]
      have h2 : (M_g' / m_g / Real.log 2) * Real.log 2 ≤
          (M_g' / m_g / Real.log 2) * Real.log (|w.im| + 2) :=
        mul_le_mul_of_nonneg_left hlog_ge (by positivity)
      nlinarith
    have h1_le : (1 : ℝ) ≤ max (M_g + 1) (M_g' / m_g / Real.log 2 + 1) := by
      have : 0 ≤ M_g' / m_g / Real.log 2 := by positivity
      linarith
    calc ‖deriv g w / g w - 1 / (w - 1)‖
        ≤ M_g' / m_g + 1 / ‖w - 1‖ := by linarith
      _ ≤ (M_g' / m_g / Real.log 2 + 1) * Real.log (|w.im| + 2) +
          max (M_g + 1) (M_g' / m_g / Real.log 2 + 1) * (1 / ‖w - 1‖) := by
            have : 1 / ‖w - 1‖ ≤ max (M_g + 1) (M_g' / m_g / Real.log 2 + 1) * (1 / ‖w - 1‖) := by
              nlinarith [div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) (le_of_lt hw1_pos)]
            linarith
      _ ≤ max (M_g + 1) (M_g' / m_g / Real.log 2 + 1) * (Real.log (|w.im| + 2) + 1 / ‖w - 1‖) := by
            nlinarith

set_option maxHeartbeats 400000 in
/-- Borel-Carathéodory bound for `‖ζ'(w)/ζ(w)‖` in the transition strip
`1 - (1/2) δ(|t|+3) ≤ w.re < 1 + d₀` at large height `|t| ≥ 100`. -/
private lemma logDeriv_transition_bound (hVK_ax : ZetaZeroVKRegion)
    {C_z C_inv M_log : ℝ} (hCz_pos : 0 < C_z) (hCinv_pos : 0 < C_inv)
    (hM_log_ge1 : 1 ≤ M_log) (hM_log_ge : Real.log (max 1 (C_z * C_inv)) + 4 ≤ M_log)
    (hCinv_ge1 : 2 / delta0 hVK_ax ≤ C_inv) (hCinv_ge2 : 4 / cVK hVK_ax ≤ C_inv)
    {w : ℂ} (ht_ge : 100 ≤ |w.im|)
    (hd₀_le_q : min (delta0 hVK_ax) (cVK hVK_ax / vkF (|w.im| + 4)) ≤ 1 / 4)
    (hre_lo : 1 - (1 / 2 : ℝ) * min (delta0 hVK_ax) (cVK hVK_ax / vkF (|w.im| + 3)) ≤ w.re)
    (hre_lt : w.re < 1 + min (delta0 hVK_ax) (cVK hVK_ax / vkF (|w.im| + 4)))
    (hRichert_zone : ∀ z : ℂ,
      1 - 0.9 * min (delta0 hVK_ax) (cVK hVK_ax / vkF (|w.im| + 4)) ≤ z.re → z.re ≤ 2 →
      3 ≤ |z.im| → |z.im| ≤ |w.im| + 1 →
      ‖riemannZeta z‖ ≤ C_z * Real.log (|w.im| + 2)) :
    ‖deriv riemannZeta w / riemannZeta w‖ ≤
      (70 * M_log * (1 / delta0 hVK_ax + 14 / cVK hVK_ax)) * Real.log (|w.im| + 2) := by
  set δ₀ := delta0 hVK_ax
  set c₀ := cVK hVK_ax
  set t := w.im
  set d₀ := min δ₀ (c₀ / vkF (|t| + 4))
  have hδ₀_pos : 0 < δ₀ := hdelta0 hVK_ax
  have hc₀_pos : 0 < c₀ := hcVK hVK_ax
  have hd₀_pos : 0 < d₀ := lt_min hδ₀_pos (div_pos hc₀_pos (vkF_pos (by linarith)))
  have hlog2_ge1 : 1 ≤ Real.log (|t| + 2) := by
    have : Real.exp 1 < 102 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hlog4_gt4 : 4 < Real.log (|t| + 4) := by
    have h1 : Real.exp 4 < 104 := by
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      calc (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 := by gcongr
        _ < 104 := by norm_num
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 4) (by linarith)
  have hll4_gt1 : 1 < Real.log (Real.log (|t| + 4)) := by
    have : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) (lt_trans this hlog4_gt4)
  have hlog4_le_2log2 : Real.log (|t| + 4) ≤ 2 * Real.log (|t| + 2) := by
    have h1 : |t| + 4 ≤ (|t| + 2) ^ 2 := by nlinarith
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_pow] at h2; push_cast at h2; linarith
  have hvk_le_log4 : vkF (|t| + 4) ≤ Real.log (|t| + 4) := by
    unfold vkF
    have hx : 0 < Real.log (|t| + 4) := by linarith
    have hll_le : Real.log (Real.log (|t| + 4)) ≤ Real.log (|t| + 4) := by
      linarith [Real.log_le_sub_one_of_pos hx]
    calc (Real.log (|t| + 4)) ^ ((2 : ℝ) / 3) * (Real.log (Real.log (|t| + 4))) ^ ((1 : ℝ) / 3)
        ≤ (Real.log (|t| + 4)) ^ ((2 : ℝ) / 3) * (Real.log (|t| + 4)) ^ ((1 : ℝ) / 3) := by gcongr
      _ = Real.log (|t| + 4) := by rw [← Real.rpow_add hx]; norm_num
  set s₀ : ℂ := ((1 + d₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hs₀_re : s₀.re = 1 + d₀ := by simp [s₀]
  have hs₀_im : s₀.im = t := by simp [s₀]
  have hR_pos : 0 < 1.9 * d₀ := by positivity
  have hz_props : ∀ z ∈ Metric.ball s₀ (1.9 * d₀),
      z ≠ 1 ∧ 1 - 0.9 * d₀ ≤ z.re ∧ z.re ≤ 2 ∧
      3 ≤ |z.im| ∧ |z.im| ≤ |t| + 1 ∧ riemannZeta z ≠ 0 := by
    intro z hz
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have hre_diff : |z.re - (1 + d₀)| < 1.9 * d₀ := by
      have := Complex.abs_re_le_norm (z - s₀)
      simp [hs₀_re] at this; linarith
    have him_diff : |z.im - t| < 1.9 * d₀ := by
      have := Complex.abs_im_le_norm (z - s₀)
      simp [hs₀_im] at this; linarith
    have hz_re_lo : 1 - 0.9 * d₀ < z.re := by linarith [(abs_lt.mp hre_diff).1]
    have hz_re_hi : z.re ≤ 2 := by linarith [(abs_lt.mp hre_diff).2]
    have hzim_lo : 3 ≤ |z.im| := by
      have h1 : |t| - |z.im| ≤ |t - z.im| := abs_sub_abs_le_abs_sub t z.im
      rw [abs_sub_comm] at h1; linarith
    have hzim_hi : |z.im| ≤ |t| + 1 := by
      have h1 : |z.im| - |t| ≤ |z.im - t| := abs_sub_abs_le_abs_sub z.im t
      linarith
    have hz1 : z ≠ 1 := by
      intro h0; rw [h0] at hzim_lo; simp at hzim_lo; linarith
    have hz_ne0 : riemannZeta z ≠ 0 := by
      have hδ_le : d₀ ≤ min δ₀ (c₀ / vkF (|z.im| + 3)) := by
        refine le_min (min_le_left _ _) ?_
        exact le_trans (min_le_right _ _)
          (div_le_div_of_nonneg_left (le_of_lt hc₀_pos) (vkF_pos (by linarith))
            (vkF_mono (by linarith) (by linarith)))
      exact vk_zero_free hVK_ax z (by linarith)
    exact ⟨hz1, le_of_lt hz_re_lo, hz_re_hi, hzim_lo, hzim_hi, hz_ne0⟩
  have hs₀_ne0 : riemannZeta s₀ ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by rw [hs₀_re]; linarith)
  have hdiff_ratio : DifferentiableOn ℂ (fun z => riemannZeta z / riemannZeta s₀) (Metric.ball s₀ (1.9 * d₀)) :=
    fun z hz => ((differentiableAt_riemannZeta (hz_props z hz).1).div_const _).differentiableWithinAt
  have hne_ratio : ∀ z ∈ Metric.ball s₀ (1.9 * d₀), riemannZeta z / riemannZeta s₀ ≠ 0 :=
    fun z hz => div_ne_zero (hz_props z hz).2.2.2.2.2 hs₀_ne0
  obtain ⟨L, hL_diff, hL_s₀, hL_exp, hL_deriv⟩ :=
    Goldbach.ZetaVK.exists_holomorphic_log_on_ball hR_pos hdiff_ratio hne_ratio (div_self hs₀_ne0)
  set M := M_log * Real.log (Real.log (|t| + 4))
  have hM_pos : 0 < M := mul_pos (by linarith) (by linarith)
  have hL_re_le : ∀ z ∈ Metric.ball s₀ (1.9 * d₀), (L z).re ≤ M := by
    intro z hz
    obtain ⟨-, hz_lo, hz_hi, hzim_lo, hzim_hi, -⟩ := hz_props z hz
    have hζz := hRichert_zone z hz_lo hz_hi hzim_lo hzim_hi
    have hinv_s₀ : ‖riemannZeta s₀‖⁻¹ ≤ 1 + 1 / d₀ := by
      have h1 := Goldbach.ZetaVK.inv_norm_riemannZeta_le (s := s₀) (by rw [hs₀_re]; linarith)
      have hsub : s₀.re - 1 = d₀ := by linarith
      rwa [hsub] at h1
    have hinv_le : ‖riemannZeta s₀‖⁻¹ ≤ C_inv * Real.log (|t| + 2) := by
      have h1 : 1 + 1 / d₀ ≤ 2 / d₀ := by
        have hle1 : 1 ≤ 1 / d₀ := (one_le_div hd₀_pos).mpr (by linarith)
        have heq2 : 2 / d₀ = 1 / d₀ + 1 / d₀ := by ring
        linarith
      have h2 : 2 / d₀ ≤ C_inv * Real.log (|t| + 2) := by
        rcases le_total δ₀ (c₀ / vkF (|t| + 4)) with hle | hle
        · have hd_eq : d₀ = δ₀ := min_eq_left hle
          rw [hd_eq]
          nlinarith [div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (le_of_lt hδ₀_pos)]
        · have hd_eq : d₀ = c₀ / vkF (|t| + 4) := min_eq_right hle
          rw [hd_eq, div_div_eq_mul_div]
          have h3 : 2 * vkF (|t| + 4) / c₀ ≤ (4 / c₀) * Real.log (|t| + 2) := by
            have := le_trans hvk_le_log4 hlog4_le_2log2
            rw [div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hc₀_pos)
          exact le_trans h3 (mul_le_mul_of_nonneg_right hCinv_ge2 (by linarith))
      exact le_trans hinv_s₀ (le_trans h1 h2)
    have hratio_norm : ‖riemannZeta z / riemannZeta s₀‖ ≤
        (C_z * C_inv) * (Real.log (|t| + 2)) ^ 2 := by
      rw [norm_div, div_eq_mul_inv]
      calc ‖riemannZeta z‖ * ‖riemannZeta s₀‖⁻¹
          ≤ (C_z * Real.log (|t| + 2)) * (C_inv * Real.log (|t| + 2)) :=
            mul_le_mul hζz hinv_le (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
        _ = (C_z * C_inv) * (Real.log (|t| + 2)) ^ 2 := by ring
    have hexp_norm : Real.exp (L z).re = ‖riemannZeta z / riemannZeta s₀‖ := by
      rw [← Complex.norm_exp, hL_exp z hz]
    have hre_eq : (L z).re = Real.log ‖riemannZeta z / riemannZeta s₀‖ := by
      rw [← hexp_norm, Real.log_exp]
    rw [hre_eq]
    have hpos_ratio : 0 < ‖riemannZeta z / riemannZeta s₀‖ :=
      norm_pos_iff.mpr (hne_ratio z hz)
    have hlog_le : Real.log ‖riemannZeta z / riemannZeta s₀‖ ≤
        Real.log (max 1 (C_z * C_inv) * (Real.log (|t| + 4)) ^ 2) := by
      refine Real.log_le_log hpos_ratio (le_trans hratio_norm ?_)
      have h1 : Real.log (|t| + 2) ≤ Real.log (|t| + 4) :=
        Real.log_le_log (by linarith) (by linarith)
      exact mul_le_mul (le_max_right _ _)
        (pow_le_pow_left₀ (by linarith) h1 2) (by positivity) (by positivity)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_le
    push_cast at hlog_le
    have hlog_max_nn : 0 ≤ Real.log (max 1 (C_z * C_inv)) :=
      Real.log_nonneg (le_max_left _ _)
    nlinarith
  have hw_dist : ‖w - s₀‖ < 1.55 * d₀ := by
    have hsub : w - s₀ = ((w.re - (1 + d₀) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [s₀, t]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    have hδ_ratio : min δ₀ (c₀ / vkF (|t| + 3)) ≤ (1.01 : ℝ) * d₀ := by
      have hvk := vkF_shift_le ht_ge
      rcases le_total δ₀ (c₀ / vkF (|t| + 4)) with hle | hle
      · have : d₀ = δ₀ := min_eq_left hle
        rw [this]; exact le_trans (min_le_left _ _) (by linarith)
      · have hd_eq : d₀ = c₀ / vkF (|t| + 4) := min_eq_right hle
        rw [hd_eq]
        refine le_trans (min_le_right _ _) ?_
        have hvk_pos3 : 0 < vkF (|t| + 3) := vkF_pos (by linarith)
        have hvk_pos4 : 0 < vkF (|t| + 4) := vkF_pos (by linarith)
        rw [div_le_iff₀ hvk_pos3]
        calc c₀ = (c₀ / vkF (|t| + 4)) * vkF (|t| + 4) := by
              field_simp [ne_of_gt hvk_pos4]
          _ ≤ (c₀ / vkF (|t| + 4)) * ((1.01 : ℝ) * vkF (|t| + 3)) :=
              mul_le_mul_of_nonneg_left hvk (by positivity)
          _ = (1.01 : ℝ) * (c₀ / vkF (|t| + 4)) * vkF (|t| + 3) := by ring
    linarith
  have hLw_norm : ‖L w‖ ≤ 11 * M := by
    let f : ℂ → ℂ := fun z => L (s₀ + z)
    have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 (1.9 * d₀)) := by
      refine hL_diff.comp (differentiableOn_const s₀ |>.add differentiableOn_id) ?_
      intro z hz
      rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left]
      simpa [Metric.mem_ball, Complex.dist_eq] using hz
    have hf_re : ∀ z ∈ Metric.ball (0 : ℂ) (1.9 * d₀), (f z).re ≤ M := by
      intro z hz
      apply hL_re_le
      rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left]
      simpa [Metric.mem_ball, Complex.dist_eq] using hz
    have hws₀_mem : w - s₀ ∈ Metric.ball (0 : ℂ) (1.9 * d₀) := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hbc := Complex.borelCaratheodory hM_pos hf_diff hf_re hR_pos hws₀_mem
    have hf0 : f 0 = 0 := by simp [f, hL_s₀]
    rw [hf0, norm_zero, zero_mul, zero_div, add_zero] at hbc
    have hfw : f (w - s₀) = L w := by simp [f]
    rw [hfw] at hbc
    have hnum : 2 * M * ‖w - s₀‖ / (1.9 * d₀ - ‖w - s₀‖) ≤
        2 * M * (1.55 * d₀) / (1.9 * d₀ - 1.55 * d₀) := by
      have hden_pos : 0 < 1.9 * d₀ - 1.55 * d₀ := by linarith
      exact div_le_div₀ (by positivity) (by nlinarith) hden_pos (by linarith)
    have hval : 2 * M * (1.55 * d₀) / (1.9 * d₀ - 1.55 * d₀) = (62 / 7 : ℝ) * M := by
      have hdne : d₀ ≠ 0 := ne_of_gt hd₀_pos
      have hsub : 1.9 * d₀ - 1.55 * d₀ = 0.35 * d₀ := by ring
      rw [hsub]; field_simp [hdne]; ring
    linarith
  have hsub_ball : Metric.ball w (0.35 * d₀) ⊆ Metric.ball s₀ (1.9 * d₀) := by
    intro z hz
    rw [Metric.mem_ball, Complex.dist_eq] at hz ⊢
    calc ‖z - s₀‖ = ‖(z - w) + (w - s₀)‖ := by ring_nf
      _ ≤ ‖z - w‖ + ‖w - s₀‖ := norm_add_le _ _
      _ < 0.35 * d₀ + 1.55 * d₀ := add_lt_add hz hw_dist
      _ = 1.9 * d₀ := by ring
  have hLw_diff : DifferentiableOn ℂ (fun z => L z - L w) (Metric.ball w (0.35 * d₀)) :=
    (hL_diff.mono hsub_ball).sub (differentiableOn_const _)
  have hLw_re : ∀ z ∈ Metric.ball w (0.35 * d₀), (L z - L w).re ≤ 12 * M := by
    intro z hz
    have h1 : (L z).re ≤ M := hL_re_le z (hsub_ball hz)
    have h2 : -(L w).re ≤ ‖L w‖ :=
      le_trans (neg_le_abs (L w).re) (Complex.abs_re_le_norm (L w))
    simp only [Complex.sub_re]; linarith
  have hderiv_Lw := Goldbach.ZetaVK.norm_deriv_le_of_re_le_ball
    (s₀ := w) (r := 0.35 * d₀) (M := 12 * M) (by positivity) (by positivity)
    hLw_diff (sub_self (L w)) hLw_re
  have hw_mem : w ∈ Metric.ball s₀ (1.9 * d₀) := by
    rw [Metric.mem_ball, Complex.dist_eq]; linarith
  have hderiv_eq : deriv (fun z => L z - L w) w = deriv riemannZeta w / riemannZeta w := by
    have hLd := hL_deriv w hw_mem
    have hsub_deriv : deriv (fun z => L z - L w) w = deriv L w := by
      have h1 : HasDerivAt (fun z => L z - L w) (deriv L w - 0) w :=
        hLd.differentiableAt.hasDerivAt.sub (hasDerivAt_const w (L w))
      simp [h1.deriv]
    rw [hsub_deriv, hLd.deriv]
    have hd_rhs : deriv (fun z => riemannZeta z / riemannZeta s₀) w =
        deriv riemannZeta w / riemannZeta s₀ :=
      (((differentiableAt_riemannZeta (hz_props w hw_mem).1).hasDerivAt).div_const _).deriv
    rw [hd_rhs]
    have hζw_ne : riemannZeta w ≠ 0 := (hz_props w hw_mem).2.2.2.2.2
    field_simp [hζw_ne, hs₀_ne0]
  rw [hderiv_eq] at hderiv_Lw
  have hstep1 : 2 * (12 * M) / (0.35 * d₀) ≤ 70 * (M / d₀) := by
    have hnum : 2 * (12 * M) / (0.35 * d₀) = (480 / 7 : ℝ) * (M / d₀) := by
      field_simp [ne_of_gt hd₀_pos]; ring
    rw [hnum]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hM_div_d₀ : M / d₀ ≤ M_log * (1 / δ₀ + 14 / c₀) * Real.log (|t| + 2) := by
    rcases le_total δ₀ (c₀ / vkF (|t| + 4)) with hle | hle
    · have hd_eq : d₀ = δ₀ := min_eq_left hle
      rw [hd_eq]
      have hll_half : Real.log (Real.log (|t| + 4)) ≤ (1 / 2 : ℝ) * Real.log (|t| + 4) := by
        set x := Real.log (|t| + 4)
        have hsq : Real.log (x ^ ((1 : ℝ) / 2)) ≤ x ^ ((1 : ℝ) / 2) - 1 :=
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) _)
        rw [Real.log_rpow (by linarith)] at hsq
        have hrt : x ^ ((1 : ℝ) / 2) ≤ x / 4 + 1 := by
          have h2 : (x ^ ((1 : ℝ) / 2) - 2) ^ 2 ≥ 0 := sq_nonneg _
          have hsq2 : (x ^ ((1 : ℝ) / 2)) ^ 2 = x := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
          nlinarith
        linarith
      have hll_le2 : Real.log (Real.log (|t| + 4)) ≤ Real.log (|t| + 2) := by linarith
      calc M / δ₀ = M_log * (1 / δ₀) * Real.log (Real.log (|t| + 4)) := by simp only [M]; ring
        _ ≤ M_log * (1 / δ₀) * Real.log (|t| + 2) :=
            mul_le_mul_of_nonneg_left hll_le2 (by positivity)
        _ ≤ M_log * (1 / δ₀ + 14 / c₀) * Real.log (|t| + 2) := by
            have : 0 ≤ M_log * (14 / c₀) * Real.log (|t| + 2) := by positivity
            nlinarith
    · have hd_eq : d₀ = c₀ / vkF (|t| + 4) := min_eq_right hle
      rw [hd_eq, div_div_eq_mul_div]
      set x := Real.log (|t| + 4)
      have hprod : Real.log x * vkF (|t| + 4) = x ^ ((2 : ℝ) / 3) * (Real.log x) ^ ((4 : ℝ) / 3) := by
        unfold vkF
        have hll_pos : 0 < Real.log x := by linarith
        have h1 : Real.log x * (Real.log x) ^ ((1 : ℝ) / 3) = (Real.log x) ^ ((4 : ℝ) / 3) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (Real.log x)]
          rw [← Real.rpow_add hll_pos]; norm_num
        calc Real.log x * (x ^ ((2 : ℝ) / 3) * (Real.log x) ^ ((1 : ℝ) / 3))
            = x ^ ((2 : ℝ) / 3) * (Real.log x * (Real.log x) ^ ((1 : ℝ) / 3)) := by ring
          _ = x ^ ((2 : ℝ) / 3) * (Real.log x) ^ ((4 : ℝ) / 3) := by rw [h1]
      have h7x : Real.log x * vkF (|t| + 4) ≤ 7 * x := by
        rw [hprod]; exact rpow_two_thirds_mul_log_four_thirds_le (le_of_lt hlog4_gt4)
      have h14 : Real.log x * vkF (|t| + 4) ≤ 14 * Real.log (|t| + 2) := by linarith
      calc M * vkF (|t| + 4) / c₀
          = M_log / c₀ * (Real.log x * vkF (|t| + 4)) := by simp only [M, x]; ring
        _ ≤ M_log / c₀ * (14 * Real.log (|t| + 2)) :=
            mul_le_mul_of_nonneg_left h14 (by positivity)
        _ = M_log * (14 / c₀) * Real.log (|t| + 2) := by ring
        _ ≤ M_log * (1 / δ₀ + 14 / c₀) * Real.log (|t| + 2) := by
            have : 0 ≤ M_log * (1 / δ₀) * Real.log (|t| + 2) := by positivity
            nlinarith
  calc ‖deriv riemannZeta w / riemannZeta w‖
      ≤ 2 * (12 * M) / (0.35 * d₀) := hderiv_Lw
    _ ≤ 70 * (M / d₀) := hstep1
    _ ≤ 70 * (M_log * (1 / δ₀ + 14 / c₀) * Real.log (|t| + 2)) :=
        mul_le_mul_of_nonneg_left hM_div_d₀ (by norm_num)
    _ = (70 * M_log * (1 / δ₀ + 14 / c₀)) * Real.log (|t| + 2) := by ring

set_option maxHeartbeats 400000 in
/-- Main theorem of Phase 3: bounds for `ζ` and `ζ'/ζ` in the half-width VK zero-free region. -/
theorem zeta_VK_region_bounds_proved (hVK_ax : ZetaZeroVKRegion) :
    ZetaVKRegionBounds hVK_ax := by
  obtain ⟨A, B, hA_pos, hB_pos, hRichert⟩ := Goldbach.ZetaRichert.norm_riemannZeta_richert
  obtain ⟨C_ld, hC_ld_pos, hld_real⟩ := Goldbach.ZetaVK.neg_logDeriv_zeta_real_le
  obtain ⟨C_32, hC_32_pos, hζ_32⟩ := norm_riemannZeta_le_of_re_ge_three_halves
  set δ₀ := delta0 hVK_ax
  set c₀ := cVK hVK_ax
  have hδ₀_pos : 0 < δ₀ := hdelta0 hVK_ax
  have hc₀_pos : 0 < c₀ := hcVK hVK_ax
  have hT₁_exists : ∃ T₁ : ℝ, 100 ≤ T₁ ∧ c₀ / vkF (T₁ + 3) ≤ 1 / 4 := by
    have hlog103_gt1 : 1 < Real.log 103 := by
      have : Real.exp 1 < 103 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) this
    have hll103_pos : 0 < (Real.log (Real.log 103)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (Real.log_pos hlog103_gt1) _
    set M := max 1 (4 * c₀ / (Real.log (Real.log 103)) ^ ((1 : ℝ) / 3))
    refine ⟨max 100 (Real.exp (M ^ 2)), le_max_left _ _, ?_⟩
    set T₁ := max 100 (Real.exp (M ^ 2))
    have hT₁_100 : 100 ≤ T₁ := le_max_left _ _
    have hT₁_exp : Real.exp (M ^ 2) ≤ T₁ := le_max_right _ _
    have hlog_ge : M ^ 2 ≤ Real.log (T₁ + 3) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (by linarith)
    have hM_ge1 : 1 ≤ M := le_max_left _ _
    have hlog_rpow_ge : M ≤ (Real.log (T₁ + 3)) ^ ((2 : ℝ) / 3) := by
      calc M = M ^ (1 : ℝ) := (Real.rpow_one M).symm
        _ ≤ M ^ ((4 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le hM_ge1 (by norm_num)
        _ = (M ^ 2) ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
        _ ≤ (Real.log (T₁ + 3)) ^ ((2 : ℝ) / 3) :=
            Real.rpow_le_rpow (by positivity) hlog_ge (by norm_num)
    have hll_ge : (Real.log (Real.log 103)) ^ ((1 : ℝ) / 3) ≤
        (Real.log (Real.log (T₁ + 3))) ^ ((1 : ℝ) / 3) := by
      refine Real.rpow_le_rpow (le_of_lt (Real.log_pos hlog103_gt1)) ?_ (by norm_num)
      exact Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) (by linarith))
    have hvk_ge : 4 * c₀ ≤ vkF (T₁ + 3) := by
      unfold vkF
      have h1 : 4 * c₀ ≤ M * (Real.log (Real.log 103)) ^ ((1 : ℝ) / 3) :=
        (div_le_iff₀ hll103_pos).mp (le_max_right _ _)
      have hlogT1_nn : 0 ≤ Real.log (T₁ + 3) := Real.log_nonneg (by linarith)
      exact le_trans h1 (mul_le_mul hlog_rpow_ge hll_ge (le_of_lt hll103_pos) (Real.rpow_nonneg hlogT1_nn _))
    rw [div_le_iff₀ (vkF_pos (by linarith))]
    linarith
  obtain ⟨T₁, hT₁_100, hT₁_vk⟩ := hT₁_exists
  obtain ⟨C_bh, hC_bh_pos, hbh⟩ := bounded_height_bounds hVK_ax T₁ (by linarith)
  set E_rich := Real.exp (2 * B * c₀ ^ ((3 : ℝ) / 2))
  have hE_rich_pos : 0 < E_rich := Real.exp_pos _
  set C_z := 2 * A * E_rich
  have hCz_pos : 0 < C_z := by positivity
  set C_inv := max (2 / δ₀) (4 / c₀)
  have hCinv_pos : 0 < C_inv := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set M_log := max 1 (Real.log (max 1 (C_z * C_inv)) + 4)
  have hM_log_ge1 : 1 ≤ M_log := le_max_left _ _
  set C_large_ζ := max (C_32 / Real.log 2 + 1) (C_z + 1)
  set C_large_ld := max (max (2 + C_ld) (1 / δ₀ + 2 / c₀ + C_ld))
      (70 * M_log * (1 / δ₀ + 14 / c₀) + 1)
  set C := max C_bh (max C_large_ζ C_large_ld)
  have hC_pos : 0 < C := lt_of_lt_of_le hC_bh_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun w hre_lo hre_hi hw1 => ?_⟩
  by_cases hT : |w.im| ≤ T₁
  · obtain ⟨h1, h2⟩ := hbh w hre_lo hre_hi hT hw1
    have hnn : 0 ≤ Real.log (|w.im| + 2) + 1 / ‖w - 1‖ := by
      have : 0 ≤ Real.log (|w.im| + 2) := Real.log_nonneg (by linarith [abs_nonneg w.im])
      positivity
    exact ⟨le_trans h1 (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn),
           le_trans h2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)⟩
  · push Not at hT
    set t := w.im
    have ht_ge : 100 ≤ |t| := by linarith
    have hlog2_ge1 : 1 ≤ Real.log (|t| + 2) := by
      have : Real.exp 1 < 102 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (by linarith)
    have hlog4_gt4 : 4 < Real.log (|t| + 4) := by
      have h1 : Real.exp 4 < 104 := by
        have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h4]
        calc (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 := by gcongr
          _ < 104 := by norm_num
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 4) (by linarith)
    have hll4_gt1 : 1 < Real.log (Real.log (|t| + 4)) := by
      have : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) (lt_trans this hlog4_gt4)
    have hlog4_le_2log2 : Real.log (|t| + 4) ≤ 2 * Real.log (|t| + 2) := by
      have h1 : |t| + 4 ≤ (|t| + 2) ^ 2 := by nlinarith
      have h2 := Real.log_le_log (by linarith) h1
      rw [Real.log_pow] at h2; push_cast at h2; linarith
    have hvk_le_log4 : vkF (|t| + 4) ≤ Real.log (|t| + 4) := by
      unfold vkF
      have hx : 0 < Real.log (|t| + 4) := by linarith
      have hll_le : Real.log (Real.log (|t| + 4)) ≤ Real.log (|t| + 4) := by
        linarith [Real.log_le_sub_one_of_pos hx]
      calc (Real.log (|t| + 4)) ^ ((2 : ℝ) / 3) * (Real.log (Real.log (|t| + 4))) ^ ((1 : ℝ) / 3)
          ≤ (Real.log (|t| + 4)) ^ ((2 : ℝ) / 3) * (Real.log (|t| + 4)) ^ ((1 : ℝ) / 3) := by gcongr
        _ = Real.log (|t| + 4) := by rw [← Real.rpow_add hx]; norm_num
    set d₀ := min δ₀ (c₀ / vkF (|t| + 4))
    have hd₀_pos : 0 < d₀ := lt_min hδ₀_pos (div_pos hc₀_pos (vkF_pos (by linarith)))
    have hd₀_le_quarter : d₀ ≤ 1 / 4 := by
      calc d₀ ≤ c₀ / vkF (|t| + 4) := min_le_right _ _
        _ ≤ c₀ / vkF (T₁ + 3) :=
            div_le_div_of_nonneg_left (le_of_lt hc₀_pos) (vkF_pos (by linarith))
              (vkF_mono (by linarith) (by linarith))
        _ ≤ 1 / 4 := hT₁_vk
    have hinv_d₀_le : 1 / d₀ ≤ (1 / δ₀ + 2 / c₀) * Real.log (|t| + 2) := by
      rcases le_total δ₀ (c₀ / vkF (|t| + 4)) with hle | hle
      · have hd_eq : d₀ = δ₀ := min_eq_left hle
        rw [hd_eq]
        have : 0 ≤ (2 / c₀) * Real.log (|t| + 2) := by positivity
        nlinarith [div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) (le_of_lt hδ₀_pos)]
      · have hd_eq : d₀ = c₀ / vkF (|t| + 4) := min_eq_right hle
        rw [hd_eq, one_div_div]
        have h1 : vkF (|t| + 4) / c₀ ≤ (2 / c₀) * Real.log (|t| + 2) := by
          have : vkF (|t| + 4) ≤ 2 * Real.log (|t| + 2) := le_trans hvk_le_log4 hlog4_le_2log2
          rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right this (le_of_lt hc₀_pos)
        have h2 : 0 ≤ (1 / δ₀) * Real.log (|t| + 2) := by positivity
        linarith
    have hlog_le_rhs : Real.log (|t| + 2) ≤ Real.log (|t| + 2) + 1 / ‖w - 1‖ := by
      linarith [div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) (norm_nonneg (w - 1))]
    have hRichert_zone : ∀ z : ℂ, 1 - 0.9 * d₀ ≤ z.re → z.re ≤ 2 →
        3 ≤ |z.im| → |z.im| ≤ |t| + 1 →
        ‖riemannZeta z‖ ≤ C_z * Real.log (|t| + 2) := by
      intro z hz_lo hz_hi hzim_lo hzim_hi
      have hz_half : (1 / 2 : ℝ) ≤ z.re := by linarith
      have hR := hRichert z.re z.im hz_half hz_hi hzim_lo
      have hzeq : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
      rw [hzeq] at hR
      have hmax_le : max (1 - z.re) 0 ≤ c₀ / vkF (|t| + 4) := by
        refine max_le ?_ (le_of_lt (div_pos hc₀_pos (vkF_pos (by linarith))))
        have : 1 - z.re ≤ 0.9 * d₀ := by linarith
        exact le_trans this (by nlinarith [min_le_right δ₀ (c₀ / vkF (|t| + 4))])
      have hvk_pow : (vkF (|t| + 4)) ^ ((3 : ℝ) / 2) =
          Real.log (|t| + 4) * (Real.log (Real.log (|t| + 4))) ^ ((1 : ℝ) / 2) := by
        unfold vkF
        rw [Real.mul_rpow (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _),
            ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith)]
        norm_num
      have hmax_pow : (max (1 - z.re) 0) ^ ((3 : ℝ) / 2) ≤
          c₀ ^ ((3 : ℝ) / 2) / Real.log (|t| + 4) := by
        calc (max (1 - z.re) 0) ^ ((3 : ℝ) / 2)
            ≤ (c₀ / vkF (|t| + 4)) ^ ((3 : ℝ) / 2) :=
              Real.rpow_le_rpow (le_max_right _ _) hmax_le (by norm_num)
          _ = c₀ ^ ((3 : ℝ) / 2) / (vkF (|t| + 4)) ^ ((3 : ℝ) / 2) :=
              Real.div_rpow (le_of_lt hc₀_pos) (le_of_lt (vkF_pos (by linarith))) _
          _ = c₀ ^ ((3 : ℝ) / 2) / (Real.log (|t| + 4) * (Real.log (Real.log (|t| + 4))) ^ ((1 : ℝ) / 2)) := by
              rw [hvk_pow]
          _ ≤ c₀ ^ ((3 : ℝ) / 2) / Real.log (|t| + 4) := by
              have h1 : 1 ≤ (Real.log (Real.log (|t| + 4))) ^ ((1 : ℝ) / 2) :=
                Real.one_le_rpow (le_of_lt hll4_gt1) (by norm_num)
              refine div_le_div_of_nonneg_left (Real.rpow_nonneg (le_of_lt hc₀_pos) _) (by linarith) ?_
              nlinarith
      have hlogz_le : Real.log |z.im| ≤ Real.log (|t| + 4) :=
        Real.log_le_log (by linarith) (by linarith)
      have hpow_le : |z.im| ^ (B * (max (1 - z.re) 0) ^ ((3 : ℝ) / 2)) ≤ E_rich := by
        rw [Real.rpow_def_of_pos (by linarith)]
        apply Real.exp_le_exp.mpr
        have h1 : Real.log |z.im| * (B * (max (1 - z.re) 0) ^ ((3 : ℝ) / 2)) ≤
            Real.log (|t| + 4) * (B * (c₀ ^ ((3 : ℝ) / 2) / Real.log (|t| + 4))) := by
          refine mul_le_mul hlogz_le (mul_le_mul_of_nonneg_left hmax_pow (le_of_lt hB_pos))
            (by positivity) (by linarith)
        have h2 : Real.log (|t| + 4) * (B * (c₀ ^ ((3 : ℝ) / 2) / Real.log (|t| + 4))) =
            B * c₀ ^ ((3 : ℝ) / 2) := by
          field_simp [ne_of_gt (by linarith : (0 : ℝ) < Real.log (|t| + 4))]
        have h3 : 0 ≤ B * c₀ ^ ((3 : ℝ) / 2) := by positivity
        linarith
      have hlog_23 : (Real.log |z.im|) ^ ((2 : ℝ) / 3) ≤ 2 * Real.log (|t| + 2) := by
        have h1 : 1 ≤ Real.log |z.im| := by
          have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          have hle : Real.exp 1 ≤ |z.im| := le_trans (le_of_lt hexp) hzim_lo
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hle
        calc (Real.log |z.im|) ^ ((2 : ℝ) / 3)
            ≤ (Real.log |z.im|) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
          _ = Real.log |z.im| := Real.rpow_one _
          _ ≤ Real.log (|t| + 4) := hlogz_le
          _ ≤ 2 * Real.log (|t| + 2) := hlog4_le_2log2
      calc ‖riemannZeta z‖
          ≤ A * |z.im| ^ (B * (max (1 - z.re) 0) ^ ((3 : ℝ) / 2)) * (Real.log |z.im|) ^ ((2 : ℝ) / 3) := hR
        _ ≤ A * E_rich * (2 * Real.log (|t| + 2)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (le_of_lt hA_pos)) hlog_23
              (Real.rpow_nonneg (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ |z.im| by linarith)]) _)
              (by positivity)
        _ = C_z * Real.log (|t| + 2) := by simp only [C_z]; ring
    have hζ_bound : ‖riemannZeta w‖ ≤ C * (Real.log (|t| + 2) + 1 / ‖w - 1‖) := by
      have hC_ge : C_large_ζ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
      by_cases h32 : (3 / 2 : ℝ) ≤ w.re
      · have h1 := hζ_32 w h32
        have h2 : C_32 ≤ C_large_ζ * Real.log (|t| + 2) := by
          have hC_ge1 : C_32 / Real.log 2 + 1 ≤ C_large_ζ := le_max_left _ _
          have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hlog_ge : Real.log 2 ≤ Real.log (|t| + 2) :=
            Real.log_le_log (by norm_num) (by linarith)
          have h3 : C_32 = (C_32 / Real.log 2) * Real.log 2 := by field_simp [ne_of_gt hlog2_pos]
          have h4 : 0 ≤ C_32 / Real.log 2 := div_nonneg (le_of_lt hC_32_pos) (le_of_lt hlog2_pos)
          nlinarith
        calc ‖riemannZeta w‖ ≤ C_32 := h1
          _ ≤ C_large_ζ * Real.log (|t| + 2) := h2
          _ ≤ C * (Real.log (|t| + 2) + 1 / ‖w - 1‖) :=
              mul_le_mul hC_ge hlog_le_rhs (by linarith) (le_of_lt hC_pos)
      · push Not at h32
        have hδ_ratio : min δ₀ (c₀ / vkF (|t| + 3)) ≤ (1.01 : ℝ) * d₀ := by
          have hvk := vkF_shift_le ht_ge
          rcases le_total δ₀ (c₀ / vkF (|t| + 4)) with hle | hle
          · have : d₀ = δ₀ := min_eq_left hle
            rw [this]; exact le_trans (min_le_left _ _) (by linarith)
          · have hd_eq : d₀ = c₀ / vkF (|t| + 4) := min_eq_right hle
            rw [hd_eq]
            refine le_trans (min_le_right _ _) ?_
            have hvk_pos3 : 0 < vkF (|t| + 3) := vkF_pos (by linarith)
            have hvk_pos4 : 0 < vkF (|t| + 4) := vkF_pos (by linarith)
            rw [div_le_iff₀ hvk_pos3]
            calc c₀ = (c₀ / vkF (|t| + 4)) * vkF (|t| + 4) := by
                  field_simp [ne_of_gt hvk_pos4]
              _ ≤ (c₀ / vkF (|t| + 4)) * ((1.01 : ℝ) * vkF (|t| + 3)) :=
                  mul_le_mul_of_nonneg_left hvk (by positivity)
              _ = (1.01 : ℝ) * (c₀ / vkF (|t| + 4)) * vkF (|t| + 3) := by ring
        have hw_lo : 1 - 0.9 * d₀ ≤ w.re := by linarith
        have h1 := hRichert_zone w hw_lo (by linarith) (by linarith) (by linarith)
        have hCz_le : C_z ≤ C_large_ζ := le_trans (by linarith) (le_max_right _ _)
        calc ‖riemannZeta w‖ ≤ C_z * Real.log (|t| + 2) := h1
          _ ≤ C_large_ζ * Real.log (|t| + 2) := mul_le_mul_of_nonneg_right hCz_le (by linarith)
          _ ≤ C * (Real.log (|t| + 2) + 1 / ‖w - 1‖) :=
              mul_le_mul hC_ge hlog_le_rhs (by linarith) (le_of_lt hC_pos)
    have hld_bound : ‖deriv riemannZeta w / riemannZeta w‖ ≤ C * (Real.log (|t| + 2) + 1 / ‖w - 1‖) := by
      have hC_ge : C_large_ld ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
      by_cases hre_gt : 1 + d₀ ≤ w.re
      · have hw_gt1 : 1 < w.re := by linarith
        have h1 := norm_logDeriv_zeta_le_real hw_gt1
        by_cases hre_2 : w.re ≤ 2
        · have h2 := hld_real w.re hw_gt1 hre_2
          have h3 : 1 / (w.re - 1) ≤ 1 / d₀ :=
            one_div_le_one_div_of_le hd₀_pos (by linarith)
          have h4 : 1 / d₀ + C_ld ≤ (1 / δ₀ + 2 / c₀ + C_ld) * Real.log (|t| + 2) := by
            nlinarith [hinv_d₀_le]
          have h5 : 1 / δ₀ + 2 / c₀ + C_ld ≤ C_large_ld :=
            le_trans (le_max_right _ _) (le_max_left _ _)
          calc ‖deriv riemannZeta w / riemannZeta w‖
              ≤ 1 / (w.re - 1) + C_ld := le_trans h1 h2
            _ ≤ 1 / d₀ + C_ld := by linarith
            _ ≤ (1 / δ₀ + 2 / c₀ + C_ld) * Real.log (|t| + 2) := h4
            _ ≤ C * (Real.log (|t| + 2) + 1 / ‖w - 1‖) :=
                mul_le_mul (le_trans h5 hC_ge) hlog_le_rhs (by linarith) (le_of_lt hC_pos)
        · push Not at hre_2
          have h2 : (-deriv riemannZeta (w.re : ℂ) / riemannZeta (w.re : ℂ)).re ≤
              (-deriv riemannZeta (2 : ℂ) / riemannZeta (2 : ℂ)).re := by
            have hLw := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := (w.re : ℂ)) (by simpa using hw_gt1)
            have hL2 := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := (2 : ℂ)) (by norm_num)
            rw [← hLw, ← hL2]
            have habs_w := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (w.re : ℂ)) (by simpa using hw_gt1)
            have habs_2 := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by norm_num)
            rw [LSeries, LSeries, Complex.re_tsum habs_w, Complex.re_tsum habs_2]
            refine Summable.tsum_le_tsum (fun n => ?_) (Complex.reCLM.summable habs_w) (Complex.reCLM.summable habs_2)
            by_cases hn : n = 0
            · simp [hn, LSeries.term]
            · simp only [LSeries.term, hn, ↓reduceIte]
              have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
              have hcpow_w : ((n : ℂ) ^ (w.re : ℂ)) = (((n : ℝ) ^ w.re : ℝ) : ℂ) := by
                rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (le_of_lt hn_pos)]
              have hcpow_2 : ((n : ℂ) ^ (2 : ℂ)) = (((n : ℝ) ^ (2 : ℝ) : ℝ) : ℂ) := by
                have : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
                rw [this, ← Complex.ofReal_natCast, Complex.ofReal_cpow (le_of_lt hn_pos)]
              rw [hcpow_w, hcpow_2, ← Complex.ofReal_div, ← Complex.ofReal_div,
                  Complex.ofReal_re, Complex.ofReal_re]
              refine div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (by positivity) ?_
              have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
              exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
          have h3 := hld_real 2 (by norm_num) (by norm_num)
          have h4 : 1 / ((2 : ℝ) - 1) + C_ld ≤ (2 + C_ld) * Real.log (|t| + 2) := by
            norm_num; nlinarith
          have h5 : 2 + C_ld ≤ C_large_ld := le_trans (le_max_left _ _) (le_max_left _ _)
          calc ‖deriv riemannZeta w / riemannZeta w‖
              ≤ 1 / ((2 : ℝ) - 1) + C_ld := le_trans (le_trans h1 h2) h3
            _ ≤ (2 + C_ld) * Real.log (|t| + 2) := h4
            _ ≤ C * (Real.log (|t| + 2) + 1 / ‖w - 1‖) :=
                mul_le_mul (le_trans h5 hC_ge) hlog_le_rhs (by linarith) (le_of_lt hC_pos)
      · push Not at hre_gt
        have htr := logDeriv_transition_bound hVK_ax hCz_pos hCinv_pos hM_log_ge1
          (le_max_right _ _) (le_max_left _ _) (le_max_right _ _)
          ht_ge hd₀_le_quarter hre_lo hre_gt hRichert_zone
        have hC_ld_ge : 70 * M_log * (1 / δ₀ + 14 / c₀) ≤ C_large_ld :=
          le_trans (by linarith) (le_max_right _ _)
        calc ‖deriv riemannZeta w / riemannZeta w‖
            ≤ (70 * M_log * (1 / δ₀ + 14 / c₀)) * Real.log (|t| + 2) := htr
          _ ≤ C * (Real.log (|t| + 2) + 1 / ‖w - 1‖) :=
              mul_le_mul (le_trans hC_ld_ge hC_ge) hlog_le_rhs (by linarith) (le_of_lt hC_pos)
    exact ⟨hζ_bound, hld_bound⟩

end Goldbach.ZetaVKBounds
