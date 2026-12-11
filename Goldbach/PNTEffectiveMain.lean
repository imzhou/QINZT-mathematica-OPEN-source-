import Goldbach.PNTEffective

/-!
# Effective Prime Number Theorem: Instantiation, Unsmoothing, and `θ(x)`

This module instantiates `Goldbach.PNTEffective.contour_shift_VK_bound` for
`F = -ζ'/ζ` (giving `ψ₁(x) = x²/2 + O(x² exp(-c√log x))`) and `F = 1/ζ`
(giving `M₁(x) = O(x² exp(-c√log x))`), unsmooths both via step
`h = x exp(-(c/2)√log x)` to obtain effective bounds for `ψ(x)` and `M(x)`,
and deduces the effective bound for `θ(x)` from `ψ(x) - θ(x) = O(√x log x)`.
-/

open Complex Real MeasureTheory Filter Topology Finset
open scoped BigOperators

namespace Goldbach.PNTEffective

/-! ## §4.1 Basic arithmetic helpers -/

lemma vonMangoldt_eq_mathlib (n : ℕ) :
    vonMangoldt n = ArithmeticFunction.vonMangoldt n := by
  unfold vonMangoldt ArithmeticFunction.vonMangoldt
  by_cases hn : n ≤ 1
  · have hnot : ¬ IsPrimePow n := by
      rintro ⟨p, k, hp, hk, rfl⟩
      have h2 : 2 ≤ p := hp.nat_prime.two_le
      have h2k : 2 ≤ p ^ k := le_trans h2 (Nat.le_self_pow hk.ne' p)
      omega
    simp [hn, hnot]
  · simp only [hn, ↓reduceIte]
    have hiff : (∃ k : ℕ, 0 < k ∧ n.minFac ^ k = n) ↔ IsPrimePow n := by
      constructor
      · rintro ⟨k, hk, hpk⟩
        exact ⟨n.minFac, k, (Nat.minFac_prime (by omega)).prime, hk, hpk⟩
      · rintro ⟨p, k, hp, hk, rfl⟩
        refine ⟨k, hk, ?_⟩
        have hmin : (p ^ k).minFac = p := by
          have hp_nat : p.Prime := hp.nat_prime
          have h1 : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd _
          have h2 : (p ^ k).minFac.Prime := Nat.minFac_prime (by
            have := hp_nat.two_le
            have := Nat.le_self_pow hk.ne' p
            omega)
          have h3 : (p ^ k).minFac ∣ p := h2.dvd_of_dvd_pow h1
          exact (hp_nat.eq_one_or_self_of_dvd _ h3).resolve_left h2.ne_one
        rw [hmin]
    by_cases h : IsPrimePow n
    · simp [h, hiff.mpr h]
    · simp [h, mt hiff.mp h]

lemma norm_moebius_le_one (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  have hle : |ArithmeticFunction.moebius n| ≤ 1 := by
    by_cases hsq : Squarefree n
    · simp [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
  exact_mod_cast hle

lemma abs_moebius_le_one (n : ℕ) : |moebius n| ≤ 1 := by
  unfold moebius
  have hle : |ArithmeticFunction.moebius n| ≤ 1 := by
    by_cases hsq : Squarefree n
    · simp [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
  exact_mod_cast hle

/-- Integral test bound: for `1 < σ`, `∑' n : ℕ, (n : ℝ) ^ (-σ) ≤ 1 + 1 / (σ - 1)`. -/
lemma tsum_nat_rpow_neg_le {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, (n : ℝ) ^ (-σ) ≤ 1 + 1 / (σ - 1) := by
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
    simpa [Real.summable_nat_rpow_inv] using (Real.summable_nat_rpow_inv.mpr hσ)
  have h0 : ((0 : ℕ) : ℝ) ^ (-σ) = 0 := by simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
  have h1 : ((1 : ℕ) : ℝ) ^ (-σ) = 1 := by simp
  have hshift : ∑' n : ℕ, (n : ℝ) ^ (-σ) = 1 + ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-σ) := by
    rw [hsum.tsum_eq_zero_add, h0, zero_add]
    have hsum1 : Summable (fun b : ℕ => ((b + 1 : ℕ) : ℝ) ^ (-σ)) :=
      hsum.comp_injective (add_left_injective 1)
    rw [hsum1.tsum_eq_zero_add]
    simp [h1, add_assoc]
  rw [hshift]
  have htail : ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-σ) ≤ 1 / (σ - 1) := by
    have hterm : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-σ) ≤
        ((k + 1 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) - ((k + 2 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) := by
      intro k
      have ha : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hb : (0 : ℝ) < (k + 2 : ℕ) := by positivity
      have hderiv : ∀ x ∈ Set.Icc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ),
          HasDerivAt (fun t : ℝ => -t ^ (1 - σ) / (σ - 1)) (x ^ (-σ)) x := by
        intro x hx
        have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
        have hd : HasDerivAt (fun t : ℝ => -t ^ (1 - σ) / (σ - 1))
            (-((1 - σ) * x ^ ((1 - σ) - 1)) / (σ - 1)) x :=
          ((Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl hx_pos.ne')).neg).div_const (σ - 1)
        have heq : -((1 - σ) * x ^ ((1 - σ) - 1)) / (σ - 1) = x ^ (-σ) := by
          rw [show (1 - σ) - 1 = -σ by ring]
          field_simp [show σ - 1 ≠ 0 by linarith]
          ring
        rwa [heq] at hd
      have hint : ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), x ^ (-σ) =
          ((k + 1 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) - ((k + 2 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x hx => hderiv x (by rwa [Set.uIcc_of_le (by push_cast; linarith)] at hx))]
        · ring
        · refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le (by push_cast; linarith)]
          exact fun x hx => (Real.continuousAt_rpow_const x (-σ)
            (Or.inl (lt_of_lt_of_le ha hx.1).ne')).continuousWithinAt
      rw [← hint]
      have hmono : ∀ x ∈ Set.Icc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ),
          ((k + 2 : ℕ) : ℝ) ^ (-σ) ≤ x ^ (-σ) := by
        intro x hx
        have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
        rw [Real.rpow_neg hb.le, Real.rpow_neg hx_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos σ)
          (Real.rpow_le_rpow hx_pos.le hx.2 (by linarith))
      have hconst : ∫ _ in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), ((k + 2 : ℕ) : ℝ) ^ (-σ) =
          ((k + 2 : ℕ) : ℝ) ^ (-σ) := by
        rw [intervalIntegral.integral_const]; push_cast; ring
      rw [← hconst]
      exact intervalIntegral.integral_mono_on (by push_cast; linarith)
        intervalIntegrable_const
        (ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le (by push_cast; linarith)]
          exact fun x hx => (Real.continuousAt_rpow_const x (-σ)
            (Or.inl (lt_of_lt_of_le ha hx.1).ne')).continuousWithinAt))
        hmono
    refine Real.tsum_le_of_sum_range_le (fun k => Real.rpow_nonneg (Nat.cast_nonneg _) _) fun N => ?_
    calc ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ) ^ (-σ)
        ≤ ∑ k ∈ Finset.range N,
            (((k + 1 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) - ((k + 2 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1)) :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = ((0 + 1 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) - ((N + 1 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) := by
          induction N with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, ih]
            have : n + 1 + 1 = n + 2 := by omega
            rw [this]; ring
      _ ≤ 1 / (σ - 1) := by
          have h1' : ((0 + 1 : ℕ) : ℝ) ^ (1 - σ) = 1 := by norm_num
          have h2' : 0 ≤ ((N + 1 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) :=
            div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by linarith)
          rw [h1']; linarith
  linarith

/-! ## §4.2 Smoothed Mertens bound `M₁(x) = O(x² exp(-c√log x))` -/

/-- For `1 < σ`, `‖invZeta (σ + it)‖ ≤ 1 + 1 / (σ - 1)`. -/
lemma norm_invZeta_right_le (σ t : ℝ) (hσ : 1 < σ) :
    ‖invZeta ((σ : ℂ) + t * I)‖ ≤ 1 + 1 / (σ - 1) := by
  have hre : 1 < ((σ : ℂ) + t * I).re := by simp [hσ]
  have hne1 : ((σ : ℂ) + t * I) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hinv : invZeta ((σ : ℂ) + t * I) = (riemannZeta ((σ : ℂ) + t * I))⁻¹ := by
    unfold invZeta; simp [hne1]
  rw [hinv]
  have hL : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) ((σ : ℂ) + t * I) =
      (riemannZeta ((σ : ℂ) + t * I))⁻¹ := by
    have hmul := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hre
    rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hre] at hmul
    exact eq_inv_of_mul_eq_one_right hmul
  rw [← hL]
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
    simpa [Real.summable_nat_rpow_inv] using (Real.summable_nat_rpow_inv.mpr hσ)
  have hterm_le : ∀ n : ℕ, ‖LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ))
      ((σ : ℂ) + t * I) n‖ ≤ (n : ℝ) ^ (-σ) := by
    intro n
    unfold LSeries.term
    split_ifs with hn
    · simp; positivity
    · rw [norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      rw [Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _))
        (norm_moebius_le_one n)
  have hnorm_sum : Summable (fun n : ℕ => ‖LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ))
      ((σ : ℂ) + t * I) n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsum
  calc ‖LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) ((σ : ℂ) + t * I)‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ))
          ((σ : ℂ) + t * I) n‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, (n : ℝ) ^ (-σ) := hnorm_sum.tsum_le_tsum hterm_le hsum
    _ ≤ 1 + 1 / (σ - 1) := tsum_nat_rpow_neg_le hσ

/-- `invZeta` is differentiable at every `w` with `1 - vkHalfWidth w.im ≤ w.re` and `w ≠ 1`. -/
lemma differentiableAt_invZeta_in_vkHalf {w : ℂ} (hw : 1 - vkHalfWidth w.im ≤ w.re) (hw1 : w ≠ 1) :
    DifferentiableAt ℂ invZeta w := by
  have hne : riemannZeta w ≠ 0 := riemannZeta_ne_zero_in_vkHalf hw
  have hdiff : DifferentiableAt ℂ (fun s => (riemannZeta s)⁻¹) w :=
    (differentiableAt_riemannZeta hw1).inv hne
  refine hdiff.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hw1] with s hs
  unfold invZeta; simp [hs]

/-- Smoothed Mertens bound: `|∑_{n ≤ x} μ(n)(x - n)| ≤ C * x² * exp(-c √(log x))`. -/
theorem smoothed_mertens_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      |∑ n ∈ Finset.range (⌊x⌋₊ + 1), moebius n * (x - n)| ≤
        C * (x ^ 2 * Real.exp (-c * Real.sqrt (Real.log x))) := by
  obtain ⟨C₁, hC₁_pos, hinv_bd⟩ := invZeta_VK_bound
  set B : ℝ := max C₁ 2
  have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hshift := contour_shift_VK_bound (F := invZeta) (r := 0) (B := B) hB_pos
    (fun w hre _ hw1 => differentiableAt_invZeta_in_vkHalf hre hw1)
    (Or.inl (by
      have hcont : ContinuousAt invZeta 1 :=
        (differentiableAt_invZeta (w := 1) (by simp; linarith [vkHalfWidth_pos 0])).continuousAt
      refine hcont.congr ?_
      filter_upwards with w
      by_cases hw : w = 1
      · subst hw; unfold invZeta; simp
      · simp [hw]))
    (fun w hre hre2 _ => by
      have h1 := hinv_bd w hre (by linarith)
      have h2 : C₁ * Real.exp (C₁ * (Real.log (|w.im| + 2)) ^ ((1 : ℝ) / 2)) ≤
          B * Real.exp (B * (Real.log (|w.im| + 2)) ^ ((1 : ℝ) / 2)) := by
        refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) hB_pos.le
        exact mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (Real.log_nonneg (by linarith [abs_nonneg w.im])) _)
      have h3 : (1 : ℝ) ≤ 1 + 1 / ‖w - 1‖ := by
        linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (norm_nonneg (w - 1))]
      calc ‖invZeta w‖ ≤ B * Real.exp (B * (Real.log (|w.im| + 2)) ^ ((1 : ℝ) / 2)) := le_trans h1 h2
        _ ≤ B * Real.exp (B * (Real.log (|w.im| + 2)) ^ ((1 : ℝ) / 2)) * (1 + 1 / ‖w - 1‖) :=
            le_mul_of_one_le_right (by positivity) h3)
    (fun σ t hσ _ => by
      have h1 := norm_invZeta_right_le σ t hσ
      have hB1 : 1 ≤ B := le_trans (by norm_num) (le_max_right _ _)
      nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (show 0 ≤ σ - 1 by linarith)])
  obtain ⟨c, C, x₀, hc_pos, hC_pos, hx₀, hbound⟩ := hshift
  refine ⟨c, hc_pos, C, hC_pos, max x₀ 2, le_max_right _ _, fun x hx => ?_⟩
  have hx_ge : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx_ge2 : 2 ≤ x := le_trans (le_max_right _ _) hx
  have hL_pos : 0 < Real.log x := Real.log_pos (by linarith)
  set σ₁ : ℝ := 1 + 1 / Real.log x
  have hσ₁ : 1 < σ₁ := by dsimp only [σ₁]; linarith [div_pos one_pos hL_pos]
  have hperron := smoothed_perron_LSeries (a := fun n => (ArithmeticFunction.moebius n : ℂ))
    (x := x) (σ₁ := σ₁) (by linarith) hσ₁ (by simp) (by
      refine LSeriesSummable_of_bounded_of_one_lt_re
        (f := fun n => (ArithmeticFunction.moebius n : ℂ)) (m := 1) (fun n _ => norm_moebius_le_one n)
        (by simp [hσ₁]))
  have hL_eq : (∫ t : ℝ, invZeta ((σ₁ : ℂ) + t * I) * smoothKernel x ((σ₁ : ℂ) + t * I)) =
      ∫ t : ℝ, LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) ((σ₁ : ℂ) + t * I) *
        smoothKernel x ((σ₁ : ℂ) + t * I) := by
    congr 1; ext t
    have hre : 1 < ((σ₁ : ℂ) + t * I).re := by simp [hσ₁]
    have hne1 : ((σ₁ : ℂ) + t * I) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hmul := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hre
    rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hre] at hmul
    have h1 : invZeta ((σ₁ : ℂ) + t * I) =
        LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) ((σ₁ : ℂ) + t * I) := by
      unfold invZeta; simp [hne1]; exact (eq_inv_of_mul_eq_one_right hmul).symm
    rw [h1]
  have hb := hbound x hx_ge
  rw [zero_mul, sub_zero, hL_eq, hperron] at hb
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).ne'
  have hcancel : (1 / (2 * (Real.pi : ℂ))) * (2 * Real.pi * ∑ n ∈ Finset.range (⌊x⌋₊ + 1),
      (ArithmeticFunction.moebius n : ℂ) * ((x - (n : ℝ) : ℝ) : ℂ)) =
      ((∑ n ∈ Finset.range (⌊x⌋₊ + 1), moebius n * (x - n) : ℝ) : ℂ) := by
    rw [← mul_assoc, one_div_mul_cancel h2pi, one_mul]
    unfold moebius; push_cast; rfl
  rw [hcancel, Complex.norm_real, Real.norm_eq_abs] at hb
  exact hb

/-! ## §4.3 Smoothed Chebyshev bound `ψ₁(x) = x²/2 + O(x² exp(-c√log x))` -/

/-- Auxiliary holomorphic function `g(s) = (s - 1) ζ(s)` with removable singularity `g(1) = 1`. -/
noncomputable def zetaTimesSubOne (s : ℂ) : ℂ :=
  if s = 1 then 1 else (s - 1) * riemannZeta s

lemma differentiableAt_zetaTimesSubOne (s : ℂ) : DifferentiableAt ℂ zetaTimesSubOne s := by
  by_cases hs : s = 1
  · subst hs
    have hcont : ContinuousAt zetaTimesSubOne 1 := by
      have htend : Tendsto (fun w : ℂ => (w - 1) * riemannZeta w) (𝓝[≠] 1) (𝓝 1) :=
        riemannZeta_residue_one
      have h1 : zetaTimesSubOne 1 = 1 := by unfold zetaTimesSubOne; simp
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend ε hε
      refine ⟨δ, hδ, fun w hw => ?_⟩
      by_cases hw1 : w = 1
      · subst hw1; simp [h1, hε]
      · simpa [zetaTimesSubOne, hw1, h1] using h hw1 hw
    have hdiff_ne : DifferentiableOn ℂ zetaTimesSubOne (Set.univ \ {1}) := by
      intro w hw
      have hw1 : w ≠ 1 := hw.2
      have h1 : DifferentiableAt ℂ (fun z => (z - 1) * riemannZeta z) w :=
        (differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hw1)
      refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [isOpen_ne.mem_nhds hw1] with z hz
      unfold zetaTimesSubOne; simp [hz]
    exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff Filter.univ_mem).mp
      ⟨hdiff_ne, hcont⟩).differentiableAt Filter.univ_mem
  · have h1 : DifferentiableAt ℂ (fun z => (z - 1) * riemannZeta z) s :=
      (differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hs)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hs] with z hz
    unfold zetaTimesSubOne; simp [hz]

/-- Near `s = 1`, `-ζ'(s)/ζ(s) - 1/(s - 1) = -g'(s)/g(s)` has a removable singularity at `s = 1`. -/
lemma neg_logDeriv_zeta_sub_inv_eq {s : ℂ} (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    -deriv riemannZeta s / riemannZeta s - 1 / (s - 1) =
      -deriv zetaTimesSubOne s / zetaTimesSubOne s := by
  have hg_eq : zetaTimesSubOne =ᶠ[𝓝 s] fun z => (z - 1) * riemannZeta z := by
    filter_upwards [isOpen_ne.mem_nhds hs1] with z hz
    unfold zetaTimesSubOne; simp [hz]
  have hd : deriv zetaTimesSubOne s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
    rw [hg_eq.deriv_eq]
    have h1 : HasDerivAt (fun z : ℂ => (z - 1) * riemannZeta z)
        (1 * riemannZeta s + (s - 1) * deriv riemannZeta s) s :=
      ((hasDerivAt_id s).sub_const 1).mul (differentiableAt_riemannZeta hs1).hasDerivAt
    rw [h1.deriv]; ring
  have hg_val : zetaTimesSubOne s = (s - 1) * riemannZeta s := by
    unfold zetaTimesSubOne; simp [hs1]
  rw [hd, hg_val]
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp [hs1', hζ]
  ring

/-- Holomorphy of `-ζ'/ζ` in the half-width VK region minus `{1}`. -/
lemma differentiableAt_neg_logDeriv_zeta {w : ℂ} (hw : 1 - vkHalfWidth w.im ≤ w.re) (hw1 : w ≠ 1) :
    DifferentiableAt ℂ (fun s => -deriv riemannZeta s / riemannZeta s) w := by
  have hne : riemannZeta w ≠ 0 := riemannZeta_ne_zero_in_vkHalf hw
  have hζ_diff : DifferentiableAt ℂ riemannZeta w := differentiableAt_riemannZeta hw1
  have hd_diff : DifferentiableAt ℂ (deriv riemannZeta) w := by
    have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
    exact (differentiableOn_riemannZeta.deriv hopen).differentiableAt (hopen.mem_nhds hw1)
  exact (hd_diff.neg).div hζ_diff hne

/-- Continuous extension of `-ζ'(s)/ζ(s) - 1/(s - 1)` at `s = 1`. -/
lemma continuousAt_neg_logDeriv_zeta_sub_inv :
    ∃ c₀ : ℂ, ContinuousAt
      (fun w => if w = 1 then c₀ else -deriv riemannZeta w / riemannZeta w - 1 / (w - 1)) 1 := by
  refine ⟨-deriv zetaTimesSubOne 1 / zetaTimesSubOne 1, ?_⟩
  have hg_diff : Differentiable ℂ zetaTimesSubOne := differentiableAt_zetaTimesSubOne
  have hg1 : zetaTimesSubOne 1 ≠ 0 := by unfold zetaTimesSubOne; simp
  have hcont : ContinuousAt (fun w => -deriv zetaTimesSubOne w / zetaTimesSubOne w) 1 := by
    have hd_cont : ContinuousAt (deriv zetaTimesSubOne) 1 :=
      (hg_diff.contDiff (n := 2) |>.continuous_deriv (by norm_num)).continuousAt
    exact (hd_cont.neg).div (hg_diff.continuous.continuousAt) hg1
  refine hcont.congr ?_
  have hopen : IsOpen {w : ℂ | 1 - vkHalfWidth 1 < w.re ∧ |w.im| < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have h1mem : (1 : ℂ) ∈ {w : ℂ | 1 - vkHalfWidth 1 < w.re ∧ |w.im| < 1} := by
    refine ⟨?_, ?_⟩
    · simp; exact vkHalfWidth_pos 1
    · simp
  filter_upwards [hopen.mem_nhds h1mem] with w hw
  by_cases hw1 : w = 1
  · subst hw1; simp
  · simp only [hw1, ↓reduceIte]
    have hre : 1 - vkHalfWidth w.im ≤ w.re := by
      have h1 : vkHalfWidth 1 ≤ vkHalfWidth w.im :=
        vkHalfWidth_anti (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1)]; exact hw.2.le)
      linarith [hw.1]
    exact (neg_logDeriv_zeta_sub_inv_eq hw1 (riemannZeta_ne_zero_in_vkHalf hre)).symm

/-- Smoothed Chebyshev bound: `|∑_{n ≤ x} Λ(n)(x - n) - x²/2| ≤ C * x² * exp(-c √(log x))`. -/
theorem smoothed_psi_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      |∑ n ∈ Finset.range (⌊x⌋₊ + 1), vonMangoldt n * (x - n) - x ^ 2 / 2| ≤
        C * (x ^ 2 * Real.exp (-c * Real.sqrt (Real.log x))) := by
  obtain ⟨C₁, hC₁_pos, hVK_bd⟩ :=
    Goldbach.ZetaVKBounds.zeta_VK_region_bounds_proved Goldbach.ZetaVK.zeta_zero_VK_region_proved
  set B : ℝ := max (4 * C₁) 2
  have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hshift := contour_shift_VK_bound
    (F := fun s => -deriv riemannZeta s / riemannZeta s) (r := 1) (B := B) hB_pos
    (fun w hre _ hw1 => differentiableAt_neg_logDeriv_zeta hre hw1)
    (Or.inr continuousAt_neg_logDeriv_zeta_sub_inv)
    (fun w hre hre2 hw1 => by
      have hbd := (hVK_bd w hre (by linarith) hw1).2
      rw [neg_div, norm_neg]
      have hlog_le : Real.log (|w.im| + 2) ≤ 4 * Real.exp (Real.sqrt (Real.log (|w.im| + 2))) := by
        set u : ℝ := Real.sqrt (Real.log (|w.im| + 2))
        have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
        have h1 : u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
        have h2 : (u / 2) ^ 2 ≤ (Real.exp (u / 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        have h3 : (Real.exp (u / 2)) ^ 2 = Real.exp u := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        have h4 : u ^ 2 = Real.log (|w.im| + 2) :=
          Real.sq_sqrt (Real.log_nonneg (by linarith [abs_nonneg w.im]))
        rw [h3] at h2; nlinarith
      have hlog_nonneg : 0 ≤ Real.log (|w.im| + 2) := Real.log_nonneg (by linarith [abs_nonneg w.im])
      have h1 : Real.exp (Real.sqrt (Real.log (|w.im| + 2))) ≤
          Real.exp (B * (Real.log (|w.im| + 2)) ^ ((1 : ℝ) / 2)) := by
        rw [Real.sqrt_eq_rpow]
        refine Real.exp_le_exp.mpr ?_
        have hB1 : 1 ≤ B := le_trans (by norm_num) (le_max_right _ _)
        nlinarith [Real.rpow_nonneg hlog_nonneg ((1 : ℝ) / 2)]
      have h2 : 1 ≤ Real.exp (B * (Real.log (|w.im| + 2)) ^ ((1 : ℝ) / 2)) :=
        Real.one_le_exp (mul_nonneg hB_pos.le (Real.rpow_nonneg hlog_nonneg _))
      calc ‖deriv riemannZeta w / riemannZeta w‖
          ≤ C₁ * (Real.log (|w.im| + 2) + 1 / ‖w - 1‖) := hbd
        _ ≤ C₁ * (4 * Real.exp (B * (Real.log (|w.im| + 2)) ^ ((1 : ℝ) / 2)) +
              Real.exp (B * (Real.log (|w.im| + 2)) ^ ((1 : ℝ) / 2)) * (1 / ‖w - 1‖)) := by
            refine mul_le_mul_of_nonneg_left ?_ hC₁_pos.le
            have : 1 / ‖w - 1‖ ≤ Real.exp (B * (Real.log (|w.im| + 2)) ^ ((1 : ℝ) / 2)) * (1 / ‖w - 1‖) :=
              le_mul_of_one_le_left (by positivity) h2
            linarith
        _ ≤ 4 * C₁ * Real.exp (B * (Real.log (|w.im| + 2)) ^ ((1 : ℝ) / 2)) * (1 + 1 / ‖w - 1‖) := by
            have hpos : 0 ≤ C₁ * Real.exp (B * (Real.log (|w.im| + 2)) ^ ((1 : ℝ) / 2)) * (1 / ‖w - 1‖) := by
              positivity
            linarith
        _ ≤ B * Real.exp (B * (Real.log (|w.im| + 2)) ^ ((1 : ℝ) / 2)) * (1 + 1 / ‖w - 1‖) := by
            have h4 : 4 * C₁ ≤ B := le_max_left _ _
            have hpos : 0 ≤ Real.exp (B * (Real.log (|w.im| + 2)) ^ ((1 : ℝ) / 2)) * (1 + 1 / ‖w - 1‖) := by
              positivity
            nlinarith)
    (fun σ t hσ hσ2 => by
      -- `‖-ζ'/ζ(σ+it)‖ = ‖LSeries Λ (σ+it)‖ ≤ ∑' n, Λ(n) n^{-σ} = (-ζ'/ζ(σ)).re ≤ ‖ζ'(σ)/ζ(σ)‖`.
      have hre : 1 < ((σ : ℂ) + t * I).re := by simp [hσ]
      have hreσ : 1 < (σ : ℂ).re := by simp [hσ]
      have hL1 := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
      have hL2 := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hreσ
      have hsum_real : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) := by
        have hΛ := ArithmeticFunction.LSeriesSummable_vonMangoldt hreσ
        refine Summable.of_nonneg_of_le (fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
          (fun n => ?_) hΛ.norm
        unfold LSeries.term
        by_cases hn : n = 0
        · subst hn; simp
        · simp only [hn, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.ofReal_re]
          exact le_rfl
      have hnorm_le : ‖-deriv riemannZeta ((σ : ℂ) + t * I) / riemannZeta ((σ : ℂ) + t * I)‖ ≤
          ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ := by
        rw [← hL1]
        unfold LSeries
        have hterm_le : ∀ n : ℕ, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
            ((σ : ℂ) + t * I) n‖ ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ := by
          intro n; unfold LSeries.term
          by_cases hn : n = 0
          · subst hn; simp
          · simp only [hn, ↓reduceIte, norm_div, Complex.norm_real,
              Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
              Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), add_re, ofReal_re, mul_re,
              I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
            exact le_rfl
        have hns : Summable (fun n : ℕ => ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
            ((σ : ℂ) + t * I) n‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsum_real
        exact le_trans (norm_tsum_le_tsum_norm hns) (hns.tsum_le_tsum hterm_le hsum_real)
      have hreal_eq : ((∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ) =
          -deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ) := by
        rw [← hL2, LSeries, Complex.ofReal_tsum]
        congr 1; ext n; unfold LSeries.term
        by_cases hn : n = 0
        · subst hn; simp
        · simp only [hn, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
      have hσ_bd : ‖-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)‖ ≤ C₁ * (Real.log 2 + 1 / (σ - 1)) := by
        have h1 := (hVK_bd (σ : ℂ) (by
            have h0 : 0 < vkHalfWidth 0 := vkHalfWidth_pos 0
            change 1 - vkHalfWidth (σ : ℂ).im ≤ (σ : ℂ).re
            simp; linarith)
          (by simp; linarith)
          (by intro h; have := congrArg Complex.re h; simp at this; linarith)).2
        rw [neg_div, norm_neg]
        have hsub : ‖(σ : ℂ) - 1‖ = σ - 1 := by
          rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)]
        simp only [Complex.ofReal_im, abs_zero, zero_add, hsub] at h1
        exact h1
      have htsum_nonneg : 0 ≤ ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ :=
        tsum_nonneg fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
      have htsum_eq_norm : ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ =
          ‖-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)‖ := by
        rw [← hreal_eq, Complex.norm_real, Real.norm_of_nonneg htsum_nonneg]
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have hC1_le : C₁ ≤ B := le_trans (by linarith) (le_max_left _ _)
      calc ‖-deriv riemannZeta ((σ : ℂ) + t * I) / riemannZeta ((σ : ℂ) + t * I)‖
          ≤ ‖-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)‖ := by rwa [← htsum_eq_norm]
        _ ≤ C₁ * (Real.log 2 + 1 / (σ - 1)) := hσ_bd
        _ ≤ B * (1 + 1 / (σ - 1)) := by
            have hpos : 0 ≤ 1 / (σ - 1) := div_nonneg zero_le_one (by linarith)
            nlinarith)
  obtain ⟨c, C, x₀, hc_pos, hC_pos, hx₀, hbound⟩ := hshift
  refine ⟨c, hc_pos, C, hC_pos, max x₀ 2, le_max_right _ _, fun x hx => ?_⟩
  have hx_ge : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx_ge2 : 2 ≤ x := le_trans (le_max_right _ _) hx
  have hL_pos : 0 < Real.log x := Real.log_pos (by linarith)
  set σ₁ : ℝ := 1 + 1 / Real.log x
  have hσ₁ : 1 < σ₁ := by dsimp only [σ₁]; linarith [div_pos one_pos hL_pos]
  have hperron := smoothed_perron_LSeries
    (a := fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
    (x := x) (σ₁ := σ₁) (by linarith) hσ₁
    (by simp)
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp [hσ₁]))
  have hL_eq : (∫ t : ℝ, (-deriv riemannZeta ((σ₁ : ℂ) + t * I) / riemannZeta ((σ₁ : ℂ) + t * I)) *
        smoothKernel x ((σ₁ : ℂ) + t * I)) =
      ∫ t : ℝ, LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((σ₁ : ℂ) + t * I) *
        smoothKernel x ((σ₁ : ℂ) + t * I) := by
    congr 1; ext t
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simp [hσ₁])]
  have hb := hbound x hx_ge
  rw [one_mul, hL_eq, hperron] at hb
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).ne'
  have hcancel : (1 / (2 * (Real.pi : ℂ))) * (2 * Real.pi * ∑ n ∈ Finset.range (⌊x⌋₊ + 1),
      (ArithmeticFunction.vonMangoldt n : ℂ) * ((x - (n : ℝ) : ℝ) : ℂ)) - ((x ^ 2 / 2 : ℝ) : ℂ) =
      ((∑ n ∈ Finset.range (⌊x⌋₊ + 1), vonMangoldt n * (x - n) - x ^ 2 / 2 : ℝ) : ℂ) := by
    rw [← mul_assoc, one_div_mul_cancel h2pi, one_mul]
    simp_rw [vonMangoldt_eq_mathlib]
    push_cast; rfl
  rw [hcancel, Complex.norm_real, Real.norm_eq_abs] at hb
  exact hb

/-! ## §4.4 Unsmoothing `ψ₁ → ψ`, `M₁ → M`, and deducing `θ` -/

/-- Helper: `∑_{n ≤ y} a(n)(y - n) - ∑_{n ≤ x} a(n)(x - n) = (y - x) * ∑_{n ≤ x} a(n) + ∑_{x < n ≤ y} a(n)(y - n)`. -/
lemma smoothed_diff_eq (a : ℕ → ℝ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (∑ n ∈ Finset.range (⌊y⌋₊ + 1), a n * (y - n)) -
    (∑ n ∈ Finset.range (⌊x⌋₊ + 1), a n * (x - n)) =
    (y - x) * (∑ n ∈ Finset.range (⌊x⌋₊ + 1), a n) +
    ∑ n ∈ (Finset.range (⌊y⌋₊ + 1) \ Finset.range (⌊x⌋₊ + 1)), a n * (y - n) := by
  have hsub : Finset.range (⌊x⌋₊ + 1) ⊆ Finset.range (⌊y⌋₊ + 1) :=
    Finset.range_mono (Nat.succ_le_succ (Nat.floor_mono hxy))
  rw [← Finset.sum_sdiff hsub]
  have h1 : (∑ n ∈ Finset.range (⌊x⌋₊ + 1), a n * (y - n)) -
      (∑ n ∈ Finset.range (⌊x⌋₊ + 1), a n * (x - n)) =
      (y - x) * ∑ n ∈ Finset.range (⌊x⌋₊ + 1), a n := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  linarith

set_option maxHeartbeats 800000 in
/-- Effective PNT for `ψ(x)`: `∑_{n ≤ x} Λ(n) - x = O(x exp(-c √(log x)))`. -/
theorem psi_effective_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ C x₀ : ℝ, 0 < C ∧ ∀ x : ℝ, x₀ ≤ x →
      |∑ n ∈ Finset.range (⌊x⌋₊ + 1), vonMangoldt n - x| ≤
        C * |x * Real.exp (-c * Real.sqrt (Real.log x))| := by
  obtain ⟨c, hc_pos, C₁, hC₁_pos, x₀, hx₀, hψ₁⟩ := smoothed_psi_bound
  set c' : ℝ := c / 2
  have hc'_pos : 0 < c' := by positivity
  -- Choose `X₀` large enough that for `x ≥ X₀`:
  -- `h = x * exp(-c' * √(log x)) ≤ x / 2`, `x - h ≥ x₀`, and `√(log (x/2)) ≥ (1/2) √(log x)`.
  set X₀ : ℝ := max (max (2 * x₀) 16) (Real.exp ((2 / c') ^ 2))
  refine ⟨c' / 2, by positivity, 10 * C₁ + 2, X₀, by positivity, fun x hx => ?_⟩
  have hx_ge16 : 16 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx_ge2x₀ : 2 * x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx_exp : Real.exp ((2 / c') ^ 2) ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos : 0 < x := by linarith
  have hL_pos : 0 < Real.log x := Real.log_pos (by linarith)
  set sL : ℝ := Real.sqrt (Real.log x)
  have hsL_pos : 0 < sL := Real.sqrt_pos.mpr hL_pos
  have hsL_ge : 2 / c' ≤ sL := by
    have h1 : (2 / c') ^ 2 ≤ Real.log x := by
      rw [← Real.log_exp ((2 / c') ^ 2)]
      exact Real.log_le_log (Real.exp_pos _) hx_exp
    have h2 : (2 / c') ^ 2 ≤ sL ^ 2 := by rwa [Real.sq_sqrt hL_pos.le]
    nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc'_pos.le]
  set h : ℝ := x * Real.exp (-c' * sL)
  have hh_pos : 0 < h := by positivity
  have hh_le_half : h ≤ x / 2 := by
    have h1 : Real.exp (-c' * sL) ≤ 1 / 2 := by
      have h2 : 2 ≤ c' * sL := by
        have := (div_le_iff₀ hc'_pos).mp hsL_ge; linarith
      have h3 : (2 : ℝ) ≤ Real.exp (c' * sL) := by linarith [Real.add_one_le_exp (c' * sL)]
      rw [show -c' * sL = -(c' * sL) by ring, Real.exp_neg, inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) h3
    dsimp only [h]; nlinarith
  have hxh_ge : x₀ ≤ x - h := by linarith
  have hx_ge : x₀ ≤ x := by linarith
  have hxh'_ge : x₀ ≤ x + h := by linarith
  -- Upper bound on `ψ(x)` from `ψ₁(x + h) - ψ₁(x) ≥ h * ψ(x)`:
  have hupper_diff : h * (∑ n ∈ Finset.range (⌊x⌋₊ + 1), vonMangoldt n) ≤
      (∑ n ∈ Finset.range (⌊x + h⌋₊ + 1), vonMangoldt n * (x + h - n)) -
      (∑ n ∈ Finset.range (⌊x⌋₊ + 1), vonMangoldt n * (x - n)) := by
    have hsd := smoothed_diff_eq vonMangoldt hx_pos.le (by linarith : x ≤ x + h)
    have hring : (x + h) - x = h := by ring
    rw [hring] at hsd
    have hnonneg : 0 ≤ ∑ n ∈ (Finset.range (⌊x + h⌋₊ + 1) \ Finset.range (⌊x⌋₊ + 1)),
        vonMangoldt n * (x + h - n) := by
      refine Finset.sum_nonneg fun n hn => mul_nonneg ?_ ?_
      · rw [vonMangoldt_eq_mathlib]; exact ArithmeticFunction.vonMangoldt_nonneg
      · have hlt : n ≤ ⌊x + h⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sdiff.mp hn).1)
        have hle : (n : ℝ) ≤ x + h := le_trans (Nat.cast_le.mpr hlt) (Nat.floor_le (by linarith))
        linarith
    linarith
  -- Lower bound on `ψ(x)` from `ψ₁(x) - ψ₁(x - h) ≤ h * ψ(x)`:
  have hlower_diff : (∑ n ∈ Finset.range (⌊x⌋₊ + 1), vonMangoldt n * (x - n)) -
      (∑ n ∈ Finset.range (⌊x - h⌋₊ + 1), vonMangoldt n * (x - h - n)) ≤
      h * (∑ n ∈ Finset.range (⌊x⌋₊ + 1), vonMangoldt n) := by
    have hsub : Finset.range (⌊x - h⌋₊ + 1) ⊆ Finset.range (⌊x⌋₊ + 1) :=
      Finset.range_mono (Nat.succ_le_succ (Nat.floor_mono (by linarith)))
    rw [← Finset.sum_sdiff hsub]
    have h1 : (∑ n ∈ Finset.range (⌊x - h⌋₊ + 1), vonMangoldt n * (x - n)) -
        (∑ n ∈ Finset.range (⌊x - h⌋₊ + 1), vonMangoldt n * (x - h - n)) =
        h * ∑ n ∈ Finset.range (⌊x - h⌋₊ + 1), vonMangoldt n := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    have h2 : ∑ n ∈ (Finset.range (⌊x⌋₊ + 1) \ Finset.range (⌊x - h⌋₊ + 1)), vonMangoldt n * (x - n) ≤
        h * ∑ n ∈ (Finset.range (⌊x⌋₊ + 1) \ Finset.range (⌊x - h⌋₊ + 1)), vonMangoldt n := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hge : ⌊x - h⌋₊ + 1 ≤ n := by
        have := Finset.mem_sdiff.mp hn
        exact Nat.le_of_not_lt (by simpa [Finset.mem_range] using this.2)
      have hgt : x - h < n := lt_of_lt_of_le (Nat.lt_floor_add_one (x - h)) (by exact_mod_cast hge)
      have hΛ : 0 ≤ vonMangoldt n := by rw [vonMangoldt_eq_mathlib]; exact ArithmeticFunction.vonMangoldt_nonneg
      nlinarith
    have h3 : h * ∑ n ∈ Finset.range (⌊x⌋₊ + 1), vonMangoldt n =
        h * (∑ n ∈ (Finset.range (⌊x⌋₊ + 1) \ Finset.range (⌊x - h⌋₊ + 1)), vonMangoldt n) +
        h * (∑ n ∈ Finset.range (⌊x - h⌋₊ + 1), vonMangoldt n) := by
      rw [← Finset.sum_sdiff hsub, mul_add]
    linarith
  -- Error bounds at `x - h`, `x`, `x + h`:
  have herr_x := hψ₁ x hx_ge
  have herr_xp := hψ₁ (x + h) hxh'_ge
  have herr_xm := hψ₁ (x - h) hxh_ge
  have hexp_xp : Real.exp (-c * Real.sqrt (Real.log (x + h))) ≤ Real.exp (-c * sL) :=
    Real.exp_le_exp.mpr (by
      have : sL ≤ Real.sqrt (Real.log (x + h)) :=
        Real.sqrt_le_sqrt (Real.log_le_log hx_pos (by linarith))
      nlinarith)
  have hexp_xm : Real.exp (-c * Real.sqrt (Real.log (x - h))) ≤ Real.exp (-c * (sL / 2)) := by
    refine Real.exp_le_exp.mpr ?_
    have hlog_half : Real.log x / 4 ≤ Real.log (x - h) := by
      have h1 : x / 2 ≤ x - h := by linarith
      have h2 : Real.log (x / 2) ≤ Real.log (x - h) := Real.log_le_log (by linarith) h1
      rw [Real.log_div hx_pos.ne' (by norm_num)] at h2
      have hlog16 : 4 * Real.log 2 ≤ Real.log x := by
        have : (2 : ℝ) ^ 4 ≤ x := by norm_num; linarith
        have := Real.log_le_log (by positivity) this
        rw [Real.log_pow] at this; norm_num at this; linarith
      linarith
    have hsq : sL / 2 ≤ Real.sqrt (Real.log (x - h)) := by
      have : Real.sqrt (Real.log x / 4) ≤ Real.sqrt (Real.log (x - h)) := Real.sqrt_le_sqrt hlog_half
      rw [Real.sqrt_div hL_pos.le, show Real.sqrt 4 = 2 by norm_num] at this
      exact this
    nlinarith
  -- Upper bound on `ψ(x) - x`:
  have hup : ∑ n ∈ Finset.range (⌊x⌋₊ + 1), vonMangoldt n - x ≤
      (10 * C₁ + 2) * (x * Real.exp (-(c' / 2) * sL)) := by
    have h1 : h * (∑ n ∈ Finset.range (⌊x⌋₊ + 1), vonMangoldt n - x) ≤
        h ^ 2 / 2 + C₁ * ((x + h) ^ 2 * Real.exp (-c * sL)) + C₁ * (x ^ 2 * Real.exp (-c * sL)) := by
      have hxp' : ∑ n ∈ Finset.range (⌊x + h⌋₊ + 1), vonMangoldt n * (x + h - n) ≤
          (x + h) ^ 2 / 2 + C₁ * ((x + h) ^ 2 * Real.exp (-c * sL)) := by
        have := (abs_le.mp herr_xp).2
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_xp (sq_nonneg (x + h))) hC₁_pos.le
        linarith
      have hx' : x ^ 2 / 2 - C₁ * (x ^ 2 * Real.exp (-c * sL)) ≤
          ∑ n ∈ Finset.range (⌊x⌋₊ + 1), vonMangoldt n * (x - n) := by
        linarith [(abs_le.mp herr_x).1]
      have hsq : (x + h) ^ 2 / 2 - x ^ 2 / 2 = h * x + h ^ 2 / 2 := by ring
      linarith
    have hxh_sq : (x + h) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
    have hdiv : h * (∑ n ∈ Finset.range (⌊x⌋₊ + 1), vonMangoldt n - x) ≤
        h * ((10 * C₁ + 2) * (x * Real.exp (-(c' / 2) * sL))) := by
      have hterm1 : h ^ 2 / 2 ≤ h * (2 * (x * Real.exp (-(c' / 2) * sL))) := by
        have he : Real.exp (-c' * sL) ≤ Real.exp (-(c' / 2) * sL) := Real.exp_le_exp.mpr (by nlinarith only [hc'_pos, hsL_pos])
        have hle : h ≤ x * Real.exp (-(c' / 2) * sL) := mul_le_mul_of_nonneg_left he hx_pos.le
        nlinarith only [hh_pos, hle]
      have hterm2 : C₁ * ((x + h) ^ 2 * Real.exp (-c * sL)) + C₁ * (x ^ 2 * Real.exp (-c * sL)) ≤
          5 * C₁ * (x ^ 2 * Real.exp (-c * sL)) := by
        have : (x + h) ^ 2 * Real.exp (-c * sL) ≤ 4 * x ^ 2 * Real.exp (-c * sL) :=
          mul_le_mul_of_nonneg_right hxh_sq (Real.exp_nonneg _)
        nlinarith
      have hterm3 : 5 * C₁ * (x ^ 2 * Real.exp (-c * sL)) ≤
          h * (10 * C₁ * (x * Real.exp (-(c' / 2) * sL))) := by
        have he : Real.exp (-c * sL) ≤ Real.exp (-c' * sL) * Real.exp (-(c' / 2) * sL) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp only [c']; nlinarith)
        have hmul : x ^ 2 * Real.exp (-c * sL) ≤ h * (x * Real.exp (-(c' / 2) * sL)) := by
          dsimp only [h]
          calc x ^ 2 * Real.exp (-c * sL) ≤ x ^ 2 * (Real.exp (-c' * sL) * Real.exp (-(c' / 2) * sL)) :=
                mul_le_mul_of_nonneg_left he (sq_nonneg x)
            _ = (x * Real.exp (-c' * sL)) * (x * Real.exp (-(c' / 2) * sL)) := by ring
        nlinarith
      linarith
    exact le_of_mul_le_mul_left hdiv hh_pos
  -- Lower bound on `ψ(x) - x`:
  have hlo : -(10 * C₁ + 2) * (x * Real.exp (-(c' / 2) * sL)) ≤
      ∑ n ∈ Finset.range (⌊x⌋₊ + 1), vonMangoldt n - x := by
    have hexp_xm34 : Real.exp (-c * Real.sqrt (Real.log (x - h))) ≤ Real.exp (-c * (3 / 4 * sL)) := by
      refine Real.exp_le_exp.mpr ?_
      have hlog34 : (9 / 16 : ℝ) * Real.log x ≤ Real.log (x - h) := by
        have h1 : x / 2 ≤ x - h := by linarith
        have h2 : Real.log (x / 2) ≤ Real.log (x - h) := Real.log_le_log (by linarith) h1
        rw [Real.log_div hx_pos.ne' (by norm_num)] at h2
        have hlog16 : 4 * Real.log 2 ≤ Real.log x := by
          have : (2 : ℝ) ^ 4 ≤ x := by norm_num; linarith
          have := Real.log_le_log (by positivity) this
          rw [Real.log_pow] at this; norm_num at this; linarith
        linarith
      have hsq : (3 / 4) * sL ≤ Real.sqrt (Real.log (x - h)) := by
        have : Real.sqrt ((9 / 16 : ℝ) * Real.log x) ≤ Real.sqrt (Real.log (x - h)) := Real.sqrt_le_sqrt hlog34
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt (9 / 16 : ℝ) = 3 / 4 by
          rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num] at this
        exact this
      nlinarith only [hc_pos, hsq]
    have h1' : h * (x - ∑ n ∈ Finset.range (⌊x⌋₊ + 1), vonMangoldt n) ≤
        h ^ 2 / 2 + C₁ * (x ^ 2 * Real.exp (-c * sL)) + C₁ * ((x - h) ^ 2 * Real.exp (-c * (3 / 4 * sL))) := by
      have hx' : x ^ 2 / 2 - C₁ * (x ^ 2 * Real.exp (-c * sL)) ≤
          ∑ n ∈ Finset.range (⌊x⌋₊ + 1), vonMangoldt n * (x - n) := by
        linarith only [(abs_le.mp herr_x).1]
      have hxm' : ∑ n ∈ Finset.range (⌊x - h⌋₊ + 1), vonMangoldt n * (x - h - n) ≤
          (x - h) ^ 2 / 2 + C₁ * ((x - h) ^ 2 * Real.exp (-c * (3 / 4 * sL))) := by
        have hA := (abs_le.mp herr_xm).2
        have hB := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_xm34 (sq_nonneg (x - h))) hC₁_pos.le
        linarith only [hA, hB]
      have hsq : x ^ 2 / 2 - (x - h) ^ 2 / 2 = h * x - h ^ 2 / 2 := by ring
      linarith only [hlower_diff, hx', hxm', hsq]
    have hdiv : h * (x - ∑ n ∈ Finset.range (⌊x⌋₊ + 1), vonMangoldt n) ≤
        h * ((10 * C₁ + 2) * (x * Real.exp (-(c' / 2) * sL))) := by
      have hterm1 : h ^ 2 / 2 ≤ h * (2 * (x * Real.exp (-(c' / 2) * sL))) := by
        have he : Real.exp (-c' * sL) ≤ Real.exp (-(c' / 2) * sL) := Real.exp_le_exp.mpr (by nlinarith only [hc'_pos, hsL_pos])
        have hle : h ≤ x * Real.exp (-(c' / 2) * sL) := mul_le_mul_of_nonneg_left he hx_pos.le
        nlinarith only [hh_pos, hle]
      have hxm_sq : (x - h) ^ 2 ≤ x ^ 2 := by nlinarith
      have he_le : Real.exp (-c * sL) ≤ Real.exp (-c * (3 / 4 * sL)) := Real.exp_le_exp.mpr (by nlinarith)
      have hterm2 : C₁ * (x ^ 2 * Real.exp (-c * sL)) + C₁ * ((x - h) ^ 2 * Real.exp (-c * (3 / 4 * sL))) ≤
          2 * C₁ * (x ^ 2 * Real.exp (-c * (3 / 4 * sL))) := by
        have h1 : x ^ 2 * Real.exp (-c * sL) ≤ x ^ 2 * Real.exp (-c * (3 / 4 * sL)) :=
          mul_le_mul_of_nonneg_left he_le (sq_nonneg x)
        have h2 : (x - h) ^ 2 * Real.exp (-c * (3 / 4 * sL)) ≤ x ^ 2 * Real.exp (-c * (3 / 4 * sL)) :=
          mul_le_mul_of_nonneg_right hxm_sq (Real.exp_nonneg _)
        nlinarith
      have hterm3 : 2 * C₁ * (x ^ 2 * Real.exp (-c * (3 / 4 * sL))) ≤
          h * (10 * C₁ * (x * Real.exp (-(c' / 2) * sL))) := by
        have he : Real.exp (-c * (3 / 4 * sL)) ≤ Real.exp (-c' * sL) * Real.exp (-(c' / 2) * sL) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp only [c']; nlinarith)
        have hmul : x ^ 2 * Real.exp (-c * (3 / 4 * sL)) ≤ h * (x * Real.exp (-(c' / 2) * sL)) := by
          dsimp only [h]
          calc x ^ 2 * Real.exp (-c * (3 / 4 * sL))
              ≤ x ^ 2 * (Real.exp (-c' * sL) * Real.exp (-(c' / 2) * sL)) :=
                mul_le_mul_of_nonneg_left he (sq_nonneg x)
            _ = (x * Real.exp (-c' * sL)) * (x * Real.exp (-(c' / 2) * sL)) := by ring
        nlinarith
      linarith only [h1', hterm1, hterm2, hterm3]
    have hfin := le_of_mul_le_mul_left hdiv hh_pos
    linarith
  rw [abs_of_pos (by positivity : 0 < x * Real.exp (-(c' / 2) * sL))]
  exact abs_le.mpr ⟨by linarith, hup⟩

/-- Effective Mertens bound: `∑_{n ≤ x} μ(n) = O(x exp(-c √(log x)))`. -/
theorem mertens_effective_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ C x₀ : ℝ, 0 < C ∧ ∀ x : ℝ, x₀ ≤ x →
      |∑ n ∈ Finset.range (⌊x⌋₊ + 1), moebius n| ≤
        C * |x * Real.exp (-c * Real.sqrt (Real.log x))| := by
  obtain ⟨c, hc_pos, C₁, hC₁_pos, x₀, hx₀, hM₁⟩ := smoothed_mertens_bound
  set c' : ℝ := c / 2
  have hc'_pos : 0 < c' := by positivity
  set X₀ : ℝ := max (max x₀ 16) (Real.exp (c' ^ 2))
  refine ⟨c', hc'_pos, 5 * C₁ + 2, X₀, by positivity, fun x hx => ?_⟩
  have hx_ge16 : 16 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx_ge : x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx_exp : Real.exp (c' ^ 2) ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos : 0 < x := by linarith
  have hL_pos : 0 < Real.log x := Real.log_pos (by linarith)
  set sL : ℝ := Real.sqrt (Real.log x)
  set h : ℝ := x * Real.exp (-c' * sL)
  have hh_pos : 0 < h := by positivity
  have hh_le_x : h ≤ x := mul_le_of_le_one_right hx_pos.le (Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (Real.log x)]))
  -- `h * M(x) = M₁(x + h) - M₁(x) - ∑_{x < n ≤ x + h} μ(n)(x + h - n)`
  have hsd := smoothed_diff_eq moebius hx_pos.le (by linarith : x ≤ x + h)
  have hring : (x + h) - x = h := by ring
  rw [hring] at hsd
  have htail_le : |∑ n ∈ (Finset.range (⌊x + h⌋₊ + 1) \ Finset.range (⌊x⌋₊ + 1)), moebius n * (x + h - n)| ≤
      h * (h + 1) := by
    calc |∑ n ∈ (Finset.range (⌊x + h⌋₊ + 1) \ Finset.range (⌊x⌋₊ + 1)), moebius n * (x + h - n)|
        ≤ ∑ n ∈ (Finset.range (⌊x + h⌋₊ + 1) \ Finset.range (⌊x⌋₊ + 1)), |moebius n * (x + h - n)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ (Finset.range (⌊x + h⌋₊ + 1) \ Finset.range (⌊x⌋₊ + 1)), h := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [abs_mul]
          have hge : ⌊x⌋₊ + 1 ≤ n :=
            Nat.le_of_not_lt (by simpa [Finset.mem_range] using (Finset.mem_sdiff.mp hn).2)
          have hgt : x < n := lt_of_lt_of_le (Nat.lt_floor_add_one x) (by exact_mod_cast hge)
          have hlt : n ≤ ⌊x + h⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sdiff.mp hn).1)
          have hle : (n : ℝ) ≤ x + h := le_trans (Nat.cast_le.mpr hlt) (Nat.floor_le (by linarith))
          rw [abs_of_nonneg (show 0 ≤ x + h - (n : ℝ) by linarith)]
          calc |moebius n| * (x + h - n) ≤ 1 * (x + h - n) :=
                mul_le_mul_of_nonneg_right (abs_moebius_le_one n) (by linarith)
            _ ≤ h := by linarith
      _ = ((Finset.range (⌊x + h⌋₊ + 1) \ Finset.range (⌊x⌋₊ + 1)).card : ℝ) * h := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (h + 1) * h := by
          refine mul_le_mul_of_nonneg_right ?_ hh_pos.le
          have hsub : Finset.range (⌊x⌋₊ + 1) ⊆ Finset.range (⌊x + h⌋₊ + 1) :=
            Finset.range_mono (Nat.succ_le_succ (Nat.floor_mono (by linarith)))
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_range, Finset.card_range]
          have hle : ⌊x + h⌋₊ - ⌊x⌋₊ ≤ ⌊h⌋₊ + 1 := by
            have h1 : (⌊x + h⌋₊ : ℝ) < (⌊x⌋₊ : ℝ) + (⌊h⌋₊ : ℝ) + 2 := by
              have := Nat.floor_le (by linarith : 0 ≤ x + h)
              have := Nat.lt_floor_add_one x
              have := Nat.lt_floor_add_one h
              linarith
            have h2 : ⌊x + h⌋₊ < ⌊x⌋₊ + ⌊h⌋₊ + 2 := by exact_mod_cast h1
            omega
          have h3 : ((⌊x + h⌋₊ + 1 - (⌊x⌋₊ + 1) : ℕ) : ℝ) ≤ (⌊h⌋₊ : ℝ) + 1 := by
            have : ⌊x + h⌋₊ + 1 - (⌊x⌋₊ + 1) = ⌊x + h⌋₊ - ⌊x⌋₊ := by omega
            rw [this]; exact_mod_cast hle
          linarith [Nat.floor_le hh_pos.le]
      _ = h * (h + 1) := by ring
  -- Bound `|M₁(x + h) - M₁(x)| ≤ 5 C₁ x² exp(-c sL)`:
  have hM₁_diff : |∑ n ∈ Finset.range (⌊x + h⌋₊ + 1), moebius n * (x + h - n) -
      ∑ n ∈ Finset.range (⌊x⌋₊ + 1), moebius n * (x - n)| ≤
      5 * C₁ * (x ^ 2 * Real.exp (-c * sL)) := by
    have h1 := hM₁ (x + h) (by linarith)
    have h2 := hM₁ x hx_ge
    have hexp : Real.exp (-c * Real.sqrt (Real.log (x + h))) ≤ Real.exp (-c * sL) :=
      Real.exp_le_exp.mpr (by
        have : sL ≤ Real.sqrt (Real.log (x + h)) :=
          Real.sqrt_le_sqrt (Real.log_le_log hx_pos (by linarith))
        nlinarith)
    have hsq : (x + h) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
    calc |∑ n ∈ Finset.range (⌊x + h⌋₊ + 1), moebius n * (x + h - n) -
            ∑ n ∈ Finset.range (⌊x⌋₊ + 1), moebius n * (x - n)|
        ≤ |∑ n ∈ Finset.range (⌊x + h⌋₊ + 1), moebius n * (x + h - n)| +
          |∑ n ∈ Finset.range (⌊x⌋₊ + 1), moebius n * (x - n)| := abs_sub _ _
      _ ≤ C₁ * ((x + h) ^ 2 * Real.exp (-c * sL)) + C₁ * (x ^ 2 * Real.exp (-c * sL)) := by
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (sq_nonneg (x + h))) hC₁_pos.le
          linarith
      _ ≤ 5 * C₁ * (x ^ 2 * Real.exp (-c * sL)) := by
          have := mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg (-c * sL))
          nlinarith
  -- Also `1 ≤ h` for large `x`? Actually `1 ≤ x * exp(-c' sL)` for `x ≥ exp((2/c')^2)` since `c' sL ≤ (1/2) log x`!
  -- Wait: for `sL ≥ 2 * c'`, `c' sL ≤ (1/2) sL² = (1/2) log x`, so `h = x exp(-c' sL) ≥ √x ≥ 4 ≥ 1`!
  -- Even simpler: `1 ≤ h` holds whenever `c' * sL ≤ log x`, i.e., `c' ≤ sL`, and `c' ≤ 1/2 ≤ 2 ≤ sL`?
  -- Let's just use `c' * sL ≤ (1/2) * sL^2`? We don't know `c' ≤ 1`, so just note `1 ≤ h` OR bound `1 ≤ x * exp(-c' sL)`?
  -- Wait: `h = x * exp(-c' sL)` might be `< 1` if `c'` is huge, so let's bound `1 ≤ h` only if `c' ≤ sL` — wait, `c` could be anything, so just note `x ≥ exp(4 * c'^2)`!
  -- Actually `1 ≤ x * exp(-c' sL)` iff `c' * sL ≤ log x = sL^2` iff `c' ≤ sL` iff `c'^2 ≤ log x`!
  -- Let's add `max ... (Real.exp (c' ^ 2))` to `X₀`? Wait: we already chose `X₀`, let's just prove `|M(x)| ≤ (5 C₁ + 2) * h` after dividing by `h` if `1 ≤ h`!
  -- Wait: let's check `h * |M(x)| ≤ 5 C₁ x² exp(-c sL) + h * (h + 1) = h * (5 C₁ h + h + 1)`!
  -- If `1 ≤ h`, then `5 C₁ h + h + 1 ≤ (5 C₁ + 2) * h`!
  -- Wait: we can't prove `1 ≤ h` unless `X₀ ≥ exp(c'^2)`. Let's just define `X₀ := max (max x₀ 16) (Real.exp (c' ^ 2))`!
  have h1_le_h : 1 ≤ h := by
    have hlog_ge : c' ^ 2 ≤ Real.log x := by
      rw [← Real.log_exp (c' ^ 2)]
      exact Real.log_le_log (Real.exp_pos _) hx_exp
    have hsL_ge : c' ≤ sL := by
      have : c' ^ 2 ≤ sL ^ 2 := by rwa [Real.sq_sqrt hL_pos.le]
      nlinarith [Real.sqrt_nonneg (Real.log x)]
    have hcsL : c' * sL ≤ Real.log x := by
      have : sL ^ 2 = Real.log x := Real.sq_sqrt hL_pos.le
      nlinarith
    dsimp only [h]
    calc (1 : ℝ) = x * Real.exp (-Real.log x) := by rw [Real.exp_neg, Real.exp_log hx_pos]; field_simp [hx_pos.ne']
      _ ≤ x * Real.exp (-c' * sL) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hx_pos.le
  have hmul : h * |∑ n ∈ Finset.range (⌊x⌋₊ + 1), moebius n| ≤ h * ((5 * C₁ + 2) * h) := by
    have heq : h * ∑ n ∈ Finset.range (⌊x⌋₊ + 1), moebius n =
        (∑ n ∈ Finset.range (⌊x + h⌋₊ + 1), moebius n * (x + h - n) -
         ∑ n ∈ Finset.range (⌊x⌋₊ + 1), moebius n * (x - n)) -
        ∑ n ∈ (Finset.range (⌊x + h⌋₊ + 1) \ Finset.range (⌊x⌋₊ + 1)), moebius n * (x + h - n) := by
      linarith
    have habs : h * |∑ n ∈ Finset.range (⌊x⌋₊ + 1), moebius n| =
        |h * ∑ n ∈ Finset.range (⌊x⌋₊ + 1), moebius n| := by
      rw [abs_mul, abs_of_pos hh_pos]
    rw [habs, heq]
    have htri := abs_sub
      (∑ n ∈ Finset.range (⌊x + h⌋₊ + 1), moebius n * (x + h - n) -
       ∑ n ∈ Finset.range (⌊x⌋₊ + 1), moebius n * (x - n))
      (∑ n ∈ (Finset.range (⌊x + h⌋₊ + 1) \ Finset.range (⌊x⌋₊ + 1)), moebius n * (x + h - n))
    have hh2 : x ^ 2 * Real.exp (-c * sL) = h * h := by
      dsimp only [h, c']
      have : -c * sL = -(c / 2) * sL + -(c / 2) * sL := by ring
      rw [this, Real.exp_add]; ring
    rw [hh2] at hM₁_diff
    nlinarith
  have hfin := le_of_mul_le_mul_left hmul hh_pos
  rw [abs_of_pos hh_pos]
  exact hfin

/-! ## §4.5 Elementary bound `0 ≤ ψ(x) - θ(x) ≤ √x * (log x)²` and `θ(x)` -/

/-- Elementary bound: `0 ≤ ψ(x) - θ(x) ≤ 2 * √x * (Real.log x) ^ 2` for `x ≥ 4`. -/
lemma psi_sub_theta_le {x : ℝ} (hx : 4 ≤ x) :
    0 ≤ (∑ n ∈ Finset.range (⌊x⌋₊ + 1), vonMangoldt n) -
        (∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime), Real.log (p : ℝ)) ∧
    (∑ n ∈ Finset.range (⌊x⌋₊ + 1), vonMangoldt n) -
        (∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime), Real.log (p : ℝ)) ≤
      2 * Real.sqrt x * (Real.log x) ^ 2 := by
  have hx_pos : 0 < x := by linarith
  have hL_pos : 0 < Real.log x := Real.log_pos (by linarith)
  -- Split `range (⌊x⌋₊ + 1)` into primes and non-primes:
  have hsplit : ∑ n ∈ Finset.range (⌊x⌋₊ + 1), vonMangoldt n =
      (∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime), Real.log (p : ℝ)) +
      ∑ n ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun n => ¬ n.Prime), vonMangoldt n := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (⌊x⌋₊ + 1)) (fun n => n.Prime)]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    exact vonMangoldt_prime p (Finset.mem_filter.mp hp).2
  rw [hsplit, add_sub_cancel_left]
  refine ⟨Finset.sum_nonneg fun n _ => by rw [vonMangoldt_eq_mathlib]; exact ArithmeticFunction.vonMangoldt_nonneg, ?_⟩
  -- Every non-prime `n ≤ x` with `Λ(n) ≠ 0` is `p^k` with `p` prime, `k ≥ 2`, so `p ≤ √x` and `2^k ≤ x`.
  -- There are at most `⌊√x⌋₊` choices for `p` and at most `⌊log x / log 2⌋₊` choices for `k`, each contributing `≤ log x`.
  -- So the sum is `≤ √x * (log x / log 2) * log x ≤ 2 * √x * (log x)^2` (since `log 2 ≥ 1/2`)!
  set S := (Finset.range (⌊x⌋₊ + 1)).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)
  have hsum_eq : ∑ n ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun n => ¬ n.Prime), vonMangoldt n =
      ∑ n ∈ S, vonMangoldt n := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hp : n.Prime
    · simp [hp]
    · by_cases hpp : IsPrimePow n
      · simp [hp, hpp]
      · simp [hp, hpp, vonMangoldt_eq_mathlib, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
  rw [hsum_eq]
  have hterm_le : ∀ n ∈ S, vonMangoldt n ≤ Real.log x := by
    intro n hn
    have hle : n ≤ ⌊x⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
    have hn_le : (n : ℝ) ≤ x := le_trans (Nat.cast_le.mpr hle) (Nat.floor_le hx_pos.le)
    rw [vonMangoldt_eq_mathlib]
    calc ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log x := by
          by_cases hn0 : n = 0
          · subst hn0; simp; exact hL_pos.le
          · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) hn_le
  -- Bound `S.card ≤ ⌊√x⌋₊ * ⌊Real.log x / Real.log 2⌋₊` via `Icc 2 ... ×ˢ Icc 2 ...`
  have hcard : (S.card : ℝ) ≤ Real.sqrt x * (2 * Real.log x) := by
    set P := Finset.Icc 2 ⌊Real.sqrt x⌋₊
    set K := Finset.Icc 2 ⌊Real.log x / Real.log 2⌋₊
    have hsub : S ⊆ (P ×ˢ K).image (fun pk => pk.1 ^ pk.2) := by
      intro n hn
      have hmem := Finset.mem_filter.mp hn
      have hle : n ≤ ⌊x⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
      have hn_le : (n : ℝ) ≤ x := le_trans (Nat.cast_le.mpr hle) (Nat.floor_le hx_pos.le)
      obtain ⟨p, k, hp, hk, rfl⟩ := hmem.2.2
      have hp_nat : p.Prime := hp.nat_prime
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        subst hk1; simp at hmem; exact hmem.2.1 hp_nat
      have hp_le : p ≤ ⌊Real.sqrt x⌋₊ := by
        refine Nat.le_floor ?_
        have h1 : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ k :=
          pow_le_pow_right₀ (by exact_mod_cast hp_nat.one_le) hk2
        have h2 : (p : ℝ) ^ 2 ≤ x := le_trans h1 (by exact_mod_cast hn_le)
        rw [Real.le_sqrt (Nat.cast_nonneg p) hx_pos.le]; nlinarith
      have hk_le : k ≤ ⌊Real.log x / Real.log 2⌋₊ := by
        refine Nat.le_floor ?_
        rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
        have h1 : (2 : ℝ) ^ k ≤ (p : ℝ) ^ k :=
          pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp_nat.two_le) k
        have h2 : (2 : ℝ) ^ k ≤ x := le_trans h1 (by exact_mod_cast hn_le)
        have h3 := Real.log_le_log (by positivity) h2
        rwa [Real.log_pow] at h3
      exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp_nat.two_le, hp_le⟩,
         Finset.mem_Icc.mpr ⟨hk2, hk_le⟩⟩, rfl⟩
    have hcard_le : S.card ≤ ⌊Real.sqrt x⌋₊ * ⌊Real.log x / Real.log 2⌋₊ := by
      calc S.card ≤ ((P ×ˢ K).image (fun pk => pk.1 ^ pk.2)).card := Finset.card_le_card hsub
        _ ≤ (P ×ˢ K).card := Finset.card_image_le
        _ = P.card * K.card := Finset.card_product _ _
        _ ≤ ⌊Real.sqrt x⌋₊ * ⌊Real.log x / Real.log 2⌋₊ := by
            refine Nat.mul_le_mul ?_ ?_ <;> (rw [Nat.card_Icc]; omega)
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h1 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h2 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hdiv_le : Real.log x / Real.log 2 ≤ 2 * Real.log x := by
      rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
      nlinarith
    calc (S.card : ℝ) ≤ (⌊Real.sqrt x⌋₊ : ℝ) * (⌊Real.log x / Real.log 2⌋₊ : ℝ) := by exact_mod_cast hcard_le
      _ ≤ Real.sqrt x * (Real.log x / Real.log 2) :=
          mul_le_mul (Nat.floor_le (Real.sqrt_nonneg x))
            (Nat.floor_le (div_nonneg hL_pos.le (Real.log_pos (by norm_num)).le))
            (Nat.cast_nonneg _) (Real.sqrt_nonneg x)
      _ ≤ Real.sqrt x * (2 * Real.log x) := mul_le_mul_of_nonneg_left hdiv_le (Real.sqrt_nonneg x)
  calc ∑ n ∈ S, vonMangoldt n ≤ ∑ _n ∈ S, Real.log x := Finset.sum_le_sum hterm_le
    _ = (S.card : ℝ) * Real.log x := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.sqrt x * (2 * Real.log x)) * Real.log x := mul_le_mul_of_nonneg_right hcard hL_pos.le
    _ = 2 * Real.sqrt x * (Real.log x) ^ 2 := by ring

/-- Combined effective PNT for `ψ`, `θ`, and `M` with a common constant `c > 0`. -/
theorem pnt_effective_proved :
    ∃ c : ℝ, 0 < c ∧
      (∃ C x₀ : ℝ, 0 < C ∧ ∀ x : ℝ, x₀ ≤ x →
        |∑ n ∈ Finset.range (⌊x⌋₊ + 1), vonMangoldt n - x| ≤
          C * |x * Real.exp (-c * Real.sqrt (Real.log x))|) ∧
      (∃ C x₀ : ℝ, 0 < C ∧ ∀ x : ℝ, x₀ ≤ x →
        |∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime), Real.log (p : ℝ) - x| ≤
          C * |x * Real.exp (-c * Real.sqrt (Real.log x))|) ∧
      (∃ C x₀ : ℝ, 0 < C ∧ ∀ x : ℝ, x₀ ≤ x →
        |∑ n ∈ Finset.range (⌊x⌋₊ + 1), moebius n| ≤
          C * |x * Real.exp (-c * Real.sqrt (Real.log x))|) := by
  obtain ⟨c₁, hc₁, C₁, x₁, hC₁, hψ⟩ := psi_effective_bound
  obtain ⟨c₂, hc₂, C₂, x₂, hC₂, hM⟩ := mertens_effective_bound
  set c : ℝ := min (min c₁ c₂) (1 / 4)
  have hc_pos : 0 < c := lt_min (lt_min hc₁ hc₂) (by norm_num)
  have hc_le1 : c ≤ c₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hc_le2 : c ≤ c₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hc_le4 : c ≤ 1 / 4 := min_le_right _ _
  have hmono : ∀ {c₀ : ℝ}, c ≤ c₀ → ∀ x : ℝ, 1 ≤ x →
      |x * Real.exp (-c₀ * Real.sqrt (Real.log x))| ≤ |x * Real.exp (-c * Real.sqrt (Real.log x))| := by
    intro c₀ hc₀ x hx
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg (Real.log x)])) (by linarith)
  refine ⟨c, hc_pos, ?_, ?_, ?_⟩
  · refine ⟨C₁, max x₁ 1, hC₁, fun x hx =>
      le_trans (hψ x (le_trans (le_max_left _ _) hx))
        (mul_le_mul_of_nonneg_left (hmono hc_le1 x (le_trans (le_max_right _ _) hx)) hC₁.le)⟩
  · -- Deduce `θ(x) - x` from `ψ(x) - x` and `0 ≤ ψ(x) - θ(x) ≤ 2 √x (log x)²`:
    refine ⟨C₁ + 128, max x₁ 16, by positivity, fun x hx => ?_⟩
    have hx1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
    have hx16 : 16 ≤ x := le_trans (le_max_right _ _) hx
    have hx_pos : 0 < x := by linarith
    have hL_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hL_ge1 : 1 ≤ Real.log x := by
      have : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
    have hψ' := le_trans (hψ x hx1) (mul_le_mul_of_nonneg_left (hmono hc_le1 x (by linarith)) hC₁.le)
    have hdiff := psi_sub_theta_le (by linarith : 4 ≤ x)
    -- Bound `2 √x (log x)² ≤ 128 * x * exp(-c √(log x))`:
    have hrem : 2 * Real.sqrt x * (Real.log x) ^ 2 ≤ 128 * (x * Real.exp (-c * Real.sqrt (Real.log x))) := by
      have hlog_sq : (Real.log x) ^ 2 ≤ 64 * Real.exp (Real.log x / 4) := by
        have h1 : Real.log x / 8 ≤ Real.exp (Real.log x / 8) := by linarith [Real.add_one_le_exp (Real.log x / 8)]
        have h2 : (Real.log x / 8) ^ 2 ≤ (Real.exp (Real.log x / 8)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        have h3 : (Real.exp (Real.log x / 8)) ^ 2 = Real.exp (Real.log x / 4) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [h3] at h2; nlinarith
      have hsqrt_x : Real.sqrt x = x * Real.exp (-(Real.log x / 2)) := by
        have h1 : Real.exp (Real.log x / 2) = Real.sqrt x := by
          have hsq : (Real.exp (Real.log x / 2)) ^ 2 = x := by
            rw [← Real.exp_nat_mul, show (2 : ℕ) * (Real.log x / 2) = Real.log x by push_cast; ring, Real.exp_log hx_pos]
          rw [← Real.sqrt_sq (Real.exp_pos (Real.log x / 2)).le, hsq]
        rw [Real.exp_neg, h1]
        field_simp [(Real.sqrt_pos.mpr hx_pos).ne']
        exact Real.sq_sqrt hx_pos.le
      have hsL_le : Real.sqrt (Real.log x) ≤ Real.log x := by
        have : (Real.sqrt (Real.log x)) ^ 2 = Real.log x := Real.sq_sqrt hL_pos.le
        nlinarith [Real.sqrt_nonneg (Real.log x)]
      have hexp_le : Real.exp (-(Real.log x / 2)) * Real.exp (Real.log x / 4) ≤
          Real.exp (-c * Real.sqrt (Real.log x)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      calc 2 * Real.sqrt x * (Real.log x) ^ 2
          ≤ 2 * (x * Real.exp (-(Real.log x / 2))) * (64 * Real.exp (Real.log x / 4)) := by
            rw [hsqrt_x]
            exact mul_le_mul_of_nonneg_left hlog_sq (by positivity)
        _ = 128 * (x * (Real.exp (-(Real.log x / 2)) * Real.exp (Real.log x / 4))) := by ring
        _ ≤ 128 * (x * Real.exp (-c * Real.sqrt (Real.log x))) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hx_pos.le) (by norm_num)
    have htri : |∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime), Real.log (p : ℝ) - x| ≤
        |∑ n ∈ Finset.range (⌊x⌋₊ + 1), vonMangoldt n - x| +
        |(∑ n ∈ Finset.range (⌊x⌋₊ + 1), vonMangoldt n) -
         (∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime), Real.log (p : ℝ))| := by
      have : (∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime), Real.log (p : ℝ) - x) =
          (∑ n ∈ Finset.range (⌊x⌋₊ + 1), vonMangoldt n - x) -
          ((∑ n ∈ Finset.range (⌊x⌋₊ + 1), vonMangoldt n) -
           (∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime), Real.log (p : ℝ))) := by ring
      rw [this]; exact abs_sub _ _
    rw [abs_of_nonneg hdiff.1] at htri
    rw [abs_of_pos (by positivity : 0 < x * Real.exp (-c * Real.sqrt (Real.log x)))] at hψ' ⊢
    linarith
  · refine ⟨C₂, max x₂ 1, hC₂, fun x hx =>
      le_trans (hM x (le_trans (le_max_left _ _) hx))
        (mul_le_mul_of_nonneg_left (hmono hc_le2 x (le_trans (le_max_right _ _) hx)) hC₂.le)⟩

end Goldbach.PNTEffective
