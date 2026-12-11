/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Zeros of the Riemann zeta function: trivial zeros vs. the critical strip

The paper (Chapters 18/19) uses the classical fact that every nontrivial zero of `ζ` lies in the
open critical strip `0 < Re ρ < 1`; in the formalization this was carried as the opaque axiom
`zeta_zeros_critical_strip`, because `zetaZeros` is opaque data.

This file **proves the classification** directly from the Riemann zeta function, using mathlib's
functional equation, the non-vanishing on `Re ≥ 1`, and the trivial zeros at `-2, -4, ...`:

* `riemannZeta_eq_zero_trivial_or_strip` : if `ζ s = 0`, then either `s` is a trivial zero
  (`s = -2(n+1)`) or `0 < s.re ∧ s.re < 1`;
* as a corollary, any zero which is *not* trivial lies in the open critical strip.

These results are the mathematical input needed to replace the opaque `zetaZeros` data by a
concrete finite truncation of the zeros of `ζ`.
-/

import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

open Complex

noncomputable section

namespace Goldbach

private lemma two_pi_ne_zero : ((2 * (Real.pi : ℂ))) ≠ 0 := by
  refine mul_ne_zero two_ne_zero ?_
  exact ofReal_ne_zero.mpr Real.pi_ne_zero

private lemma pi_ne_zero_c : ((Real.pi : ℂ)) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero

/-- From `π z / 2 = (2k+1) π / 2` (with `π ≠ 0`) conclude `z = 2k+1`. -/
private lemma eq_int_of_pi_mul_div_two {z : ℂ} {k : ℤ}
    (h : (Real.pi : ℂ) * z / 2 = ((2 * k + 1 : ℤ) : ℂ) * (Real.pi : ℂ) / 2) :
    z = ((2 * k + 1 : ℤ) : ℂ) := by
  have h2 : (Real.pi : ℂ) * z = ((2 * k + 1 : ℤ) : ℂ) * (Real.pi : ℂ) := by
    have := congrArg (fun w : ℂ => 2 * w) h
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  have h3 := congrArg (fun w : ℂ => w * ((Real.pi : ℂ))⁻¹) h2
  simpa [mul_assoc, mul_comm, mul_left_comm, inv_mul_cancel₀ pi_ne_zero_c] using h3

/-- The `cos` factor in the functional equation vanishes. -/
private lemma cos_factor_eq_zero_of_prod_zero {A G C Z : ℂ}
    (hprod : ((2 : ℂ) * A * G) * C * Z = 0)
    (hA : A ≠ 0) (hG : G ≠ 0) (hZ : Z ≠ 0) : C = 0 := by
  have h2A : (2 : ℂ) * A ≠ 0 := mul_ne_zero two_ne_zero hA
  have h2AG : ((2 : ℂ) * A) * G ≠ 0 := mul_ne_zero h2A hG
  have hX : (((2 : ℂ) * A) * G) * Z ≠ 0 := mul_ne_zero h2AG hZ
  rcases mul_eq_zero.mp hprod with h | hZ'
  · rcases mul_eq_zero.mp h with h | hC
    · rcases mul_eq_zero.mp h with h | hG'
      · exfalso
        rcases mul_eq_zero.mp h with h | hA'
        · exact absurd h (by norm_num)
        · exact hA hA'
      · exfalso; exact hG hG'
    · exact hC
  · exfalso; exact hZ hZ'

/-- If `Re s ≤ 0` and `s` is not a trivial zero of `ζ`, then `ζ s ≠ 0`.

Proof: for `s = -n` with `n` odd, the functional equation expresses `ζ(-n)` as a product whose
factors are all non-zero; for `s` not of the form `-n`, the functional equation with argument
`1 - s` shows that `cos (π(1-s)/2) = 0`, hence `s = -2k` with `k ≥ 0`, i.e. `s = 0` or a trivial
zero — both excluded. -/
theorem riemannZeta_ne_zero_of_re_nonpos_of_not_trivial {s : ℂ} (hs : s.re ≤ 0)
    (hnt : ¬ ∃ n : ℕ, s = -2 * (n + 1)) : riemannZeta s ≠ 0 := by
  intro hz
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [riemannZeta_zero] at hz
    norm_num at hz
  by_cases hN : ∃ n : ℕ, s = -n
  · -- `s = -n`, `n > 0`
    obtain ⟨n, rfl⟩ := hN
    have hnpos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        exfalso
        exact hs0 (by norm_num)
      · exact hn
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · -- `n` even, `s = -2m, m ≥ 1` is trivial
      have hmpos : 0 < m := by omega
      apply hnt
      refine ⟨m - 1, ?_⟩
      have hcast : ((n : ℂ)) = (2 * (m : ℂ)) := by
        rw [hm]; push_cast; ring
      rw [hcast]
      have hm1 : (m : ℂ) = ((m - 1 : ℕ) : ℂ) + 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; ring
      rw [hm1]; ring
    · -- `n` odd: functional equation at `n + 1`
      have hodd : Odd n := ⟨m, by omega⟩
      have hne : ∀ l : ℕ, ((n : ℂ) + 1) ≠ -l := by
        intro l hl
        have hre : (n : ℝ) + 1 = -(l : ℝ) := by
          simpa using congrArg Complex.re hl
        have hl0 : (0:ℝ) ≤ (l : ℝ) := by positivity
        have hn0 : (0:ℝ) ≤ (n : ℝ) := by positivity
        linarith
      have hne1 : ((n : ℂ) + 1) ≠ 1 := by
        intro h
        have hn0 : n = 0 := by
          have h1 : (n : ℝ) + 1 = 1 := by
            simpa using congrArg Complex.re h
          have : (n : ℝ) = 0 := by linarith
          exact_mod_cast this
        omega
      have hfac := riemannZeta_one_sub (s := ((n : ℂ) + 1)) hne hne1
      have hz' : riemannZeta (1 - ((n : ℂ) + 1)) = 0 := by
        have hsub : 1 - ((n : ℂ) + 1) = -(n : ℂ) := by ring
        rw [hsub]; simpa using hz
      rw [hz'] at hfac
      have hA : ((2 * (Real.pi : ℂ)) ^ (-((n : ℂ) + 1))) ≠ 0 := by
        refine Complex.cpow_ne_zero_iff.mpr (Or.inl ?_)
        exact two_pi_ne_zero
      have hG : Complex.Gamma ((n : ℂ) + 1) ≠ 0 := by
        refine Complex.Gamma_ne_zero_of_re_pos ?_
        have : (((n : ℂ) + 1)).re = (n : ℝ) + 1 := by simp
        rw [this]
        positivity
      have hζ : riemannZeta ((n : ℂ) + 1) ≠ 0 := by
        refine riemannZeta_ne_zero_of_one_lt_re ?_
        have : (((n : ℂ) + 1)).re = (n : ℝ) + 1 := by simp
        rw [this]
        have : (0:ℝ) < (n : ℝ) := by exact_mod_cast hnpos
        linarith
      have hprod : ((2 : ℂ) * ((2 * (Real.pi : ℂ)) ^ (-((n : ℂ) + 1)))
            * Complex.Gamma ((n : ℂ) + 1)) * Complex.cos (Real.pi * ((n : ℂ) + 1) / 2)
            * riemannZeta ((n : ℂ) + 1) = 0 := by
        exact hfac.symm
      have hcos0 : Complex.cos (Real.pi * ((n : ℂ) + 1) / 2) = 0 :=
        cos_factor_eq_zero_of_prod_zero hprod hA hG hζ
      rcases Complex.cos_eq_zero_iff.mp hcos0 with ⟨k, hk⟩
      have harg : ((n : ℂ) + 1) = ((2 * k + 1 : ℤ) : ℂ) :=
        eq_int_of_pi_mul_div_two (by simpa [mul_comm, mul_left_comm, mul_assoc] using hk)
      have hkey : (n : ℤ) + 1 = 2 * k + 1 := by
        have hℝ : (n : ℝ) + 1 = 2 * (k : ℝ) + 1 := by
          have := congrArg Complex.re harg
          push_cast at this
          simpa using this
        have : ((n : ℤ) + 1 : ℝ) = (2 * k + 1 : ℝ) := by push_cast; exact hℝ
        exact_mod_cast this
      rcases hodd with ⟨m', hm'⟩
      have hncast : (n : ℤ) = 2 * (m' : ℤ) + 1 := by
        rw [hm']; push_cast; ring
      omega
  · -- `s` is not of the form `-n`: functional equation with argument `1 - s`
    have hne : ∀ l : ℕ, (1 - s) ≠ -l := by
      intro l hl
      have hre : s.re = 1 + (l : ℝ) := by
        have := congrArg Complex.re hl
        have h1 : (((1 : ℂ) - s)).re = 1 - s.re := by simp
        have h2 : ((-(l : ℂ))).re = -(l : ℝ) := by simp
        rw [h1, h2] at this
        linarith
      linarith [show (0:ℝ) ≤ (l:ℝ) by positivity]
    have hne1 : (1 : ℂ) - s ≠ 1 := by
      intro h
      apply hs0
      linear_combination -h
    have hfac := riemannZeta_one_sub (s := (1 - s)) hne hne1
    have hz' : riemannZeta (1 - (1 - s)) = 0 := by
      rw [show 1 - (1 - s) = s from by ring]; exact hz
    rw [hz'] at hfac
    have hA : ((2 * (Real.pi : ℂ)) ^ (-(1 - s))) ≠ 0 := by
      refine Complex.cpow_ne_zero_iff.mpr (Or.inl ?_)
      exact two_pi_ne_zero
    have hG : Complex.Gamma (1 - s) ≠ 0 := by
      refine Complex.Gamma_ne_zero_of_re_pos ?_
      have : (1 - s).re = 1 - s.re := by simp
      rw [this]; linarith
    have hζ : riemannZeta (1 - s) ≠ 0 := by
      refine riemannZeta_ne_zero_of_one_le_re ?_
      have : (1 - s).re = 1 - s.re := by simp
      rw [this]; linarith
    have hprod : ((2 : ℂ) * ((2 * (Real.pi : ℂ)) ^ (-(1 - s))) * Complex.Gamma (1 - s))
          * Complex.cos (Real.pi * (1 - s) / 2) * riemannZeta (1 - s) = 0 := by
      exact hfac.symm
    have hcos0 : Complex.cos (Real.pi * (1 - s) / 2) = 0 :=
      cos_factor_eq_zero_of_prod_zero hprod hA hG hζ
    rcases Complex.cos_eq_zero_iff.mp hcos0 with ⟨k, hk⟩
    have harg : (1 : ℂ) - s = ((2 * k + 1 : ℤ) : ℂ) :=
      eq_int_of_pi_mul_div_two (by simpa [mul_comm, mul_left_comm, mul_assoc] using hk)
    have harg' : (1 : ℂ) - s = 2 * (k : ℂ) + 1 := by
      simpa using harg
    have hs_eq : s = -(2 * (k : ℂ)) := by linear_combination -harg'
    have hre : s.re = -(2 * (k : ℝ)) := by
      rw [hs_eq]; simp
    have hk_nonneg : 0 ≤ k := by
      have h2 : (0:ℝ) ≤ (k : ℝ) := by
        linarith [hs, hre]
      exact_mod_cast h2
    rcases eq_or_lt_of_le hk_nonneg with hk0 | hkpos
    · -- `k = 0` gives `s = 0`
      apply hs0
      rw [hs_eq, hk0.symm]
      push_cast
      ring
    · -- `k > 0`: `s = -2(m+1)` is a trivial zero
      obtain ⟨m, hm⟩ : ∃ m : ℕ, k = m + 1 := by
        obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show (0:ℤ) ≤ k - 1 by omega)
        exact ⟨m, by omega⟩
      apply hnt
      refine ⟨m, ?_⟩
      rw [hs_eq, hm]
      push_cast
      ring

/-- **Classification of the zeros of the Riemann zeta function**: every zero is either a trivial
zero (`-2, -4, -6, ...`) or lies in the open critical strip `0 < Re s < 1`. -/
theorem riemannZeta_eq_zero_trivial_or_strip {s : ℂ} (hs : riemannZeta s = 0) :
    (∃ n : ℕ, s = -2 * (n + 1)) ∨ (0 < s.re ∧ s.re < 1) := by
  by_cases htr : ∃ n : ℕ, s = -2 * (n + 1)
  · exact Or.inl htr
  · right
    constructor
    · by_contra h0
      push_neg at h0
      exact (riemannZeta_ne_zero_of_re_nonpos_of_not_trivial h0 htr) hs
    · by_contra h1
      push_neg at h1
      exact (riemannZeta_ne_zero_of_one_le_re h1) hs

/-- Any zero of `ζ` which is **not** trivial lies in the open critical strip. -/
theorem riemannZeta_nontrivial_zero_in_strip {s : ℂ} (hs : riemannZeta s = 0)
    (hnt : ¬ ∃ n : ℕ, s = -2 * (n + 1)) : 0 < s.re ∧ s.re < 1 := by
  rcases riemannZeta_eq_zero_trivial_or_strip hs with h | h
  · exact absurd h hnt
  · exact h

/-- Finset version: a finite set of zeros of `ζ` containing no trivial zeros lies in the strip. -/
theorem finset_riemannZeta_zeros_in_strip (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, riemannZeta ρ = 0)
    (hnt : ∀ ρ ∈ S, ¬ ∃ n : ℕ, ρ = -2 * (n + 1)) :
    ∀ ρ ∈ S, 0 < ρ.re ∧ ρ.re < 1 := by
  intro ρ hρ
  exact riemannZeta_nontrivial_zero_in_strip (hS ρ hρ) (hnt ρ hρ)

/-! ## A concrete finite truncation of the nontrivial zeros of `ζ`

The paper uses the nontrivial zeros with `|Im ρ| ≤ T(N)` (`T(N) = N^{1+ε}`).  We provide the
concrete finite set of zeros of `ζ` in the box `-1 ≤ Re ≤ 2`, `-T ≤ Im ≤ T` (the box excludes all
trivial zeros, which have `Re = -2,-4,... ≤ -2`). -/

/-- The truncated box `-1 ≤ Re s ≤ 2`, `-T ≤ Im s ≤ T` is compact. -/
private lemma isCompact_zetaBox (T : ℝ) :
    IsCompact {s : ℂ | s.re ∈ Set.Icc (-1 : ℝ) 2 ∧ s.im ∈ Set.Icc (-T) T} := by
  have h := (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 2)).reProdIm
    (isCompact_Icc : IsCompact (Set.Icc (-T) T))
  convert h using 1
  ext s
  simp [Complex.reProdIm]

/-- The actual finite set of zeros of `ζ` in the truncated critical box. -/
noncomputable def zetaZerosUpTo (T : ℝ) : Finset ℂ :=
  ((isCompact_zetaBox T).inter_riemannZetaZeros_finite).toFinset

/-- Membership in `zetaZerosUpTo`. -/
theorem mem_zetaZerosUpTo {T : ℝ} {ρ : ℂ} :
    ρ ∈ zetaZerosUpTo T ↔
      riemannZeta ρ = 0 ∧ ρ.re ∈ Set.Icc (-1 : ℝ) 2 ∧ ρ.im ∈ Set.Icc (-T) T := by
  unfold zetaZerosUpTo
  rw [Set.Finite.mem_toFinset]
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, riemannZetaZeros,
    Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, hζ⟩
    exact ⟨hζ, h1, h2⟩
  · rintro ⟨hζ, h1, h2⟩
    exact ⟨⟨h1, h2⟩, hζ⟩

/-- Every element of the truncated zero set lies in the open critical strip. -/
theorem zetaZerosUpTo_subset_strip (T : ℝ) :
    ∀ ρ ∈ zetaZerosUpTo T, 0 < ρ.re ∧ ρ.re < 1 := by
  refine finset_riemannZeta_zeros_in_strip (zetaZerosUpTo T) ?_ ?_
  · intro ρ hρ
    exact (mem_zetaZerosUpTo.mp hρ).1
  · intro ρ hρ htriv
    obtain ⟨-, hre1, -⟩ := mem_zetaZerosUpTo.mp hρ
    obtain ⟨n, rfl⟩ := htriv
    have hre : ((-2 * ((n : ℂ) + 1))).re = -2 * ((n : ℝ) + 1) := by simp
    simp only [Set.mem_Icc] at hre1
    rw [hre] at hre1
    have : (0:ℝ) ≤ (n : ℝ) := by positivity
    linarith [hre1.1]

/-! ### §2zBU — Vinogradov–Korobov zero-free region for `ζ` (external input, user-approved)

Paper §18.5 / §19.3 truncate the zeros at height `T(N) = N^{1+ε}` and need a zero-free region
`δ(T) ≫ L^{-3/4}` (`L = log N`) for the saving `N^{1-δ(T)}`. The repository's `zetaZerosUpTo T`
is already parametrised by the height, so this section only supplies the uniform gap. -/

/-- The Vinogradov–Korobov function `f(T) = (log T)^{2/3} (log log T)^{1/3}`. -/
noncomputable def vkF (T : ℝ) : ℝ :=
  (Real.log T) ^ (2 / 3 : ℝ) * (Real.log (Real.log T)) ^ (1 / 3 : ℝ)

/-- Vinogradov–Korobov zero-free region for `ζ` (paper Theorem 3.1; Titchmarsh Thm 6.19).
Named `Prop` (not an axiom): to be proved from scratch in Phase 2 (`Goldbach/ZetaVK.lean`). -/
def ZetaZeroVKRegion : Prop :=
    ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 3 ≤ |ρ.im| →
      ρ.re ≤ 1 - c / vkF |ρ.im|

private lemma one_lt_log_of_three_le {y : ℝ} (hy : 3 ≤ y) : 1 < Real.log y := by
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hy
  linarith [Real.log_three_gt_d9]

/-- `f` is monotone on `[3, ∞)`. -/
lemma vkF_mono {y T : ℝ} (hy : 3 ≤ y) (hyT : y ≤ T) : vkF y ≤ vkF T := by
  have hy1 := one_lt_log_of_three_le hy
  have hlogle : Real.log y ≤ Real.log T := Real.log_le_log (by linarith) hyT
  have h1 : (Real.log y) ^ (2 / 3 : ℝ) ≤ (Real.log T) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow (by linarith) hlogle (by norm_num)
  have hll0 : 0 ≤ Real.log (Real.log y) := Real.log_nonneg hy1.le
  have hll : Real.log (Real.log y) ≤ Real.log (Real.log T) :=
    Real.log_le_log (by linarith) hlogle
  have h2 : (Real.log (Real.log y)) ^ (1 / 3 : ℝ) ≤ (Real.log (Real.log T)) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow hll0 hll (by norm_num)
  unfold vkF
  exact mul_le_mul h1 h2 (Real.rpow_nonneg hll0 _) (Real.rpow_nonneg (by linarith) _)

/-- `f(T) > 0` for `T ≥ 3`. -/
lemma vkF_pos {T : ℝ} (hT : 3 ≤ T) : 0 < vkF T := by
  unfold vkF
  have h1 := one_lt_log_of_three_le hT
  have h2 : 0 < Real.log (Real.log T) := Real.log_pos h1
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos h2 _)

/-- The finitely many zeros in the low box `|Im| ≤ 3` have a uniform gap from `Re = 1`. -/
private lemma exists_low_box_gap :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ ρ ∈ zetaZerosUpTo 3, ρ.re ≤ 1 - δ₀ := by
  classical
  by_cases hne : (zetaZerosUpTo 3).Nonempty
  · obtain ⟨ρ₀, hρ₀, hmax⟩ := (zetaZerosUpTo 3).exists_max_image (fun ρ => ρ.re) hne
    have hlt : ρ₀.re < 1 := (zetaZerosUpTo_subset_strip 3 ρ₀ hρ₀).2
    exact ⟨(1 - ρ₀.re) / 2, by linarith, fun ρ hρ => by linarith [hmax ρ hρ]⟩
  · exact ⟨1, one_pos, fun ρ hρ => absurd ⟨ρ, hρ⟩ hne⟩

/-- **Uniform zero-free gap on the truncated zero sets.** For every height `T ≥ 3`, every zero
`ρ` in `zetaZerosUpTo T` satisfies `Re ρ ≤ 1 − min(δ₀, c / f(T))`, with `c, δ₀` independent of `T`. -/
theorem zetaZerosUpTo_VK_uniform (hVK_ax : ZetaZeroVKRegion) :
    ∃ c δ₀ : ℝ, 0 < c ∧ 0 < δ₀ ∧ ∀ T : ℝ, 3 ≤ T → ∀ ρ ∈ zetaZerosUpTo T,
      ρ.re ≤ 1 - min δ₀ (c / vkF T) := by
  obtain ⟨c, hc, hVK⟩ := hVK_ax
  obtain ⟨δ₀, hδ₀, hlow⟩ := exists_low_box_gap
  refine ⟨c, δ₀, hc, hδ₀, fun T hT ρ hρ => ?_⟩
  obtain ⟨hζ, hre, him⟩ := mem_zetaZerosUpTo.mp hρ
  have hstrip := zetaZerosUpTo_subset_strip T ρ hρ
  have hImT : |ρ.im| ≤ T := abs_le.mpr him
  have hmin1 : min δ₀ (c / vkF T) ≤ δ₀ := min_le_left _ _
  by_cases h3 : 3 ≤ |ρ.im|
  · have hV := hVK ρ hζ hstrip.1 hstrip.2 h3
    have hmono : vkF |ρ.im| ≤ vkF T := vkF_mono h3 hImT
    have hpos : 0 < vkF |ρ.im| := vkF_pos h3
    have hcle : c / vkF T ≤ c / vkF |ρ.im| := div_le_div_of_nonneg_left hc.le hpos hmono
    have hmin2 : min δ₀ (c / vkF T) ≤ c / vkF T := min_le_right _ _
    linarith
  · have hlt3 : |ρ.im| < 3 := not_le.mp h3
    have hab := abs_lt.mp hlt3
    have hmem : ρ ∈ zetaZerosUpTo 3 :=
      mem_zetaZerosUpTo.mpr ⟨hζ, hre, ⟨hab.1.le, hab.2.le⟩⟩
    have hl := hlow ρ hmem
    linarith


open Filter Topology

/-! ### §2zBU(b) — exponent comparison at the paper's truncation `T(N)`

For `log T(N) ≤ 2 log N` the zero-free gap `min(δ₀, c / f(T(N)))` gives the saving
`exp(L^{1/4}) · L^K · N^{-δ_N} → 0` (paper Thm 19.3 exponent comparison; `L = log N`,
`P = exp(L^{1/4})`).  Pure real analysis; no new input beyond `zetaZerosUpTo_VK_uniform`. -/

/-- `f(T) ≤ 4 L^{2/3} (log L)^{1/3}` when `log T ≤ 2L` and `L ≥ 2`. -/
lemma vkF_le_four {T L : ℝ} (hT3 : 3 ≤ T) (hTlog : Real.log T ≤ 2 * L) (hL2 : 2 ≤ L) :
    vkF T ≤ 4 * L ^ (2/3 : ℝ) * (Real.log L) ^ (1/3 : ℝ) := by
  have hy1 : 1 < Real.log T := one_lt_log_of_three_le hT3
  have hLpos : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hL0 : 0 ≤ L ^ (2/3 : ℝ) := Real.rpow_nonneg hLpos.le _
  have h1 : (Real.log T) ^ (2/3 : ℝ) ≤ 2 * L ^ (2/3 : ℝ) := by
    calc (Real.log T) ^ (2/3 : ℝ) ≤ (2 * L) ^ (2/3 : ℝ) :=
          Real.rpow_le_rpow (by linarith) hTlog (by norm_num)
      _ = (2 : ℝ) ^ (2/3 : ℝ) * L ^ (2/3 : ℝ) := Real.mul_rpow (by norm_num) hLpos.le
      _ ≤ 2 * L ^ (2/3 : ℝ) := by
          have h2 : (2 : ℝ) ^ (2/3 : ℝ) ≤ 2 := by
            calc (2 : ℝ) ^ (2/3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          exact mul_le_mul_of_nonneg_right h2 hL0
  have hz0 : 0 ≤ Real.log (Real.log T) := Real.log_nonneg hy1.le
  have hz1 : Real.log (Real.log T) ≤ 2 * Real.log L := by
    have h := Real.log_le_log (by linarith : 0 < Real.log T) hTlog
    rw [Real.log_mul (by norm_num) (by linarith)] at h
    have hl2 : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num) hL2
    linarith
  have h2 : (Real.log (Real.log T)) ^ (1/3 : ℝ) ≤ 2 * (Real.log L) ^ (1/3 : ℝ) := by
    calc (Real.log (Real.log T)) ^ (1/3 : ℝ) ≤ (2 * Real.log L) ^ (1/3 : ℝ) :=
          Real.rpow_le_rpow hz0 hz1 (by norm_num)
      _ = (2 : ℝ) ^ (1/3 : ℝ) * (Real.log L) ^ (1/3 : ℝ) := Real.mul_rpow (by norm_num) hlogL
      _ ≤ 2 * (Real.log L) ^ (1/3 : ℝ) := by
          have h3 : (2 : ℝ) ^ (1/3 : ℝ) ≤ 2 := by
            calc (2 : ℝ) ^ (1/3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hlogL _)
  unfold vkF
  have hA : 0 ≤ (Real.log T) ^ (2/3 : ℝ) := Real.rpow_nonneg (by linarith) _
  calc (Real.log T) ^ (2/3 : ℝ) * (Real.log (Real.log T)) ^ (1/3 : ℝ)
      ≤ (2 * L ^ (2/3 : ℝ)) * (2 * (Real.log L) ^ (1/3 : ℝ)) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hz0 _) (by positivity)
    _ = 4 * L ^ (2/3 : ℝ) * (Real.log L) ^ (1/3 : ℝ) := by ring

/-- `(log L)^{1/3} ≤ C L^{1/24}` with `C = 8^{1/3}`, for `L ≥ 1`. -/
lemma log_cube_root_le {L : ℝ} (hL1 : 1 ≤ L) :
    (Real.log L) ^ (1/3 : ℝ) ≤ (8 : ℝ) ^ (1/3 : ℝ) * L ^ (1/24 : ℝ) := by
  have hLpos : 0 < L := by linarith
  have hlog8 : Real.log L ≤ 8 * L ^ (1/8 : ℝ) := by
    have h := Real.log_le_rpow_div hLpos.le (by norm_num : (0 : ℝ) < 1/8)
    have he : L ^ (1/8 : ℝ) / (1/8) = 8 * L ^ (1/8 : ℝ) := by ring
    linarith
  calc (Real.log L) ^ (1/3 : ℝ) ≤ (8 * L ^ (1/8 : ℝ)) ^ (1/3 : ℝ) :=
        Real.rpow_le_rpow (Real.log_nonneg hL1) hlog8 (by norm_num)
    _ = (8 : ℝ) ^ (1/3 : ℝ) * (L ^ (1/8 : ℝ)) ^ (1/3 : ℝ) :=
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg hLpos.le _)
    _ = (8 : ℝ) ^ (1/3 : ℝ) * L ^ (1/24 : ℝ) := by
        rw [← Real.rpow_mul hLpos.le]; norm_num

/-- Core analytic fact: `a L^{7/24} - L^{1/4} - K log L → ∞` for `a > 0`. -/
lemma zeta_saving_core_tendsto {a K : ℝ} (ha : 0 < a) :
    Tendsto (fun L : ℝ => a * L ^ (7/24 : ℝ) - L ^ (1/4 : ℝ) - K * Real.log L) atTop atTop := by
  have h1 : Tendsto (fun L : ℝ => a * L ^ (1/24 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/24)).const_mul_atTop ha
  have hB : Tendsto (fun L : ℝ => a * L ^ (1/24 : ℝ) - (1 + 8 * |K|)) atTop atTop := by
    have h2 := Filter.tendsto_atTop_add_const_right atTop (-(1 + 8 * |K|)) h1
    refine Tendsto.congr (fun L => ?_) h2
    simp only [sub_eq_add_neg]
  have hP : Tendsto (fun L : ℝ => L ^ (1/4 : ℝ) * (a * L ^ (1/24 : ℝ) - (1 + 8 * |K|))) atTop atTop :=
    Filter.Tendsto.atTop_mul_atTop₀ (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)) hB
  refine Filter.tendsto_atTop_mono' atTop ?_ hP
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL1
  have hLpos : 0 < L := by linarith
  have hsplit : L ^ (7/24 : ℝ) = L ^ (1/4 : ℝ) * L ^ (1/24 : ℝ) := by
    rw [← Real.rpow_add hLpos]; norm_num
  have hlog : Real.log L ≤ 8 * L ^ (1/8 : ℝ) := by
    have h := Real.log_le_rpow_div hLpos.le (by norm_num : (0 : ℝ) < 1/8)
    have he : L ^ (1/8 : ℝ) / (1/8) = 8 * L ^ (1/8 : ℝ) := by ring
    linarith
  have hL18 : L ^ (1/8 : ℝ) ≤ L ^ (1/4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hKlog : K * Real.log L ≤ |K| * (8 * L ^ (1/4 : ℝ)) := by
    have e1 : K * Real.log L ≤ |K| * Real.log L :=
      mul_le_mul_of_nonneg_right (le_abs_self K) (Real.log_nonneg hL1)
    have e2 : |K| * Real.log L ≤ |K| * (8 * L ^ (1/8 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog (abs_nonneg K)
    have e3 : |K| * (8 * L ^ (1/8 : ℝ)) ≤ |K| * (8 * L ^ (1/4 : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg K)
    linarith
  have hid : L ^ (1/4 : ℝ) * (a * L ^ (1/24 : ℝ) - (1 + 8 * |K|))
      = a * L ^ (7/24 : ℝ) - (1 + 8 * |K|) * L ^ (1/4 : ℝ) := by
    rw [hsplit]; ring
  show L ^ (1/4 : ℝ) * (a * L ^ (1/24 : ℝ) - (1 + 8 * |K|))
      ≤ a * L ^ (7/24 : ℝ) - L ^ (1/4 : ℝ) - K * Real.log L
  rw [hid]
  nlinarith [hKlog]


/-- Exponent comparison for the zero-residue layer at the paper's truncation `T(N)`:
`exp(L^{1/4}) · L^K · N^{-δ_N} → 0`, where `δ_N = min(δ₀, c / f(T(N)))` and `log T(N) ≤ 2 log N`. -/
theorem zeta_zero_exp_saving_tendsto (c δ₀ : ℝ) (hc : 0 < c) (hδ₀ : 0 < δ₀) (T : ℕ → ℝ)
    (hT : ∀ᶠ N : ℕ in atTop, 3 ≤ T N ∧ Real.log (T N) ≤ 2 * Real.log (N : ℝ)) (K : ℝ) :
    Tendsto (fun N : ℕ => Real.exp ((Real.log (N : ℝ)) ^ (1/4 : ℝ)) * (Real.log (N : ℝ)) ^ K *
        Real.exp (-(min δ₀ (c / vkF (T N))) * Real.log (N : ℝ))) atTop (𝓝 0) := by
  have hm : 0 < min δ₀ (c / 4) := lt_min hδ₀ (by linarith)
  have hm_le : min δ₀ (c / 4) ≤ δ₀ := min_le_left _ _
  have hm_le' : min δ₀ (c / 4) ≤ c / 4 := min_le_right _ _
  have hC : (0 : ℝ) < (8 : ℝ) ^ (1/3 : ℝ) := by positivity
  set a : ℝ := min δ₀ (c / 4) / (8 : ℝ) ^ (1/3 : ℝ) with ha_def
  have ha : 0 < a := div_pos hm hC
  have hLN : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hG : Tendsto (fun N : ℕ => a * (Real.log (N : ℝ)) ^ (7/24 : ℝ)
      - (Real.log (N : ℝ)) ^ (1/4 : ℝ) - K * Real.log (Real.log (N : ℝ))) atTop atTop :=
    (zeta_saving_core_tendsto (K := K) ha).comp hLN
  have hGexp : Tendsto (fun N : ℕ => Real.exp (-(a * (Real.log (N : ℝ)) ^ (7/24 : ℝ)
      - (Real.log (N : ℝ)) ^ (1/4 : ℝ) - K * Real.log (Real.log (N : ℝ))))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hG)
  refine squeeze_zero' (Eventually.of_forall fun N => ?_) ?_ hGexp
  · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (Real.rpow_nonneg (Real.log_natCast_nonneg N) _)) (Real.exp_pos _).le
  · filter_upwards [hLN.eventually_ge_atTop 3, hT] with N hL3 hTN
    obtain ⟨hT3, hTlog⟩ := hTN
    set L : ℝ := Real.log (N : ℝ) with hL_def
    have hlog1 : 1 < Real.log L := one_lt_log_of_three_le hL3
    have hLpos : 0 < L := by linarith
    have hvk : vkF (T N) ≤ 4 * L ^ (2/3 : ℝ) * (Real.log L) ^ (1/3 : ℝ) :=
      vkF_le_four hT3 hTlog (by linarith)
    have hvkpos : 0 < vkF (T N) := vkF_pos hT3
    set X : ℝ := L ^ (2/3 : ℝ) * (Real.log L) ^ (1/3 : ℝ) with hX_def
    have hX1 : 1 ≤ X :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith) (by norm_num))
        (Real.one_le_rpow hlog1.le (by norm_num))
    have hXpos : 0 < X := by linarith
    have hvk' : vkF (T N) ≤ 4 * X := by rw [hX_def, ← mul_assoc]; exact hvk
    have hδge : min δ₀ (c / 4) / X ≤ min δ₀ (c / vkF (T N)) := by
      refine le_min ?_ ?_
      · exact (div_le_self hm.le hX1).trans hm_le
      · calc min δ₀ (c / 4) / X ≤ (c / 4) / X := div_le_div_of_nonneg_right hm_le' hXpos.le
          _ = c / (4 * X) := by rw [div_div]
          _ ≤ c / vkF (T N) := div_le_div_of_nonneg_left hc.le hvkpos hvk'
    have hlogpow := log_cube_root_le (show (1 : ℝ) ≤ L by linarith)
    have hsplit : L ^ (7/24 : ℝ) * L ^ (2/3 : ℝ) * L ^ (1/24 : ℝ) = L := by
      rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; norm_num
    have hXle : X ≤ L ^ (2/3 : ℝ) * ((8 : ℝ) ^ (1/3 : ℝ) * L ^ (1/24 : ℝ)) := by
      rw [hX_def]; exact mul_le_mul_of_nonneg_left hlogpow (Real.rpow_nonneg hLpos.le _)
    have hkey : a * L ^ (7/24 : ℝ) ≤ min δ₀ (c / 4) / X * L := by
      have hfac : a * L ^ (7/24 : ℝ) * (L ^ (2/3 : ℝ) * ((8 : ℝ) ^ (1/3 : ℝ) * L ^ (1/24 : ℝ)))
          = (a * (8 : ℝ) ^ (1/3 : ℝ)) * (L ^ (7/24 : ℝ) * L ^ (2/3 : ℝ) * L ^ (1/24 : ℝ)) := by
        ring
      have hac : a * (8 : ℝ) ^ (1/3 : ℝ) = min δ₀ (c / 4) := by
        rw [ha_def]; field_simp
      have hprod : a * L ^ (7/24 : ℝ) * X
          ≤ a * L ^ (7/24 : ℝ) * (L ^ (2/3 : ℝ) * ((8 : ℝ) ^ (1/3 : ℝ) * L ^ (1/24 : ℝ))) :=
        mul_le_mul_of_nonneg_left hXle (mul_nonneg ha.le (Real.rpow_nonneg hLpos.le _))
      rw [hfac, hsplit, hac] at hprod
      have hmain : a * L ^ (7/24 : ℝ) * X ≤ min δ₀ (c / 4) * L := hprod
      have hconv : min δ₀ (c / 4) / X * L = min δ₀ (c / 4) * L / X := by ring
      rw [hconv, le_div_iff₀ hXpos]
      exact hmain
    have hδL : a * L ^ (7/24 : ℝ) ≤ min δ₀ (c / vkF (T N)) * L :=
      le_trans hkey (mul_le_mul_of_nonneg_right hδge hLpos.le)
    have hexp : Real.exp (L ^ (1/4 : ℝ)) * L ^ K * Real.exp (-(min δ₀ (c / vkF (T N))) * L)
        = Real.exp (L ^ (1/4 : ℝ) + K * Real.log L + -(min δ₀ (c / vkF (T N)) * L)) := by
      rw [Real.rpow_def_of_pos hLpos K, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    apply Real.exp_le_exp.mpr
    linarith

/-! ### §2zBV — zero counting with multiplicity and the weighted sum `Σ m_ρ/|ρ| ≪ log²T`

Paper §3.2 / §19.3: standard zero counting (Riemann–von Mangoldt, with multiplicity) gives
`Σ_{|γ|≤T} m_ρ ≪ T log T`, hence the weighted sum `Σ_{|γ|≤T} m_ρ/|ρ| ≪ log² T`
(dyadic blocks).  Only the counting bound is an external input (user-approved, A2 step 1). -/

/-- Multiplicity `m_ρ` of a zero of `ζ`: the order of vanishing `analyticOrderAt`, as a natural
number (for a zero it is the finite multiplicity `≥ 1`; `ζ ≢ 0` makes it finite). -/
noncomputable def zetaMultNat (ρ : ℂ) : ℕ := (analyticOrderAt riemannZeta ρ).toNat

/-- Riemann–von Mangoldt zero count with multiplicity (Titchmarsh §9.3; paper §3.2 / Remark 19.2).
Named `Prop` (not an axiom): to be proved in Phase 1 via Jensen's formula and the functional equation. -/
def ZetaZeroCountRvM : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      ∑ ρ ∈ zetaZerosUpTo T, (zetaMultNat ρ : ℝ) ≤ C * T * Real.log T

lemma zetaZerosUpTo_mono {T T' : ℝ} (h : T ≤ T') : zetaZerosUpTo T ⊆ zetaZerosUpTo T' := by
  intro ρ hρ
  obtain ⟨hζ, hre, him⟩ := mem_zetaZerosUpTo.mp hρ
  exact mem_zetaZerosUpTo.mpr ⟨hζ, hre, ⟨by linarith [him.1], by linarith [him.2]⟩⟩

/-- The weighted zero sum `A(T) = Σ_{|γ|≤T} m_ρ/|ρ|`. -/
noncomputable def zetaWeightSum (T : ℝ) : ℝ :=
  ∑ ρ ∈ zetaZerosUpTo T, (zetaMultNat ρ : ℝ) / ‖ρ‖

lemma zetaWeightSum_nonneg (T : ℝ) : 0 ≤ zetaWeightSum T :=
  Finset.sum_nonneg (fun ρ _ => div_nonneg (Nat.cast_nonneg _) (norm_nonneg _))

lemma zetaWeightSum_mono {T T' : ℝ} (h : T ≤ T') : zetaWeightSum T ≤ zetaWeightSum T' :=
  Finset.sum_le_sum_of_subset_of_nonneg (zetaZerosUpTo_mono h)
    (fun ρ _ _ => div_nonneg (Nat.cast_nonneg _) (norm_nonneg _))

/-- One dyadic block: `A(2T) ≤ A(T) + 2 C log(2T)` for `T ≥ 1`. -/
lemma zetaWeightSum_double_le {T C : ℝ} (hT : 1 ≤ T)
    (hC : ∀ T' : ℝ, 2 ≤ T' → ∑ ρ ∈ zetaZerosUpTo T', (zetaMultNat ρ : ℝ) ≤ C * T' * Real.log T') :
    zetaWeightSum (2 * T) ≤ zetaWeightSum T + 2 * C * Real.log (2 * T) := by
  have hpos : 0 < T := by linarith
  have hsub : zetaZerosUpTo T ⊆ zetaZerosUpTo (2 * T) := zetaZerosUpTo_mono (by linarith)
  have hblock : ∑ ρ ∈ zetaZerosUpTo (2 * T) \ zetaZerosUpTo T, (zetaMultNat ρ : ℝ) / ‖ρ‖
      ≤ (1 / T) * ∑ ρ ∈ zetaZerosUpTo (2 * T), (zetaMultNat ρ : ℝ) := by
    calc ∑ ρ ∈ zetaZerosUpTo (2 * T) \ zetaZerosUpTo T, (zetaMultNat ρ : ℝ) / ‖ρ‖
        ≤ ∑ ρ ∈ zetaZerosUpTo (2 * T) \ zetaZerosUpTo T, (1 / T) * (zetaMultNat ρ : ℝ) := by
          apply Finset.sum_le_sum
          intro ρ hρ
          rw [Finset.mem_sdiff] at hρ
          obtain ⟨hρ2, hρ1⟩ := hρ
          have him_gt : T < |ρ.im| := by
            by_contra hcon
            push_neg at hcon
            apply hρ1
            obtain ⟨hζ, hre, _⟩ := mem_zetaZerosUpTo.mp hρ2
            exact mem_zetaZerosUpTo.mpr ⟨hζ, hre, abs_le.mp hcon⟩
          have hnorm : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
          calc (zetaMultNat ρ : ℝ) / ‖ρ‖ ≤ (zetaMultNat ρ : ℝ) / T :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos (by linarith)
            _ = (1 / T) * (zetaMultNat ρ : ℝ) := by ring
      _ ≤ ∑ ρ ∈ zetaZerosUpTo (2 * T), (1 / T) * (zetaMultNat ρ : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            (fun ρ _ _ => mul_nonneg (by positivity) (Nat.cast_nonneg _))
      _ = (1 / T) * ∑ ρ ∈ zetaZerosUpTo (2 * T), (zetaMultNat ρ : ℝ) := by
          rw [Finset.mul_sum]
  have hcount := hC (2 * T) (by linarith)
  have hbound : (1 / T) * ∑ ρ ∈ zetaZerosUpTo (2 * T), (zetaMultNat ρ : ℝ)
      ≤ 2 * C * Real.log (2 * T) := by
    have h1 : (1 / T) * ∑ ρ ∈ zetaZerosUpTo (2 * T), (zetaMultNat ρ : ℝ)
        ≤ (1 / T) * (C * (2 * T) * Real.log (2 * T)) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    have h2 : (1 / T) * (C * (2 * T) * Real.log (2 * T)) = 2 * C * Real.log (2 * T) := by
      field_simp
    linarith
  have hsplit : ∑ ρ ∈ zetaZerosUpTo (2 * T) \ zetaZerosUpTo T, (zetaMultNat ρ : ℝ) / ‖ρ‖
      + zetaWeightSum T = zetaWeightSum (2 * T) := Finset.sum_sdiff hsub
  unfold zetaWeightSum at *
  linarith

/-- Dyadic induction: `A(2^J) ≤ A(1) + C log 2 · J(J+1)`. -/
lemma zetaWeightSum_two_pow_le {C : ℝ}
    (hC : ∀ T' : ℝ, 2 ≤ T' → ∑ ρ ∈ zetaZerosUpTo T', (zetaMultNat ρ : ℝ) ≤ C * T' * Real.log T')
    (J : ℕ) :
    zetaWeightSum ((2 : ℝ) ^ J) ≤ zetaWeightSum 1 + C * Real.log 2 * ((J : ℝ) * ((J : ℝ) + 1)) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ J := one_le_pow₀ (by norm_num)
    have hstep := zetaWeightSum_double_le h1 hC
    have e : (2 : ℝ) ^ (J + 1) = 2 * (2 : ℝ) ^ J := by ring
    have hlog : Real.log (2 * (2 : ℝ) ^ J) = ((J : ℝ) + 1) * Real.log 2 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast
      ring
    rw [e]
    rw [hlog] at hstep
    have hid : C * Real.log 2 * (((J : ℝ) + 1) * ((J : ℝ) + 1 + 1))
        = C * Real.log 2 * ((J : ℝ) * ((J : ℝ) + 1)) + 2 * C * (((J : ℝ) + 1) * Real.log 2) := by
      ring
    push_cast
    linarith

/-- **Weighted zero sum `Σ_{|γ|≤T} m_ρ/|ρ| ≤ K (log T)²`** for `T ≥ 2`.  Derived from the
zero-counting axiom `zeta_zero_count_RvM` by dyadic blocks (paper §19.3 / Lemma 19.4a). -/
theorem zeta_zero_weight_sum_le (hRvM : ZetaZeroCountRvM) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 2 ≤ T → zetaWeightSum T ≤ K * (Real.log T) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := hRvM
  have hB0 : 0 ≤ zetaWeightSum 1 := zetaWeightSum_nonneg 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨zetaWeightSum 1 / (Real.log 2) ^ 2 + 6 * C / Real.log 2,
    by positivity, fun T hT2 => ?_⟩
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hlogT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT2
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hT1 (by norm_num : (1 : ℝ) < 2)
  -- bound on the dyadic index
  have hnlog : (n : ℝ) * Real.log 2 ≤ Real.log T := by
    have h := Real.log_le_log (by positivity) hn1
    rw [Real.log_pow] at h
    exact h
  set u : ℝ := Real.log T / Real.log 2 with hu_def
  have hn_u : (n : ℝ) ≤ u := by
    rw [hu_def, le_div_iff₀ hlog2]; exact hnlog
  have hu1 : 1 ≤ u := by
    rw [hu_def, le_div_iff₀ hlog2]; linarith
  have hprod : ((n : ℝ) + 1) * ((n : ℝ) + 1 + 1) ≤ 6 * u ^ 2 := by
    have h1 : (n : ℝ) + 1 ≤ 2 * u := by linarith
    have h2 : (n : ℝ) + 1 + 1 ≤ 3 * u := by linarith
    calc ((n : ℝ) + 1) * ((n : ℝ) + 1 + 1) ≤ (2 * u) * (3 * u) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 6 * u ^ 2 := by ring
  have hmono : zetaWeightSum T ≤ zetaWeightSum ((2 : ℝ) ^ (n + 1)) :=
    zetaWeightSum_mono (le_of_lt hn2)
  have hbig := zetaWeightSum_two_pow_le hC (n + 1)
  push_cast at hbig
  have hCpos : 0 ≤ C * Real.log 2 := by positivity
  have hstep1 : C * Real.log 2 * (((n : ℝ) + 1) * ((n : ℝ) + 1 + 1))
      ≤ C * Real.log 2 * (6 * u ^ 2) := mul_le_mul_of_nonneg_left hprod hCpos
  have hu2 : C * Real.log 2 * (6 * u ^ 2) = 6 * C / Real.log 2 * (Real.log T) ^ 2 := by
    rw [hu_def]; field_simp
  have hB : zetaWeightSum 1 ≤ zetaWeightSum 1 / (Real.log 2) ^ 2 * (Real.log T) ^ 2 := by
    have hL2 : (Real.log 2) ^ 2 ≤ (Real.log T) ^ 2 := by nlinarith
    have hBeq : zetaWeightSum 1 = zetaWeightSum 1 / (Real.log 2) ^ 2 * (Real.log 2) ^ 2 := by
      field_simp
    calc zetaWeightSum 1 = zetaWeightSum 1 / (Real.log 2) ^ 2 * (Real.log 2) ^ 2 := hBeq
      _ ≤ zetaWeightSum 1 / (Real.log 2) ^ 2 * (Real.log T) ^ 2 :=
          mul_le_mul_of_nonneg_left hL2 (div_nonneg hB0 (sq_nonneg _))
  have hfinal : zetaWeightSum T ≤ zetaWeightSum 1 / (Real.log 2) ^ 2 * (Real.log T) ^ 2
      + 6 * C / Real.log 2 * (Real.log T) ^ 2 := by
    linarith
  have hK : (zetaWeightSum 1 / (Real.log 2) ^ 2 + 6 * C / Real.log 2) * (Real.log T) ^ 2
      = zetaWeightSum 1 / (Real.log 2) ^ 2 * (Real.log T) ^ 2
        + 6 * C / Real.log 2 * (Real.log T) ^ 2 := by ring
  rw [hK]
  exact hfinal

/-- Extracted positive VK zero-free constants from `zetaZerosUpTo_VK_uniform`. -/
noncomputable def cVK (hVK_ax : ZetaZeroVKRegion) : ℝ :=
  Classical.choose (zetaZerosUpTo_VK_uniform hVK_ax)
noncomputable def delta0 (hVK_ax : ZetaZeroVKRegion) : ℝ :=
  min (1 / 2 : ℝ) (Classical.choose (Classical.choose_spec (zetaZerosUpTo_VK_uniform hVK_ax)))

lemma hcVK (hVK_ax : ZetaZeroVKRegion) : 0 < cVK hVK_ax :=
  (Classical.choose_spec (Classical.choose_spec (zetaZerosUpTo_VK_uniform hVK_ax))).1
lemma hdelta0 (hVK_ax : ZetaZeroVKRegion) : 0 < delta0 hVK_ax :=
  lt_min (by norm_num)
    (Classical.choose_spec (Classical.choose_spec (zetaZerosUpTo_VK_uniform hVK_ax))).2.1
lemma hdelta0_le_half (hVK_ax : ZetaZeroVKRegion) : delta0 hVK_ax ≤ 1 / 2 :=
  min_le_left _ _
lemma hVK_spec (hVK_ax : ZetaZeroVKRegion) (T : ℝ) (hT : 3 ≤ T) (ρ : ℂ)
    (hρ : ρ ∈ zetaZerosUpTo T) :
    ρ.re ≤ 1 - min (delta0 hVK_ax) (cVK hVK_ax / vkF T) := by
  have hspec := (Classical.choose_spec (Classical.choose_spec (zetaZerosUpTo_VK_uniform hVK_ax))).2.2 T hT ρ hρ
  change ρ.re ≤ 1 - min (Classical.choose (Classical.choose_spec (zetaZerosUpTo_VK_uniform hVK_ax)))
      (cVK hVK_ax / vkF T) at hspec
  have hle : delta0 hVK_ax ≤ Classical.choose (Classical.choose_spec (zetaZerosUpTo_VK_uniform hVK_ax)) :=
    min_le_right _ _
  have hmin : min (delta0 hVK_ax) (cVK hVK_ax / vkF T) ≤
      min (Classical.choose (Classical.choose_spec (zetaZerosUpTo_VK_uniform hVK_ax))) (cVK hVK_ax / vkF T) :=
    min_le_min_right _ hle
  linarith

/-- Half-width VK zero-free region bounds for `ζ` and `ζ'/ζ` (Titchmarsh Ch. III).
Named `Prop` (not an axiom): proved in `Goldbach/ZetaVKBounds.lean`. -/
def ZetaVKRegionBounds (hVK_ax : ZetaZeroVKRegion) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ,
    1 - (1 / 2 : ℝ) * min (delta0 hVK_ax) (cVK hVK_ax / vkF (|w.im| + 3)) ≤ w.re → w.re ≤ 4 → w ≠ 1 →
    ‖riemannZeta w‖ ≤ C * (Real.log (|w.im| + 2) + 1 / ‖w - 1‖) ∧
    ‖deriv riemannZeta w / riemannZeta w‖ ≤ C * (Real.log (|w.im| + 2) + 1 / ‖w - 1‖)

end Goldbach
