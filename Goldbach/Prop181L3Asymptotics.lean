import Goldbach.PerronProductDecomposition
import Goldbach.ZetaZerosNSmooth
import Goldbach.PerronContour
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

/-!
# Proposition 18.1 (`t`-asymptotics of `L3t`), `N`-dependent setup and Mellin bridge

This module sets up the `N`-dependent version of paper Proposition 18.1:
```
  L3t N t = L3momentPartial N J t + L3mean N t + L3zeroSumN N t + L3strictRemN N J t
```
for `t ∈ [1/N, 1]`, where:
* `L3momentPartial N J t = ∑_{j=0}^J (-t)^j / j! * L3(-j)` (from `PerronProductDecomposition`);
* `L3mean N t = (-M1U(P) * log(1/t) + c₀) / t` (from `PerronProductDecomposition`);
* `L3zeroSumN N t = ∑_{ρ ∈ zetaZerosN N} (-m_ρ * Γ(ρ)) * t^{-ρ}`;
* `L3strictRemN N J t` is the strict remainder `O(t^{-1+δ} (log(1/t) + 1)^{O(1)})`.

Proved here (no new axioms):
* `L3t_eq_decomp` and `L3strictRemN_eq_tail_sub_zeroSum`: algebraic decomposition linking to
  `L3tailPartial`;
* `norm_L3zeroSumN_le`: pointwise `t^{-1+δ}` bound on `L3zeroSumN N t` for `t ∈ (0, 1]` from a
  uniform real-part gap `ρ.re ≤ 1 - δ`;
* `intervalIntegrable_mellinWeight_L3zeroSumN`: `IntervalIntegrable` on `[1/N, 1]`;
* `segmentMellin_L3zeroSumN`: exact Mellin transform of `L3zeroSumN N` on `[1/N, 1]`,
  `∑_{ρ ∈ zetaZerosN N} ω_ρ * (1 - N^{ρ - s}) / (s - ρ)`, connecting Prop. 18.1 directly to the
  `s = ρ` pole terms of Lemma 18.4a.

Named analytic input (Prop, **not** an axiom):
* `prop181N_bound`: the strict remainder bound `O(t^{-1+δ(1/t)} (log(1/t) + 1)^{O(1)})` on
  `t ∈ [1/N, 1]`, which requires the explicit formula for `L3t` (contour shift of `Γ(w) L3(w) t^{-w}`).
-/

open scoped BigOperators
open Complex Filter MeasureTheory

noncomputable section

namespace Goldbach

open TypeIReduction

/-- Paper weight `ω_ρ = -m_ρ * Γ(ρ)` of Proposition 18.1. -/
def omegaRho (ρ : ℂ) : ℂ :=
  -((zetaZeroMult ρ : ℂ) * Complex.Gamma ρ)

/-- The `N`-dependent zero sum `∑_{ρ ∈ zetaZerosN N} ω_ρ * t^{-ρ}` of Proposition 18.1. -/
def L3zeroSumN (N : ℕ) (t : ℝ) : ℂ :=
  ∑ ρ ∈ zetaZerosN N, omegaRho ρ * ((t : ℝ) : ℂ) ^ (-ρ)

/-- The strict remainder of Proposition 18.1 in the `N`-dependent model. -/
def L3strictRemN (N J : ℕ) (t : ℝ) : ℂ :=
  L3t N t - (L3momentPartial N J t + L3mean N t + L3zeroSumN N t)

lemma L3strictRemN_eq_tail_sub_zeroSum (N J : ℕ) (t : ℝ) :
    L3strictRemN N J t = L3tailPartial N J t - L3zeroSumN N t := by
  unfold L3strictRemN L3tailPartial L3mainPartial
  ring

lemma L3t_eq_decomp (N J : ℕ) (t : ℝ) :
    L3t N t = L3momentPartial N J t + L3mean N t + L3zeroSumN N t + L3strictRemN N J t := by
  unfold L3strictRemN
  ring

lemma norm_cpow_neg_of_pos {t : ℝ} (ht : 0 < t) (ρ : ℂ) :
    ‖((t : ℝ) : ℂ) ^ (-ρ)‖ = t ^ (-ρ.re) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht (-ρ), Complex.neg_re]

/-- On `(0, 1]`, a uniform zero-free margin `ρ.re ≤ 1 - δ` gives `‖t^{-ρ}‖ ≤ t^{-1 + δ}`. -/
lemma norm_cpow_neg_le_of_re_le {t δ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    {ρ : ℂ} (hρ : ρ.re ≤ 1 - δ) :
    ‖((t : ℝ) : ℂ) ^ (-ρ)‖ ≤ t ^ (-1 + δ) := by
  rw [norm_cpow_neg_of_pos ht0 ρ]
  exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)

/-- Pointwise bound on `L3zeroSumN N t` on `(0, 1]` given a uniform real-part gap `ρ.re ≤ 1 - δ`. -/
lemma norm_L3zeroSumN_le (N : ℕ) {t δ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hgap : ∀ ρ ∈ zetaZerosN N, ρ.re ≤ 1 - δ) :
    ‖L3zeroSumN N t‖ ≤
      (∑ ρ ∈ zetaZerosN N, ‖omegaRho ρ‖) * t ^ (-1 + δ) := by
  unfold L3zeroSumN
  calc ‖∑ ρ ∈ zetaZerosN N, omegaRho ρ * ((t : ℝ) : ℂ) ^ (-ρ)‖
      ≤ ∑ ρ ∈ zetaZerosN N, ‖omegaRho ρ * ((t : ℝ) : ℂ) ^ (-ρ)‖ :=
        norm_sum_le _ _
    _ = ∑ ρ ∈ zetaZerosN N, ‖omegaRho ρ‖ * ‖((t : ℝ) : ℂ) ^ (-ρ)‖ := by
        refine Finset.sum_congr rfl ?_
        intro ρ _
        exact norm_mul _ _
    _ ≤ ∑ ρ ∈ zetaZerosN N, ‖omegaRho ρ‖ * t ^ (-1 + δ) := by
        refine Finset.sum_le_sum ?_
        intro ρ hρ
        exact mul_le_mul_of_nonneg_left (norm_cpow_neg_le_of_re_le ht0 ht1 (hgap ρ hρ))
          (norm_nonneg _)
    _ = (∑ ρ ∈ zetaZerosN N, ‖omegaRho ρ‖) * t ^ (-1 + δ) := by
        rw [← Finset.sum_mul]

/-- Each term `t ↦ t^{s-1} * (ω_ρ * t^{-ρ})` is interval-integrable on `[1/N, 1]`. -/
lemma intervalIntegrable_mellinWeight_zeroTerm (N : ℕ) (hN : 1 ≤ N) (s ρ : ℂ) :
    IntervalIntegrable
      (fun t : ℝ => mellinWeight s t * (omegaRho ρ * ((t : ℝ) : ℂ) ^ (-ρ)))
      volume (1 / (N : ℝ)) (1 : ℝ) := by
  have h1 : IntervalIntegrable
      (fun t : ℝ => omegaRho ρ * (mellinWeight s t * ((t : ℝ) : ℂ) ^ (-ρ)))
      volume (1 / (N : ℝ)) (1 : ℝ) :=
    (intervalIntegrable_mellinWeightCpow N hN s (-ρ)).const_mul (omegaRho ρ)
  refine h1.congr ?_
  intro t _
  ring

/-- `t ↦ t^{s-1} * L3zeroSumN N t` is interval-integrable on `[1/N, 1]`. -/
lemma intervalIntegrable_mellinWeight_L3zeroSumN (N : ℕ) (hN : 1 ≤ N) (s : ℂ) :
    IntervalIntegrable
      (fun t : ℝ => mellinWeight s t * L3zeroSumN N t)
      volume (1 / (N : ℝ)) (1 : ℝ) := by
  have hsum : IntervalIntegrable
      (∑ ρ ∈ zetaZerosN N, fun t : ℝ => mellinWeight s t * (omegaRho ρ * ((t : ℝ) : ℂ) ^ (-ρ)))
      volume (1 / (N : ℝ)) (1 : ℝ) :=
    IntervalIntegrable.sum (zetaZerosN N) (fun ρ _ =>
      intervalIntegrable_mellinWeight_zeroTerm N hN s ρ)
  refine hsum.congr ?_
  intro t _
  simp only [Finset.sum_apply, L3zeroSumN, Finset.mul_sum]

/-- Exact segment Mellin transform of a single zero term `t ↦ t^{-ρ}` on `[1/N, 1]`. -/
theorem segmentMellin_cpow_neg_complex (N : ℕ) (hN : 1 ≤ N) (ρ : ℂ) {s : ℂ} (hs : s ≠ ρ) :
    segmentMellin N (fun t : ℝ => ((t : ℝ) : ℂ) ^ (-ρ)) s
      = (1 - (N : ℂ) ^ (ρ - s)) / (s - ρ) := by
  have hne : s - ρ - 1 ≠ -1 := by
    intro h
    apply hs
    linear_combination h
  have hcongr : Set.EqOn
      (fun t : ℝ => mellinWeight s t * ((t : ℝ) : ℂ) ^ (-ρ))
      (fun t : ℝ => ((t : ℝ) : ℂ) ^ (s - ρ - 1))
      (Set.uIcc (1 / (N : ℝ)) 1) := by
    intro t ht
    have htpos : 0 < t := segmentMemPos hN ht
    dsimp only [mellinWeight]
    rw [← segmentCpowAdd t htpos (s - 1) (-ρ)]
    congr 1
    ring
  have hint : segmentMellin N (fun t : ℝ => ((t : ℝ) : ℂ) ^ (-ρ)) s
      = ∫ t in (1 / (N : ℝ))..(1 : ℝ), ((t : ℝ) : ℂ) ^ (s - ρ - 1) := by
    unfold segmentMellin
    exact intervalIntegral.integral_congr hcongr
  rw [hint, integral_cpow_segment N hN hne]
  have hexp : s - ρ - 1 + 1 = s - ρ := by ring
  rw [hexp]
  have hneg : -(s - ρ) = ρ - s := by ring
  rw [hneg]

/-- Exact segment Mellin transform of `L3zeroSumN N` on `[1/N, 1]`, connecting Proposition 18.1's
zero sum directly to the `s = ρ` pole terms `(1 - N^{ρ - s}) / (s - ρ)` of Lemma 18.4a. -/
theorem segmentMellin_L3zeroSumN (N : ℕ) (hN : 1 ≤ N) {s : ℂ}
    (hs : ∀ ρ ∈ zetaZerosN N, s ≠ ρ) :
    segmentMellin N (L3zeroSumN N) s
      = ∑ ρ ∈ zetaZerosN N, omegaRho ρ * ((1 - (N : ℂ) ^ (ρ - s)) / (s - ρ)) := by
  unfold segmentMellin
  have hcongr : Set.EqOn
      (fun t : ℝ => mellinWeight s t * L3zeroSumN N t)
      (fun t : ℝ => ∑ ρ ∈ zetaZerosN N, mellinWeight s t * (omegaRho ρ * ((t : ℝ) : ℂ) ^ (-ρ)))
      (Set.uIcc (1 / (N : ℝ)) 1) := by
    intro t _
    dsimp only [L3zeroSumN]
    rw [Finset.mul_sum]
  rw [intervalIntegral.integral_congr hcongr]
  rw [intervalIntegral.integral_finsetSum (fun ρ _ =>
    intervalIntegrable_mellinWeight_zeroTerm N hN s ρ)]
  refine Finset.sum_congr rfl ?_
  intro ρ hρ
  have hpull :
      ∫ t in (1 / (N : ℝ))..(1 : ℝ), mellinWeight s t * (omegaRho ρ * ((t : ℝ) : ℂ) ^ (-ρ))
        = omegaRho ρ * segmentMellin N (fun t : ℝ => ((t : ℝ) : ℂ) ^ (-ρ)) s := by
    unfold segmentMellin
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr ?_
    intro t _
    ring
  rw [hpull, segmentMellin_cpow_neg_complex N hN ρ (hs ρ hρ)]

/-- **Named analytic input (Proposition 18.1 strict remainder bound, `N`-dependent).**
Not proved: requires the explicit formula / contour shift for `L3t`. -/
def prop181N_bound (c : ℝ) (J : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, 1 / (N : ℝ) ≤ t → t ≤ 1 →
    ‖L3strictRemN N J t‖ ≤
      C * (Real.log (1 / t) + 1) ^ C * t ^ ((-1 : ℝ) + vkDelta c (1 / t))

/-! ## Dirichlet series decomposition for `L3(w)` (Proposition 18.1 proof setup) -/

/-- Finite Dirichlet polynomial `M_{≤U}(w) = ∑_{1 ≤ d ≤ ⌊U⌋} μ(d) d^{-w}`. -/
def M_le_U (N : ℕ) (w : ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 (Nat.floor (vaughanU N)), (moebius d : ℂ) * (d : ℂ) ^ (-w)

/-- Finite Dirichlet polynomial `L_{≤V}^{(Λ)}(w) = ∑_{1 ≤ e ≤ ⌊V⌋} Λ(e) e^{-w}`. -/
def L_le_V (N : ℕ) (w : ℂ) : ℂ :=
  ∑ e ∈ Finset.Icc 1 (Nat.floor (vaughanV N)), (vonMangoldt e : ℂ) * (e : ℂ) ^ (-w)

/-- Finite truncated Dirichlet polynomial of `Λ₃`: `∑_{1 ≤ n ≤ N} Λ₃(n) n^{-w}`. -/
def L3dirichletFinite (N : ℕ) (w : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, ((vaughanLambda3 N n : ℝ) : ℂ) * (n : ℂ) ^ (-w)

/-- Meromorphic continuation of `L₃(w) = M_{>U}(w) · L_{>V}^{(Λ)}(w) · ζ(w)` via
`M_{>U}(w) = 1/ζ(w) - M_{≤U}(w)` and `L_{>V}^{(Λ)}(w) = -ζ'(w)/ζ(w) - L_{≤V}^{(Λ)}(w)`. -/
def L3meromorphic (N : ℕ) (w : ℂ) : ℂ :=
  ((1 / riemannZeta w) - M_le_U N w) *
    (-(deriv riemannZeta w / riemannZeta w) - L_le_V N w) * riemannZeta w

/-- Exact cancellation of `1 / ζ(w)` and `ζ(w)` in `L3meromorphic`: for `ζ(w) ≠ 0`,
`L₃(w) = (1 - M_{≤U}(w) · ζ(w)) · (-ζ'(w)/ζ(w) - L_{≤V}^{(Λ)}(w))`,
which exposes the simple poles at `ζ`-zeros as coming solely from `-ζ'/ζ`. -/
theorem L3meromorphic_eq_cancel (N : ℕ) (w : ℂ) (hζ : riemannZeta w ≠ 0) :
    L3meromorphic N w =
      (1 - M_le_U N w * riemannZeta w) *
        (-(deriv riemannZeta w / riemannZeta w) - L_le_V N w) := by
  unfold L3meromorphic
  field_simp [hζ]

/-- Mellin identity for `L3t` expressed in terms of `L3dirichletFinite`. -/
theorem mellin_L3t_eq_dirichletFinite (N : ℕ) (s : ℂ) (hs : 1 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), ((t : ℝ) : ℂ) ^ (s - 1) * L3t N t
      = Complex.Gamma s * L3dirichletFinite N s :=
  mellin_L3t N s hs

/-- Elementary polynomial bound `|Λ₃(n)| ≤ n^2` for all `n : ℕ`. -/
lemma abs_vaughanLambda3_le_sq (N n : ℕ) :
    |vaughanLambda3 N n| ≤ ((n : ℝ)) ^ 2 := by
  have h1 := vaughanLambda3_bound N n
  have hdiv : (n.divisors.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by
      by_cases hn0 : n = 0
      · subst hn0; simp
      · calc n.divisors.card ≤ (Finset.Icc 1 n).card := by
              refine Finset.card_le_card ?_
              intro d hd
              rw [Finset.mem_Icc]
              have hd_mem := Nat.mem_divisors.mp hd
              exact ⟨Nat.pos_of_dvd_of_pos hd_mem.1 (Nat.pos_of_ne_zero hn0),
                     Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd_mem.1⟩
          _ = n := by simp : n.divisors.card ≤ n)
  have hlog : Real.log ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hle := Real.log_le_sub_one_of_pos hpos
    push_cast at hle ⊢
    linarith
  have hlog_nn : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    exact this
  calc |vaughanLambda3 N n|
      ≤ (n.divisors.card : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := h1
    _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul hdiv hlog hlog_nn (Nat.cast_nonneg n)
    _ = ((n : ℝ)) ^ 2 := (sq (n : ℝ)).symm

/-- The infinite Laplace series `L₃^∞(t) = ∑'_{n ≥ 1} Λ₃(n) e^{-nt}`. -/
def L3tInf (N : ℕ) (t : ℝ) : ℂ :=
  ∑' n : ℕ, ((vaughanLambda3 N n : ℝ) : ℂ) * Complex.exp (-(((n : ℝ) * t : ℝ) : ℂ))

/-- The truncation tail `∑'_{n > N} Λ₃(n) e^{-nt}` separating `L3tInf` from `L3t`. -/
def L3tTail (N : ℕ) (t : ℝ) : ℂ :=
  ∑' n : ℕ, if N < n then
    ((vaughanLambda3 N n : ℝ) : ℂ) * Complex.exp (-(((n : ℝ) * t : ℝ) : ℂ))
  else 0

/-- For every `t > 0`, the infinite series defining `L3tInf N t` is summable. -/
lemma summable_L3tInf (N : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ =>
      ((vaughanLambda3 N n : ℝ) : ℂ) * Complex.exp (-(((n : ℝ) * t : ℝ) : ℂ))) := by
  have hr_lt : Real.exp (-t / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_nn : 0 ≤ Real.exp (-t / 2) := le_of_lt (Real.exp_pos _)
  have hC : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ((n : ℝ)) ^ 2 * Real.exp (-(n : ℝ) * t) ≤
      C * (Real.exp (-t / 2)) ^ n := by
    refine ⟨(4 / t) ^ 2, by positivity, ?_⟩
    intro n
    have hsplit : Real.exp (-(n : ℝ) * t) = Real.exp (-(n : ℝ) * (t / 2)) * (Real.exp (-t / 2)) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    rw [hsplit]
    have hx : 0 ≤ (n : ℝ) * (t / 2) := by positivity
    have hexp : ((n : ℝ) * (t / 2)) ^ 2 ≤ 2 * Real.exp ((n : ℝ) * (t / 2)) := by
      have h := Real.sum_le_exp_of_nonneg hx 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      nlinarith
    have hinv : ((n : ℝ)) ^ 2 * Real.exp (-(n : ℝ) * (t / 2)) ≤ (4 / t) ^ 2 := by
      have hepos : 0 < Real.exp ((n : ℝ) * (t / 2)) := Real.exp_pos _
      rw [show -(n : ℝ) * (t / 2) = -((n : ℝ) * (t / 2)) by ring, Real.exp_neg,
          ← div_eq_mul_inv, div_le_iff₀ hepos]
      have h4 : ((n : ℝ)) ^ 2 = (4 / t ^ 2) * ((n : ℝ) * (t / 2)) ^ 2 := by
        field_simp [ne_of_gt ht]
        try ring
      have h4' : (4 / t) ^ 2 = 4 * (4 / t ^ 2) := by
        field_simp [ne_of_gt ht]
        try ring
      rw [h4, h4']
      have hmul : (4 / t ^ 2) * ((n : ℝ) * (t / 2)) ^ 2 ≤ (4 / t ^ 2) * (2 * Real.exp ((n : ℝ) * (t / 2))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      nlinarith
    calc ((n : ℝ)) ^ 2 * (Real.exp (-(n : ℝ) * (t / 2)) * (Real.exp (-t / 2)) ^ n)
        = (((n : ℝ)) ^ 2 * Real.exp (-(n : ℝ) * (t / 2))) * (Real.exp (-t / 2)) ^ n := by ring
      _ ≤ (4 / t) ^ 2 * (Real.exp (-t / 2)) ^ n :=
          mul_le_mul_of_nonneg_right hinv (pow_nonneg hr_nn n)
  obtain ⟨C, _, hC⟩ := hC
  refine Summable.of_norm_bounded (g := fun n : ℕ => C * (Real.exp (-t / 2)) ^ n)
    ((summable_geometric_of_lt_one hr_nn hr_lt).mul_left C) ?_
  intro n
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
  calc |vaughanLambda3 N n| * Real.exp (-((n : ℝ) * t))
      ≤ ((n : ℝ)) ^ 2 * Real.exp (-(n : ℝ) * t) := by
        rw [show -((n : ℝ) * t) = -(n : ℝ) * t by ring]
        exact mul_le_mul_of_nonneg_right (abs_vaughanLambda3_le_sq N n) (le_of_lt (Real.exp_pos _))
    _ ≤ C * (Real.exp (-t / 2)) ^ n := hC n

/-- Pointwise bound used for both summability and tail estimates of `L3tInf`. -/
lemma norm_L3tInf_term_le (N n : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖((vaughanLambda3 N n : ℝ) : ℂ) * Complex.exp (-(((n : ℝ) * t : ℝ) : ℂ))‖ ≤
      (4 / t) ^ 2 * (Real.exp (-t / 2)) ^ n := by
  have hr_nn : 0 ≤ Real.exp (-t / 2) := le_of_lt (Real.exp_pos _)
  have hsplit : Real.exp (-(n : ℝ) * t) = Real.exp (-(n : ℝ) * (t / 2)) * (Real.exp (-t / 2)) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hx : 0 ≤ (n : ℝ) * (t / 2) := by positivity
  have hexp : ((n : ℝ) * (t / 2)) ^ 2 ≤ 2 * Real.exp ((n : ℝ) * (t / 2)) := by
    have h := Real.sum_le_exp_of_nonneg hx 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    nlinarith
  have hinv : ((n : ℝ)) ^ 2 * Real.exp (-(n : ℝ) * (t / 2)) ≤ (4 / t) ^ 2 := by
    have hepos : 0 < Real.exp ((n : ℝ) * (t / 2)) := Real.exp_pos _
    rw [show -(n : ℝ) * (t / 2) = -((n : ℝ) * (t / 2)) by ring, Real.exp_neg,
        ← div_eq_mul_inv, div_le_iff₀ hepos]
    have h4 : ((n : ℝ)) ^ 2 = (4 / t ^ 2) * ((n : ℝ) * (t / 2)) ^ 2 := by
      field_simp [ne_of_gt ht]
      try ring
    have h4' : (4 / t) ^ 2 = 4 * (4 / t ^ 2) := by
      field_simp [ne_of_gt ht]
      try ring
    rw [h4, h4']
    have hmul : (4 / t ^ 2) * ((n : ℝ) * (t / 2)) ^ 2 ≤ (4 / t ^ 2) * (2 * Real.exp ((n : ℝ) * (t / 2))) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    nlinarith
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
  calc |vaughanLambda3 N n| * Real.exp (-((n : ℝ) * t))
      ≤ ((n : ℝ)) ^ 2 * Real.exp (-(n : ℝ) * t) := by
        rw [show -((n : ℝ) * t) = -(n : ℝ) * t by ring]
        exact mul_le_mul_of_nonneg_right (abs_vaughanLambda3_le_sq N n) (le_of_lt (Real.exp_pos _))
    _ = (((n : ℝ)) ^ 2 * Real.exp (-(n : ℝ) * (t / 2))) * (Real.exp (-t / 2)) ^ n := by
        rw [hsplit]; ring
    _ ≤ (4 / t) ^ 2 * (Real.exp (-t / 2)) ^ n :=
        mul_le_mul_of_nonneg_right hinv (pow_nonneg hr_nn n)

/-- Decomposition `L3tInf N t = L3t N t + L3tTail N t` for every `t > 0`. -/
theorem L3tInf_eq_L3t_add_tail (N : ℕ) {t : ℝ} (ht : 0 < t) :
    L3tInf N t = L3t N t + L3tTail N t := by
  let f : ℕ → ℂ := fun n =>
    ((vaughanLambda3 N n : ℝ) : ℂ) * Complex.exp (-(((n : ℝ) * t : ℝ) : ℂ))
  have hf : Summable f := summable_L3tInf N ht
  have hsplit : ∑' n : ℕ, f n = (∑ n ∈ Finset.range (N + 1), f n) +
      ∑' n : ℕ, if N < n then f n else 0 := by
    have h1 : Summable (fun n : ℕ => if n ≤ N then f n else 0) :=
      summable_of_ne_finset_zero (s := Finset.range (N + 1)) (fun n hn => by
        rw [Finset.mem_range, not_lt] at hn
        rw [if_neg (not_le.mpr hn)])
    have h2 : Summable (fun n : ℕ => if N < n then f n else 0) :=
      Summable.of_norm_bounded
        (g := fun n : ℕ => (4 / t) ^ 2 * (Real.exp (-t / 2)) ^ n)
        ((summable_geometric_of_lt_one (le_of_lt (Real.exp_pos _))
          (Real.exp_lt_one_iff.mpr (by linarith))).mul_left ((4 / t) ^ 2))
        (fun n => by
          by_cases hn : N < n
          · simp only [hn, ↓reduceIte]; exact norm_L3tInf_term_le N n ht
          · simp only [hn, ↓reduceIte, norm_zero]; positivity)
    have heq : f = fun n => (if n ≤ N then f n else 0) + (if N < n then f n else 0) := by
      ext n
      by_cases hn : n ≤ N
      · simp [hn, not_lt.mpr hn]
      · simp [hn, lt_of_not_ge hn]
    conv_lhs => rw [heq]
    rw [h1.tsum_add h2]
    congr 1
    rw [tsum_eq_sum (s := Finset.range (N + 1)) (fun n hn => by
      rw [Finset.mem_range, not_lt] at hn
      rw [if_neg (not_le.mpr hn)])]
    refine Finset.sum_congr rfl ?_
    intro n hn
    rw [Finset.mem_range] at hn
    rw [if_pos (Nat.lt_succ_iff.mp hn)]
  have hL3t : ∑ n ∈ Finset.range (N + 1), f n = L3t N t := by
    have h0 : f 0 = 0 := by
      have hz : vaughanLambda3 N 0 = 0 := by
        have h := abs_vaughanLambda3_le_sq N 0
        simpa using h
      simp [f, hz]
    have hIcc : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext n
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert (by simp), h0, zero_add]
    unfold L3t
    refine Finset.sum_congr rfl ?_
    intro n _
    simp [f]
  unfold L3tInf L3tTail
  rw [show (∑' n : ℕ, ((vaughanLambda3 N n : ℝ) : ℂ) * Complex.exp (-(((n : ℝ) * t : ℝ) : ℂ)))
      = ∑' n : ℕ, f n from rfl, hsplit, hL3t]

/-- Explicit geometric decay bound on the truncation tail `L3tTail N t` for `t > 0`. -/
theorem norm_L3tTail_le (N : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖L3tTail N t‖ ≤ (4 / t) ^ 2 * (Real.exp (-t / 2)) ^ (N + 1) / (1 - Real.exp (-t / 2)) := by
  let f : ℕ → ℂ := fun n =>
    ((vaughanLambda3 N n : ℝ) : ℂ) * Complex.exp (-(((n : ℝ) * t : ℝ) : ℂ))
  let r : ℝ := Real.exp (-t / 2)
  have hr_nn : 0 ≤ r := le_of_lt (Real.exp_pos _)
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum_g : Summable (fun n : ℕ => if N < n then (4 / t) ^ 2 * r ^ n else 0) := by
    have hg : Summable (fun n : ℕ => (4 / t) ^ 2 * r ^ n) :=
      (summable_geometric_of_lt_one hr_nn hr_lt).mul_left ((4 / t) ^ 2)
    exact hg.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
      (fun n => by split_ifs <;> [exact le_rfl; positivity])
  have hbound : ‖L3tTail N t‖ ≤ ∑' n : ℕ, if N < n then (4 / t) ^ 2 * r ^ n else 0 := by
    unfold L3tTail
    calc ‖∑' n : ℕ, if N < n then f n else 0‖
        ≤ ∑' n : ℕ, ‖if N < n then f n else 0‖ :=
          norm_tsum_le_tsum_norm (hsum_g.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
            by_cases hn : N < n
            · simp only [hn, ↓reduceIte]; exact norm_L3tInf_term_le N n ht
            · simp [hn]))
      _ ≤ ∑' n : ℕ, if N < n then (4 / t) ^ 2 * r ^ n else 0 := by
          refine Summable.tsum_le_tsum (fun n => ?_)
            (hsum_g.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
              by_cases hn : N < n
              · simp only [hn, ↓reduceIte]; exact norm_L3tInf_term_le N n ht
              · simp [hn]))
            hsum_g
          by_cases hn : N < n
          · simp only [hn, ↓reduceIte]; exact norm_L3tInf_term_le N n ht
          · simp [hn]
  have hshift : (∑' n : ℕ, if N < n then (4 / t) ^ 2 * r ^ n else 0)
      = (4 / t) ^ 2 * r ^ (N + 1) / (1 - r) := by
    have htsum_eq : (∑' n : ℕ, if N < n then (4 / t) ^ 2 * r ^ n else 0)
        = ∑' k : ℕ, (4 / t) ^ 2 * r ^ (k + (N + 1)) := by
      have hsub := ((summable_geometric_of_lt_one hr_nn hr_lt).mul_left ((4 / t) ^ 2)).sum_add_tsum_nat_add (N + 1)
      have hfull : (∑' n : ℕ, (4 / t) ^ 2 * r ^ n)
          = (∑ n ∈ Finset.range (N + 1), (4 / t) ^ 2 * r ^ n)
            + (∑' n : ℕ, if N < n then (4 / t) ^ 2 * r ^ n else 0) := by
        have h1 : Summable (fun n : ℕ => if n ≤ N then (4 / t) ^ 2 * r ^ n else 0) :=
          summable_of_ne_finset_zero (s := Finset.range (N + 1)) (fun n hn => by
            rw [Finset.mem_range, not_lt] at hn; rw [if_neg (not_le.mpr hn)])
        have heq : (fun n : ℕ => (4 / t) ^ 2 * r ^ n) =
            fun n => (if n ≤ N then (4 / t) ^ 2 * r ^ n else 0) +
                     (if N < n then (4 / t) ^ 2 * r ^ n else 0) := by
          ext n; by_cases hn : n ≤ N <;> simp [hn, not_lt.mpr, lt_of_not_ge]
        conv_lhs => rw [heq]
        rw [h1.tsum_add hsum_g]
        congr 1
        rw [tsum_eq_sum (s := Finset.range (N + 1)) (fun n hn => by
          rw [Finset.mem_range, not_lt] at hn; rw [if_neg (not_le.mpr hn)])]
        refine Finset.sum_congr rfl ?_
        intro n hn; rw [Finset.mem_range] at hn; rw [if_pos (Nat.lt_succ_iff.mp hn)]
      linarith
    rw [htsum_eq]
    have hfac : (fun k : ℕ => (4 / t) ^ 2 * r ^ (k + (N + 1)))
        = fun k : ℕ => ((4 / t) ^ 2 * r ^ (N + 1)) * r ^ k := by
      ext k; rw [pow_add]; ring
    rw [hfac, tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt]
    ring
  exact hbound.trans_eq hshift

/-- The infinite Dirichlet series `L₃(w) = ∑'_{n ≥ 1} Λ₃(n) n^{-w}`. -/
def L3dirichletInf (N : ℕ) (w : ℂ) : ℂ :=
  ∑' n : ℕ, ((vaughanLambda3 N n : ℝ) : ℂ) * (n : ℂ) ^ (-w)

/-- Absolute convergence of `L3dirichletInf N w` for `Re w > 3` (using `|Λ₃(n)| ≤ n²`). -/
lemma summable_L3dirichletInf (N : ℕ) {w : ℂ} (hw : 3 < w.re) :
    Summable (fun n : ℕ => ((vaughanLambda3 N n : ℝ) : ℂ) * (n : ℂ) ^ (-w)) := by
  have hp : 1 < w.re - 2 := by linarith
  have hsum : Summable (fun n : ℕ => ((n : ℝ) ^ (w.re - 2))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hp
  refine Summable.of_norm_bounded (g := fun n : ℕ => ((n : ℝ) ^ (w.re - 2))⁻¹) hsum ?_
  intro n
  by_cases hn0 : n = 0
  · subst hn0
    have hz : vaughanLambda3 N 0 = 0 := by
      have h := abs_vaughanLambda3_le_sq N 0
      simpa using h
    simp [hz]
    positivity
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast_cpow_of_pos hn (-w), Complex.neg_re]
    calc |vaughanLambda3 N n| * (n : ℝ) ^ (-w.re)
        ≤ ((n : ℝ)) ^ 2 * (n : ℝ) ^ (-w.re) :=
          mul_le_mul_of_nonneg_right (abs_vaughanLambda3_le_sq N n)
            (Real.rpow_nonneg (le_of_lt hnR) _)
      _ = (n : ℝ) ^ ((2 : ℝ) + (-w.re)) := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnR]
          norm_num
      _ = ((n : ℝ) ^ (w.re - 2))⁻¹ := by
          rw [← Real.rpow_neg (le_of_lt hnR)]
          congr 1
          ring

/-- Tail Dirichlet series `M_{>U}(w) = ∑'_{d > U} μ(d) d^{-w}`. -/
def M_gt_U (N : ℕ) (w : ℂ) : ℂ :=
  ∑' d : ℕ, if vaughanU N < (d : ℝ) then (moebius d : ℂ) * (d : ℂ) ^ (-w) else 0

/-- Tail Dirichlet series `L_{>V}^{(Λ)}(w) = ∑'_{e > V} Λ(e) e^{-w}`. -/
def L_gt_V (N : ℕ) (w : ℂ) : ℂ :=
  ∑' e : ℕ, if vaughanV N < (e : ℝ) then (vonMangoldt e : ℂ) * (e : ℂ) ^ (-w) else 0

/-- Absolute convergence of `M_gt_U N w` for `Re w > 1`. -/
lemma summable_M_gt_U (N : ℕ) {w : ℂ} (hw : 1 < w.re) :
    Summable (fun d : ℕ => if vaughanU N < (d : ℝ) then (moebius d : ℂ) * (d : ℂ) ^ (-w) else 0) := by
  have hsum : Summable (fun d : ℕ => ((d : ℝ) ^ w.re)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hw
  refine Summable.of_norm_bounded (g := fun d : ℕ => ((d : ℝ) ^ w.re)⁻¹) hsum ?_
  intro d
  by_cases hd : vaughanU N < (d : ℝ)
  · simp only [hd, ↓reduceIte]
    have hd0 : 0 < d := by
      have hU : (0 : ℝ) ≤ vaughanU N := by unfold vaughanU; exact Real.sqrt_nonneg _
      have : (0 : ℝ) < (d : ℝ) := lt_of_le_of_lt hU hd
      exact_mod_cast this
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hd0 (-w), Complex.neg_re,
        Real.rpow_neg (le_of_lt hdR)]
    have hμ : ‖(moebius d : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      show |(ArithmeticFunction.moebius d : ℝ)| ≤ 1
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    calc ‖(moebius d : ℂ)‖ * ((d : ℝ) ^ w.re)⁻¹
        ≤ 1 * ((d : ℝ) ^ w.re)⁻¹ := mul_le_mul_of_nonneg_right hμ (by positivity)
      _ = ((d : ℝ) ^ w.re)⁻¹ := one_mul _
  · simp only [hd, ↓reduceIte, norm_zero]
    positivity

/-- Absolute convergence of `L_gt_V N w` for `Re w > 2`. -/
lemma summable_L_gt_V (N : ℕ) {w : ℂ} (hw : 2 < w.re) :
    Summable (fun e : ℕ => if vaughanV N < (e : ℝ) then (vonMangoldt e : ℂ) * (e : ℂ) ^ (-w) else 0) := by
  have hp : 1 < w.re - 1 := by linarith
  have hsum : Summable (fun e : ℕ => ((e : ℝ) ^ (w.re - 1))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hp
  refine Summable.of_norm_bounded (g := fun e : ℕ => ((e : ℝ) ^ (w.re - 1))⁻¹) hsum ?_
  intro e
  by_cases he : vaughanV N < (e : ℝ)
  · simp only [he, ↓reduceIte]
    have he0 : 0 < e := by
      have hV : (0 : ℝ) ≤ vaughanV N := by unfold vaughanV; exact Real.sqrt_nonneg _
      have : (0 : ℝ) < (e : ℝ) := lt_of_le_of_lt hV he
      exact_mod_cast this
    have heR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he0
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast_cpow_of_pos he0 (-w), Complex.neg_re]
    have hΛ_nn : 0 ≤ vonMangoldt e := by
      unfold vonMangoldt
      by_cases h1 : e ≤ 1
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : ∃ k, 0 < k ∧ e.minFac ^ k = e
        · simp only [h2, ↓reduceIte]
          exact Real.log_nonneg (by exact_mod_cast Nat.minFac_pos e)
        · simp [h2]
    have hΛ_le : |vonMangoldt e| ≤ (e : ℝ) := by
      rw [abs_of_nonneg hΛ_nn]
      have hle_log : vonMangoldt e ≤ Real.log (e : ℝ) := by
        unfold vonMangoldt
        by_cases h1 : e ≤ 1
        · simp only [h1, ↓reduceIte]
          exact Real.log_nonneg (by exact_mod_cast he0)
        · simp only [h1, ↓reduceIte]
          by_cases h2 : ∃ k, 0 < k ∧ e.minFac ^ k = e
          · simp only [h2, ↓reduceIte]
            exact Real.log_le_log (by exact_mod_cast Nat.minFac_pos e)
              (by exact_mod_cast Nat.minFac_le he0)
          · simp only [h2, ↓reduceIte]
            exact Real.log_nonneg (by exact_mod_cast he0)
      calc vonMangoldt e ≤ Real.log (e : ℝ) := hle_log
        _ ≤ (e : ℝ) - 1 := Real.log_le_sub_one_of_pos heR
        _ ≤ (e : ℝ) := by linarith
    calc |vonMangoldt e| * (e : ℝ) ^ (-w.re)
        ≤ (e : ℝ) * (e : ℝ) ^ (-w.re) :=
          mul_le_mul_of_nonneg_right hΛ_le (Real.rpow_nonneg (le_of_lt heR) _)
      _ = (e : ℝ) ^ ((1 : ℝ) + (-w.re)) := by
          rw [Real.rpow_add heR, Real.rpow_one]
      _ = ((e : ℝ) ^ (w.re - 1))⁻¹ := by
          rw [← Real.rpow_neg (le_of_lt heR)]
          congr 1
          ring
  · simp only [he, ↓reduceIte, norm_zero]
    positivity

/-- Identity `M_{>U}(w) = 1 / ζ(w) - M_{≤U}(w)` for `Re w > 1`. -/
theorem M_gt_U_eq_inv_zeta_sub (N : ℕ) {w : ℂ} (hw : 1 < w.re) :
    M_gt_U N w = 1 / riemannZeta w - M_le_U N w := by
  have hζne : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hw
  have hmul := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hw
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hw] at hmul
  have hLμ : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) w = 1 / riemannZeta w := by
    apply eq_div_of_mul_eq hζne
    rw [mul_comm]
    exact hmul
  have hsum_all : Summable (fun d : ℕ => (moebius d : ℂ) * (d : ℂ) ^ (-w)) := by
    have hsum : Summable (fun d : ℕ => ((d : ℝ) ^ w.re)⁻¹) :=
      Real.summable_nat_rpow_inv.mpr hw
    refine Summable.of_norm_bounded (g := fun d : ℕ => ((d : ℝ) ^ w.re)⁻¹) hsum ?_
    intro d
    by_cases hd0 : d = 0
    · subst hd0; simp [moebius]; positivity
    · have hd : 0 < d := Nat.pos_of_ne_zero hd0
      have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hd (-w), Complex.neg_re,
          Real.rpow_neg (le_of_lt hdR)]
      have hμ : ‖(moebius d : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        show |(ArithmeticFunction.moebius d : ℝ)| ≤ 1
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      calc ‖(moebius d : ℂ)‖ * ((d : ℝ) ^ w.re)⁻¹
          ≤ 1 * ((d : ℝ) ^ w.re)⁻¹ := mul_le_mul_of_nonneg_right hμ (by positivity)
        _ = ((d : ℝ) ^ w.re)⁻¹ := one_mul _
  have hLμ_eq : ∑' d : ℕ, (moebius d : ℂ) * (d : ℂ) ^ (-w) = 1 / riemannZeta w := by
    rw [← hLμ]
    unfold LSeries LSeries.term
    refine tsum_congr ?_
    intro d
    by_cases hd0 : d = 0
    · subst hd0; simp [moebius]
    · simp only [hd0, ↓reduceIte, Complex.cpow_neg]
      rw [div_eq_mul_inv]
      rfl
  have hU_nn : (0 : ℝ) ≤ vaughanU N := by unfold vaughanU; exact Real.sqrt_nonneg _
  have hsplit : (∑' d : ℕ, (moebius d : ℂ) * (d : ℂ) ^ (-w)) = M_le_U N w + M_gt_U N w := by
    have h1 : Summable (fun d : ℕ =>
        if (d : ℝ) ≤ vaughanU N then (moebius d : ℂ) * (d : ℂ) ^ (-w) else 0) :=
      summable_of_ne_finset_zero (s := Finset.range (Nat.floor (vaughanU N) + 1)) (fun d hd => by
        rw [Finset.mem_range, not_lt] at hd
        have hgt : vaughanU N < (d : ℝ) := by
          have := Nat.lt_floor_add_one (vaughanU N)
          have hd' : (Nat.floor (vaughanU N) + 1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        rw [if_neg (not_le.mpr hgt)])
    have h2 := summable_M_gt_U N hw
    have heq : (fun d : ℕ => (moebius d : ℂ) * (d : ℂ) ^ (-w)) =
        fun d : ℕ => (if (d : ℝ) ≤ vaughanU N then (moebius d : ℂ) * (d : ℂ) ^ (-w) else 0) +
                     (if vaughanU N < (d : ℝ) then (moebius d : ℂ) * (d : ℂ) ^ (-w) else 0) := by
      ext d
      by_cases hd : (d : ℝ) ≤ vaughanU N
      · simp [hd, not_lt.mpr hd]
      · simp [hd, lt_of_not_ge hd]
    conv_lhs => rw [heq]
    rw [h1.tsum_add h2]
    congr 1
    rw [tsum_eq_sum (s := Finset.range (Nat.floor (vaughanU N) + 1)) (fun d hd => by
      rw [Finset.mem_range, not_lt] at hd
      have hgt : vaughanU N < (d : ℝ) := by
        have := Nat.lt_floor_add_one (vaughanU N)
        have hd' : (Nat.floor (vaughanU N) + 1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      rw [if_neg (not_le.mpr hgt)])]
    have hIcc : Finset.range (Nat.floor (vaughanU N) + 1) =
        insert 0 (Finset.Icc 1 (Nat.floor (vaughanU N))) := by
      ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have h0 : (if ((0 : ℕ) : ℝ) ≤ vaughanU N then (moebius 0 : ℂ) * ((0 : ℕ) : ℂ) ^ (-w) else 0) = 0 := by
      simp [moebius]
    rw [h0, zero_add]
    unfold M_le_U
    refine Finset.sum_congr rfl ?_
    intro d hd
    rw [Finset.mem_Icc] at hd
    have hle : (d : ℝ) ≤ vaughanU N := (Nat.le_floor_iff hU_nn).mp hd.2
    rw [if_pos hle]
  rw [← hLμ_eq, hsplit]
  ring

/-- Identity `L_{>V}^{(Λ)}(w) = -ζ'(w)/ζ(w) - L_{≤V}^{(Λ)}(w)` for `Re w > 2`. -/
theorem L_gt_V_eq_neg_logDeriv_sub (N : ℕ) {w : ℂ} (hw : 2 < w.re) :
    L_gt_V N w = -(deriv riemannZeta w / riemannZeta w) - L_le_V N w := by
  have hw1 : 1 < w.re := by linarith
  have hLΛ := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hw1
  have hLΛ_eq : ∑' e : ℕ, (vonMangoldt e : ℂ) * (e : ℂ) ^ (-w)
      = -(deriv riemannZeta w / riemannZeta w) := by
    rw [← neg_div, ← hLΛ]
    unfold LSeries LSeries.term
    refine tsum_congr ?_
    intro e
    by_cases he0 : e = 0
    · subst he0; simp [vonMangoldt_eq_arithmetic]
    · simp only [he0, ↓reduceIte, Complex.cpow_neg, vonMangoldt_eq_arithmetic]
      rw [div_eq_mul_inv]
  have hV_nn : (0 : ℝ) ≤ vaughanV N := by unfold vaughanV; exact Real.sqrt_nonneg _
  have hsplit : (∑' e : ℕ, (vonMangoldt e : ℂ) * (e : ℂ) ^ (-w)) = L_le_V N w + L_gt_V N w := by
    have h1 : Summable (fun e : ℕ =>
        if (e : ℝ) ≤ vaughanV N then (vonMangoldt e : ℂ) * (e : ℂ) ^ (-w) else 0) :=
      summable_of_ne_finset_zero (s := Finset.range (Nat.floor (vaughanV N) + 1)) (fun e he => by
        rw [Finset.mem_range, not_lt] at he
        have hgt : vaughanV N < (e : ℝ) := by
          have := Nat.lt_floor_add_one (vaughanV N)
          have he' : (Nat.floor (vaughanV N) + 1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
          linarith
        rw [if_neg (not_le.mpr hgt)])
    have h2 := summable_L_gt_V N hw
    have heq : (fun e : ℕ => (vonMangoldt e : ℂ) * (e : ℂ) ^ (-w)) =
        fun e : ℕ => (if (e : ℝ) ≤ vaughanV N then (vonMangoldt e : ℂ) * (e : ℂ) ^ (-w) else 0) +
                     (if vaughanV N < (e : ℝ) then (vonMangoldt e : ℂ) * (e : ℂ) ^ (-w) else 0) := by
      ext e
      by_cases he : (e : ℝ) ≤ vaughanV N
      · simp [he, not_lt.mpr he]
      · simp [he, lt_of_not_ge he]
    conv_lhs => rw [heq]
    rw [h1.tsum_add h2]
    congr 1
    rw [tsum_eq_sum (s := Finset.range (Nat.floor (vaughanV N) + 1)) (fun e he => by
      rw [Finset.mem_range, not_lt] at he
      have hgt : vaughanV N < (e : ℝ) := by
        have := Nat.lt_floor_add_one (vaughanV N)
        have he' : (Nat.floor (vaughanV N) + 1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
        linarith
      rw [if_neg (not_le.mpr hgt)])]
    have hIcc : Finset.range (Nat.floor (vaughanV N) + 1) =
        insert 0 (Finset.Icc 1 (Nat.floor (vaughanV N))) := by
      ext e; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have h0 : (if ((0 : ℕ) : ℝ) ≤ vaughanV N then (vonMangoldt 0 : ℂ) * ((0 : ℕ) : ℂ) ^ (-w) else 0) = 0 := by
      simp [vonMangoldt_eq_arithmetic]
    rw [h0, zero_add]
    unfold L_le_V
    refine Finset.sum_congr rfl ?_
    intro e he
    rw [Finset.mem_Icc] at he
    have hle : (e : ℝ) ≤ vaughanV N := (Nat.le_floor_iff hV_nn).mp he.2
    rw [if_pos hle]
  rw [← hLΛ_eq, hsplit]
  ring

/-- For `Re w > 2`, the product `M_{>U}(w) · L_{>V}^{(Λ)}(w) · ζ(w)` equals `L3meromorphic N w`. -/
theorem M_gt_U_mul_L_gt_V_mul_zeta_eq_meromorphic (N : ℕ) {w : ℂ} (hw : 2 < w.re) :
    M_gt_U N w * L_gt_V N w * riemannZeta w = L3meromorphic N w := by
  have hw1 : 1 < w.re := by linarith
  rw [M_gt_U_eq_inv_zeta_sub N hw1, L_gt_V_eq_neg_logDeriv_sub N hw]
  rfl

/-- Arithmetic function `μ_{>U}` as `ℕ → ℂ`. -/
def muGtUFn (N : ℕ) (d : ℕ) : ℂ :=
  if vaughanU N < (d : ℝ) then (moebius d : ℂ) else 0

/-- Arithmetic function `Λ_{>V}` as `ℕ → ℂ`. -/
def lambdaGtVFn (N : ℕ) (e : ℕ) : ℂ :=
  if vaughanV N < (e : ℝ) then (vonMangoldt e : ℂ) else 0

/-- Convolution identity `((μ_{>U} * Λ_{>V}) * 1)(n) = Λ₃(n)` for all `n : ℕ`. -/
lemma convolution_muGtU_lambdaGtV_one (N n : ℕ) :
    LSeries.convolution (LSeries.convolution (muGtUFn N) (lambdaGtVFn N)) (fun _ => (1 : ℂ)) n
      = ((vaughanLambda3 N n : ℝ) : ℂ) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hz : vaughanLambda3 N 0 = 0 := by
      have h := abs_vaughanLambda3_le_sq N 0
      simpa using h
    simp [LSeries.convolution, hz]
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    rw [LSeries.convolution_def]
    simp only [mul_one]
    have h1 : (∑ p ∈ n.divisorsAntidiagonal, LSeries.convolution (muGtUFn N) (lambdaGtVFn N) p.1)
        = ∑ m ∈ n.divisors, ∑ d ∈ m.divisors, muGtUFn N d * lambdaGtVFn N (m / d) := by
      rw [Nat.sum_divisorsAntidiagonal (fun m _ => LSeries.convolution (muGtUFn N) (lambdaGtVFn N) m)]
      refine Finset.sum_congr rfl ?_
      intro m _
      rw [LSeries.convolution_def]
      dsimp only
      rw [Nat.sum_divisorsAntidiagonal (fun d e => muGtUFn N d * lambdaGtVFn N e)]
    rw [h1]
    have h2 : (∑ m ∈ n.divisors, ∑ d ∈ m.divisors, muGtUFn N d * lambdaGtVFn N (m / d))
        = ∑ d ∈ n.divisors, muGtUFn N d * ∑ e ∈ (n / d).divisors, lambdaGtVFn N e := by
      have hsub : ∀ m ∈ n.divisors,
          (∑ d ∈ m.divisors, muGtUFn N d * lambdaGtVFn N (m / d))
            = ∑ d ∈ n.divisors, if d ∣ m then muGtUFn N d * lambdaGtVFn N (m / d) else 0 := by
        intro m hm
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · intro ⟨hdm, hm0⟩
          exact ⟨⟨dvd_trans hdm (Nat.mem_divisors.mp hm).1, hn0⟩, hdm⟩
        · intro ⟨⟨_, _⟩, hdm⟩
          exact ⟨hdm, ne_of_gt (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hm).1 hn)⟩
      rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro d hd
      have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hd0 : d ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hd_dvd hn)
      rw [Finset.mul_sum]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun m _ => m / d) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_filter] at hm
        rw [Nat.mem_divisors]
        exact ⟨Nat.div_dvd_div hm.2 (Nat.mem_divisors.mp hm.1).1,
               Nat.div_ne_zero_iff.mpr ⟨hd0, Nat.le_of_dvd hn hd_dvd⟩⟩
      · intro m₁ hm₁ m₂ hm₂ hdiv
        rw [Finset.mem_filter] at hm₁ hm₂
        have h1' := Nat.mul_div_cancel' hm₁.2
        have h2' := Nat.mul_div_cancel' hm₂.2
        rw [← h1', ← h2', hdiv]
      · intro e he
        rw [Nat.mem_divisors] at he
        refine ⟨d * e, ?_, Nat.mul_div_cancel_left e (Nat.pos_of_ne_zero hd0)⟩
        rw [Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨?_, hn0⟩, dvd_mul_right d e⟩
        have hmul : d * e ∣ d * (n / d) := mul_dvd_mul_left d he.1
        rwa [Nat.mul_div_cancel' hd_dvd] at hmul
      · intro m _
        rfl
    rw [h2]
    unfold vaughanLambda3
    rw [Complex.ofReal_sum]
    have hdiv_eq : (Finset.range (n + 1)).filter (fun d => d ∣ n ∧ vaughanU N < (d : ℝ))
        = n.divisors.filter (fun d : ℕ => vaughanU N < (d : ℝ)) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
      constructor
      · intro ⟨_, hd, hU⟩; exact ⟨⟨hd, hn0⟩, hU⟩
      · intro ⟨⟨hd, _⟩, hU⟩; exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn hd), hd, hU⟩
    rw [hdiv_eq]
    have hzero : ∀ d ∈ n.divisors, ¬(vaughanU N < (d : ℝ)) →
        muGtUFn N d * ∑ e ∈ (n / d).divisors, lambdaGtVFn N e = 0 := by
      intro d _ hnot
      simp [muGtUFn, hnot]
    rw [← Finset.sum_filter_of_ne (p := fun d : ℕ => vaughanU N < (d : ℝ))
      (fun d hd hne => by by_contra hnot; exact hne (hzero d hd hnot))]
    refine Finset.sum_congr rfl ?_
    intro d hd
    rw [Finset.mem_filter] at hd
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd.1).1
    have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd hn)
    have hnd0 : n / d ≠ 0 := ne_of_gt hnd_pos
    simp only [muGtUFn, hd.2, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1
    have he_eq : (Finset.range (n / d + 1)).filter (fun e => e ∣ n / d ∧ vaughanV N < (e : ℝ))
        = (n / d).divisors.filter (fun e : ℕ => vaughanV N < (e : ℝ)) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
      constructor
      · intro ⟨_, he, hV⟩; exact ⟨⟨he, hnd0⟩, hV⟩
      · intro ⟨⟨he, _⟩, hV⟩; exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hnd_pos he), he, hV⟩
    rw [he_eq]
    rw [← Finset.sum_filter_of_ne (p := fun e : ℕ => vaughanV N < (e : ℝ))
      (fun e _ hne => by by_contra hnot; exact hne (by simp [lambdaGtVFn, hnot]))]
    refine Finset.sum_congr rfl ?_
    intro e he
    rw [Finset.mem_filter] at he
    simp [lambdaGtVFn, he.2]

/-- Exact Dirichlet series factorization `L₃(w) = M_{>U}(w) · L_{>V}^{(Λ)}(w) · ζ(w) = L3meromorphic N w`
for `Re w > 2`. -/
theorem L3dirichletInf_eq_meromorphic (N : ℕ) {w : ℂ} (hw : 2 < w.re) :
    L3dirichletInf N w = L3meromorphic N w := by
  have hw1 : 1 < w.re := by linarith
  have hM_sum : LSeriesSummable (muGtUFn N) w := by
    unfold LSeriesSummable
    refine (summable_M_gt_U N hw1).congr ?_
    intro d
    by_cases hd0 : d = 0
    · subst hd0
      have hU : (0 : ℝ) ≤ vaughanU N := by unfold vaughanU; exact Real.sqrt_nonneg _
      simp [LSeries.term, not_lt.mpr hU]
    · simp only [LSeries.term, hd0, ↓reduceIte, muGtUFn, Complex.cpow_neg]
      by_cases hU : vaughanU N < (d : ℝ)
      · simp [hU, div_eq_mul_inv]
      · simp [hU]
  have hL_sum : LSeriesSummable (lambdaGtVFn N) w := by
    unfold LSeriesSummable
    refine (summable_L_gt_V N hw).congr ?_
    intro e
    by_cases he0 : e = 0
    · subst he0
      have hV : (0 : ℝ) ≤ vaughanV N := by unfold vaughanV; exact Real.sqrt_nonneg _
      simp [LSeries.term, not_lt.mpr hV]
    · simp only [LSeries.term, he0, ↓reduceIte, lambdaGtVFn, Complex.cpow_neg]
      by_cases hV : vaughanV N < (e : ℝ)
      · simp [hV, div_eq_mul_inv]
      · simp [hV]
  have h1_sum : LSeriesSummable (fun _ : ℕ => (1 : ℂ)) w := by
    have h := ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hw1
    refine h.congr ?_
    intro n
    by_cases hn : n = 0 <;> simp [LSeries.term, hn]
  have hML_sum : LSeriesSummable (LSeries.convolution (muGtUFn N) (lambdaGtVFn N)) w :=
    hM_sum.convolution hL_sum
  have hL3_eq : L3dirichletInf N w =
      LSeries (LSeries.convolution (LSeries.convolution (muGtUFn N) (lambdaGtVFn N))
        (fun _ => (1 : ℂ))) w := by
    unfold L3dirichletInf LSeries
    refine tsum_congr ?_
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      have hz : vaughanLambda3 N 0 = 0 := by
        have h := abs_vaughanLambda3_le_sq N 0
        simpa using h
      simp [LSeries.term, hz]
    · simp only [LSeries.term, hn0, ↓reduceIte, Complex.cpow_neg, div_eq_mul_inv,
        convolution_muGtU_lambdaGtV_one]
  have hM_eq : LSeries (muGtUFn N) w = M_gt_U N w := by
    unfold LSeries M_gt_U
    refine tsum_congr ?_
    intro d
    by_cases hd0 : d = 0
    · subst hd0
      have hU : (0 : ℝ) ≤ vaughanU N := by unfold vaughanU; exact Real.sqrt_nonneg _
      simp [LSeries.term, not_lt.mpr hU]
    · simp only [LSeries.term, hd0, ↓reduceIte, muGtUFn, Complex.cpow_neg]
      by_cases hU : vaughanU N < (d : ℝ)
      · simp [hU, div_eq_mul_inv]
      · simp [hU]
  have hL_eq : LSeries (lambdaGtVFn N) w = L_gt_V N w := by
    unfold LSeries L_gt_V
    refine tsum_congr ?_
    intro e
    by_cases he0 : e = 0
    · subst he0
      have hV : (0 : ℝ) ≤ vaughanV N := by unfold vaughanV; exact Real.sqrt_nonneg _
      simp [LSeries.term, not_lt.mpr hV]
    · simp only [LSeries.term, he0, ↓reduceIte, lambdaGtVFn, Complex.cpow_neg]
      by_cases hV : vaughanV N < (e : ℝ)
      · simp [hV, div_eq_mul_inv]
      · simp [hV]
  have hζ_eq : LSeries (fun _ : ℕ => (1 : ℂ)) w = riemannZeta w := by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hw1]
    unfold LSeries
    refine tsum_congr ?_
    intro n
    by_cases hn : n = 0 <;> simp [LSeries.term, hn]
  rw [hL3_eq, LSeries_convolution' hML_sum h1_sum, LSeries_convolution' hM_sum hL_sum,
      hM_eq, hL_eq, hζ_eq, M_gt_U_mul_L_gt_V_mul_zeta_eq_meromorphic N hw]

/-! ## Mellin inversion for `L3t` -/

/-- `L3t N` is continuous everywhere on `ℝ` (finite sum of exponentials). -/
lemma continuous_L3t (N : ℕ) : Continuous (L3t N) := by
  unfold L3t
  refine continuous_finsetSum _ ?_
  intro n _
  refine continuous_const.mul ?_
  refine Complex.continuous_exp.comp ?_
  exact (continuous_const.mul Complex.continuous_ofReal).neg

/-- `mellin (L3t N) s = Γ(s) · L3dirichletFinite N s` for `Re s > 1`. -/
theorem mellin_L3t_eq (N : ℕ) {s : ℂ} (hs : 1 < s.re) :
    mellin (L3t N) s = Complex.Gamma s * L3dirichletFinite N s := by
  unfold mellin
  have hcongr : Set.EqOn
      (fun t : ℝ => (t : ℂ) ^ (s - 1) • L3t N t)
      (fun t : ℝ => ((t : ℝ) : ℂ) ^ (s - 1) * L3t N t)
      (Set.Ioi (0 : ℝ)) := fun _ _ => rfl
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  exact mellin_L3t_eq_dirichletFinite N s hs

/-- `L3t N` is Mellin-convergent at every `σ > 1`. -/
lemma mellinConvergent_L3t (N : ℕ) {σ : ℝ} (hσ : 1 < σ) :
    MellinConvergent (L3t N) (σ : ℂ) := by
  unfold MellinConvergent
  have hσ0 : 0 < (σ : ℂ).re := by simp; linarith
  have hsum : IntegrableOn
      (fun t : ℝ => ∑ n ∈ Finset.Icc 1 N,
        ((vaughanLambda3 N n : ℝ) : ℂ) * (((t : ℝ) : ℂ) ^ ((σ : ℂ) - 1)
          * Complex.exp (-(((n : ℝ) : ℂ) * ((t : ℝ) : ℂ)))))
      (Set.Ioi (0 : ℝ)) volume := by
    refine integrable_finsetSum _ ?_
    intro n hn
    exact (integrable_laplaceTerm n (Finset.mem_Icc.mp hn).1 (σ : ℂ) hσ0).const_mul _
  refine hsum.congr_fun ?_ measurableSet_Ioi
  intro t _
  simp only [smul_eq_mul, L3t, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro n _
  ring

/-- Mellin inversion for `L3t N` at any `σ > 1` and `t > 0`, conditional on vertical
integrability of `s ↦ Γ(s) · L3dirichletFinite N s` along `Re s = σ`. -/
theorem mellinInv_L3t_eq (N : ℕ) {σ t : ℝ} (hσ : 1 < σ) (ht : 0 < t)
    (hV : VerticalIntegrable (fun s : ℂ => Complex.Gamma s * L3dirichletFinite N s) σ) :
    mellinInv σ (fun s : ℂ => Complex.Gamma s * L3dirichletFinite N s) t = L3t N t := by
  have hEq : VerticalIntegrable (mellin (L3t N)) σ := by
    refine hV.congr ?_
    filter_upwards with y
    have hre : 1 < ((σ : ℂ) + (y : ℂ) * Complex.I).re := by simp [hσ]
    exact (mellin_L3t_eq N hre).symm
  have hinv := mellinInv_mellin_eq σ (L3t N) ht (mellinConvergent_L3t N hσ) hEq
    (continuous_L3t N).continuousAt
  have hcongr : mellinInv σ (fun s : ℂ => Complex.Gamma s * L3dirichletFinite N s) t
      = mellinInv σ (mellin (L3t N)) t := by
    unfold mellinInv
    congr 1
    refine integral_congr_ae ?_
    filter_upwards with y
    have hre : 1 < ((σ : ℂ) + (y : ℂ) * Complex.I).re := by simp [hσ]
    rw [mellin_L3t_eq N hre]
  rw [hcongr, hinv]

/-- Explicit exponential decay of `‖Γ(1/2 + i y)‖` along `Re s = 1/2` via Euler's reflection
formula `Γ(1/2 + i y) Γ(1/2 - i y) = π / cosh(π y)`. -/
lemma norm_Gamma_half_add_I_mul_le (y : ℝ) :
    ‖Complex.Gamma ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |y|) := by
  set z : ℂ := (1 / 2 : ℂ) + (y : ℂ) * Complex.I
  have h1sub : (1 : ℂ) - z = starRingEnd ℂ z := by
    apply Complex.ext <;> simp [z]; norm_num
  have hrefl := Complex.Gamma_mul_Gamma_one_sub z
  rw [h1sub, Complex.Gamma_conj] at hrefl
  have hnorm_sq : ‖Complex.Gamma z‖ ^ 2 = ‖Complex.Gamma z * starRingEnd ℂ (Complex.Gamma z)‖ := by
    rw [norm_mul, Complex.norm_conj, sq]
  have hsin : Complex.sin ((Real.pi : ℂ) * z) = (Real.cosh (Real.pi * y) : ℂ) := by
    have hmul : (Real.pi : ℂ) * z = (Real.pi / 2 : ℂ) + ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
      simp only [z]; push_cast; ring
    rw [hmul, Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two,
        one_mul, zero_mul, add_zero, Complex.cos_mul_I, Complex.ofReal_cosh]
  rw [hrefl, hsin] at hnorm_sq
  have hcosh_pos : 0 < Real.cosh (Real.pi * y) := Real.cosh_pos _
  have hnorm_rhs : ‖(Real.pi : ℂ) / (Real.cosh (Real.pi * y) : ℂ)‖ =
      Real.pi / Real.cosh (Real.pi * y) := by
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, abs_of_pos hcosh_pos]
  rw [hnorm_rhs] at hnorm_sq
  have hcosh_ge : Real.exp (Real.pi * |y|) / 2 ≤ Real.cosh (Real.pi * y) := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (Real.pi * |y|) ≤ Real.exp (Real.pi * y) + Real.exp (-(Real.pi * y)) := by
      rcases le_or_gt 0 y with hy | hy
      · rw [abs_of_nonneg hy]; linarith [Real.exp_pos (-(Real.pi * y))]
      · rw [abs_of_neg hy, mul_neg]; linarith [Real.exp_pos (Real.pi * y)]
    linarith
  have hsq_le : ‖Complex.Gamma z‖ ^ 2 ≤ 2 * Real.pi * Real.exp (-(Real.pi * |y|)) := by
    rw [hnorm_sq]
    have hexp_pos : 0 < Real.exp (Real.pi * |y|) := Real.exp_pos _
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hcosh_pos hexp_pos]
    linarith [mul_le_mul_of_nonneg_left hcosh_ge (le_of_lt Real.pi_pos)]
  have hrhs_sq : (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |y|)) ^ 2 =
      2 * Real.pi * Real.exp (-(Real.pi * |y|)) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    congr 2
    ring
  rw [← hrhs_sq] at hsq_le
  exact le_of_sq_le_sq hsq_le (by positivity)

/-- `Complex.Gamma` is vertically integrable along `Re s = 5/2`. -/
lemma verticalIntegrable_Gamma_five_halves :
    VerticalIntegrable Complex.Gamma (5 / 2 : ℝ) := by
  have hcont : Continuous (fun y : ℝ => Complex.Gamma (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    refine continuous_iff_continuousAt.mpr ?_
    intro y
    have hne : ∀ n : ℕ, (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) ≠ -(n : ℂ) := by
      intro n h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    exact ContinuousAt.comp (g := Complex.Gamma)
      (f := fun y : ℝ => ((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)
      (Complex.differentiableAt_Gamma _ hne).continuousAt (by fun_prop)
  have hbound : ∀ y : ℝ,
      ‖Complex.Gamma (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        (16 * Real.sqrt (2 * Real.pi)) * Real.exp (-(Real.pi / 4) * |y|) := by
    intro y
    set z : ℂ := (1 / 2 : ℂ) + (y : ℂ) * Complex.I
    have h1 : (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) = (z + 1) + 1 := by
      simp only [z]; push_cast; ring
    have hz0 : z ≠ 0 := by
      intro h; have hre := congrArg Complex.re h; simp [z] at hre
    have hz1 : z + 1 ≠ 0 := by
      intro h; have hre := congrArg Complex.re h; simp [z] at hre; linarith
    rw [h1, Complex.Gamma_add_one (z + 1) hz1, Complex.Gamma_add_one z hz0]
    have hnz : ‖z‖ ≤ 1 / 2 + |y| := by
      calc ‖z‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = 1 / 2 + |y| := by simp [Real.norm_eq_abs]
    have hnz1 : ‖z + 1‖ ≤ 3 / 2 + |y| := by
      calc ‖z + 1‖ ≤ ‖(3 / 2 : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := by
            have : z + 1 = (3 / 2 : ℂ) + (y : ℂ) * Complex.I := by simp only [z]; ring
            rw [this]; exact norm_add_le _ _
        _ = 3 / 2 + |y| := by simp [Real.norm_eq_abs]
    have hpoly : (3 / 2 + |y|) * (1 / 2 + |y|) * Real.exp (-(Real.pi / 4) * |y|) ≤ 16 := by
      have hx : 0 ≤ (Real.pi / 4) * |y| := by positivity
      have hexp : ((Real.pi / 4) * |y|) ^ 2 / 2 + (Real.pi / 4) * |y| + 1
          ≤ Real.exp ((Real.pi / 4) * |y|) := by
        have h := Real.sum_le_exp_of_nonneg hx 3
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have hpi2 : 9 < Real.pi ^ 2 := by nlinarith
      have hle : (3 / 2 + |y|) * (1 / 2 + |y|) ≤ 16 * (((Real.pi / 4) * |y|) ^ 2 / 2 + (Real.pi / 4) * |y| + 1) := by
        nlinarith [abs_nonneg y, sq_nonneg |y|]
      have hepos : 0 < Real.exp ((Real.pi / 4) * |y|) := Real.exp_pos _
      rw [show -(Real.pi / 4) * |y| = -((Real.pi / 4) * |y|) by ring, Real.exp_neg,
          ← div_eq_mul_inv, div_le_iff₀ hepos]
      nlinarith
    have hsplit : Real.exp (-(Real.pi / 2) * |y|) =
        Real.exp (-(Real.pi / 4) * |y|) * Real.exp (-(Real.pi / 4) * |y|) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [norm_mul, norm_mul]
    calc ‖z + 1‖ * (‖z‖ * ‖Complex.Gamma z‖)
        ≤ (3 / 2 + |y|) * ((1 / 2 + |y|) * (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |y|))) := by
          refine mul_le_mul hnz1 (mul_le_mul hnz (norm_Gamma_half_add_I_mul_le y) (norm_nonneg _) (by positivity))
            (by positivity) (by positivity)
      _ = ((3 / 2 + |y|) * (1 / 2 + |y|) * Real.exp (-(Real.pi / 4) * |y|))
            * (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 4) * |y|)) := by
          rw [hsplit]; ring
      _ ≤ 16 * (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 4) * |y|)) :=
          mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ = (16 * Real.sqrt (2 * Real.pi)) * Real.exp (-(Real.pi / 4) * |y|) := by ring
  have hint_exp : Integrable (fun y : ℝ => (16 * Real.sqrt (2 * Real.pi)) * Real.exp (-(Real.pi / 4) * |y|)) := by
    have ha : -(Real.pi / 4) < 0 := by linarith [Real.pi_pos]
    have hpos : IntegrableOn (fun y : ℝ => Real.exp (-(Real.pi / 4) * |y|)) (Set.Ioi 0) volume := by
      refine (integrableOn_exp_mul_Ioi ha 0).congr_fun ?_ measurableSet_Ioi
      intro y hy
      dsimp only
      rw [abs_of_pos (Set.mem_Ioi.mp hy)]
    have hneg : IntegrableOn (fun y : ℝ => Real.exp (-(Real.pi / 4) * |y|)) (Set.Iic 0) volume := by
      have h1 : IntegrableOn (fun y : ℝ => Real.exp ((Real.pi / 4) * y)) (Set.Iic 0) volume :=
        integrableOn_exp_mul_Iic (by positivity) 0
      refine h1.congr_fun ?_ measurableSet_Iic
      intro y hy
      dsimp only
      rw [abs_of_nonpos (Set.mem_Iic.mp hy)]
      ring_nf
    have h1 : Integrable (fun y : ℝ => Real.exp (-(Real.pi / 4) * |y|)) := by
      rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
      exact hneg.union hpos
    exact h1.const_mul _
  exact hint_exp.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbound)

/-- Unconditional Mellin inversion for `L3t N` along `Re s = 5/2` for every `t > 0`. -/
theorem mellinInv_L3t_five_halves (N : ℕ) {t : ℝ} (ht : 0 < t) :
    mellinInv (5 / 2 : ℝ) (fun s : ℂ => Complex.Gamma s * L3dirichletFinite N s) t = L3t N t := by
  refine mellinInv_L3t_eq N (by norm_num : (1 : ℝ) < 5 / 2) ht ?_
  have hcont : Continuous (fun y : ℝ =>
      Complex.Gamma (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        L3dirichletFinite N (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    refine Continuous.mul ?_ ?_
    · refine continuous_iff_continuousAt.mpr fun y => ?_
      have hne : ∀ n : ℕ, (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) ≠ -(n : ℂ) := by
        intro n h; have hre := congrArg Complex.re h; simp at hre; linarith
      exact ContinuousAt.comp (g := Complex.Gamma)
        (f := fun y : ℝ => ((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)
        (Complex.differentiableAt_Gamma _ hne).continuousAt (by fun_prop)
    · unfold L3dirichletFinite
      refine continuous_finsetSum _ fun n hn => continuous_const.mul ?_
      have hn0 : (0 : ℝ) < ((n : ℂ)).re := by
        simp; exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hn).1)
      refine (Continuous.cpow continuous_const
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg) ?_)
      intro _; exact Or.inl hn0
  set B : ℝ := ∑ n ∈ Finset.Icc 1 N, |vaughanLambda3 N n|
  have hB : ∀ y : ℝ, ‖L3dirichletFinite N (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B := by
    intro y
    unfold L3dirichletFinite
    calc ‖∑ n ∈ Finset.Icc 1 N, ((vaughanLambda3 N n : ℝ) : ℂ) *
            (n : ℂ) ^ (-(((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖((vaughanLambda3 N n : ℝ) : ℂ) *
            (n : ℂ) ^ (-(((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ := norm_sum_le _ _
      _ ≤ B := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_natCast_cpow_of_pos hn1]
          have hre : (-(((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re = -(5 / 2 : ℝ) := by simp
          rw [hre]
          have hle1 : (n : ℝ) ^ (-(5 / 2 : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by norm_num)
          calc |vaughanLambda3 N n| * (n : ℝ) ^ (-(5 / 2 : ℝ))
              ≤ |vaughanLambda3 N n| * 1 := mul_le_mul_of_nonneg_left hle1 (abs_nonneg _)
            _ = |vaughanLambda3 N n| := mul_one _
  have hdom : Integrable (fun y : ℝ =>
      B * ‖Complex.Gamma (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖) :=
    verticalIntegrable_Gamma_five_halves.norm.const_mul B
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _)

/-- `L3tInf N` is continuous at every `t > 0` (Weierstrass M-test on `[t/2, ∞)`). -/
lemma continuousAt_L3tInf (N : ℕ) {t : ℝ} (ht : 0 < t) : ContinuousAt (L3tInf N) t := by
  have ht2 : 0 < t / 2 := half_pos ht
  have hr_nn : 0 ≤ Real.exp (-(t / 2) / 2) := le_of_lt (Real.exp_pos _)
  have hr_lt : Real.exp (-(t / 2) / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hbound : Summable (fun n : ℕ => (4 / (t / 2)) ^ 2 * (Real.exp (-(t / 2) / 2)) ^ n) :=
    (summable_geometric_of_lt_one hr_nn hr_lt).mul_left _
  have hcont_on : ContinuousOn (L3tInf N) (Set.Ici (t / 2)) := by
    unfold L3tInf
    refine continuousOn_tsum (u := fun n : ℕ => (4 / (t / 2)) ^ 2 * (Real.exp (-(t / 2) / 2)) ^ n)
      (fun n => ?_) hbound (fun n x hx => ?_)
    · fun_prop
    · have hx_pos : 0 < x := lt_of_lt_of_le ht2 hx
      calc ‖((vaughanLambda3 N n : ℝ) : ℂ) * Complex.exp (-(((n : ℝ) * x : ℝ) : ℂ))‖
          = |vaughanLambda3 N n| * Real.exp (-((n : ℝ) * x)) := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_neg,
                Complex.norm_exp_ofReal]
        _ ≤ |vaughanLambda3 N n| * Real.exp (-((n : ℝ) * (t / 2))) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
            nlinarith [Set.mem_Ici.mp hx, Nat.cast_nonneg (α := ℝ) n]
        _ = ‖((vaughanLambda3 N n : ℝ) : ℂ) * Complex.exp (-(((n : ℝ) * (t / 2) : ℝ) : ℂ))‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_neg,
                Complex.norm_exp_ofReal]
        _ ≤ (4 / (t / 2)) ^ 2 * (Real.exp (-(t / 2) / 2)) ^ n :=
            norm_L3tInf_term_le N n ht2
  exact hcont_on.continuousAt (Ici_mem_nhds (by linarith))

/-- `Complex.Gamma` is vertically integrable along `Re s = 7/2`. -/
lemma verticalIntegrable_Gamma_seven_halves :
    VerticalIntegrable Complex.Gamma (7 / 2 : ℝ) := by
  have hcont : Continuous (fun y : ℝ => Complex.Gamma (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hne : ∀ n : ℕ, (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) ≠ -(n : ℂ) := by
      intro n h; have hre := congrArg Complex.re h; simp at hre; linarith
    exact ContinuousAt.comp (g := Complex.Gamma)
      (f := fun y : ℝ => ((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)
      (Complex.differentiableAt_Gamma _ hne).continuousAt (by fun_prop)
  have hbound : ∀ y : ℝ,
      ‖Complex.Gamma (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        (128 * Real.sqrt (2 * Real.pi)) * Real.exp (-(Real.pi / 4) * |y|) := by
    intro y
    set z : ℂ := (1 / 2 : ℂ) + (y : ℂ) * Complex.I
    have h1 : (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) = ((z + 1) + 1) + 1 := by
      simp only [z]; push_cast; ring
    have hz0 : z ≠ 0 := by intro h; have hre := congrArg Complex.re h; simp [z] at hre
    have hz1 : z + 1 ≠ 0 := by intro h; have hre := congrArg Complex.re h; simp [z] at hre; linarith
    have hz2 : (z + 1) + 1 ≠ 0 := by intro h; have hre := congrArg Complex.re h; simp [z] at hre; linarith
    rw [h1, Complex.Gamma_add_one ((z + 1) + 1) hz2, Complex.Gamma_add_one (z + 1) hz1,
        Complex.Gamma_add_one z hz0]
    have hnz : ‖z‖ ≤ 1 / 2 + |y| := by
      calc ‖z‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = 1 / 2 + |y| := by simp [Real.norm_eq_abs]
    have hnz1 : ‖z + 1‖ ≤ 3 / 2 + |y| := by
      calc ‖z + 1‖ ≤ ‖(3 / 2 : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := by
            have : z + 1 = (3 / 2 : ℂ) + (y : ℂ) * Complex.I := by simp only [z]; ring
            rw [this]; exact norm_add_le _ _
        _ = 3 / 2 + |y| := by simp [Real.norm_eq_abs]
    have hnz2 : ‖(z + 1) + 1‖ ≤ 5 / 2 + |y| := by
      calc ‖(z + 1) + 1‖ ≤ ‖(5 / 2 : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := by
            have : (z + 1) + 1 = (5 / 2 : ℂ) + (y : ℂ) * Complex.I := by simp only [z]; ring
            rw [this]; exact norm_add_le _ _
        _ = 5 / 2 + |y| := by simp [Real.norm_eq_abs]
    have hpoly : (5 / 2 + |y|) * (3 / 2 + |y|) * (1 / 2 + |y|) * Real.exp (-(Real.pi / 4) * |y|) ≤ 128 := by
      have hx : 0 ≤ (Real.pi / 4) * |y| := by positivity
      have hexp : ((Real.pi / 4) * |y|) ^ 3 / 6 + ((Real.pi / 4) * |y|) ^ 2 / 2
          + (Real.pi / 4) * |y| + 1 ≤ Real.exp ((Real.pi / 4) * |y|) := by
        have h := Real.sum_le_exp_of_nonneg hx 4
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have hpi2 : 9 < Real.pi ^ 2 := by nlinarith
      have hpi3 : 27 < Real.pi ^ 3 := by nlinarith
      have hle : (5 / 2 + |y|) * (3 / 2 + |y|) * (1 / 2 + |y|) ≤
          128 * (((Real.pi / 4) * |y|) ^ 3 / 6 + ((Real.pi / 4) * |y|) ^ 2 / 2
            + (Real.pi / 4) * |y| + 1) := by
        have hy : 0 ≤ |y| := abs_nonneg y
        have h3 : |y| ^ 3 ≤ 128 * (((Real.pi / 4) * |y|) ^ 3 / 6) := by
          have : (Real.pi / 4) ^ 3 * 128 / 6 = Real.pi ^ 3 / 3 := by ring
          nlinarith [pow_nonneg hy 3]
        have h2 : (9 / 2) * |y| ^ 2 ≤ 128 * (((Real.pi / 4) * |y|) ^ 2 / 2) := by
          nlinarith [sq_nonneg |y|]
        have h1' : (23 / 4) * |y| ≤ 128 * ((Real.pi / 4) * |y|) := by nlinarith
        nlinarith
      have hepos : 0 < Real.exp ((Real.pi / 4) * |y|) := Real.exp_pos _
      rw [show -(Real.pi / 4) * |y| = -((Real.pi / 4) * |y|) by ring, Real.exp_neg,
          ← div_eq_mul_inv, div_le_iff₀ hepos]
      nlinarith
    have hsplit : Real.exp (-(Real.pi / 2) * |y|) =
        Real.exp (-(Real.pi / 4) * |y|) * Real.exp (-(Real.pi / 4) * |y|) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖(z + 1) + 1‖ * (‖z + 1‖ * (‖z‖ * ‖Complex.Gamma z‖))
        ≤ (5 / 2 + |y|) * ((3 / 2 + |y|) * ((1 / 2 + |y|) *
            (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |y|)))) := by
          refine mul_le_mul hnz2
            (mul_le_mul hnz1
              (mul_le_mul hnz (norm_Gamma_half_add_I_mul_le y) (norm_nonneg _) (by positivity))
              (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = ((5 / 2 + |y|) * (3 / 2 + |y|) * (1 / 2 + |y|) * Real.exp (-(Real.pi / 4) * |y|))
            * (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 4) * |y|)) := by
          rw [hsplit]; ring
      _ ≤ 128 * (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 4) * |y|)) :=
          mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ = (128 * Real.sqrt (2 * Real.pi)) * Real.exp (-(Real.pi / 4) * |y|) := by ring
  have hint_exp : Integrable (fun y : ℝ => (128 * Real.sqrt (2 * Real.pi)) * Real.exp (-(Real.pi / 4) * |y|)) := by
    have ha : -(Real.pi / 4) < 0 := by linarith [Real.pi_pos]
    have hpos : IntegrableOn (fun y : ℝ => Real.exp (-(Real.pi / 4) * |y|)) (Set.Ioi 0) volume := by
      refine (integrableOn_exp_mul_Ioi ha 0).congr_fun ?_ measurableSet_Ioi
      intro y hy; dsimp only; rw [abs_of_pos (Set.mem_Ioi.mp hy)]
    have hneg : IntegrableOn (fun y : ℝ => Real.exp (-(Real.pi / 4) * |y|)) (Set.Iic 0) volume := by
      have h1 : IntegrableOn (fun y : ℝ => Real.exp ((Real.pi / 4) * y)) (Set.Iic 0) volume :=
        integrableOn_exp_mul_Iic (by positivity) 0
      refine h1.congr_fun ?_ measurableSet_Iic
      intro y hy; dsimp only; rw [abs_of_nonpos (Set.mem_Iic.mp hy)]; ring_nf
    have h1 : Integrable (fun y : ℝ => Real.exp (-(Real.pi / 4) * |y|)) := by
      rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
      exact hneg.union hpos
    exact h1.const_mul _
  exact hint_exp.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbound)

/-- Mellin transform of the infinite series `L3tInf N` for `Re s > 3`:
`mellin (L3tInf N) s = Γ(s) · L3meromorphic N s`. -/
theorem mellin_L3tInf_eq (N : ℕ) {s : ℂ} (hs : 3 < s.re) :
    mellin (L3tInf N) s = Complex.Gamma s * L3meromorphic N s := by
  have hs0 : 0 < s.re := by linarith
  have hs2 : 2 < s.re := by linarith
  let f : ℕ → ℝ → ℂ := fun n t =>
    ((t : ℝ) : ℂ) ^ (s - 1) *
      (((vaughanLambda3 N n : ℝ) : ℂ) * Complex.exp (-(((n : ℝ) * t : ℝ) : ℂ)))
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (f n) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro n
    have hcont : ContinuousOn (f n) (Set.Ioi (0 : ℝ)) := by
      refine ContinuousOn.mul ?_ (by fun_prop)
      refine ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const ?_
      intro t ht
      exact Or.inl (by simp [Set.mem_Ioi.mp ht])
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hterm_norm : ∀ n : ℕ,
      ∫⁻ t in Set.Ioi (0 : ℝ), ‖f n t‖ₑ ≤
        ENNReal.ofReal (Real.Gamma s.re * ((n : ℝ) ^ (s.re - 2))⁻¹) := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      have hz : vaughanLambda3 N 0 = 0 := by
        have h := abs_vaughanLambda3_le_sq N 0
        simpa using h
      simp [f, hz]
    · have hn : 0 < n := Nat.pos_of_ne_zero hn0
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hint_re : IntegrableOn (fun t : ℝ => t ^ (s.re - 1) * Real.exp (-((n : ℝ) * t)))
          (Set.Ioi (0 : ℝ)) volume := by
        have hval := integrable_laplaceTerm n hn s hs0
        refine IntegrableOn.congr_fun hval.norm ?_ measurableSet_Ioi
        intro t ht
        have htpos : 0 < t := Set.mem_Ioi.mp ht
        dsimp only
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos,
            show (s - 1).re = s.re - 1 by simp,
            show -(((n : ℝ) : ℂ) * (t : ℂ)) = ((-((n : ℝ) * t) : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_exp_ofReal]
      have hval_re : ∫ t in Set.Ioi (0 : ℝ), t ^ (s.re - 1) * Real.exp (-((n : ℝ) * t))
          = (n : ℝ) ^ (-s.re) * Real.Gamma s.re := by
        have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := (s.re : ℂ)) (r := (n : ℝ))
          (by simp [hs0]) hnR
        have hre := congrArg Complex.re h
        have hlhs : (∫ t in Set.Ioi (0 : ℝ), ((t : ℝ) : ℂ) ^ ((s.re : ℂ) - 1) *
              Complex.exp (-(((n : ℝ) : ℂ) * (t : ℂ)))).re =
            ∫ t in Set.Ioi (0 : ℝ), t ^ (s.re - 1) * Real.exp (-((n : ℝ) * t)) := by
          have hint_c : IntegrableOn
              (fun t : ℝ => ((t : ℝ) : ℂ) ^ ((s.re : ℂ) - 1) * Complex.exp (-(((n : ℝ) : ℂ) * (t : ℂ))))
              (Set.Ioi (0 : ℝ)) volume := by
            have h1 := integrable_laplaceTerm n hn (s.re : ℂ) (by simp [hs0])
            exact h1
          rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_c]
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          have htpos : 0 < t := Set.mem_Ioi.mp ht
          dsimp only [Complex.reCLM_apply]
          rw [show ((t : ℝ) : ℂ) ^ ((s.re : ℂ) - 1) = ((t ^ (s.re - 1) : ℝ) : ℂ) by
                rw [Complex.ofReal_cpow (le_of_lt htpos), Complex.ofReal_sub, Complex.ofReal_one],
              show -(((n : ℝ) : ℂ) * (t : ℂ)) = ((-((n : ℝ) * t) : ℝ) : ℂ) by push_cast; ring,
              ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
        have hrhs : ((1 / ((n : ℝ) : ℂ)) ^ (s.re : ℂ) * Complex.Gamma (s.re : ℂ)).re =
            (n : ℝ) ^ (-s.re) * Real.Gamma s.re := by
          have h1 : (1 / ((n : ℝ) : ℂ)) ^ (s.re : ℂ) = (((n : ℝ) ^ (-s.re) : ℝ) : ℂ) := by
            rw [show (1 : ℂ) / ((n : ℝ) : ℂ) = (((n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rw [one_div],
                ← Complex.ofReal_cpow (inv_nonneg.mpr (le_of_lt hnR)), Real.inv_rpow (le_of_lt hnR),
                Real.rpow_neg (le_of_lt hnR)]
          rw [h1, Complex.Gamma_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
        rw [hlhs, hrhs] at hre
        exact hre
      have hfn_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
          ‖f n t‖ₑ = ENNReal.ofReal (|vaughanLambda3 N n| * (t ^ (s.re - 1) * Real.exp (-((n : ℝ) * t)))) := by
        intro t ht
        have htpos : 0 < t := Set.mem_Ioi.mp ht
        rw [← ofReal_norm]
        congr 1
        dsimp only [f]
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos,
            show (s - 1).re = s.re - 1 by simp, Complex.norm_real, Real.norm_eq_abs,
            ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
        ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hfn_eq]
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_re.const_mul _)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
          have : 0 < t := ht; positivity)]
      rw [integral_const_mul, hval_re]
      refine ENNReal.ofReal_le_ofReal ?_
      have hΓ_nn : 0 ≤ Real.Gamma s.re := le_of_lt (Real.Gamma_pos_of_pos hs0)
      calc |vaughanLambda3 N n| * ((n : ℝ) ^ (-s.re) * Real.Gamma s.re)
          = Real.Gamma s.re * (|vaughanLambda3 N n| * (n : ℝ) ^ (-s.re)) := by ring
        _ ≤ Real.Gamma s.re * (((n : ℝ)) ^ 2 * (n : ℝ) ^ (-s.re)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (abs_vaughanLambda3_le_sq N n)
                (Real.rpow_nonneg (le_of_lt hnR) _)) hΓ_nn
        _ = Real.Gamma s.re * ((n : ℝ) ^ (s.re - 2))⁻¹ := by
            congr 1
            rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnR, ← Real.rpow_neg (le_of_lt hnR)]
            congr 1; ring
  have hsum_lintegral : ∑' n : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖f n t‖ₑ ≠ ⊤ := by
    have hsum_r : Summable (fun n : ℕ => Real.Gamma s.re * ((n : ℝ) ^ (s.re - 2))⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left _
    have hle : ∑' n : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖f n t‖ₑ ≤
        ∑' n : ℕ, ENNReal.ofReal (Real.Gamma s.re * ((n : ℝ) ^ (s.re - 2))⁻¹) :=
      ENNReal.tsum_le_tsum hterm_norm
    have hfin : ∑' n : ℕ, ENNReal.ofReal (Real.Gamma s.re * ((n : ℝ) ^ (s.re - 2))⁻¹) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by
        have := le_of_lt (Real.Gamma_pos_of_pos hs0); positivity) hsum_r]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hfin hle
  have htsum_eq : mellin (L3tInf N) s = ∫ t in Set.Ioi (0 : ℝ), ∑' n : ℕ, f n t := by
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have htpos : 0 < t := Set.mem_Ioi.mp ht
    simp only [smul_eq_mul, L3tInf, f, tsum_mul_left]
  rw [htsum_eq, integral_tsum hmeas hsum_lintegral]
  have hterm_eq : ∀ n : ℕ, ∫ t in Set.Ioi (0 : ℝ), f n t =
      Complex.Gamma s * (((vaughanLambda3 N n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      have hz : vaughanLambda3 N 0 = 0 := by
        have h := abs_vaughanLambda3_le_sq N 0; simpa using h
      simp [f, hz]
    · have hn : 0 < n := Nat.pos_of_ne_zero hn0
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hcongr : Set.EqOn (f n)
          (fun t : ℝ => ((vaughanLambda3 N n : ℝ) : ℂ) *
            (((t : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(((n : ℝ) : ℂ) * (t : ℂ)))))
          (Set.Ioi (0 : ℝ)) := by
        intro t _
        dsimp only [f]
        have : -(((n : ℝ) * t : ℝ) : ℂ) = -(((n : ℝ) : ℂ) * (t : ℂ)) := by push_cast; ring
        rw [this]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
          Complex.integral_cpow_mul_exp_neg_mul_Ioi hs0 hnR]
      have hinv : (((n : ℝ) : ℂ))⁻¹ ^ s = (n : ℂ) ^ (-s) := by
        rw [Complex.cpow_neg, Complex.inv_cpow_eq_ite, if_neg]
        · push_cast; rfl
        · rw [Complex.arg_ofReal_of_nonneg (le_of_lt hnR)]
          exact Real.pi_ne_zero.symm
      rw [one_div, hinv]
      ring
  simp_rw [hterm_eq, tsum_mul_left]
  rw [show (∑' n : ℕ, ((vaughanLambda3 N n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) = L3dirichletInf N s from rfl,
      L3dirichletInf_eq_meromorphic N hs2]

/-- `L3tInf N` is Mellin-convergent at `σ = 7/2`. -/
lemma mellinConvergent_L3tInf_seven_halves (N : ℕ) :
    MellinConvergent (L3tInf N) ((7 / 2 : ℝ) : ℂ) := by
  unfold MellinConvergent
  set s : ℂ := ((7 / 2 : ℝ) : ℂ)
  have hs0 : 0 < s.re := by simp [s]
  let f : ℕ → ℝ → ℂ := fun n t =>
    ((t : ℝ) : ℂ) ^ (s - 1) *
      (((vaughanLambda3 N n : ℝ) : ℂ) * Complex.exp (-(((n : ℝ) * t : ℝ) : ℂ)))
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (f n) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro n
    have hcont : ContinuousOn (f n) (Set.Ioi (0 : ℝ)) := by
      refine ContinuousOn.mul ?_ (by fun_prop)
      refine ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const ?_
      intro t ht; exact Or.inl (by simp [Set.mem_Ioi.mp ht])
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hsum_r : Summable (fun n : ℕ => Real.Gamma s.re * ((n : ℝ) ^ (s.re - 2))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by simp [s]; norm_num)).mul_left _
  have hterm_norm : ∀ n : ℕ,
      ∫⁻ t in Set.Ioi (0 : ℝ), ‖f n t‖ₑ ≤
        ENNReal.ofReal (Real.Gamma s.re * ((n : ℝ) ^ (s.re - 2))⁻¹) := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      have hz : vaughanLambda3 N 0 = 0 := by
        have h := abs_vaughanLambda3_le_sq N 0; simpa using h
      simp [f, hz]
    · have hn : 0 < n := Nat.pos_of_ne_zero hn0
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hint_re : IntegrableOn (fun t : ℝ => t ^ (s.re - 1) * Real.exp (-((n : ℝ) * t)))
          (Set.Ioi (0 : ℝ)) volume := by
        have hval := integrable_laplaceTerm n hn s hs0
        refine IntegrableOn.congr_fun hval.norm ?_ measurableSet_Ioi
        intro t ht
        have htpos : 0 < t := Set.mem_Ioi.mp ht
        dsimp only
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos,
            show (s - 1).re = s.re - 1 by simp,
            show -(((n : ℝ) : ℂ) * (t : ℂ)) = ((-((n : ℝ) * t) : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_exp_ofReal]
      have hval_re : ∫ t in Set.Ioi (0 : ℝ), t ^ (s.re - 1) * Real.exp (-((n : ℝ) * t))
          = (n : ℝ) ^ (-s.re) * Real.Gamma s.re := by
        have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := (s.re : ℂ)) (r := (n : ℝ))
          (by simp [hs0]) hnR
        have hre := congrArg Complex.re h
        have hlhs : (∫ t in Set.Ioi (0 : ℝ), ((t : ℝ) : ℂ) ^ ((s.re : ℂ) - 1) *
              Complex.exp (-(((n : ℝ) : ℂ) * (t : ℂ)))).re =
            ∫ t in Set.Ioi (0 : ℝ), t ^ (s.re - 1) * Real.exp (-((n : ℝ) * t)) := by
          have hint_c : IntegrableOn
              (fun t : ℝ => ((t : ℝ) : ℂ) ^ ((s.re : ℂ) - 1) * Complex.exp (-(((n : ℝ) : ℂ) * (t : ℂ))))
              (Set.Ioi (0 : ℝ)) volume := integrable_laplaceTerm n hn (s.re : ℂ) (by simp [hs0])
          rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_c]
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          have htpos : 0 < t := Set.mem_Ioi.mp ht
          dsimp only [Complex.reCLM_apply]
          rw [show ((t : ℝ) : ℂ) ^ ((s.re : ℂ) - 1) = ((t ^ (s.re - 1) : ℝ) : ℂ) by
                rw [Complex.ofReal_cpow (le_of_lt htpos), Complex.ofReal_sub, Complex.ofReal_one],
              show -(((n : ℝ) : ℂ) * (t : ℂ)) = ((-((n : ℝ) * t) : ℝ) : ℂ) by push_cast; ring,
              ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
        have hrhs : ((1 / ((n : ℝ) : ℂ)) ^ (s.re : ℂ) * Complex.Gamma (s.re : ℂ)).re =
            (n : ℝ) ^ (-s.re) * Real.Gamma s.re := by
          have h1 : (1 / ((n : ℝ) : ℂ)) ^ (s.re : ℂ) = (((n : ℝ) ^ (-s.re) : ℝ) : ℂ) := by
            rw [show (1 : ℂ) / ((n : ℝ) : ℂ) = (((n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rw [one_div],
                ← Complex.ofReal_cpow (inv_nonneg.mpr (le_of_lt hnR)), Real.inv_rpow (le_of_lt hnR),
                Real.rpow_neg (le_of_lt hnR)]
          rw [h1, Complex.Gamma_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
        rw [hlhs, hrhs] at hre
        exact hre
      have hfn_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
          ‖f n t‖ₑ = ENNReal.ofReal (|vaughanLambda3 N n| * (t ^ (s.re - 1) * Real.exp (-((n : ℝ) * t)))) := by
        intro t ht
        have htpos : 0 < t := Set.mem_Ioi.mp ht
        rw [← ofReal_norm]
        congr 1
        dsimp only [f]
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos,
            show (s - 1).re = s.re - 1 by simp, Complex.norm_real, Real.norm_eq_abs,
            ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
        ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hfn_eq]
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_re.const_mul _)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
          have : 0 < t := ht; positivity)]
      rw [integral_const_mul, hval_re]
      refine ENNReal.ofReal_le_ofReal ?_
      have hΓ_nn : 0 ≤ Real.Gamma s.re := le_of_lt (Real.Gamma_pos_of_pos hs0)
      calc |vaughanLambda3 N n| * ((n : ℝ) ^ (-s.re) * Real.Gamma s.re)
          = Real.Gamma s.re * (|vaughanLambda3 N n| * (n : ℝ) ^ (-s.re)) := by ring
        _ ≤ Real.Gamma s.re * (((n : ℝ)) ^ 2 * (n : ℝ) ^ (-s.re)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (abs_vaughanLambda3_le_sq N n)
                (Real.rpow_nonneg (le_of_lt hnR) _)) hΓ_nn
        _ = Real.Gamma s.re * ((n : ℝ) ^ (s.re - 2))⁻¹ := by
            congr 1
            rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnR, ← Real.rpow_neg (le_of_lt hnR)]
            congr 1; ring
  have hsum_lintegral : ∑' n : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖f n t‖ₑ ≠ ⊤ := by
    have hle : ∑' n : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖f n t‖ₑ ≤
        ∑' n : ℕ, ENNReal.ofReal (Real.Gamma s.re * ((n : ℝ) ^ (s.re - 2))⁻¹) :=
      ENNReal.tsum_le_tsum hterm_norm
    have hfin : ∑' n : ℕ, ENNReal.ofReal (Real.Gamma s.re * ((n : ℝ) ^ (s.re - 2))⁻¹) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by
        have := le_of_lt (Real.Gamma_pos_of_pos hs0); positivity) hsum_r]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hfin hle
  have hint_tsum : IntegrableOn (fun t : ℝ => ∑' n : ℕ, f n t) (Set.Ioi (0 : ℝ)) volume := by
    refine ⟨AEStronglyMeasurable.tsum hmeas, ?_⟩
    unfold HasFiniteIntegral
    calc ∫⁻ t in Set.Ioi (0 : ℝ), ‖∑' n : ℕ, f n t‖ₑ
        ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ∑' n : ℕ, ‖f n t‖ₑ :=
          lintegral_mono fun t => enorm_tsum_le_tsum_enorm
      _ = ∑' n : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖f n t‖ₑ :=
          lintegral_tsum fun n => (hmeas n).enorm
      _ < ⊤ := lt_top_iff_ne_top.mpr hsum_lintegral
  refine hint_tsum.congr_fun ?_ measurableSet_Ioi
  intro t _
  simp only [smul_eq_mul, L3tInf, f, tsum_mul_left]

/-- Unconditional Mellin inversion for `L3tInf N` along `Re s = 7/2`:
`mellinInv (7/2) (fun s => Γ(s) · L3meromorphic N s) t = L3tInf N t` for every `t > 0`. -/
theorem mellinInv_L3tInf_seven_halves (N : ℕ) {t : ℝ} (ht : 0 < t) :
    mellinInv (7 / 2 : ℝ) (fun s : ℂ => Complex.Gamma s * L3meromorphic N s) t = L3tInf N t := by
  have hbound_series : Summable (fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hterm_le : ∀ n : ℕ, ∀ y : ℝ,
      ‖((vaughanLambda3 N n : ℝ) : ℂ) *
        (n : ℂ) ^ (-(((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    intro n y
    by_cases hn0 : n = 0
    · subst hn0
      have hz : vaughanLambda3 N 0 = 0 := by
        have h := abs_vaughanLambda3_le_sq N 0; simpa using h
      simp [hz]
    · have hn : 0 < n := Nat.pos_of_ne_zero hn0
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast_cpow_of_pos hn]
      have hre : (-(((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re = -(7 / 2 : ℝ) := by simp
      rw [hre]
      calc |vaughanLambda3 N n| * (n : ℝ) ^ (-(7 / 2 : ℝ))
          ≤ ((n : ℝ)) ^ 2 * (n : ℝ) ^ (-(7 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (abs_vaughanLambda3_le_sq N n)
              (Real.rpow_nonneg (le_of_lt hnR) _)
        _ = (n : ℝ) ^ ((2 : ℝ) + (-(7 / 2 : ℝ))) := by
            rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnR]; norm_num
        _ = ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← Real.rpow_neg (le_of_lt hnR)]; congr 1; norm_num
  have hcont_L3 : Continuous (fun y : ℝ =>
      L3dirichletInf N (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    unfold L3dirichletInf
    refine continuous_tsum (u := fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹)
      (fun n => ?_) hbound_series hterm_le
    by_cases hn0 : n = 0
    · subst hn0
      have hz : vaughanLambda3 N 0 = 0 := by
        have h := abs_vaughanLambda3_le_sq N 0; simpa using h
      simp [hz]; exact continuous_const
    · have hn : 0 < n := Nat.pos_of_ne_zero hn0
      refine continuous_const.mul ?_
      refine Continuous.cpow continuous_const
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg) ?_
      intro _; exact Or.inl (by simp; exact_mod_cast hn)
  have hcont_Γ : Continuous (fun y : ℝ =>
      Complex.Gamma (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hne : ∀ n : ℕ, (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) ≠ -(n : ℂ) := by
      intro n h; have hre := congrArg Complex.re h; simp at hre; linarith
    exact ContinuousAt.comp (g := Complex.Gamma)
      (f := fun y : ℝ => ((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)
      (Complex.differentiableAt_Gamma _ hne).continuousAt (by fun_prop)
  set B : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹
  have hB : ∀ y : ℝ, ‖L3dirichletInf N (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B := by
    intro y
    unfold L3dirichletInf
    calc ‖∑' n : ℕ, ((vaughanLambda3 N n : ℝ) : ℂ) *
            (n : ℂ) ^ (-(((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖
        ≤ ∑' n : ℕ, ‖((vaughanLambda3 N n : ℝ) : ℂ) *
            (n : ℂ) ^ (-(((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ :=
          norm_tsum_le_tsum_norm (hbound_series.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hterm_le n y))
      _ ≤ B := Summable.tsum_le_tsum (fun n => hterm_le n y)
          (hbound_series.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hterm_le n y))
          hbound_series
  have hV_mero : VerticalIntegrable (fun s : ℂ => Complex.Gamma s * L3meromorphic N s) (7 / 2 : ℝ) := by
    have hV_dir : VerticalIntegrable (fun s : ℂ => Complex.Gamma s * L3dirichletInf N s) (7 / 2 : ℝ) := by
      have hdom : Integrable (fun y : ℝ =>
          B * ‖Complex.Gamma (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖) :=
        verticalIntegrable_Gamma_seven_halves.norm.const_mul B
      refine hdom.mono' (hcont_Γ.mul hcont_L3).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _)
    refine hV_dir.congr ?_
    filter_upwards with y
    have hre : 2 < (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I).re := by simp; norm_num
    rw [L3dirichletInf_eq_meromorphic N hre]
  have hV_mellin : VerticalIntegrable (mellin (L3tInf N)) (7 / 2 : ℝ) := by
    refine hV_mero.congr ?_
    filter_upwards with y
    have hre : 3 < (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I).re := by simp; norm_num
    exact (mellin_L3tInf_eq N hre).symm
  have hinv := mellinInv_mellin_eq (7 / 2 : ℝ) (L3tInf N) ht
    (mellinConvergent_L3tInf_seven_halves N) hV_mellin (continuousAt_L3tInf N ht)
  have hcongr : mellinInv (7 / 2 : ℝ) (fun s : ℂ => Complex.Gamma s * L3meromorphic N s) t
      = mellinInv (7 / 2 : ℝ) (mellin (L3tInf N)) t := by
    unfold mellinInv
    congr 1
    refine integral_congr_ae ?_
    filter_upwards with y
    have hre : 3 < (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I).re := by simp; norm_num
    rw [mellin_L3tInf_eq N hre]
  rw [hcongr, hinv]

/-- Exact representation of `L3t N t` as the Mellin inverse of `Γ(s) · L3meromorphic N s` along
`Re s = 7/2` minus the exponentially small truncation tail `L3tTail N t`. -/
theorem L3t_eq_mellinInv_meromorphic_sub_tail (N : ℕ) {t : ℝ} (ht : 0 < t) :
    L3t N t = mellinInv (7 / 2 : ℝ) (fun s : ℂ => Complex.Gamma s * L3meromorphic N s) t - L3tTail N t := by
  rw [mellinInv_L3tInf_seven_halves N ht, L3tInf_eq_L3t_add_tail N ht]
  ring

/-! ## Residue harvesting for Proposition 18.1 via `rectBoundary` -/

/-- The Mellin integrand `w ↦ Γ(w) · L3meromorphic N w · t^{-w}` of Proposition 18.1. -/
def L3mellinIntegrand (N : ℕ) (t : ℝ) (w : ℂ) : ℂ :=
  Complex.Gamma w * L3meromorphic N w * ((t : ℝ) : ℂ) ^ (-w)

/-- Explicit pole part of `L3mellinIntegrand N t` inside a rectangle containing `w = 1`,
`w = ρ ∈ zetaZerosN N`, and `w = -j` (`0 ≤ j ≤ J`):
each simple pole has residue matching the corresponding term of Proposition 18.1. -/
def L3mellinPolePart (N J : ℕ) (t : ℝ) (w : ℂ) : ℂ :=
  L3mean N t * (1 / (w - 1))
  + ∑ ρ ∈ zetaZerosN N, (omegaRho ρ * ((t : ℝ) : ℂ) ^ (-ρ)) * (1 / (w - ρ))
  + ∑ j ∈ Finset.range (J + 1),
      ((-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (L3moment N j : ℂ)) * (1 / (w - (-(j : ℂ))))

private lemma rectBoundary_mul_inv_sub_eq (c z : ℂ) {a b T : ℝ}
    (ha : a < z.re) (hb : z.re < b) (hT1 : -T < z.im) (hT2 : z.im < T) :
    rectBoundary (fun w => c * (1 / (w - z))) a b T = (2 * Real.pi * Complex.I) * c := by
  have hsmul := rectBoundary_smul c (fun w => 1 / (w - z)) a b T
  have hinv := rectBoundary_inv_sub_complex_eq_two_pi_I z ha hb hT1 hT2
  simp only [smul_eq_mul] at hsmul
  rw [hsmul, hinv]; ring

/-- Exact rectangle boundary integral of `L3mellinPolePart N J t`:
when `[a, b] × [-T, T]` encloses `1`, all `ρ ∈ zetaZerosN N`, and all `-j` (`0 ≤ j ≤ J`),
`rectBoundary (L3mellinPolePart N J t) a b T = 2πi · (L3mean + L3zeroSumN + L3momentPartial)`. -/
theorem rectBoundary_L3mellinPolePart_eq (N J : ℕ) (t : ℝ) {a b T : ℝ}
    (ha1 : a < 1) (hb1 : 1 < b) (hT : 0 < T)
    (hzeros : ∀ ρ ∈ zetaZerosN N, a < ρ.re ∧ ρ.re < b ∧ |ρ.im| < T)
    (hmom : ∀ j ∈ Finset.range (J + 1), a < -(j : ℝ)) :
    rectBoundary (L3mellinPolePart N J t) a b T =
      (2 * Real.pi * Complex.I) * (L3mean N t + L3zeroSumN N t + L3momentPartial N J t) := by
  let g1 : ℂ → ℂ := fun w => L3mean N t * (1 / (w - 1))
  let g2 : ℂ → ℂ := fun w => ∑ ρ ∈ zetaZerosN N, (omegaRho ρ * ((t : ℝ) : ℂ) ^ (-ρ)) * (1 / (w - ρ))
  let g3 : ℂ → ℂ := fun w => ∑ j ∈ Finset.range (J + 1),
      ((-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (L3moment N j : ℂ)) * (1 / (w - (-(j : ℂ))))
  have hint_pole : ∀ (c z : ℂ), a < z.re → z.re < b → -T < z.im → z.im < T →
      IntervalIntegrable (fun x : ℝ => c * (1 / ((x : ℂ) + (-T) * Complex.I - z))) volume a b ∧
      IntervalIntegrable (fun x : ℝ => c * (1 / ((x : ℂ) + T * Complex.I - z))) volume a b ∧
      IntervalIntegrable (fun y : ℝ => c * (1 / ((b : ℂ) + (y : ℂ) * Complex.I - z))) volume (-T) T ∧
      IntervalIntegrable (fun y : ℝ => c * (1 / ((a : ℂ) + (y : ℂ) * Complex.I - z))) volume (-T) T := by
    intro c z hza hzb hz1 hz2
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ContinuousOn.intervalIntegrable (ContinuousOn.mul continuousOn_const
        (ContinuousOn.div continuousOn_const (by fun_prop) fun x _ h => ?_))
      have him := congrArg Complex.im h; simp at him; linarith
    · refine ContinuousOn.intervalIntegrable (ContinuousOn.mul continuousOn_const
        (ContinuousOn.div continuousOn_const (by fun_prop) fun x _ h => ?_))
      have him := congrArg Complex.im h; simp at him; linarith
    · refine ContinuousOn.intervalIntegrable (ContinuousOn.mul continuousOn_const
        (ContinuousOn.div continuousOn_const (by fun_prop) fun y _ h => ?_))
      have hre := congrArg Complex.re h; simp at hre; linarith
    · refine ContinuousOn.intervalIntegrable (ContinuousOn.mul continuousOn_const
        (ContinuousOn.div continuousOn_const (by fun_prop) fun y _ h => ?_))
      have hre := congrArg Complex.re h; simp at hre; linarith
  have hp1 := hint_pole (L3mean N t) 1 (by simp [ha1]) (by simp [hb1])
    (by simp [hT]) (by simp [hT])
  have hp2 : ∀ ρ ∈ zetaZerosN N,
      IntervalIntegrable (fun x : ℝ => (omegaRho ρ * ((t : ℝ) : ℂ) ^ (-ρ)) *
        (1 / ((x : ℂ) + (-T) * Complex.I - ρ))) volume a b ∧
      IntervalIntegrable (fun x : ℝ => (omegaRho ρ * ((t : ℝ) : ℂ) ^ (-ρ)) *
        (1 / ((x : ℂ) + T * Complex.I - ρ))) volume a b ∧
      IntervalIntegrable (fun y : ℝ => (omegaRho ρ * ((t : ℝ) : ℂ) ^ (-ρ)) *
        (1 / ((b : ℂ) + (y : ℂ) * Complex.I - ρ))) volume (-T) T ∧
      IntervalIntegrable (fun y : ℝ => (omegaRho ρ * ((t : ℝ) : ℂ) ^ (-ρ)) *
        (1 / ((a : ℂ) + (y : ℂ) * Complex.I - ρ))) volume (-T) T := by
    intro ρ hρ
    obtain ⟨hρa, hρb, hρim⟩ := hzeros ρ hρ
    exact hint_pole _ ρ hρa hρb (by linarith [(abs_lt.mp hρim).1]) (by linarith [(abs_lt.mp hρim).2])
  have hp3 : ∀ j ∈ Finset.range (J + 1),
      IntervalIntegrable (fun x : ℝ => ((-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (L3moment N j : ℂ)) *
        (1 / ((x : ℂ) + (-T) * Complex.I - (-(j : ℂ))))) volume a b ∧
      IntervalIntegrable (fun x : ℝ => ((-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (L3moment N j : ℂ)) *
        (1 / ((x : ℂ) + T * Complex.I - (-(j : ℂ))))) volume a b ∧
      IntervalIntegrable (fun y : ℝ => ((-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (L3moment N j : ℂ)) *
        (1 / ((b : ℂ) + (y : ℂ) * Complex.I - (-(j : ℂ))))) volume (-T) T ∧
      IntervalIntegrable (fun y : ℝ => ((-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (L3moment N j : ℂ)) *
        (1 / ((a : ℂ) + (y : ℂ) * Complex.I - (-(j : ℂ))))) volume (-T) T := by
    intro j hj
    exact hint_pole _ (-(j : ℂ)) (by simpa using hmom j hj)
      (by simp; have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith)
      (by simp [hT]) (by simp [hT])
  have h1 : rectBoundary g1 a b T = (2 * Real.pi * Complex.I) * L3mean N t :=
    rectBoundary_mul_inv_sub_eq (L3mean N t) 1 (by simp [ha1]) (by simp [hb1])
      (by simp [hT]) (by simp [hT])
  have h2 : rectBoundary g2 a b T = (2 * Real.pi * Complex.I) * L3zeroSumN N t := by
    change rectBoundary (fun w => ∑ ρ ∈ zetaZerosN N, (omegaRho ρ * ((t : ℝ) : ℂ) ^ (-ρ)) * (1 / (w - ρ))) a b T = _
    rw [rectBoundary_finset_sum _ _ _ _ _
      (fun ρ hρ => (hp2 ρ hρ).1) (fun ρ hρ => (hp2 ρ hρ).2.1)
      (fun ρ hρ => (hp2 ρ hρ).2.2.1) (fun ρ hρ => (hp2 ρ hρ).2.2.2)]
    unfold L3zeroSumN
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    obtain ⟨hρa, hρb, hρim⟩ := hzeros ρ hρ
    exact rectBoundary_mul_inv_sub_eq _ ρ hρa hρb
      (by linarith [(abs_lt.mp hρim).1]) (by linarith [(abs_lt.mp hρim).2])
  have h3 : rectBoundary g3 a b T = (2 * Real.pi * Complex.I) * L3momentPartial N J t := by
    change rectBoundary (fun w => ∑ j ∈ Finset.range (J + 1),
      ((-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (L3moment N j : ℂ)) * (1 / (w - (-(j : ℂ))))) a b T = _
    rw [rectBoundary_finset_sum _ _ _ _ _
      (fun j hj => (hp3 j hj).1) (fun j hj => (hp3 j hj).2.1)
      (fun j hj => (hp3 j hj).2.2.1) (fun j hj => (hp3 j hj).2.2.2)]
    unfold L3momentPartial
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    exact rectBoundary_mul_inv_sub_eq _ (-(j : ℂ)) (by simpa using hmom j hj)
      (by simp; have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith)
      (by simp [hT]) (by simp [hT])
  have hsum2_int :
      IntervalIntegrable (fun x : ℝ => g2 ((x : ℂ) + (-T) * Complex.I)) volume a b ∧
      IntervalIntegrable (fun x : ℝ => g2 ((x : ℂ) + T * Complex.I)) volume a b ∧
      IntervalIntegrable (fun y : ℝ => g2 ((b : ℂ) + (y : ℂ) * Complex.I)) volume (-T) T ∧
      IntervalIntegrable (fun y : ℝ => g2 ((a : ℂ) + (y : ℂ) * Complex.I)) volume (-T) T :=
    ⟨(IntervalIntegrable.sum (zetaZerosN N) (fun ρ hρ => (hp2 ρ hρ).1)).congr (fun _ _ => by simp [g2, Finset.sum_apply]),
     (IntervalIntegrable.sum (zetaZerosN N) (fun ρ hρ => (hp2 ρ hρ).2.1)).congr (fun _ _ => by simp [g2, Finset.sum_apply]),
     (IntervalIntegrable.sum (zetaZerosN N) (fun ρ hρ => (hp2 ρ hρ).2.2.1)).congr (fun _ _ => by simp [g2, Finset.sum_apply]),
     (IntervalIntegrable.sum (zetaZerosN N) (fun ρ hρ => (hp2 ρ hρ).2.2.2)).congr (fun _ _ => by simp [g2, Finset.sum_apply])⟩
  have hsum3_int :
      IntervalIntegrable (fun x : ℝ => g3 ((x : ℂ) + (-T) * Complex.I)) volume a b ∧
      IntervalIntegrable (fun x : ℝ => g3 ((x : ℂ) + T * Complex.I)) volume a b ∧
      IntervalIntegrable (fun y : ℝ => g3 ((b : ℂ) + (y : ℂ) * Complex.I)) volume (-T) T ∧
      IntervalIntegrable (fun y : ℝ => g3 ((a : ℂ) + (y : ℂ) * Complex.I)) volume (-T) T :=
    ⟨(IntervalIntegrable.sum (Finset.range (J + 1)) (fun j hj => (hp3 j hj).1)).congr (fun _ _ => by simp [g3, Finset.sum_apply]),
     (IntervalIntegrable.sum (Finset.range (J + 1)) (fun j hj => (hp3 j hj).2.1)).congr (fun _ _ => by simp [g3, Finset.sum_apply]),
     (IntervalIntegrable.sum (Finset.range (J + 1)) (fun j hj => (hp3 j hj).2.2.1)).congr (fun _ _ => by simp [g3, Finset.sum_apply]),
     (IntervalIntegrable.sum (Finset.range (J + 1)) (fun j hj => (hp3 j hj).2.2.2)).congr (fun _ _ => by simp [g3, Finset.sum_apply])⟩
  have hadd1 := rectBoundary_add (g1 + g2) g3 a b T
    (hp1.1.add hsum2_int.1) (hp1.2.1.add hsum2_int.2.1)
    (hp1.2.2.1.add hsum2_int.2.2.1) (hp1.2.2.2.add hsum2_int.2.2.2)
    hsum3_int.1 hsum3_int.2.1 hsum3_int.2.2.1 hsum3_int.2.2.2
  have hadd2 := rectBoundary_add g1 g2 a b T
    hp1.1 hp1.2.1 hp1.2.2.1 hp1.2.2.2
    hsum2_int.1 hsum2_int.2.1 hsum2_int.2.2.1 hsum2_int.2.2.2
  change rectBoundary ((g1 + g2) + g3) a b T = _
  rw [hadd1, hadd2, h1, h2, h3]
  ring

/-- Vertical segment integral `i ∫_{-T}^T Γ(σ+iy) L₃(σ+iy) t^{-(σ+iy)} dy`. -/
def L3vertSeg (N : ℕ) (t σ T : ℝ) : ℂ :=
  Complex.I * ∫ y : ℝ in (-T)..T, L3mellinIntegrand N t ((σ : ℂ) + (y : ℂ) * Complex.I)

/-- Horizontal segment integral `∫_a^b Γ(x+ih) L₃(x+ih) t^{-(x+ih)} dx`. -/
def L3horizSeg (N : ℕ) (t a b h : ℝ) : ℂ :=
  ∫ x : ℝ in a..b, L3mellinIntegrand N t ((x : ℂ) + (h : ℂ) * Complex.I)

lemma rectBoundary_L3mellinIntegrand_eq_segs (N : ℕ) (t a b T : ℝ) :
    rectBoundary (L3mellinIntegrand N t) a b T =
      L3horizSeg N t a b (-T) - L3horizSeg N t a b T
        + L3vertSeg N t b T - L3vertSeg N t a T := by
  unfold rectBoundary L3horizSeg L3vertSeg
  simp only [smul_eq_mul, Complex.ofReal_neg]

/-- As `T → ∞`, `(2πi)⁻¹ · L3vertSeg N t (7/2) T → L3tInf N t` for every `t > 0`. -/
theorem tendsto_L3vertSeg_seven_halves (N : ℕ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun T : ℝ => (2 * Real.pi * Complex.I)⁻¹ * L3vertSeg N t (7 / 2 : ℝ) T)
      atTop (nhds (L3tInf N t)) := by
  have hint_fn : Integrable (fun y : ℝ =>
      L3mellinIntegrand N t (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) volume := by
    have hV_mero : VerticalIntegrable (fun s : ℂ => Complex.Gamma s * L3meromorphic N s) (7 / 2 : ℝ) := by
      have hbound_series : Summable (fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
        Real.summable_nat_rpow_inv.mpr (by norm_num)
      have hterm_le : ∀ n : ℕ, ∀ y : ℝ,
          ‖((vaughanLambda3 N n : ℝ) : ℂ) *
            (n : ℂ) ^ (-(((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ ≤
            ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        intro n y
        by_cases hn0 : n = 0
        · subst hn0
          have hz : vaughanLambda3 N 0 = 0 := by
            have h := abs_vaughanLambda3_le_sq N 0; simpa using h
          simp [hz]
        · have hn : 0 < n := Nat.pos_of_ne_zero hn0
          have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_natCast_cpow_of_pos hn]
          have hre : (-(((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re = -(7 / 2 : ℝ) := by simp
          rw [hre]
          calc |vaughanLambda3 N n| * (n : ℝ) ^ (-(7 / 2 : ℝ))
              ≤ ((n : ℝ)) ^ 2 * (n : ℝ) ^ (-(7 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_right (abs_vaughanLambda3_le_sq N n)
                  (Real.rpow_nonneg (le_of_lt hnR) _)
            _ = (n : ℝ) ^ ((2 : ℝ) + (-(7 / 2 : ℝ))) := by
                rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnR]; norm_num
            _ = ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
                rw [← Real.rpow_neg (le_of_lt hnR)]; congr 1; norm_num
      have hcont_L3 : Continuous (fun y : ℝ =>
          L3dirichletInf N (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
        unfold L3dirichletInf
        refine continuous_tsum (u := fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹)
          (fun n => ?_) hbound_series hterm_le
        by_cases hn0 : n = 0
        · subst hn0
          have hz : vaughanLambda3 N 0 = 0 := by
            have h := abs_vaughanLambda3_le_sq N 0; simpa using h
          simp [hz]; exact continuous_const
        · have hn : 0 < n := Nat.pos_of_ne_zero hn0
          refine continuous_const.mul ?_
          refine Continuous.cpow continuous_const
            ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg) ?_
          intro _; exact Or.inl (by simp; exact_mod_cast hn)
      have hcont_Γ : Continuous (fun y : ℝ =>
          Complex.Gamma (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
        refine continuous_iff_continuousAt.mpr fun y => ?_
        have hne : ∀ n : ℕ, (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) ≠ -(n : ℂ) := by
          intro n h; have hre := congrArg Complex.re h; simp at hre; linarith
        exact ContinuousAt.comp (g := Complex.Gamma)
          (f := fun y : ℝ => ((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)
          (Complex.differentiableAt_Gamma _ hne).continuousAt (by fun_prop)
      set B : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹
      have hB : ∀ y : ℝ, ‖L3dirichletInf N (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B := by
        intro y
        unfold L3dirichletInf
        calc ‖∑' n : ℕ, ((vaughanLambda3 N n : ℝ) : ℂ) *
                (n : ℂ) ^ (-(((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖
            ≤ ∑' n : ℕ, ‖((vaughanLambda3 N n : ℝ) : ℂ) *
                (n : ℂ) ^ (-(((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ :=
              norm_tsum_le_tsum_norm (hbound_series.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hterm_le n y))
          _ ≤ B := Summable.tsum_le_tsum (fun n => hterm_le n y)
              (hbound_series.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hterm_le n y))
              hbound_series
      have hV_dir : VerticalIntegrable (fun s : ℂ => Complex.Gamma s * L3dirichletInf N s) (7 / 2 : ℝ) := by
        have hdom : Integrable (fun y : ℝ =>
            B * ‖Complex.Gamma (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖) :=
          verticalIntegrable_Gamma_seven_halves.norm.const_mul B
        refine hdom.mono' (hcont_Γ.mul hcont_L3).aestronglyMeasurable
          (Filter.Eventually.of_forall fun y => ?_)
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _)
      refine hV_dir.congr ?_
      filter_upwards with y
      have hre : 2 < (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I).re := by simp; norm_num
      rw [L3dirichletInf_eq_meromorphic N hre]
    have hcont_t : Continuous (fun y : ℝ => ((t : ℝ) : ℂ) ^ (-(((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
      refine Continuous.cpow continuous_const
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg) ?_
      intro _; exact Or.inl (by simp [ht])
    have hdom : Integrable (fun y : ℝ =>
        t ^ (-(7 / 2 : ℝ)) * ‖Complex.Gamma (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)
          * L3meromorphic N (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖) volume :=
      hV_mero.norm.const_mul (t ^ (-(7 / 2 : ℝ)))
    refine hdom.mono' (hV_mero.aestronglyMeasurable.mul hcont_t.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => ?_)
    unfold L3mellinIntegrand
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, mul_comm]
    have hre : (-(((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re = -(7 / 2 : ℝ) := by simp
    rw [hre]
  have htend := intervalIntegral_tendsto_integral hint_fn tendsto_neg_atTop_atBot tendsto_id
  have hmul := htend.const_mul ((2 * Real.pi : ℂ)⁻¹)
  have heq_lim : (2 * Real.pi : ℂ)⁻¹ *
      (∫ y : ℝ, L3mellinIntegrand N t (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) = L3tInf N t := by
    rw [← mellinInv_L3tInf_seven_halves N ht]
    unfold mellinInv L3mellinIntegrand
    simp only [smul_eq_mul, one_div, Complex.real_smul]
    push_cast
    refine congrArg ((2 * (Real.pi : ℂ))⁻¹ * ·) (integral_congr_ae ?_)
    filter_upwards with y
    ring
  rw [heq_lim] at hmul
  refine hmul.congr ?_
  intro T
  unfold L3vertSeg
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  simp only [id_eq]
  field_simp [hpi, hI]
  refine intervalIntegral.integral_congr fun y _ => ?_
  congr 1; ring

/-- Exact contour-shift decomposition of `L3strictRemN N J t`: whenever the rectangle
`[a, 7/2] × [-T, T]` captures exactly the residues `L3mean + L3zeroSumN + L3momentPartial`,
`L3strictRemN N J t` equals the left vertical segment, horizontal segments, right-tail truncation
error, and `-L3tTail N t`. -/
theorem L3strictRemN_eq_of_rectBoundary (N J : ℕ) {t a T : ℝ} (ht : 0 < t)
    (hrect : rectBoundary (L3mellinIntegrand N t) a (7 / 2 : ℝ) T =
      (2 * Real.pi * Complex.I) * (L3mean N t + L3zeroSumN N t + L3momentPartial N J t)) :
    L3strictRemN N J t =
      (2 * Real.pi * Complex.I)⁻¹ *
          (L3vertSeg N t a T - L3horizSeg N t a (7 / 2 : ℝ) (-T) + L3horizSeg N t a (7 / 2 : ℝ) T)
        + (L3tInf N t - (2 * Real.pi * Complex.I)⁻¹ * L3vertSeg N t (7 / 2 : ℝ) T)
        - L3tTail N t := by
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hseg := rectBoundary_L3mellinIntegrand_eq_segs N t a (7 / 2 : ℝ) T
  rw [hseg] at hrect
  have hsum : L3mean N t + L3zeroSumN N t + L3momentPartial N J t =
      (2 * Real.pi * Complex.I)⁻¹ *
        (L3horizSeg N t a (7 / 2 : ℝ) (-T) - L3horizSeg N t a (7 / 2 : ℝ) T
          + L3vertSeg N t (7 / 2 : ℝ) T - L3vertSeg N t a T) := by
    apply eq_of_sub_eq_zero
    have h := congrArg (fun z => (2 * Real.pi * Complex.I)⁻¹ * z) hrect
    rw [inv_mul_cancel_left₀ h2piI] at h
    rw [h]
    ring
  unfold L3strictRemN
  rw [show L3momentPartial N J t + L3mean N t + L3zeroSumN N t
      = L3mean N t + L3zeroSumN N t + L3momentPartial N J t by ring,
      hsum, show L3t N t = L3tInf N t - L3tTail N t by
        rw [L3tInf_eq_L3t_add_tail N ht]; ring]
  ring

/-! ## Gamma function bounds on the vertical strip `1/2 ≤ Re z ≤ 7/2` -/

lemma norm_Gamma_le_real_Gamma (s : ℂ) (hs : 0 < s.re) : ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : (0 : ℝ) < x := Set.mem_Ioi.mp hx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  simp

private lemma norm_Gamma_half_add_I_mul (y : ℝ) :
    ‖Complex.Gamma ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |y|) := by
  set z : ℂ := (1 / 2 : ℂ) + (y : ℂ) * Complex.I
  have h1sub : (1 : ℂ) - z = starRingEnd ℂ z := by
    apply Complex.ext <;> simp [z] <;> ring
  have hprod : Complex.Gamma z * Complex.Gamma (1 - z) = (Real.pi : ℂ) / Complex.sin (Real.pi * z) :=
    Complex.Gamma_mul_Gamma_one_sub z
  have hnorm_lhs : ‖Complex.Gamma z * Complex.Gamma (1 - z)‖ = ‖Complex.Gamma z‖ ^ 2 := by
    rw [h1sub, Complex.Gamma_conj, norm_mul, Complex.norm_conj, sq]
  have hsin : Complex.sin (Real.pi * z) = Complex.cosh ((Real.pi * y : ℝ) : ℂ) := by
    have hz : (Real.pi : ℂ) * z = (Real.pi / 2 : ℂ) + ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
      simp [z]; push_cast; ring
    rw [hz, Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two,
      one_mul, zero_mul, add_zero, Complex.cos_mul_I]
  have hcosh_pos : 0 < Real.cosh (Real.pi * y) := Real.cosh_pos _
  have hnorm_rhs : ‖(Real.pi : ℂ) / Complex.sin (Real.pi * z)‖ = Real.pi / Real.cosh (Real.pi * y) := by
    rw [hsin, ← Complex.ofReal_cosh, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hcosh_pos.le]
  have hsq : ‖Complex.Gamma z‖ ^ 2 = Real.pi / Real.cosh (Real.pi * y) := by
    rw [← hnorm_lhs, hprod, hnorm_rhs]
  have hcosh_ge : Real.exp (Real.pi * |y|) / 2 ≤ Real.cosh (Real.pi * y) := by
    rw [Real.cosh_eq]
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
      linarith [Real.exp_pos (-(Real.pi * y))]
    · rw [abs_of_nonpos hy, mul_neg]
      linarith [Real.exp_pos (Real.pi * y)]
  have hsq_le : ‖Complex.Gamma z‖ ^ 2 ≤ 2 * Real.pi * Real.exp (-(Real.pi * |y|)) := by
    rw [hsq]
    have h1 : Real.pi / Real.cosh (Real.pi * y) ≤ Real.pi / (Real.exp (Real.pi * |y|) / 2) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hcosh_ge
    refine h1.trans_eq ?_
    rw [div_div_eq_mul_div, mul_comm Real.pi 2, div_eq_mul_inv, ← Real.exp_neg]
  have hsq_eq : (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |y|)) ^ 2 =
      2 * Real.pi * Real.exp (-(Real.pi * |y|)) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  nlinarith [norm_nonneg (Complex.Gamma z),
    mul_nonneg (Real.sqrt_nonneg (2 * Real.pi)) (Real.exp_pos (-(Real.pi / 2) * |y|)).le]

private lemma norm_cos_le_exp_abs_im (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (w * Complex.I)‖ = Real.exp (-w.im) := by
    rw [Complex.norm_exp]; simp
  have h2 : ‖Complex.exp (-w * Complex.I)‖ = Real.exp w.im := by
    rw [Complex.norm_exp]; simp
  calc ‖(Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)) / 2‖
      = ‖Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)‖ / 2 := by
        rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (w * Complex.I)‖ + ‖Complex.exp (-w * Complex.I)‖) / 2 :=
        div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _ = (Real.exp (-w.im) + Real.exp w.im) / 2 := by rw [h1, h2]
    _ ≤ (Real.exp |w.im| + Real.exp |w.im|) / 2 := by
        gcongr
        · exact neg_le_abs w.im
        · exact le_abs_self w.im
    _ = Real.exp |w.im| := by ring

private lemma norm_cos_ge_quarter_exp_abs_im {w : ℂ} (hw : Real.pi / 4 ≤ |w.im|) :
    (1 / 4 : ℝ) * Real.exp |w.im| ≤ ‖Complex.cos w‖ := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (w * Complex.I)‖ = Real.exp (-w.im) := by
    rw [Complex.norm_exp]; simp
  have h2 : ‖Complex.exp (-w * Complex.I)‖ = Real.exp w.im := by
    rw [Complex.norm_exp]; simp
  have hrev : |Real.exp (-w.im) - Real.exp w.im| ≤
      ‖Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)‖ := by
    have h := abs_norm_sub_norm_le (Complex.exp (w * Complex.I)) (-Complex.exp (-w * Complex.I))
    rw [h1, norm_neg, h2, sub_neg_eq_add] at h
    exact h
  have habs_diff : |Real.exp (-w.im) - Real.exp w.im| = Real.exp |w.im| - Real.exp (-|w.im|) := by
    rcases le_total 0 w.im with h | h
    · rw [abs_of_nonneg h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
    · rw [abs_of_nonpos h, neg_neg, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
  have hexp_ratio : Real.exp (-|w.im|) ≤ (1 / 2 : ℝ) * Real.exp |w.im| := by
    have h2w : Real.pi / 2 ≤ 2 * |w.im| := by linarith
    have h15 : (1 : ℝ) ≤ 2 * |w.im| := by linarith [Real.pi_gt_three]
    have h2le : (2 : ℝ) ≤ Real.exp (2 * |w.im|) := by
      calc (2 : ℝ) = 1 + 1 := by norm_num
        _ ≤ 1 + 2 * |w.im| := by linarith
        _ ≤ Real.exp (2 * |w.im|) := by linarith [Real.add_one_le_exp (2 * |w.im|)]
    have hmul : Real.exp (-|w.im|) * Real.exp (2 * |w.im|) = Real.exp |w.im| := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith [Real.exp_pos (-|w.im|)]
  calc (1 / 4 : ℝ) * Real.exp |w.im|
      ≤ (Real.exp |w.im| - Real.exp (-|w.im|)) / 2 := by linarith
    _ = |Real.exp (-w.im) - Real.exp w.im| / 2 := by rw [habs_diff]
    _ ≤ ‖Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)‖ / 2 :=
        div_le_div_of_nonneg_right hrev (by norm_num)
    _ = ‖(Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)) / 2‖ := by
        rw [norm_div, Complex.norm_ofNat]

lemma norm_Gamma_strip_le (z : ℂ) (h1 : (1 / 2 : ℝ) ≤ z.re) (h2 : z.re ≤ (7 / 2 : ℝ))
    (h3 : 1 ≤ |z.im|) :
    ‖Complex.Gamma z‖ ≤ 512 * Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 4) * |z.im|) := by
  let F : ℂ → ℂ := fun w => Complex.Gamma w * Complex.cos ((Real.pi / 4 : ℂ) * w)
  let C : ℝ := 128 * Real.sqrt (2 * Real.pi)
  have hC_pos : 0 < C := by positivity
  have hdiff_on : DiffContOnCl ℂ F (Complex.re ⁻¹' Set.Ioo (1 / 2 : ℝ) (7 / 2 : ℝ)) := by
    have hdiff : DifferentiableOn ℂ F {w : ℂ | 0 < w.re} := by
      intro w hw
      have hne : ∀ n : ℕ, w ≠ -(n : ℂ) := by
        intro n h
        have hre := congrArg Complex.re h
        simp at hre
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hw' : (0 : ℝ) < w.re := hw
        linarith
      exact ((Complex.differentiableAt_Gamma w hne).mul
        ((Complex.differentiable_cos _).comp _ (differentiableAt_const _ |>.mul differentiableAt_id))).differentiableWithinAt
    have hsub : closure (Complex.re ⁻¹' Set.Ioo (1 / 2 : ℝ) (7 / 2 : ℝ)) ⊆ {w : ℂ | 0 < w.re} := by
      have hcl_sub : closure (Complex.re ⁻¹' Set.Ioo (1 / 2 : ℝ) (7 / 2 : ℝ)) ⊆
          Complex.re ⁻¹' Set.Icc (1 / 2 : ℝ) (7 / 2 : ℝ) :=
        closure_minimal (fun w hw => Set.Ioo_subset_Icc_self hw)
          (isClosed_Icc.preimage Complex.continuous_re)
      intro w hw
      have hre := hcl_sub hw
      show (0 : ℝ) < w.re; linarith [hre.1]
    exact (hdiff.mono hsub).diffContOnCl
  have hgrowth : ∃ c < Real.pi / ((7 / 2 : ℝ) - (1 / 2 : ℝ)),
      ∃ B : ℝ, F =O[Filter.comap (abs ∘ Complex.im) Filter.atTop ⊓
        Filter.principal (Complex.re ⁻¹' Set.Ioo (1 / 2 : ℝ) (7 / 2 : ℝ))]
          fun w => Real.exp (B * Real.exp (c * |w.im|)) := by
    refine ⟨Real.pi / 4, by nlinarith [Real.pi_pos], 1, ?_⟩
    rw [Asymptotics.isBigO_iff]
    refine ⟨max (Real.Gamma (1 / 2)) (Real.Gamma (7 / 2)), ?_⟩
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with w hw
    have hw_icc : w.re ∈ Set.Icc (1 / 2 : ℝ) (7 / 2 : ℝ) := Set.Ioo_subset_Icc_self hw
    have hw0 : 0 < w.re := by linarith [hw_icc.1]
    have hΓ_le : ‖Complex.Gamma w‖ ≤ max (Real.Gamma (1 / 2)) (Real.Gamma (7 / 2)) := by
      refine (norm_Gamma_le_real_Gamma w hw0).trans ?_
      exact Real.convexOn_Gamma.le_max_of_mem_Icc (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioi 0)
        (by norm_num : (7 / 2 : ℝ) ∈ Set.Ioi 0) hw_icc
    have hcos_le : ‖Complex.cos ((Real.pi / 4 : ℂ) * w)‖ ≤ Real.exp (Real.pi / 4 * |w.im|) := by
      have him : ((Real.pi / 4 : ℂ) * w).im = Real.pi / 4 * w.im := by
        simp [Complex.mul_im]
      simpa [him, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 4)] using
        norm_cos_le_exp_abs_im ((Real.pi / 4 : ℂ) * w)
    have hexp_le : Real.exp (Real.pi / 4 * |w.im|) ≤ Real.exp (1 * Real.exp (Real.pi / 4 * |w.im|)) := by
      rw [one_mul]
      exact Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp (Real.pi / 4 * |w.im|)])
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    calc ‖F w‖ = ‖Complex.Gamma w‖ * ‖Complex.cos ((Real.pi / 4 : ℂ) * w)‖ := norm_mul _ _
      _ ≤ max (Real.Gamma (1 / 2)) (Real.Gamma (7 / 2)) * Real.exp (1 * Real.exp (Real.pi / 4 * |w.im|)) :=
          mul_le_mul hΓ_le (hcos_le.trans hexp_le) (norm_nonneg _)
            (le_trans (Real.Gamma_pos_of_pos (by norm_num)).le (le_max_left _ _))
  have hleft : ∀ y : ℝ, ‖F ((1 / 2 : ℝ) + y * Complex.I)‖ ≤ C := by
    intro y
    have hΓ := norm_Gamma_half_add_I_mul y
    have him : ((Real.pi / 4 : ℂ) * ((1 / 2 : ℝ) + (y : ℂ) * Complex.I)).im = Real.pi / 4 * y := by
      simp [Complex.mul_im]
    have hcos : ‖Complex.cos ((Real.pi / 4 : ℂ) * ((1 / 2 : ℝ) + (y : ℂ) * Complex.I))‖ ≤
        Real.exp ((Real.pi / 4) * |y|) := by
      simpa [him, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 4)] using
        norm_cos_le_exp_abs_im ((Real.pi / 4 : ℂ) * ((1 / 2 : ℝ) + (y : ℂ) * Complex.I))
    have hprod_exp : Real.exp (-(Real.pi / 2) * |y|) * Real.exp ((Real.pi / 4) * |y|) ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, abs_nonneg y])
    calc ‖F ((1 / 2 : ℝ) + y * Complex.I)‖
        = ‖Complex.Gamma ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)‖ *
          ‖Complex.cos ((Real.pi / 4 : ℂ) * ((1 / 2 : ℝ) + (y : ℂ) * Complex.I))‖ := by
          simp [F]
      _ ≤ (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |y|)) *
          Real.exp ((Real.pi / 4) * |y|) :=
          mul_le_mul hΓ hcos (norm_nonneg _) (by positivity)
      _ = Real.sqrt (2 * Real.pi) * (Real.exp (-(Real.pi / 2) * |y|) * Real.exp ((Real.pi / 4) * |y|)) := by ring
      _ ≤ Real.sqrt (2 * Real.pi) * 1 := mul_le_mul_of_nonneg_left hprod_exp (Real.sqrt_nonneg _)
      _ ≤ C := by dsimp [C]; nlinarith [Real.sqrt_nonneg (2 * Real.pi)]
  have hright : ∀ y : ℝ, ‖F ((7 / 2 : ℝ) + y * Complex.I)‖ ≤ C := by
    intro y
    set w0 : ℂ := (1 / 2 : ℂ) + (y : ℂ) * Complex.I
    have hw0 : w0 ≠ 0 := by intro h; have := congrArg Complex.re h; simp [w0] at this
    have hw1 : w0 + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp [w0] at this; linarith
    have hw2 : w0 + 2 ≠ 0 := by intro h; have := congrArg Complex.re h; simp [w0] at this; linarith
    have hrec : Complex.Gamma ((7 / 2 : ℂ) + (y : ℂ) * Complex.I) =
        (w0 + 2) * (w0 + 1) * w0 * Complex.Gamma w0 := by
      have h3 : (7 / 2 : ℂ) + (y : ℂ) * Complex.I = (w0 + 2) + 1 := by simp [w0]; ring
      have h2' : w0 + 2 = (w0 + 1) + 1 := by ring
      rw [h3, Complex.Gamma_add_one _ hw2, h2', Complex.Gamma_add_one _ hw1,
        Complex.Gamma_add_one _ hw0]
      ring
    have hpoly : ‖(w0 + 2) * (w0 + 1) * w0‖ ≤ (3 + |y|) ^ 3 := by
      have hn0 : ‖w0‖ ≤ 3 + |y| := by
        have h := Complex.norm_le_abs_re_add_abs_im w0
        simp [w0] at h; linarith
      have hn1 : ‖w0 + 1‖ ≤ 3 + |y| := by
        have h := Complex.norm_le_abs_re_add_abs_im (w0 + 1)
        simp [w0] at h
        have habs : |(2 : ℝ)⁻¹ + 1| = (2 : ℝ)⁻¹ + 1 := abs_of_nonneg (by norm_num)
        linarith
      have hn2 : ‖w0 + 2‖ ≤ 3 + |y| := by
        have h := Complex.norm_le_abs_re_add_abs_im (w0 + 2)
        simp [w0] at h
        have habs : |(2 : ℝ)⁻¹ + 2| = (2 : ℝ)⁻¹ + 2 := abs_of_nonneg (by norm_num)
        linarith
      rw [norm_mul, norm_mul, pow_three, ← mul_assoc]
      exact mul_le_mul (mul_le_mul hn2 hn1 (norm_nonneg _) (by positivity)) hn0 (norm_nonneg _) (by positivity)
    have hpoly_exp : (3 + |y|) ^ 3 * Real.exp (-(Real.pi / 4) * |y|) ≤ 128 := by
      have hu : 0 ≤ (Real.pi / 12) * |y| := by positivity
      have hexp3 : (1 + (Real.pi / 12) * |y|) ^ 3 ≤ Real.exp ((Real.pi / 4) * |y|) := by
        have h1 := Real.add_one_le_exp ((Real.pi / 12) * |y|)
        calc (1 + (Real.pi / 12) * |y|) ^ 3
            ≤ (Real.exp ((Real.pi / 12) * |y|)) ^ 3 :=
              pow_le_pow_left₀ (by positivity) (by linarith) 3
          _ = Real.exp (3 * ((Real.pi / 12) * |y|)) := by rw [← Real.exp_nat_mul]; push_cast; rfl
          _ = Real.exp ((Real.pi / 4) * |y|) := by congr 1; ring
      have hlin : 3 + |y| ≤ 4 * (1 + (Real.pi / 12) * |y|) := by
        nlinarith [Real.pi_gt_three, abs_nonneg y]
      have hcube : (3 + |y|) ^ 3 ≤ 64 * (1 + (Real.pi / 12) * |y|) ^ 3 := by
        calc (3 + |y|) ^ 3 ≤ (4 * (1 + (Real.pi / 12) * |y|)) ^ 3 :=
              pow_le_pow_left₀ (by positivity) hlin 3
          _ = 64 * (1 + (Real.pi / 12) * |y|) ^ 3 := by ring
      have hle : (3 + |y|) ^ 3 ≤ 128 * Real.exp ((Real.pi / 4) * |y|) := by
        nlinarith [Real.exp_pos ((Real.pi / 4) * |y|)]
      calc (3 + |y|) ^ 3 * Real.exp (-(Real.pi / 4) * |y|)
          ≤ (128 * Real.exp ((Real.pi / 4) * |y|)) * Real.exp (-(Real.pi / 4) * |y|) :=
            mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
        _ = 128 * Real.exp ((Real.pi / 4) * |y| + (-(Real.pi / 4) * |y|)) := by rw [mul_assoc, ← Real.exp_add]
        _ = 128 := by simp
    have him : ((Real.pi / 4 : ℂ) * ((7 / 2 : ℝ) + (y : ℂ) * Complex.I)).im = Real.pi / 4 * y := by
      simp [Complex.mul_im]
    have hcos : ‖Complex.cos ((Real.pi / 4 : ℂ) * ((7 / 2 : ℝ) + (y : ℂ) * Complex.I))‖ ≤
        Real.exp ((Real.pi / 4) * |y|) := by
      simpa [him, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 4)] using
        norm_cos_le_exp_abs_im ((Real.pi / 4 : ℂ) * ((7 / 2 : ℝ) + (y : ℂ) * Complex.I))
    have hΓ0 := norm_Gamma_half_add_I_mul y
    calc ‖F ((7 / 2 : ℝ) + y * Complex.I)‖
        = ‖Complex.Gamma ((7 / 2 : ℂ) + (y : ℂ) * Complex.I)‖ *
          ‖Complex.cos ((Real.pi / 4 : ℂ) * ((7 / 2 : ℝ) + (y : ℂ) * Complex.I))‖ := by
          simp [F]
      _ = ‖(w0 + 2) * (w0 + 1) * w0‖ * ‖Complex.Gamma w0‖ *
          ‖Complex.cos ((Real.pi / 4 : ℂ) * ((7 / 2 : ℝ) + (y : ℂ) * Complex.I))‖ := by
          rw [hrec, norm_mul]
      _ ≤ (3 + |y|) ^ 3 * (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |y|)) *
          Real.exp ((Real.pi / 4) * |y|) := by
          exact mul_le_mul (mul_le_mul hpoly hΓ0 (norm_nonneg _) (by positivity)) hcos
            (norm_nonneg _) (by positivity)
      _ = Real.sqrt (2 * Real.pi) * ((3 + |y|) ^ 3 *
          (Real.exp (-(Real.pi / 2) * |y|) * Real.exp ((Real.pi / 4) * |y|))) := by ring
      _ = Real.sqrt (2 * Real.pi) * ((3 + |y|) ^ 3 * Real.exp (-(Real.pi / 4) * |y|)) := by
          rw [← Real.exp_add]; congr 3; ring
      _ ≤ Real.sqrt (2 * Real.pi) * 128 :=
          mul_le_mul_of_nonneg_left hpoly_exp (Real.sqrt_nonneg _)
      _ = C := by dsimp [C]; ring
  have hF_le : ‖F z‖ ≤ C :=
    PhragmenLindelof.vertical_strip hdiff_on hgrowth
      (fun w hw => by rw [← Complex.re_add_im w, hw]; exact hleft w.im)
      (fun w hw => by rw [← Complex.re_add_im w, hw]; exact hright w.im) h1 h2
  have him_z : |((Real.pi / 4 : ℂ) * z).im| = Real.pi / 4 * |z.im| := by
    have him : ((Real.pi / 4 : ℂ) * z).im = Real.pi / 4 * z.im := by simp [Complex.mul_im]
    rw [him, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 4)]
  have hcos_ge : (1 / 4 : ℝ) * Real.exp (Real.pi / 4 * |z.im|) ≤ ‖Complex.cos ((Real.pi / 4 : ℂ) * z)‖ := by
    have h := norm_cos_ge_quarter_exp_abs_im (w := (Real.pi / 4 : ℂ) * z) (by
      rw [him_z]; nlinarith [Real.pi_pos])
    rwa [him_z] at h
  have hmul_le : ‖Complex.Gamma z‖ * ((1 / 4 : ℝ) * Real.exp (Real.pi / 4 * |z.im|)) ≤ C := by
    calc ‖Complex.Gamma z‖ * ((1 / 4 : ℝ) * Real.exp (Real.pi / 4 * |z.im|))
        ≤ ‖Complex.Gamma z‖ * ‖Complex.cos ((Real.pi / 4 : ℂ) * z)‖ :=
          mul_le_mul_of_nonneg_left hcos_ge (norm_nonneg _)
      _ = ‖F z‖ := (norm_mul _ _).symm
      _ ≤ C := hF_le
  have hexp_pos : 0 < Real.exp (Real.pi / 4 * |z.im|) := Real.exp_pos _
  calc ‖Complex.Gamma z‖
      = (‖Complex.Gamma z‖ * ((1 / 4 : ℝ) * Real.exp (Real.pi / 4 * |z.im|))) *
          (4 * Real.exp (-(Real.pi / 4) * |z.im|)) := by
        rw [show -(Real.pi / 4) * |z.im| = -(Real.pi / 4 * |z.im|) by ring, Real.exp_neg]
        field_simp [hexp_pos.ne']
    _ ≤ C * (4 * Real.exp (-(Real.pi / 4) * |z.im|)) :=
        mul_le_mul_of_nonneg_right hmul_le (by positivity)
    _ = 512 * Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 4) * |z.im|) := by dsimp [C]; ring

/-! ## Corrected `[1/N, 1]` contour remainder for Proposition 18.1 -/

/-- Corrected `[1/N, 1]` contour remainder of `L3t N t`:
`L3contourRemN N t = L3t N t - (L3mean N t + L3zeroSumN N t)` (without the small-`t` moment terms). -/
def L3contourRemN (N : ℕ) (t : ℝ) : ℂ :=
  L3t N t - (L3mean N t + L3zeroSumN N t)

/-- Corrected `[1/N, 1]` Proposition 18.1 bound on `L3contourRemN N t`. -/
def prop181N_contour_bound (c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, 1 / (N : ℝ) ≤ t → t ≤ 1 →
    ‖L3contourRemN N t‖ ≤ C * (Real.log (1 / t) + 1) ^ C * t ^ ((-1 : ℝ) + vkDelta c (1 / t))

/-- Exact contour-shift decomposition of `L3contourRemN N t`: whenever the rectangle
`[a, 7/2] × [-T, T]` captures exactly the residues `L3mean N t + L3zeroSumN N t`,
`L3contourRemN N t` equals the left vertical segment, horizontal segments, right-tail truncation
error, and `-L3tTail N t`. -/
theorem L3contourRemN_eq_of_rectBoundary (N : ℕ) {t a T : ℝ} (ht : 0 < t)
    (hrect : rectBoundary (L3mellinIntegrand N t) a (7 / 2 : ℝ) T =
      (2 * Real.pi * Complex.I) * (L3mean N t + L3zeroSumN N t)) :
    L3contourRemN N t =
      (2 * Real.pi * Complex.I)⁻¹ *
          (L3vertSeg N t a T - L3horizSeg N t a (7 / 2 : ℝ) (-T) + L3horizSeg N t a (7 / 2 : ℝ) T)
        + (L3tInf N t - (2 * Real.pi * Complex.I)⁻¹ * L3vertSeg N t (7 / 2 : ℝ) T)
        - L3tTail N t := by
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hseg := rectBoundary_L3mellinIntegrand_eq_segs N t a (7 / 2 : ℝ) T
  rw [hseg] at hrect
  have hsum : L3mean N t + L3zeroSumN N t =
      (2 * Real.pi * Complex.I)⁻¹ *
        (L3horizSeg N t a (7 / 2 : ℝ) (-T) - L3horizSeg N t a (7 / 2 : ℝ) T
          + L3vertSeg N t (7 / 2 : ℝ) T - L3vertSeg N t a T) := by
    apply eq_of_sub_eq_zero
    have h := congrArg (fun z => (2 * Real.pi * Complex.I)⁻¹ * z) hrect
    rw [inv_mul_cancel_left₀ h2piI] at h
    rw [h]
    ring
  unfold L3contourRemN
  rw [hsum, show L3t N t = L3tInf N t - L3tTail N t by
    rw [L3tInf_eq_L3t_add_tail N ht]; ring]
  ring

/-- Exponentially decaying right-tail truncation error on `Re s = 7/2` (0 axioms):
for `t > 0` and `T ≥ 1`, `‖L3tInf N t - (2πi)⁻¹ L3vertSeg N t (7/2) T‖ ≤ C · t^{-7/2} · exp(-(π/4) T)`
with an explicit `N, t, T`-independent constant `C`. -/
theorem norm_L3tInf_sub_vertSeg_seven_halves_le (N : ℕ) {t T : ℝ} (ht : 0 < t) (hT : 1 ≤ T) :
    ‖L3tInf N t - (2 * Real.pi * Complex.I)⁻¹ * L3vertSeg N t (7 / 2 : ℝ) T‖ ≤
      ((4 / (Real.pi ^ 2)) * (∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) *
        (512 * Real.sqrt (2 * Real.pi))) * t ^ (-(7 / 2 : ℝ)) * Real.exp (-(Real.pi / 4) * T) := by
  set B : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹
  set KΓ : ℝ := 512 * Real.sqrt (2 * Real.pi)
  have hB_nn : 0 ≤ B := tsum_nonneg fun n => by positivity
  have hKΓ_pos : 0 < KΓ := by positivity
  have hbound_series : Summable (fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
    have h := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
    simpa using h
  have hterm_le : ∀ n : ℕ, ∀ y : ℝ,
      ‖((vaughanLambda3 N n : ℝ) : ℂ) *
        (n : ℂ) ^ (-(((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    intro n y
    by_cases hn0 : n = 0
    · subst hn0
      have hz : vaughanLambda3 N 0 = 0 := by
        have h := abs_vaughanLambda3_le_sq N 0; simpa using h
      simp [hz]
    · have hn : 0 < n := Nat.pos_of_ne_zero hn0
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast_cpow_of_pos hn]
      have hre : (-(((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re = -(7 / 2 : ℝ) := by simp
      rw [hre]
      calc |vaughanLambda3 N n| * (n : ℝ) ^ (-(7 / 2 : ℝ))
          ≤ ((n : ℝ)) ^ 2 * (n : ℝ) ^ (-(7 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (abs_vaughanLambda3_le_sq N n)
              (Real.rpow_nonneg (le_of_lt hnR) _)
        _ = (n : ℝ) ^ ((2 : ℝ) + (-(7 / 2 : ℝ))) := by
            rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnR]; norm_num
        _ = ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← Real.rpow_neg (le_of_lt hnR)]; congr 1; norm_num
  have hB : ∀ y : ℝ, ‖L3meromorphic N (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B := by
    intro y
    have hre : 2 < (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I).re := by simp; norm_num
    rw [← L3dirichletInf_eq_meromorphic N hre]
    unfold L3dirichletInf
    calc ‖∑' n : ℕ, ((vaughanLambda3 N n : ℝ) : ℂ) *
            (n : ℂ) ^ (-(((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖
        ≤ ∑' n : ℕ, ‖((vaughanLambda3 N n : ℝ) : ℂ) *
            (n : ℂ) ^ (-(((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ :=
          norm_tsum_le_tsum_norm (hbound_series.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hterm_le n y))
      _ ≤ B := Summable.tsum_le_tsum (fun n => hterm_le n y)
          (hbound_series.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hterm_le n y))
          hbound_series
  let f : ℝ → ℂ := fun y => L3mellinIntegrand N t (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)
  have hf_bound : ∀ y : ℝ, 1 ≤ |y| →
      ‖f y‖ ≤ B * KΓ * t ^ (-(7 / 2 : ℝ)) * Real.exp (-(Real.pi / 4) * |y|) := by
    intro y hy
    have hΓ := norm_Gamma_strip_le (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)
      (by simp; norm_num) (by simp) (by simpa using hy)
    have ht_norm : ‖((t : ℝ) : ℂ) ^ (-(((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ = t ^ (-(7 / 2 : ℝ)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp
    have h1 : ‖Complex.Gamma (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        KΓ * Real.exp (-(Real.pi / 4) * |y|) := by simpa [KΓ] using hΓ
    calc ‖f y‖
        = ‖Complex.Gamma (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ *
          ‖L3meromorphic N (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ *
          ‖((t : ℝ) : ℂ) ^ (-(((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ := by
          simp only [f, L3mellinIntegrand, norm_mul]
      _ ≤ (KΓ * Real.exp (-(Real.pi / 4) * |y|)) * B * t ^ (-(7 / 2 : ℝ)) := by
          rw [ht_norm]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul h1 (hB y) (norm_nonneg _) (by positivity))
            (Real.rpow_nonneg ht.le _)
      _ = B * KΓ * t ^ (-(7 / 2 : ℝ)) * Real.exp (-(Real.pi / 4) * |y|) := by ring
  -- Express `L3tInf N t - (2πi)⁻¹ L3vertSeg N t (7/2) T` as `(2π)⁻¹ * (∫_{Iic (-T)} f + ∫_{Ioi T} f)`
  have hint_f : MeasureTheory.Integrable f MeasureTheory.volume := by
    have hcont_L3 : Continuous (fun y : ℝ =>
        L3dirichletInf N (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
      unfold L3dirichletInf
      refine continuous_tsum (u := fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹)
        (fun n => ?_) hbound_series hterm_le
      by_cases hn0 : n = 0
      · subst hn0
        have hz : vaughanLambda3 N 0 = 0 := by
          have h := abs_vaughanLambda3_le_sq N 0; simpa using h
        simp [hz]; exact continuous_const
      · have hn : 0 < n := Nat.pos_of_ne_zero hn0
        refine continuous_const.mul ?_
        refine Continuous.cpow continuous_const
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg) ?_
        intro _; exact Or.inl (by simp; exact_mod_cast hn)
    have hcont_Γ : Continuous (fun y : ℝ =>
        Complex.Gamma (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
      refine continuous_iff_continuousAt.mpr fun y => ?_
      have hne : ∀ n : ℕ, (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) ≠ -(n : ℂ) := by
        intro n h; have hre := congrArg Complex.re h; simp at hre; linarith
      exact ContinuousAt.comp (g := Complex.Gamma)
        (f := fun y : ℝ => ((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)
        (Complex.differentiableAt_Gamma _ hne).continuousAt (by fun_prop)
    have hcont_t : Continuous (fun y : ℝ => ((t : ℝ) : ℂ) ^ (-(((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
      refine Continuous.cpow continuous_const
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg) ?_
      intro _; exact Or.inl (by simp [ht])
    have hcont_f : Continuous f := by
      have heq : f = fun y : ℝ => Complex.Gamma (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          L3dirichletInf N (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          ((t : ℝ) : ℂ) ^ (-(((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
        funext y
        have hre : 2 < (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I).re := by simp; norm_num
        simp only [f, L3mellinIntegrand, L3dirichletInf_eq_meromorphic N hre]
      rw [heq]; exact (hcont_Γ.mul hcont_L3).mul hcont_t
    have hdom : MeasureTheory.Integrable (fun y : ℝ =>
        (B * t ^ (-(7 / 2 : ℝ))) * ‖Complex.Gamma (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖)
        MeasureTheory.volume :=
      verticalIntegrable_Gamma_seven_halves.norm.const_mul (B * t ^ (-(7 / 2 : ℝ)))
    refine hdom.mono' hcont_f.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    have ht_norm : ‖((t : ℝ) : ℂ) ^ (-(((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ = t ^ (-(7 / 2 : ℝ)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp
    calc ‖f y‖ = ‖Complex.Gamma (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ *
            ‖L3meromorphic N (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ * t ^ (-(7 / 2 : ℝ)) := by
          simp only [f, L3mellinIntegrand, norm_mul, ht_norm]
      _ ≤ ‖Complex.Gamma (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ * B * t ^ (-(7 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hB y) (norm_nonneg _)) (Real.rpow_nonneg ht.le _)
      _ = (B * t ^ (-(7 / 2 : ℝ))) * ‖Complex.Gamma (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ := by ring
  have hL3tInf_eq : L3tInf N t = (2 * (Real.pi : ℂ))⁻¹ * ∫ y : ℝ, f y := by
    rw [← mellinInv_L3tInf_seven_halves N ht]
    unfold mellinInv
    simp only [smul_eq_mul, one_div, Complex.real_smul]
    push_cast
    refine congrArg ((2 * (Real.pi : ℂ))⁻¹ * ·) (MeasureTheory.integral_congr_ae ?_)
    filter_upwards with y
    simp only [f, L3mellinIntegrand]
    push_cast; ring
  have hseg_eq : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * L3vertSeg N t (7 / 2 : ℝ) T =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ y in (-T)..T, f y := by
    unfold L3vertSeg
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hpi, hI]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [f, L3mellinIntegrand, mul_comm Complex.I]
  have hdiff_int : (∫ y : ℝ, f y) - (∫ y in (-T)..T, f y) =
      (∫ y in Set.Iic (-T), f y) + (∫ y in Set.Ioi T, f y) := by
    have hle : -T ≤ T := by linarith
    rw [intervalIntegral.integral_of_le hle]
    have hsplit1 : (∫ y : ℝ, f y) = (∫ y in Set.Iic T, f y) + (∫ y in Set.Ioi T, f y) := by
      rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_f.integrableOn hint_f.integrableOn, Set.Iic_union_Ioi, MeasureTheory.setIntegral_univ]
    have hsplit2 : (∫ y in Set.Iic T, f y) =
        (∫ y in Set.Iic (-T), f y) + (∫ y in Set.Ioc (-T) T, f y) := by
      rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hint_f.integrableOn hint_f.integrableOn, Set.Iic_union_Ioc_eq_Iic hle]
    rw [hsplit1, hsplit2]; ring
  have hdiff : L3tInf N t - (2 * Real.pi * Complex.I)⁻¹ * L3vertSeg N t (7 / 2 : ℝ) T =
      (2 * (Real.pi : ℂ))⁻¹ * ((∫ y in Set.Iic (-T), f y) + (∫ y in Set.Ioi T, f y)) := by
    rw [hL3tInf_eq, hseg_eq, ← mul_sub, hdiff_int]
  have hpos_int : ‖∫ y in Set.Ioi T, f y‖ ≤
      (4 / Real.pi) * (B * KΓ * t ^ (-(7 / 2 : ℝ))) * Real.exp (-(Real.pi / 4) * T) := by
    have hle : ‖∫ y in Set.Ioi T, f y‖ ≤
        ∫ y in Set.Ioi T, B * KΓ * t ^ (-(7 / 2 : ℝ)) * Real.exp (-(Real.pi / 4) * y) := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      refine MeasureTheory.setIntegral_mono_on hint_f.norm.integrableOn
        ((integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) T).const_mul _) measurableSet_Ioi ?_
      intro y hy
      have hyT : T < y := Set.mem_Ioi.mp hy
      have hy1 : 1 ≤ |y| := by rw [abs_of_pos (by linarith)]; linarith
      simpa [abs_of_pos (by linarith : (0 : ℝ) < y)] using hf_bound y hy1
    refine hle.trans_eq ?_
    rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith [Real.pi_pos]) T]
    field_simp [Real.pi_ne_zero]
  have hneg_int : ‖∫ y in Set.Iic (-T), f y‖ ≤
      (4 / Real.pi) * (B * KΓ * t ^ (-(7 / 2 : ℝ))) * Real.exp (-(Real.pi / 4) * T) := by
    have hle : ‖∫ y in Set.Iic (-T), f y‖ ≤
        ∫ y in Set.Iic (-T), B * KΓ * t ^ (-(7 / 2 : ℝ)) * Real.exp ((Real.pi / 4) * y) := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      refine MeasureTheory.setIntegral_mono_on hint_f.norm.integrableOn
        ((integrableOn_exp_mul_Iic (a := Real.pi / 4) (by positivity) (-T)).const_mul _) measurableSet_Iic ?_
      intro y hy
      have hyT : y ≤ -T := Set.mem_Iic.mp hy
      have hy1 : 1 ≤ |y| := by rw [abs_of_nonpos (by linarith)]; linarith
      have h := hf_bound y hy1
      rw [abs_of_nonpos (by linarith)] at h
      simpa [mul_neg, neg_mul, neg_neg] using h
    refine hle.trans_eq ?_
    rw [MeasureTheory.integral_const_mul, integral_exp_mul_Iic (a := Real.pi / 4) (by positivity) (-T)]
    rw [show Real.pi / 4 * (-T) = -(Real.pi / 4) * T by ring]
    field_simp [Real.pi_ne_zero]
  rw [hdiff, norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  calc (2 * Real.pi)⁻¹ * ‖(∫ y in Set.Iic (-T), f y) + (∫ y in Set.Ioi T, f y)‖
      ≤ (2 * Real.pi)⁻¹ * (‖∫ y in Set.Iic (-T), f y‖ + ‖∫ y in Set.Ioi T, f y‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * ((4 / Real.pi) * (B * KΓ * t ^ (-(7 / 2 : ℝ))) * Real.exp (-(Real.pi / 4) * T) +
          (4 / Real.pi) * (B * KΓ * t ^ (-(7 / 2 : ℝ))) * Real.exp (-(Real.pi / 4) * T)) :=
        mul_le_mul_of_nonneg_left (add_le_add hneg_int hpos_int) (by positivity)
    _ = ((4 / (Real.pi ^ 2)) * B * KΓ) * t ^ (-(7 / 2 : ℝ)) * Real.exp (-(Real.pi / 4) * T) := by
        field_simp [Real.pi_ne_zero]; ring

/-! ## Concrete `w = 1` subleading Laurent residue `c0N` (paper Prop. 18.1, line 2409) -/

/-- Exact value of `M_{≤U}(w)` at `w = 1`: `∑_{1 ≤ d ≤ ⌊U⌋} μ(d) / d`. -/
def M1U_val (N : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 (Nat.floor (vaughanU N)), (moebius d : ℝ) / (d : ℝ)

/-- Derivative of `M_{≤U}(w)` at `w = 1`: `-∑_{1 ≤ d ≤ ⌊U⌋} μ(d) (log d) / d`. -/
def M1U_deriv (N : ℕ) : ℝ :=
  -∑ d ∈ Finset.Icc 1 (Nat.floor (vaughanU N)), (moebius d : ℝ) * Real.log (d : ℝ) / (d : ℝ)

/-- Value of `L_{≤V}^{(Λ)}(w)` at `w = 1`: `∑_{1 ≤ e ≤ ⌊V⌋} Λ(e) / e`. -/
def L1V (N : ℕ) : ℝ :=
  ∑ e ∈ Finset.Icc 1 (Nat.floor (vaughanV N)), (vonMangoldt e : ℝ) / (e : ℝ)

/-- Exact `N`-dependent subleading Laurent coefficient `c_0(N)` of `Γ(w) L3meromorphic N w`
at `w = 1` (paper Prop. 18.1, §18.1):
`c0N N = 1 - M1U_deriv N + M1U_val N * (L1V N + γ)`. -/
def c0N (N : ℕ) : ℝ :=
  1 - M1U_deriv N + M1U_val N * (L1V N + Real.eulerMascheroniConstant)

/-- Concrete mean term `L3meanConcrete N t` using the exact Laurent residue `M1U_val N`, `c0N N`
instead of `M1U (paramP N)` and `opaque constC0`. -/
def L3meanConcrete (N : ℕ) (t : ℝ) : ℂ :=
  (-(M1U_val N : ℂ) * Complex.log (1 / (t : ℂ)) + (c0N N : ℂ)) / (t : ℂ)

/-- Concrete `[1/N, 1]` contour remainder of `L3t N t` using `L3meanConcrete N t`. -/
def L3contourRemConcrete (N : ℕ) (t : ℝ) : ℂ :=
  L3t N t - (L3meanConcrete N t + L3zeroSumN N t)

/-- Concrete `[1/N, 1]` Proposition 18.1 bound on `L3contourRemConcrete N t`. -/
def prop181N_concrete_bound (c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, 1 / (N : ℝ) ≤ t → t ≤ 1 →
    ‖L3contourRemConcrete N t‖ ≤ C * (Real.log (1 / t) + 1) ^ C * t ^ ((-1 : ℝ) + vkDelta c (1 / t))

/-- Exact contour-shift decomposition of `L3contourRemConcrete N t`. -/
theorem L3contourRemConcrete_eq_of_rectBoundary (N : ℕ) {t a T : ℝ} (ht : 0 < t)
    (hrect : rectBoundary (L3mellinIntegrand N t) a (7 / 2 : ℝ) T =
      (2 * Real.pi * Complex.I) * (L3meanConcrete N t + L3zeroSumN N t)) :
    L3contourRemConcrete N t =
      (2 * Real.pi * Complex.I)⁻¹ *
          (L3vertSeg N t a T - L3horizSeg N t a (7 / 2 : ℝ) (-T) + L3horizSeg N t a (7 / 2 : ℝ) T)
        + (L3tInf N t - (2 * Real.pi * Complex.I)⁻¹ * L3vertSeg N t (7 / 2 : ℝ) T)
        - L3tTail N t := by
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hseg := rectBoundary_L3mellinIntegrand_eq_segs N t a (7 / 2 : ℝ) T
  rw [hseg] at hrect
  have hsum : L3meanConcrete N t + L3zeroSumN N t =
      (2 * Real.pi * Complex.I)⁻¹ *
        (L3horizSeg N t a (7 / 2 : ℝ) (-T) - L3horizSeg N t a (7 / 2 : ℝ) T
          + L3vertSeg N t (7 / 2 : ℝ) T - L3vertSeg N t a T) := by
    apply eq_of_sub_eq_zero
    have h := congrArg (fun z => (2 * Real.pi * Complex.I)⁻¹ * z) hrect
    rw [inv_mul_cancel_left₀ h2piI] at h
    rw [h]
    ring
  unfold L3contourRemConcrete
  rw [hsum, show L3t N t = L3tInf N t - L3tTail N t by
    rw [L3tInf_eq_L3t_add_tail N ht]; ring]
  ring

/-! ## VK-region bounds for `ζ`, `1/ζ`, `ζ'/ζ` (moved to `Goldbach/ZetaZeros.lean`) and `L3meromorphic` -/

/-- Elementary harmonic sum bound `∑_{d=1}^K 1/d ≤ 1 + log K` for `K ≥ 1`. -/
lemma sum_Icc_inv_le_one_add_log (K : ℕ) (hK : 1 ≤ K) :
    ∑ d ∈ Finset.Icc 1 K, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (K : ℝ) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hstep : (1 : ℝ) / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
      have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
      rw [Real.log_div hk1_pos.ne' hk_pos.ne', inv_div] at hlog
      have heq : 1 - (k : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) := by
        field_simp [hk1_pos.ne']; ring
      linarith
    push_cast
    linarith

/-- Crude logarithmic bound on `|c0N N|` for large `N`: `|c0N N| ≤ C * (logN N)^3`. -/
lemma abs_c0N_eventually_le_log_cube :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, |c0N N| ≤ C * (logN N) ^ 3 := by
  refine ⟨9 + 3 * |Real.eulerMascheroniConstant|, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN3
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL : (1 : ℝ) ≤ logN N := by
    have h3 : Real.exp 1 ≤ (N : ℝ) :=
      le_trans (le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num : (2.7182818286 : ℝ) ≤ (3 : ℝ)))
        (by exact_mod_cast hN3)
    simpa [logN] using Real.log_le_log (Real.exp_pos 1) h3
  have hP_ge1 : (1 : ℝ) ≤ arcCutoff N := by
    unfold arcCutoff
    exact Real.one_le_exp (Real.rpow_nonneg (by change (0 : ℝ) ≤ logN N; linarith) _)
  have hP_le_N : arcCutoff N ≤ (N : ℝ) := by
    unfold arcCutoff
    have hle : (logN N) ^ ((1 : ℝ) / 4) ≤ logN N := by
      have := Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1 : ℝ) / 4 ≤ 1)
      simpa using this
    calc Real.exp ((Real.log (N : ℝ)) ^ ((1 : ℝ) / 4)) ≤ Real.exp (Real.log (N : ℝ)) := Real.exp_le_exp.mpr hle
      _ = (N : ℝ) := Real.exp_log hNpos
  have hU_ge1 : (1 : ℝ) ≤ vaughanU N := by
    unfold vaughanU; exact Real.one_le_sqrt.mpr hP_ge1
  have hU_le_N : vaughanU N ≤ (N : ℝ) := by
    unfold vaughanU
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hμ_le : ∀ d : ℕ, |(moebius d : ℝ)| ≤ 1 := moebius_abs_le_one
  set K : ℕ := Nat.floor (vaughanU N)
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.lt_floor_add_one (vaughanU N)
    simp [K, h0] at this; linarith)
  have hK_le_N : (K : ℝ) ≤ (N : ℝ) := (Nat.floor_le (by linarith)).trans hU_le_N
  have hlogK_le : Real.log (K : ℝ) ≤ logN N :=
    Real.log_le_log (by exact_mod_cast hK1) hK_le_N
  have hharm := sum_Icc_inv_le_one_add_log K hK1
  have hM1_le : |M1U (paramP N)| ≤ 3 * logN N := by
    have hparamP : paramP N = arcCutoff N := rfl
    unfold M1U
    rw [hparamP]
    set KP : ℕ := Nat.ceil (arcCutoff N)
    have hKP1 : 1 ≤ KP := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have := Nat.le_ceil (arcCutoff N)
      simp [KP, h0] at this; linarith)
    have hKP_le_2N : (KP : ℝ) ≤ 2 * (N : ℝ) := by
      have hceil : (KP : ℝ) < arcCutoff N + 1 := Nat.ceil_lt_add_one (by linarith)
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      linarith
    have hlogKP_le : Real.log (KP : ℝ) ≤ 2 * logN N := by
      have h1 : Real.log (KP : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
        Real.log_le_log (by exact_mod_cast hKP1) hKP_le_2N
      rw [Real.log_mul two_ne_zero hNpos.ne'] at h1
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      change Real.log (KP : ℝ) ≤ 2 * Real.log (N : ℝ)
      have hL' : (1 : ℝ) ≤ Real.log (N : ℝ) := hL
      linarith
    have hset : (Finset.range (KP + 1)).filter (fun d => 0 < d) = Finset.Icc 1 KP := by
      ext d; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hset]
    calc |∑ d ∈ Finset.Icc 1 KP, (moebius d : ℝ) / (d : ℝ)|
        ≤ ∑ d ∈ Finset.Icc 1 KP, |(moebius d : ℝ) / (d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 KP, (1 : ℝ) / (d : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
          rw [abs_div, abs_of_pos hd_pos]
          exact div_le_div_of_nonneg_right (hμ_le d) hd_pos.le
      _ ≤ 1 + Real.log (KP : ℝ) := sum_Icc_inv_le_one_add_log KP hKP1
      _ ≤ 3 * logN N := by linarith
  have hM1'_le : |M1U_deriv N| ≤ 2 * (logN N) ^ 2 := by
    unfold M1U_deriv
    rw [abs_neg]
    calc |∑ d ∈ Finset.Icc 1 K, (moebius d : ℝ) * Real.log (d : ℝ) / (d : ℝ)|
        ≤ ∑ d ∈ Finset.Icc 1 K, |(moebius d : ℝ) * Real.log (d : ℝ) / (d : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 K, Real.log (K : ℝ) * ((1 : ℝ) / (d : ℝ)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hdK : d ≤ K := (Finset.mem_Icc.mp hd).2
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
          have hlogd : |Real.log (d : ℝ)| ≤ Real.log (K : ℝ) := by
            rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hd1))]
            exact Real.log_le_log hd_pos (by exact_mod_cast hdK)
          rw [abs_div, abs_mul, abs_of_pos hd_pos, div_eq_mul_inv, mul_one_div]
          calc |(moebius d : ℝ)| * |Real.log (d : ℝ)| * (d : ℝ)⁻¹
              ≤ 1 * Real.log (K : ℝ) * (d : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_right (mul_le_mul (hμ_le d) hlogd (abs_nonneg _) zero_le_one) (inv_nonneg.mpr hd_pos.le)
            _ = Real.log (K : ℝ) / (d : ℝ) := by ring
      _ = Real.log (K : ℝ) * ∑ d ∈ Finset.Icc 1 K, (1 : ℝ) / (d : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ logN N * (1 + logN N) :=
          mul_le_mul hlogK_le (hharm.trans (by linarith)) (Finset.sum_nonneg fun _ _ => by positivity) (by linarith)
      _ ≤ 2 * (logN N) ^ 2 := by nlinarith
  have hL1V_le : |L1V N| ≤ 2 * (logN N) ^ 2 := by
    unfold L1V
    change |∑ e ∈ Finset.Icc 1 K, (vonMangoldt e : ℝ) / (e : ℝ)| ≤ 2 * (logN N) ^ 2
    calc |∑ e ∈ Finset.Icc 1 K, (vonMangoldt e : ℝ) / (e : ℝ)|
        ≤ ∑ e ∈ Finset.Icc 1 K, |(vonMangoldt e : ℝ) / (e : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e ∈ Finset.Icc 1 K, Real.log (K : ℝ) * ((1 : ℝ) / (e : ℝ)) := by
          refine Finset.sum_le_sum fun e he => ?_
          have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
          have heK : e ≤ K := (Finset.mem_Icc.mp he).2
          have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
          have hΛ : |(vonMangoldt e : ℝ)| ≤ Real.log (K : ℝ) := by
            rw [abs_of_nonneg (vonMangoldt_nonneg e)]
            exact (vonMangoldt_le_log e).trans (Real.log_le_log he_pos (by exact_mod_cast heK))
          rw [abs_div, abs_of_pos he_pos, div_eq_mul_inv, mul_one_div]
          exact mul_le_mul_of_nonneg_right hΛ (inv_nonneg.mpr he_pos.le)
      _ = Real.log (K : ℝ) * ∑ e ∈ Finset.Icc 1 K, (1 : ℝ) / (e : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ logN N * (1 + logN N) :=
          mul_le_mul hlogK_le (hharm.trans (by linarith)) (Finset.sum_nonneg fun _ _ => by positivity) (by linarith)
      _ ≤ 2 * (logN N) ^ 2 := by nlinarith
  have hsq1 : (1 : ℝ) ≤ (logN N) ^ 2 := by nlinarith
  have hcube1 : (logN N) ^ 2 ≤ (logN N) ^ 3 := by nlinarith
  have hL_le_cube : logN N ≤ (logN N) ^ 3 := by nlinarith
  have hM1_val_le : |M1U_val N| ≤ 3 * logN N := by
    unfold M1U_val
    calc |∑ d ∈ Finset.Icc 1 K, (moebius d : ℝ) / (d : ℝ)|
        ≤ ∑ d ∈ Finset.Icc 1 K, |(moebius d : ℝ) / (d : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 K, (1 : ℝ) / (d : ℝ) := by
          refine Finset.sum_le_sum (fun d hd => ?_)
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
          rw [abs_div, abs_of_pos hd_pos]
          exact div_le_div_of_nonneg_right (by exact_mod_cast moebius_abs_le_one d) hd_pos.le
      _ ≤ 1 + Real.log (K : ℝ) := hharm
      _ ≤ 3 * logN N := by linarith
  unfold c0N
  calc |1 - M1U_deriv N + M1U_val N * (L1V N + Real.eulerMascheroniConstant)|
      ≤ |1 - M1U_deriv N| + |M1U_val N * (L1V N + Real.eulerMascheroniConstant)| := abs_add_le _ _
    _ ≤ (1 + |M1U_deriv N|) + |M1U_val N| * (|L1V N| + |Real.eulerMascheroniConstant|) := by
        gcongr
        · exact (abs_sub 1 (M1U_deriv N)).trans (by simp)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
    _ ≤ (1 + 2 * (logN N) ^ 2) + (3 * logN N) * (2 * (logN N) ^ 2 + |Real.eulerMascheroniConstant|) := by
        gcongr
    _ = 1 + 2 * (logN N) ^ 2 + 6 * (logN N) ^ 3 + 3 * |Real.eulerMascheroniConstant| * logN N := by ring
    _ ≤ (9 + 3 * |Real.eulerMascheroniConstant|) * (logN N) ^ 3 := by
        nlinarith [abs_nonneg Real.eulerMascheroniConstant]

/-- Uniform bound on `M_le_U N w` for `N ≥ 3` and `w.re ≤ 4`:
`‖M_le_U N w‖ ≤ max 1 ((vaughanU N) ^ (1 - w.re)) * (2 * logN N)`. -/
lemma norm_M_le_U_le {N : ℕ} (hN3 : 3 ≤ N) (w : ℂ) :
    ‖M_le_U N w‖ ≤ max 1 ((vaughanU N) ^ (1 - w.re)) * (2 * logN N) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL : (1 : ℝ) ≤ logN N := by
    have h3 : Real.exp 1 ≤ (N : ℝ) :=
      le_trans (le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num : (2.7182818286 : ℝ) ≤ (3 : ℝ)))
        (by exact_mod_cast hN3)
    simpa [logN] using Real.log_le_log (Real.exp_pos 1) h3
  have hP_ge1 : (1 : ℝ) ≤ arcCutoff N := by
    unfold arcCutoff
    exact Real.one_le_exp (Real.rpow_nonneg (by change (0 : ℝ) ≤ logN N; linarith) _)
  have hP_le_N : arcCutoff N ≤ (N : ℝ) := by
    unfold arcCutoff
    have hle : (logN N) ^ ((1 : ℝ) / 4) ≤ logN N := by
      have := Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1 : ℝ) / 4 ≤ 1)
      simpa using this
    calc Real.exp ((Real.log (N : ℝ)) ^ ((1 : ℝ) / 4)) ≤ Real.exp (Real.log (N : ℝ)) := Real.exp_le_exp.mpr hle
      _ = (N : ℝ) := Real.exp_log hNpos
  have hU_ge1 : (1 : ℝ) ≤ vaughanU N := by
    unfold vaughanU; exact Real.one_le_sqrt.mpr hP_ge1
  have hU_le_N : vaughanU N ≤ (N : ℝ) := by
    unfold vaughanU
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  set K : ℕ := Nat.floor (vaughanU N)
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.lt_floor_add_one (vaughanU N)
    simp [K, h0] at this; linarith)
  have hK_le_U : (K : ℝ) ≤ vaughanU N := Nat.floor_le (by linarith)
  have hlogK_le : Real.log (K : ℝ) ≤ logN N :=
    Real.log_le_log (by exact_mod_cast hK1) (hK_le_U.trans hU_le_N)
  unfold M_le_U
  calc ‖∑ d ∈ Finset.Icc 1 K, (moebius d : ℂ) * (d : ℂ) ^ (-w)‖
      ≤ ∑ d ∈ Finset.Icc 1 K, ‖(moebius d : ℂ) * (d : ℂ) ^ (-w)‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 K, max 1 ((vaughanU N) ^ (1 - w.re)) * ((1 : ℝ) / (d : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hdK : d ≤ K := (Finset.mem_Icc.mp hd).2
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        have hd_le_U : (d : ℝ) ≤ vaughanU N := (by exact_mod_cast hdK : (d : ℝ) ≤ K).trans hK_le_U
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast_cpow_of_pos hd1]
        have hre : (-w).re = -w.re := by simp
        rw [hre]
        have hpow : (d : ℝ) ^ (-w.re) ≤ max 1 ((vaughanU N) ^ (1 - w.re)) * ((1 : ℝ) / (d : ℝ)) := by
          have hsplit : (d : ℝ) ^ (-w.re) = (d : ℝ) ^ (1 - w.re) * ((1 : ℝ) / (d : ℝ)) := by
            rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hd_pos]; congr 1; ring
          rw [hsplit]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          by_cases h1 : 1 - w.re ≤ 0
          · exact (Real.rpow_le_one_of_one_le_of_nonpos hd_ge1 h1).trans (le_max_left _ _)
          · push_neg at h1
            exact (Real.rpow_le_rpow hd_pos.le hd_le_U h1.le).trans (le_max_right _ _)
        calc |moebius d| * (d : ℝ) ^ (-w.re)
            ≤ 1 * (d : ℝ) ^ (-w.re) := mul_le_mul_of_nonneg_right (moebius_abs_le_one d) (Real.rpow_nonneg hd_pos.le _)
          _ = (d : ℝ) ^ (-w.re) := one_mul _
          _ ≤ max 1 ((vaughanU N) ^ (1 - w.re)) * ((1 : ℝ) / (d : ℝ)) := hpow
    _ = max 1 ((vaughanU N) ^ (1 - w.re)) * ∑ d ∈ Finset.Icc 1 K, (1 : ℝ) / (d : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ max 1 ((vaughanU N) ^ (1 - w.re)) * (2 * logN N) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_trans zero_le_one (le_max_left _ _))
        linarith [sum_Icc_inv_le_one_add_log K hK1]

/-- Uniform bound on `L_le_V N w` for `N ≥ 3`:
`‖L_le_V N w‖ ≤ max 1 ((vaughanU N) ^ (1 - w.re)) * (2 * (logN N)^2)`. -/
lemma norm_L_le_V_le {N : ℕ} (hN3 : 3 ≤ N) (w : ℂ) :
    ‖L_le_V N w‖ ≤ max 1 ((vaughanU N) ^ (1 - w.re)) * (2 * (logN N) ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL : (1 : ℝ) ≤ logN N := by
    have h3 : Real.exp 1 ≤ (N : ℝ) :=
      le_trans (le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num : (2.7182818286 : ℝ) ≤ (3 : ℝ)))
        (by exact_mod_cast hN3)
    simpa [logN] using Real.log_le_log (Real.exp_pos 1) h3
  have hP_ge1 : (1 : ℝ) ≤ arcCutoff N := by
    unfold arcCutoff
    exact Real.one_le_exp (Real.rpow_nonneg (by change (0 : ℝ) ≤ logN N; linarith) _)
  have hP_le_N : arcCutoff N ≤ (N : ℝ) := by
    unfold arcCutoff
    have hle : (logN N) ^ ((1 : ℝ) / 4) ≤ logN N := by
      have := Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1 : ℝ) / 4 ≤ 1)
      simpa using this
    calc Real.exp ((Real.log (N : ℝ)) ^ ((1 : ℝ) / 4)) ≤ Real.exp (Real.log (N : ℝ)) := Real.exp_le_exp.mpr hle
      _ = (N : ℝ) := Real.exp_log hNpos
  have hU_ge1 : (1 : ℝ) ≤ vaughanU N := by
    unfold vaughanU; exact Real.one_le_sqrt.mpr hP_ge1
  have hU_le_N : vaughanU N ≤ (N : ℝ) := by
    unfold vaughanU
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  set K : ℕ := Nat.floor (vaughanU N)
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.lt_floor_add_one (vaughanU N)
    simp [K, h0] at this; linarith)
  have hK_le_U : (K : ℝ) ≤ vaughanU N := Nat.floor_le (by linarith)
  have hlogK_le : Real.log (K : ℝ) ≤ logN N :=
    Real.log_le_log (by exact_mod_cast hK1) (hK_le_U.trans hU_le_N)
  unfold L_le_V
  change ‖∑ e ∈ Finset.Icc 1 K, (vonMangoldt e : ℂ) * (e : ℂ) ^ (-w)‖ ≤
    max 1 ((vaughanU N) ^ (1 - w.re)) * (2 * (logN N) ^ 2)
  calc ‖∑ e ∈ Finset.Icc 1 K, (vonMangoldt e : ℂ) * (e : ℂ) ^ (-w)‖
      ≤ ∑ e ∈ Finset.Icc 1 K, ‖(vonMangoldt e : ℂ) * (e : ℂ) ^ (-w)‖ := norm_sum_le _ _
    _ ≤ ∑ e ∈ Finset.Icc 1 K, (max 1 ((vaughanU N) ^ (1 - w.re)) * logN N) * ((1 : ℝ) / (e : ℝ)) := by
        refine Finset.sum_le_sum fun e he => ?_
        have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
        have heK : e ≤ K := (Finset.mem_Icc.mp he).2
        have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
        have he_ge1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
        have he_le_U : (e : ℝ) ≤ vaughanU N := (by exact_mod_cast heK : (e : ℝ) ≤ K).trans hK_le_U
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast_cpow_of_pos he1]
        have hre : (-w).re = -w.re := by simp
        rw [hre]
        have hΛ : |vonMangoldt e| ≤ logN N := by
          rw [abs_of_nonneg (vonMangoldt_nonneg e)]
          exact (vonMangoldt_le_log e).trans ((Real.log_le_log he_pos (by exact_mod_cast heK)).trans hlogK_le)
        have hpow : (e : ℝ) ^ (-w.re) ≤ max 1 ((vaughanU N) ^ (1 - w.re)) * ((1 : ℝ) / (e : ℝ)) := by
          have hsplit : (e : ℝ) ^ (-w.re) = (e : ℝ) ^ (1 - w.re) * ((1 : ℝ) / (e : ℝ)) := by
            rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add he_pos]; congr 1; ring
          rw [hsplit]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          by_cases h1 : 1 - w.re ≤ 0
          · exact (Real.rpow_le_one_of_one_le_of_nonpos he_ge1 h1).trans (le_max_left _ _)
          · push_neg at h1
            exact (Real.rpow_le_rpow he_pos.le he_le_U h1.le).trans (le_max_right _ _)
        calc |vonMangoldt e| * (e : ℝ) ^ (-w.re)
            ≤ logN N * (max 1 ((vaughanU N) ^ (1 - w.re)) * ((1 : ℝ) / (e : ℝ))) :=
              mul_le_mul hΛ hpow (Real.rpow_nonneg he_pos.le _) (by linarith)
          _ = (max 1 ((vaughanU N) ^ (1 - w.re)) * logN N) * ((1 : ℝ) / (e : ℝ)) := by ring
    _ = (max 1 ((vaughanU N) ^ (1 - w.re)) * logN N) * ∑ e ∈ Finset.Icc 1 K, (1 : ℝ) / (e : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (max 1 ((vaughanU N) ^ (1 - w.re)) * logN N) * (2 * logN N) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (by linarith))
        linarith [sum_Icc_inv_le_one_add_log K hK1]
    _ = max 1 ((vaughanU N) ^ (1 - w.re)) * (2 * (logN N) ^ 2) := by ring

/-- VK-region bound on `L3meromorphic N w` (using the user-approved `zeta_VK_region_bounds`):
for `N ≥ 3` and `w` in the half-width VK zero-free region (`w ≠ 1`),
`‖L3meromorphic N w‖ ≤ C * (max 1 ((vaughanU N) ^ (1 - w.re))) ^ 2 * (logN N) ^ 3 * (log(|w.im| + 2) + 1/‖w - 1‖ + 1) ^ 2`. -/
theorem norm_L3meromorphic_VK_region (hVK_ax : ZetaZeroVKRegion) (hB : ZetaVKRegionBounds hVK_ax) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 3 ≤ N → ∀ w : ℂ,
      1 - (1 / 2 : ℝ) * min (delta0 hVK_ax) (cVK hVK_ax / vkF (|w.im| + 3)) ≤ w.re → w.re ≤ 4 → w ≠ 1 →
      ‖L3meromorphic N w‖ ≤
        C * (max 1 ((vaughanU N) ^ (1 - w.re))) ^ 2 * (logN N) ^ 3 *
          (Real.log (|w.im| + 2) + 1 / ‖w - 1‖ + 1) ^ 2 := by
  obtain ⟨Cζ, hCζ, hζ_bd⟩ := hB
  refine ⟨(1 + 2 * Cζ) * (Cζ + 2), by positivity, fun {N} hN3 w hre_lo hre_hi hw1 => ?_⟩
  have hL : (1 : ℝ) ≤ logN N := by
    have h3 : Real.exp 1 ≤ (N : ℝ) :=
      le_trans (le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num : (2.7182818286 : ℝ) ≤ (3 : ℝ)))
        (by exact_mod_cast hN3)
    simpa [logN] using Real.log_le_log (Real.exp_pos 1) h3
  obtain ⟨hζ, hζlog⟩ := hζ_bd w hre_lo hre_hi hw1
  set A : ℝ := max 1 ((vaughanU N) ^ (1 - w.re))
  set B : ℝ := Real.log (|w.im| + 2) + 1 / ‖w - 1‖ + 1
  have hA1 : 1 ≤ A := le_max_left _ _
  have hlog_nn : 0 ≤ Real.log (|w.im| + 2) := Real.log_nonneg (by linarith [abs_nonneg w.im])
  have hB1 : 1 ≤ B := by dsimp [B]; linarith [div_nonneg zero_le_one (norm_nonneg (w - 1))]
  have hB_ge : Real.log (|w.im| + 2) + 1 / ‖w - 1‖ ≤ B := by dsimp [B]; linarith
  have hM := norm_M_le_U_le hN3 w
  have hLV := norm_L_le_V_le hN3 w
  by_cases hζ0 : riemannZeta w = 0
  · simp only [L3meromorphic, hζ0, mul_zero, norm_zero]
    positivity
  · rw [L3meromorphic_eq_cancel N w hζ0, norm_mul]
    have h1 : ‖1 - M_le_U N w * riemannZeta w‖ ≤ (1 + 2 * Cζ) * A * logN N * B := by
      have hprod : ‖M_le_U N w * riemannZeta w‖ ≤ (2 * Cζ) * A * logN N * B := by
        rw [norm_mul]
        calc ‖M_le_U N w‖ * ‖riemannZeta w‖
            ≤ (A * (2 * logN N)) * (Cζ * (Real.log (|w.im| + 2) + 1 / ‖w - 1‖)) :=
              mul_le_mul hM hζ (norm_nonneg _) (by positivity)
          _ ≤ (A * (2 * logN N)) * (Cζ * B) := by gcongr
          _ = (2 * Cζ) * A * logN N * B := by ring
      have h1_le : (1 : ℝ) ≤ A * logN N * B := by
        have hAL : 1 ≤ A * logN N := by nlinarith
        nlinarith
      calc ‖1 - M_le_U N w * riemannZeta w‖
          ≤ ‖(1 : ℂ)‖ + ‖M_le_U N w * riemannZeta w‖ := norm_sub_le _ _
        _ ≤ 1 + (2 * Cζ) * A * logN N * B := by simpa using hprod
        _ ≤ 1 * A * logN N * B + (2 * Cζ) * A * logN N * B := by linarith
        _ = (1 + 2 * Cζ) * A * logN N * B := by ring
    have h2 : ‖-(deriv riemannZeta w / riemannZeta w) - L_le_V N w‖ ≤ (Cζ + 2) * A * (logN N) ^ 2 * B := by
      have hsq : (1 : ℝ) ≤ (logN N) ^ 2 := by nlinarith
      have hA_sq : (1 : ℝ) ≤ A * (logN N) ^ 2 := by nlinarith
      calc ‖-(deriv riemannZeta w / riemannZeta w) - L_le_V N w‖
          ≤ ‖-(deriv riemannZeta w / riemannZeta w)‖ + ‖L_le_V N w‖ := norm_sub_le _ _
        _ = ‖deriv riemannZeta w / riemannZeta w‖ + ‖L_le_V N w‖ := by rw [norm_neg]
        _ ≤ Cζ * (Real.log (|w.im| + 2) + 1 / ‖w - 1‖) + A * (2 * (logN N) ^ 2) := add_le_add hζlog hLV
        _ ≤ Cζ * B + 2 * A * (logN N) ^ 2 := by nlinarith
        _ ≤ Cζ * A * (logN N) ^ 2 * B + 2 * A * (logN N) ^ 2 * B := by
            have h1' : Cζ * B ≤ Cζ * (A * (logN N) ^ 2) * B := by
              nlinarith [mul_pos hCζ (by linarith : 0 < B)]
            have h2' : 2 * A * (logN N) ^ 2 ≤ 2 * A * (logN N) ^ 2 * B := by nlinarith
            linarith
        _ = (Cζ + 2) * A * (logN N) ^ 2 * B := by ring
    calc ‖1 - M_le_U N w * riemannZeta w‖ * ‖-(deriv riemannZeta w / riemannZeta w) - L_le_V N w‖
        ≤ ((1 + 2 * Cζ) * A * logN N * B) * ((Cζ + 2) * A * (logN N) ^ 2 * B) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (1 + 2 * Cζ) * (Cζ + 2) * A ^ 2 * (logN N) ^ 3 * B ^ 2 := by ring

/-- Exponentially decaying horizontal-segment bound in the VK region (using `norm_L3meromorphic_VK_region`
and `norm_Gamma_strip_le`): for `N ≥ 3`, `t > 0`, `1/2 ≤ a ≤ 7/2`, `|h| ≥ 1` with `a` inside the
half-width VK region at height `|h|`,
`‖L3horizSeg N t a (7/2) h‖ ≤ C * (max 1 ((vaughanU N)^(1 - a)))^2 * (logN N)^3 * (log(|h|+2) + 2)^2 * max (t^(-a)) (t^(-7/2)) * exp(-(π/4)|h|)`. -/
theorem norm_L3horizSeg_VK_exp_le (hVK_ax : ZetaZeroVKRegion) (hB : ZetaVKRegionBounds hVK_ax) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 3 ≤ N → ∀ {t a h : ℝ},
      0 < t → (1 / 2 : ℝ) ≤ a → a ≤ (7 / 2 : ℝ) → 1 ≤ |h| →
      1 - (1 / 2 : ℝ) * min (delta0 hVK_ax) (cVK hVK_ax / vkF (|h| + 3)) ≤ a →
      ‖L3horizSeg N t a (7 / 2 : ℝ) h‖ ≤
        C * (max 1 ((vaughanU N) ^ (1 - a))) ^ 2 * (logN N) ^ 3 *
          (Real.log (|h| + 2) + 2) ^ 2 *
          max (t ^ (-a)) (t ^ (-(7 / 2 : ℝ))) * Real.exp (-(Real.pi / 4) * |h|) := by
  obtain ⟨CL, hCL, hL3_bd⟩ := norm_L3meromorphic_VK_region hVK_ax hB
  set KΓ : ℝ := 512 * Real.sqrt (2 * Real.pi)
  refine ⟨3 * CL * KΓ, by positivity, fun {N} hN3 {t a h} ht ha_half ha7 hh1 ha_VK => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL : (1 : ℝ) ≤ logN N := by
    have h3 : Real.exp 1 ≤ (N : ℝ) :=
      le_trans (le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num : (2.7182818286 : ℝ) ≤ (3 : ℝ)))
        (by exact_mod_cast hN3)
    simpa [logN] using Real.log_le_log (Real.exp_pos 1) h3
  have hP_ge1 : (1 : ℝ) ≤ arcCutoff N := by
    unfold arcCutoff
    exact Real.one_le_exp (Real.rpow_nonneg (by change (0 : ℝ) ≤ logN N; linarith) _)
  have hU_ge1 : (1 : ℝ) ≤ vaughanU N := by
    unfold vaughanU; exact Real.one_le_sqrt.mpr hP_ge1
  set A : ℝ := max 1 ((vaughanU N) ^ (1 - a))
  have hA1 : 1 ≤ A := le_max_left _ _
  set M : ℝ := CL * KΓ * A ^ 2 * (logN N) ^ 3 * (Real.log (|h| + 2) + 2) ^ 2 *
      max (t ^ (-a)) (t ^ (-(7 / 2 : ℝ))) * Real.exp (-(Real.pi / 4) * |h|)
  unfold L3horizSeg
  have hlen : |(7 / 2 : ℝ) - a| ≤ 3 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have hpt : ∀ x ∈ Set.uIoc a (7 / 2 : ℝ),
      ‖L3mellinIntegrand N t ((x : ℂ) + (h : ℂ) * Complex.I)‖ ≤ M := by
    intro x hx
    rw [Set.uIoc_of_le ha7] at hx
    have hx_ge : a ≤ x := hx.1.le
    have hx_le : x ≤ 7 / 2 := hx.2
    set w : ℂ := (x : ℂ) + (h : ℂ) * Complex.I
    have hw_re : w.re = x := by simp [w]
    have hw_im : w.im = h := by simp [w]
    have hw1 : w ≠ 1 := by
      intro heq
      have him := congrArg Complex.im heq
      simp [w] at him; rw [him] at hh1; norm_num at hh1
    have hnorm_w1 : (1 : ℝ) ≤ ‖w - 1‖ := by
      have him : (w - 1).im = h := by simp [w]
      calc (1 : ℝ) ≤ |h| := hh1
        _ = |(w - 1).im| := by rw [him]
        _ ≤ ‖w - 1‖ := Complex.abs_im_le_norm (w - 1)
    have hinv_w1 : 1 / ‖w - 1‖ ≤ 1 := div_le_one_of_le₀ hnorm_w1 (norm_nonneg _)
    have hΓ : ‖Complex.Gamma w‖ ≤ KΓ * Real.exp (-(Real.pi / 4) * |h|) := by
      simpa [KΓ, hw_im] using norm_Gamma_strip_le w (by linarith) (by linarith) (by simpa [hw_im] using hh1)
    have hL3 : ‖L3meromorphic N w‖ ≤
        CL * A ^ 2 * (logN N) ^ 3 * (Real.log (|h| + 2) + 2) ^ 2 := by
      have h0 := hL3_bd hN3 w (by rw [hw_re, hw_im]; linarith) (by rw [hw_re]; linarith) hw1
      rw [hw_re, hw_im] at h0
      have hAx : max 1 ((vaughanU N) ^ (1 - x)) ≤ A := by
        refine max_le (le_max_left _ _) ?_
        exact (Real.rpow_le_rpow_of_exponent_le hU_ge1 (by linarith)).trans (le_max_right _ _)
      have hBx : Real.log (|h| + 2) + 1 / ‖w - 1‖ + 1 ≤ Real.log (|h| + 2) + 2 := by linarith
      have hlog_nn : 0 ≤ Real.log (|h| + 2) := Real.log_nonneg (by linarith [abs_nonneg h])
      calc ‖L3meromorphic N w‖
          ≤ CL * (max 1 ((vaughanU N) ^ (1 - x))) ^ 2 * (logN N) ^ 3 *
              (Real.log (|h| + 2) + 1 / ‖w - 1‖ + 1) ^ 2 := h0
        _ ≤ CL * A ^ 2 * (logN N) ^ 3 * (Real.log (|h| + 2) + 2) ^ 2 := by
            gcongr
    have ht_pow : ‖((t : ℝ) : ℂ) ^ (-w)‖ ≤ max (t ^ (-a)) (t ^ (-(7 / 2 : ℝ))) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]
      have hre : (-w).re = -x := by simp [w]
      rw [hre]
      by_cases ht1 : 1 ≤ t
      · exact (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)).trans (le_max_left _ _)
      · push_neg at ht1
        exact (Real.rpow_le_rpow_of_exponent_ge ht ht1.le (by linarith)).trans (le_max_right _ _)
    calc ‖L3mellinIntegrand N t w‖
        = ‖Complex.Gamma w‖ * ‖L3meromorphic N w‖ * ‖((t : ℝ) : ℂ) ^ (-w)‖ := by
          simp only [L3mellinIntegrand, norm_mul]
      _ ≤ (KΓ * Real.exp (-(Real.pi / 4) * |h|)) *
          (CL * A ^ 2 * (logN N) ^ 3 * (Real.log (|h| + 2) + 2) ^ 2) *
          max (t ^ (-a)) (t ^ (-(7 / 2 : ℝ))) := by
          exact mul_le_mul (mul_le_mul hΓ hL3 (norm_nonneg _) (by positivity)) ht_pow
            (norm_nonneg _) (by positivity)
      _ = M := by dsimp [M]; ring
  calc ‖∫ x : ℝ in a..(7 / 2 : ℝ), L3mellinIntegrand N t ((x : ℂ) + (h : ℂ) * Complex.I)‖
      ≤ M * |(7 / 2 : ℝ) - a| := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    _ ≤ M * 3 := mul_le_mul_of_nonneg_left hlen (by
        dsimp [M]
        have hlog_nn : 0 ≤ Real.log (|h| + 2) := Real.log_nonneg (by linarith [abs_nonneg h])
        have hmax_nn : 0 ≤ max (t ^ (-a)) (t ^ (-(7 / 2 : ℝ))) :=
          le_trans (Real.rpow_nonneg ht.le _) (le_max_left _ _)
        positivity)
    _ = 3 * CL * KΓ * A ^ 2 * (logN N) ^ 3 * (Real.log (|h| + 2) + 2) ^ 2 *
          max (t ^ (-a)) (t ^ (-(7 / 2 : ℝ))) * Real.exp (-(Real.pi / 4) * |h|) := by
        dsimp [M]; ring

set_option maxHeartbeats 400000 in
/-- `T`-uniform left-vertical-segment bound in the VK region: for `N ≥ 3`, `t > 0`, `1/2 ≤ a < 1`,
`T ≥ 1` with `a` inside the half-width VK region at height `T`,
`‖L3vertSeg N t a T‖ ≤ C * (vaughanU N)^(2*(1-a)) * (logN N)^3 * (1/(1-a) + 1)^2 * t^(-a)`. -/
theorem norm_L3vertSeg_VK_uniform_le (hVK_ax : ZetaZeroVKRegion) (hB : ZetaVKRegionBounds hVK_ax) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 3 ≤ N → ∀ {t a T : ℝ},
      0 < t → (1 / 2 : ℝ) ≤ a → a < 1 → 1 ≤ T →
      1 - (1 / 2 : ℝ) * min (delta0 hVK_ax) (cVK hVK_ax / vkF (T + 3)) ≤ a →
      ‖L3vertSeg N t a T‖ ≤
        C * (vaughanU N) ^ (2 * (1 - a)) * (logN N) ^ 3 *
          (1 / (1 - a) + 1) ^ 2 * t ^ (-a) := by
  obtain ⟨CL, hCL, hL3_bd⟩ := norm_L3meromorphic_VK_region hVK_ax hB
  set KΓ : ℝ := 512 * Real.sqrt (2 * Real.pi)
  set G0 : ℝ := max (Real.Gamma (1 / 2)) (Real.Gamma 1)
  have hG0_pos : 0 < G0 := lt_of_lt_of_le (Real.Gamma_pos_of_pos (by norm_num)) (le_max_left _ _)
  have hKΓ_pos : 0 < KΓ := by positivity
  set C1 : ℝ := max (9 * G0 * 4) (64 * KΓ)
  have hC1_pos : 0 < C1 := by positivity
  refine ⟨(16 / Real.pi) * CL * C1, by positivity, fun {N} hN3 {t a T} ht ha_half ha1 hT ha_VK => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL : (1 : ℝ) ≤ logN N := by
    have h3 : Real.exp 1 ≤ (N : ℝ) :=
      le_trans (le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num : (2.7182818286 : ℝ) ≤ (3 : ℝ)))
        (by exact_mod_cast hN3)
    simpa [logN] using Real.log_le_log (Real.exp_pos 1) h3
  have hP_ge1 : (1 : ℝ) ≤ arcCutoff N := by
    unfold arcCutoff
    exact Real.one_le_exp (Real.rpow_nonneg (by change (0 : ℝ) ≤ logN N; linarith) _)
  have hU_ge1 : (1 : ℝ) ≤ vaughanU N := by
    unfold vaughanU; exact Real.one_le_sqrt.mpr hP_ge1
  have hU_pow_ge1 : 1 ≤ (vaughanU N) ^ (1 - a) := Real.one_le_rpow hU_ge1 (by linarith)
  have hmax_eq : max 1 ((vaughanU N) ^ (1 - a)) = (vaughanU N) ^ (1 - a) := max_eq_right hU_pow_ge1
  have hsq_eq : ((vaughanU N) ^ (1 - a)) ^ 2 = (vaughanU N) ^ (2 * (1 - a)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
  have h1a_pos : 0 < 1 - a := by linarith
  -- Pointwise exponential domination on `y ∈ [-T, T]`
  set Pref : ℝ := CL * C1 * (vaughanU N) ^ (2 * (1 - a)) * (logN N) ^ 3 *
      (1 / (1 - a) + 1) ^ 2 * t ^ (-a)
  have hPref_nn : 0 ≤ Pref := by dsimp [Pref]; positivity
  have hpt : ∀ y : ℝ, y ∈ Set.Icc (-T) T →
      ‖L3mellinIntegrand N t ((a : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        Pref * Real.exp (-(Real.pi / 8) * |y|) := by
    intro y hy
    set w : ℂ := (a : ℂ) + (y : ℂ) * Complex.I
    have hw_re : w.re = a := by simp [w]
    have hw_im : w.im = y := by simp [w]
    have hyT : |y| ≤ T := abs_le.mpr hy
    have hvkF_mono : vkF (|y| + 3) ≤ vkF (T + 3) := by
      unfold vkF
      have h1 : (3 : ℝ) ≤ |y| + 3 := by linarith [abs_nonneg y]
      have h2 : |y| + 3 ≤ T + 3 := by linarith
      have hlog1 : 1 ≤ Real.log (|y| + 3) := by
        have h3 : Real.exp 1 ≤ |y| + 3 :=
          le_trans (le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num : (2.7182818286 : ℝ) ≤ (3 : ℝ))) h1
        simpa using Real.log_le_log (Real.exp_pos 1) h3
      have hlog_le : Real.log (|y| + 3) ≤ Real.log (T + 3) := Real.log_le_log (by linarith) h2
      have hll_le : Real.log (Real.log (|y| + 3)) ≤ Real.log (Real.log (T + 3)) :=
        Real.log_le_log (by linarith) hlog_le
      have hll_nn : 0 ≤ Real.log (Real.log (|y| + 3)) := Real.log_nonneg hlog1
      exact mul_le_mul (Real.rpow_le_rpow (by linarith) hlog_le (by norm_num))
        (Real.rpow_le_rpow hll_nn hll_le (by norm_num))
        (Real.rpow_nonneg hll_nn _) (Real.rpow_nonneg (by linarith) _)
    have hvkF_pos : 0 < vkF (|y| + 3) := by
      unfold vkF
      have h1 : (3 : ℝ) ≤ |y| + 3 := by linarith [abs_nonneg y]
      have hlog1 : 1 < Real.log (|y| + 3) := by
        have h3 : Real.exp 1 < |y| + 3 :=
          lt_of_lt_of_le (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < (3 : ℝ))) h1
        simpa using Real.log_lt_log (Real.exp_pos 1) h3
      have hll_pos : 0 < Real.log (Real.log (|y| + 3)) := Real.log_pos hlog1
      positivity
    have hVK_y : 1 - (1 / 2 : ℝ) * min (delta0 hVK_ax) (cVK hVK_ax / vkF (|y| + 3)) ≤ a := by
      have hdiv : cVK hVK_ax / vkF (T + 3) ≤ cVK hVK_ax / vkF (|y| + 3) :=
        div_le_div_of_nonneg_left (hcVK hVK_ax).le hvkF_pos hvkF_mono
      have hmin : min (delta0 hVK_ax) (cVK hVK_ax / vkF (T + 3)) ≤
          min (delta0 hVK_ax) (cVK hVK_ax / vkF (|y| + 3)) :=
        min_le_min_left (delta0 hVK_ax) hdiv
      linarith
    have hw1 : w ≠ 1 := by
      intro heq; have hre := congrArg Complex.re heq; simp [w] at hre; linarith
    have hnorm_w1 : 1 - a ≤ ‖w - 1‖ := by
      have hre : (w - 1).re = a - 1 := by simp [w]
      calc 1 - a = |a - 1| := by rw [abs_of_neg (by linarith)]; ring
        _ = |(w - 1).re| := by rw [hre]
        _ ≤ ‖w - 1‖ := Complex.abs_re_le_norm (w - 1)
    have hinv_w1 : 1 / ‖w - 1‖ ≤ 1 / (1 - a) := one_div_le_one_div_of_le h1a_pos hnorm_w1
    have hlog_nn : 0 ≤ Real.log (|y| + 2) := Real.log_nonneg (by linarith [abs_nonneg y])
    have hB_le : Real.log (|y| + 2) + 1 / ‖w - 1‖ + 1 ≤
        (1 / (1 - a) + 1) * (Real.log (|y| + 2) + 1) := by
      have h1 : 0 ≤ 1 / (1 - a) := by positivity
      nlinarith
    have hL3 : ‖L3meromorphic N w‖ ≤
        CL * (vaughanU N) ^ (2 * (1 - a)) * (logN N) ^ 3 *
          (1 / (1 - a) + 1) ^ 2 * (Real.log (|y| + 2) + 1) ^ 2 := by
      have h0 := hL3_bd hN3 w (by rw [hw_re, hw_im]; exact hVK_y) (by rw [hw_re]; linarith) hw1
      rw [hw_re, hw_im, hmax_eq, hsq_eq] at h0
      calc ‖L3meromorphic N w‖
          ≤ CL * (vaughanU N) ^ (2 * (1 - a)) * (logN N) ^ 3 *
              (Real.log (|y| + 2) + 1 / ‖w - 1‖ + 1) ^ 2 := h0
        _ ≤ CL * (vaughanU N) ^ (2 * (1 - a)) * (logN N) ^ 3 *
              ((1 / (1 - a) + 1) * (Real.log (|y| + 2) + 1)) ^ 2 := by gcongr
        _ = CL * (vaughanU N) ^ (2 * (1 - a)) * (logN N) ^ 3 *
              (1 / (1 - a) + 1) ^ 2 * (Real.log (|y| + 2) + 1) ^ 2 := by ring
    have hΓ_log : ‖Complex.Gamma w‖ * (Real.log (|y| + 2) + 1) ^ 2 ≤
        C1 * Real.exp (-(Real.pi / 8) * |y|) := by
      by_cases hy1 : |y| ≤ 1
      · have hΓ_le : ‖Complex.Gamma w‖ ≤ G0 := by
          refine (norm_Gamma_le_real_Gamma w (by rw [hw_re]; linarith)).trans ?_
          rw [hw_re]
          exact Real.convexOn_Gamma.le_max_of_mem_Icc (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioi 0)
            (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) ⟨ha_half, ha1.le⟩
        have hlog3 : Real.log (|y| + 2) + 1 ≤ 3 := by
          have h1 : Real.log (|y| + 2) ≤ Real.log 3 := Real.log_le_log (by linarith [abs_nonneg y]) (by linarith)
          linarith [Real.log_three_lt_d9]
        have hexp_ge : (1 / 4 : ℝ) ≤ Real.exp (-(Real.pi / 8) * |y|) := by
          have hle : -(Real.pi / 8) * |y| ≥ -1 := by nlinarith [Real.pi_lt_four, abs_nonneg y]
          have he4 : Real.exp 1 ≤ 4 := le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num)
          calc (1 / 4 : ℝ) = (4 : ℝ)⁻¹ := by norm_num
            _ ≤ (Real.exp 1)⁻¹ := inv_anti₀ (Real.exp_pos 1) he4
            _ = Real.exp (-1) := (Real.exp_neg 1).symm
            _ ≤ Real.exp (-(Real.pi / 8) * |y|) := Real.exp_le_exp.mpr hle
        have hsq9 : (Real.log (|y| + 2) + 1) ^ 2 ≤ 9 := by nlinarith
        calc ‖Complex.Gamma w‖ * (Real.log (|y| + 2) + 1) ^ 2
            ≤ G0 * 9 := mul_le_mul hΓ_le hsq9 (by positivity) hG0_pos.le
          _ = (9 * G0 * 4) * (1 / 4) := by ring
          _ ≤ C1 * Real.exp (-(Real.pi / 8) * |y|) :=
              mul_le_mul (le_max_left _ _) hexp_ge (by norm_num) hC1_pos.le
      · push_neg at hy1
        have hΓ_le : ‖Complex.Gamma w‖ ≤ KΓ * Real.exp (-(Real.pi / 4) * |y|) := by
          simpa [KΓ, hw_im] using norm_Gamma_strip_le w (by rw [hw_re]; linarith)
            (by rw [hw_re]; linarith) (by rw [hw_im]; exact hy1.le)
        have hlog_exp : (Real.log (|y| + 2) + 1) ^ 2 * Real.exp (-(Real.pi / 8) * |y|) ≤ 64 := by
          have hlog_le : Real.log (|y| + 2) + 1 ≤ |y| + 2 := by
            have := Real.log_le_sub_one_of_pos (by linarith [abs_nonneg y] : 0 < |y| + 2)
            linarith
          have hlin : |y| + 2 ≤ 8 * (1 + (Real.pi / 16) * |y|) := by
            nlinarith [Real.pi_gt_three, abs_nonneg y]
          have hexp2 : (1 + (Real.pi / 16) * |y|) ^ 2 ≤ Real.exp ((Real.pi / 8) * |y|) := by
            have h1 := Real.add_one_le_exp ((Real.pi / 16) * |y|)
            calc (1 + (Real.pi / 16) * |y|) ^ 2
                ≤ (Real.exp ((Real.pi / 16) * |y|)) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) (by linarith) 2
              _ = Real.exp (2 * ((Real.pi / 16) * |y|)) := by rw [← Real.exp_nat_mul]; push_cast; rfl
              _ = Real.exp ((Real.pi / 8) * |y|) := by congr 1; ring
          have hsq : (Real.log (|y| + 2) + 1) ^ 2 ≤ 64 * Real.exp ((Real.pi / 8) * |y|) := by
            calc (Real.log (|y| + 2) + 1) ^ 2
                ≤ (|y| + 2) ^ 2 := pow_le_pow_left₀ (by positivity) hlog_le 2
              _ ≤ (8 * (1 + (Real.pi / 16) * |y|)) ^ 2 := pow_le_pow_left₀ (by positivity) hlin 2
              _ = 64 * (1 + (Real.pi / 16) * |y|) ^ 2 := by ring
              _ ≤ 64 * Real.exp ((Real.pi / 8) * |y|) := by gcongr
          calc (Real.log (|y| + 2) + 1) ^ 2 * Real.exp (-(Real.pi / 8) * |y|)
              ≤ (64 * Real.exp ((Real.pi / 8) * |y|)) * Real.exp (-(Real.pi / 8) * |y|) :=
                mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
            _ = 64 * Real.exp ((Real.pi / 8) * |y| + (-(Real.pi / 8) * |y|)) := by rw [mul_assoc, ← Real.exp_add]
            _ = 64 := by simp
        calc ‖Complex.Gamma w‖ * (Real.log (|y| + 2) + 1) ^ 2
            ≤ (KΓ * Real.exp (-(Real.pi / 4) * |y|)) * (Real.log (|y| + 2) + 1) ^ 2 :=
              mul_le_mul_of_nonneg_right hΓ_le (by positivity)
          _ = KΓ * ((Real.log (|y| + 2) + 1) ^ 2 * Real.exp (-(Real.pi / 8) * |y|)) *
                Real.exp (-(Real.pi / 8) * |y|) := by
              rw [show -(Real.pi / 4) * |y| = -(Real.pi / 8) * |y| + -(Real.pi / 8) * |y| by ring,
                Real.exp_add]; ring
          _ ≤ (64 * KΓ) * Real.exp (-(Real.pi / 8) * |y|) := by
              have := mul_le_mul_of_nonneg_left hlog_exp hKΓ_pos.le
              nlinarith [Real.exp_pos (-(Real.pi / 8) * |y|)]
          _ ≤ C1 * Real.exp (-(Real.pi / 8) * |y|) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    have ht_norm : ‖((t : ℝ) : ℂ) ^ (-w)‖ = t ^ (-a) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp [w]
    calc ‖L3mellinIntegrand N t w‖
        = ‖Complex.Gamma w‖ * ‖L3meromorphic N w‖ * t ^ (-a) := by
          simp only [L3mellinIntegrand, norm_mul, ht_norm]
      _ ≤ ‖Complex.Gamma w‖ * (CL * (vaughanU N) ^ (2 * (1 - a)) * (logN N) ^ 3 *
            (1 / (1 - a) + 1) ^ 2 * (Real.log (|y| + 2) + 1) ^ 2) * t ^ (-a) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hL3 (norm_nonneg _)) (Real.rpow_nonneg ht.le _)
      _ = (CL * (vaughanU N) ^ (2 * (1 - a)) * (logN N) ^ 3 * (1 / (1 - a) + 1) ^ 2 * t ^ (-a)) *
            (‖Complex.Gamma w‖ * (Real.log (|y| + 2) + 1) ^ 2) := by ring
      _ ≤ (CL * (vaughanU N) ^ (2 * (1 - a)) * (logN N) ^ 3 * (1 / (1 - a) + 1) ^ 2 * t ^ (-a)) *
            (C1 * Real.exp (-(Real.pi / 8) * |y|)) :=
          mul_le_mul_of_nonneg_left hΓ_log (by positivity)
      _ = Pref * Real.exp (-(Real.pi / 8) * |y|) := by dsimp [Pref]; ring
  -- Integrate `Pref * exp(-(π/8)|y|)` over `[-T, T]`
  have hint_exp : MeasureTheory.Integrable (fun y : ℝ => Real.exp (-(Real.pi / 8) * |y|)) MeasureTheory.volume := by
    have hpos : MeasureTheory.IntegrableOn (fun y : ℝ => Real.exp (-(Real.pi / 8) * |y|)) (Set.Ioi 0) MeasureTheory.volume := by
      refine (integrableOn_exp_mul_Ioi (a := -(Real.pi / 8)) (by linarith [Real.pi_pos]) 0).congr_fun ?_ measurableSet_Ioi
      intro y hy; dsimp only; rw [abs_of_pos (Set.mem_Ioi.mp hy)]
    have hneg : MeasureTheory.IntegrableOn (fun y : ℝ => Real.exp (-(Real.pi / 8) * |y|)) (Set.Iic 0) MeasureTheory.volume := by
      refine (integrableOn_exp_mul_Iic (a := Real.pi / 8) (by positivity) 0).congr_fun ?_ measurableSet_Iic
      intro y hy; dsimp only; rw [abs_of_nonpos (Set.mem_Iic.mp hy)]; ring_nf
    rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hneg.union hpos
  have hint_val : ∫ y : ℝ, Real.exp (-(Real.pi / 8) * |y|) = 16 / Real.pi := by
    have hsplit : ∫ y : ℝ, Real.exp (-(Real.pi / 8) * |y|) =
        (∫ y in Set.Iic (0 : ℝ), Real.exp (-(Real.pi / 8) * |y|)) +
        (∫ y in Set.Ioi (0 : ℝ), Real.exp (-(Real.pi / 8) * |y|)) := by
      rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_exp.integrableOn hint_exp.integrableOn, Set.Iic_union_Ioi, MeasureTheory.setIntegral_univ]
    have hpos : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(Real.pi / 8) * |y|) = 8 / Real.pi := by
      have hcongr : Set.EqOn (fun y : ℝ => Real.exp (-(Real.pi / 8) * |y|))
          (fun y : ℝ => Real.exp (-(Real.pi / 8) * y)) (Set.Ioi 0) := by
        intro y hy; dsimp only; rw [abs_of_pos (Set.mem_Ioi.mp hy)]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
          integral_exp_mul_Ioi (by linarith [Real.pi_pos]) 0]
      simp [Real.exp_zero]
    have hneg : ∫ y in Set.Iic (0 : ℝ), Real.exp (-(Real.pi / 8) * |y|) = 8 / Real.pi := by
      have hcongr : Set.EqOn (fun y : ℝ => Real.exp (-(Real.pi / 8) * |y|))
          (fun y : ℝ => Real.exp ((Real.pi / 8) * y)) (Set.Iic 0) := by
        intro y hy; dsimp only; rw [abs_of_nonpos (Set.mem_Iic.mp hy)]; ring_nf
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Iic hcongr,
          integral_exp_mul_Iic (a := Real.pi / 8) (by positivity) 0]
      simp [Real.exp_zero]
    rw [hsplit, hneg, hpos]; ring
  unfold L3vertSeg
  rw [norm_mul, Complex.norm_I, one_mul]
  have hleT : -T ≤ T := by linarith
  have hint_sub : IntervalIntegrable (fun y : ℝ => Pref * Real.exp (-(Real.pi / 8) * |y|))
      MeasureTheory.volume (-T) T := (hint_exp.const_mul Pref).intervalIntegrable
  calc ‖∫ y : ℝ in (-T)..T, L3mellinIntegrand N t ((a : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ ∫ y : ℝ in (-T)..T, Pref * Real.exp (-(Real.pi / 8) * |y|) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hleT ?_ hint_sub
        filter_upwards with y hy
        exact hpt y (Set.Ioc_subset_Icc_self hy)
    _ ≤ ∫ y : ℝ, Pref * Real.exp (-(Real.pi / 8) * |y|) := by
        rw [intervalIntegral.integral_of_le hleT]
        exact MeasureTheory.setIntegral_le_integral (hint_exp.const_mul Pref)
          (Filter.Eventually.of_forall fun y => by positivity)
    _ = Pref * (16 / Real.pi) := by rw [MeasureTheory.integral_const_mul, hint_val]
    _ = (16 / Real.pi) * CL * C1 * (vaughanU N) ^ (2 * (1 - a)) * (logN N) ^ 3 *
          (1 / (1 - a) + 1) ^ 2 * t ^ (-a) := by dsimp [Pref]; ring

/-- Master 4-segment bound for `L3contourRemConcrete N t` given the rectangle residue identity:
combines `L3contourRemConcrete_eq_of_rectBoundary`, `norm_L3vertSeg_VK_uniform_le`,
`norm_L3horizSeg_VK_exp_le`, `norm_L3tInf_sub_vertSeg_seven_halves_le`, and `norm_L3tTail_le`. -/
theorem norm_L3contourRemConcrete_le_of_rectBoundary
    (hVK_ax : ZetaZeroVKRegion) (hB : ZetaVKRegionBounds hVK_ax) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 3 ≤ N → ∀ {t a T : ℝ},
      0 < t → (1 / 2 : ℝ) ≤ a → a < 1 → 1 ≤ T →
      1 - (1 / 2 : ℝ) * min (delta0 hVK_ax) (cVK hVK_ax / vkF (T + 3)) ≤ a →
      rectBoundary (L3mellinIntegrand N t) a (7 / 2 : ℝ) T =
        (2 * Real.pi * Complex.I) * (L3meanConcrete N t + L3zeroSumN N t) →
      ‖L3contourRemConcrete N t‖ ≤
        C * ((vaughanU N) ^ (2 * (1 - a)) * (logN N) ^ 3 * (1 / (1 - a) + 1) ^ 2 * t ^ (-a)
          + (vaughanU N) ^ (2 * (1 - a)) * (logN N) ^ 3 * (Real.log (T + 2) + 2) ^ 2 *
              max (t ^ (-a)) (t ^ (-(7 / 2 : ℝ))) * Real.exp (-(Real.pi / 4) * T)
          + t ^ (-(7 / 2 : ℝ)) * Real.exp (-(Real.pi / 4) * T)
          + (4 / t) ^ 2 * (Real.exp (-t / 2)) ^ (N + 1) / (1 - Real.exp (-t / 2))) := by
  obtain ⟨Cv, hCv, hv_bd⟩ := norm_L3vertSeg_VK_uniform_le hVK_ax hB
  obtain ⟨Ch, hCh, hh_bd⟩ := norm_L3horizSeg_VK_exp_le hVK_ax hB
  set Cr : ℝ := (4 / (Real.pi ^ 2)) * (∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) *
      (512 * Real.sqrt (2 * Real.pi))
  have hCr_nn : 0 ≤ Cr := by
    dsimp [Cr]
    have hts : 0 ≤ ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := tsum_nonneg fun n => by positivity
    positivity
  set C : ℝ := max (max ((2 * Real.pi)⁻¹ * Cv) ((2 * Real.pi)⁻¹ * (2 * Ch))) (max Cr 1)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨C, hC_pos, fun {N} hN3 {t a T} ht ha_half ha1 hT ha_VK hrect => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL : (1 : ℝ) ≤ logN N := by
    have h3 : Real.exp 1 ≤ (N : ℝ) :=
      le_trans (le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num : (2.7182818286 : ℝ) ≤ (3 : ℝ)))
        (by exact_mod_cast hN3)
    simpa [logN] using Real.log_le_log (Real.exp_pos 1) h3
  have hP_ge1 : (1 : ℝ) ≤ arcCutoff N := by
    unfold arcCutoff
    exact Real.one_le_exp (Real.rpow_nonneg (by change (0 : ℝ) ≤ logN N; linarith) _)
  have hU_ge1 : (1 : ℝ) ≤ vaughanU N := by
    unfold vaughanU; exact Real.one_le_sqrt.mpr hP_ge1
  have hU_pow_ge1 : 1 ≤ (vaughanU N) ^ (1 - a) := Real.one_le_rpow hU_ge1 (by linarith)
  have hmax_eq : max 1 ((vaughanU N) ^ (1 - a)) = (vaughanU N) ^ (1 - a) := max_eq_right hU_pow_ge1
  have hsq_eq : ((vaughanU N) ^ (1 - a)) ^ 2 = (vaughanU N) ^ (2 * (1 - a)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
  have hT_abs : |T| = T := abs_of_pos (by linarith)
  have hnegT_abs : |-T| = T := by rw [abs_neg, hT_abs]
  have hv := hv_bd hN3 ht ha_half ha1 hT ha_VK
  have hh_pos := hh_bd hN3 ht ha_half (by linarith) (by rwa [hT_abs]) (by rwa [hT_abs])
  have hh_neg := hh_bd hN3 ht ha_half (by linarith) (by rwa [hnegT_abs]) (by rwa [hnegT_abs])
  rw [hmax_eq, hsq_eq, hT_abs] at hh_pos
  rw [hmax_eq, hsq_eq, hnegT_abs] at hh_neg
  have hr := norm_L3tInf_sub_vertSeg_seven_halves_le N ht hT
  have htail := norm_L3tTail_le N ht
  have hdecomp := L3contourRemConcrete_eq_of_rectBoundary N ht hrect
  have hnorm_2piI : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  set Tv : ℝ := (vaughanU N) ^ (2 * (1 - a)) * (logN N) ^ 3 * (1 / (1 - a) + 1) ^ 2 * t ^ (-a)
  set Th : ℝ := (vaughanU N) ^ (2 * (1 - a)) * (logN N) ^ 3 * (Real.log (T + 2) + 2) ^ 2 *
      max (t ^ (-a)) (t ^ (-(7 / 2 : ℝ))) * Real.exp (-(Real.pi / 4) * T)
  set Tr : ℝ := t ^ (-(7 / 2 : ℝ)) * Real.exp (-(Real.pi / 4) * T)
  set Tt : ℝ := (4 / t) ^ 2 * (Real.exp (-t / 2)) ^ (N + 1) / (1 - Real.exp (-t / 2))
  have hTv_nn : 0 ≤ Tv := by dsimp [Tv]; positivity
  have hTh_nn : 0 ≤ Th := by
    dsimp [Th]
    have hlog_nn : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
    have hmax_nn : 0 ≤ max (t ^ (-a)) (t ^ (-(7 / 2 : ℝ))) :=
      le_trans (Real.rpow_nonneg ht.le _) (le_max_left _ _)
    positivity
  have hTr_nn : 0 ≤ Tr := by dsimp [Tr]; positivity
  have hTt_nn : 0 ≤ Tt := by
    dsimp [Tt]
    have hden : 0 < 1 - Real.exp (-t / 2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    positivity
  have hC1 : (2 * Real.pi)⁻¹ * Cv ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2 : (2 * Real.pi)⁻¹ * (2 * Ch) ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC3 : Cr ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC4 : (1 : ℝ) ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  rw [hdecomp]
  calc ‖(2 * Real.pi * Complex.I)⁻¹ *
          (L3vertSeg N t a T - L3horizSeg N t a (7 / 2 : ℝ) (-T) + L3horizSeg N t a (7 / 2 : ℝ) T)
          + (L3tInf N t - (2 * Real.pi * Complex.I)⁻¹ * L3vertSeg N t (7 / 2 : ℝ) T)
          - L3tTail N t‖
      ≤ ‖(2 * Real.pi * Complex.I)⁻¹ *
          (L3vertSeg N t a T - L3horizSeg N t a (7 / 2 : ℝ) (-T) + L3horizSeg N t a (7 / 2 : ℝ) T)
          + (L3tInf N t - (2 * Real.pi * Complex.I)⁻¹ * L3vertSeg N t (7 / 2 : ℝ) T)‖
        + ‖L3tTail N t‖ := norm_sub_le _ _
    _ ≤ (‖(2 * Real.pi * Complex.I)⁻¹ *
          (L3vertSeg N t a T - L3horizSeg N t a (7 / 2 : ℝ) (-T) + L3horizSeg N t a (7 / 2 : ℝ) T)‖
        + ‖L3tInf N t - (2 * Real.pi * Complex.I)⁻¹ * L3vertSeg N t (7 / 2 : ℝ) T‖)
        + ‖L3tTail N t‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ((2 * Real.pi)⁻¹ * (‖L3vertSeg N t a T‖ + ‖L3horizSeg N t a (7 / 2 : ℝ) (-T)‖ +
          ‖L3horizSeg N t a (7 / 2 : ℝ) T‖) + Cr * Tr) + Tt := by
        gcongr
        · rw [norm_mul, hnorm_2piI]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ‖L3vertSeg N t a T - L3horizSeg N t a (7 / 2 : ℝ) (-T) + L3horizSeg N t a (7 / 2 : ℝ) T‖
              ≤ ‖L3vertSeg N t a T - L3horizSeg N t a (7 / 2 : ℝ) (-T)‖ +
                  ‖L3horizSeg N t a (7 / 2 : ℝ) T‖ := norm_add_le _ _
            _ ≤ (‖L3vertSeg N t a T‖ + ‖L3horizSeg N t a (7 / 2 : ℝ) (-T)‖) +
                  ‖L3horizSeg N t a (7 / 2 : ℝ) T‖ := add_le_add (norm_sub_le _ _) le_rfl
        · simpa [Cr, Tr, mul_assoc] using hr
    _ ≤ ((2 * Real.pi)⁻¹ * (Cv * Tv + Ch * Th + Ch * Th) + Cr * Tr) + 1 * Tt := by
        rw [one_mul]
        have hv' : ‖L3vertSeg N t a T‖ ≤ Cv * Tv := by simpa [Tv, mul_assoc] using hv
        have hh_neg' : ‖L3horizSeg N t a (7 / 2 : ℝ) (-T)‖ ≤ Ch * Th := by simpa [Th, mul_assoc] using hh_neg
        have hh_pos' : ‖L3horizSeg N t a (7 / 2 : ℝ) T‖ ≤ Ch * Th := by simpa [Th, mul_assoc] using hh_pos
        gcongr
    _ = ((2 * Real.pi)⁻¹ * Cv) * Tv + ((2 * Real.pi)⁻¹ * (2 * Ch)) * Th + Cr * Tr + 1 * Tt := by ring
    _ ≤ C * Tv + C * Th + C * Tr + C * Tt := by
        gcongr
    _ = C * (Tv + Th + Tr + Tt) := by ring

set_option maxHeartbeats 600000 in
/-- Rectangle boundary evaluation for `L3mellinIntegrand N t` on `[a, 7/2] × [-T, T]`
when `a` lies inside the half-width VK zero-free region (so `ζ(w) ≠ 0` on the rectangle off `1`):
given that `L3mellinIntegrand N t w - (-M1U(P) / (t * (w - 1)^2) + L3meanConcrete N t / (w - 1))`
has a finite limit at `w = 1`, `rectBoundary (L3mellinIntegrand N t) a (7/2) T = (2πi) * L3meanConcrete N t`. -/
theorem rectBoundary_L3mellinIntegrand_eq_of_tendsto_one (N : ℕ) {t a T : ℝ}
    (ht : 0 < t) (ha_half : (1 / 2 : ℝ) ≤ a) (ha1 : a < 1) (hT : 1 ≤ T)
    (hζ_ne : ∀ w : ℂ, a ≤ w.re → w.re ≤ (7 / 2 : ℝ) → |w.im| ≤ T → w ≠ 1 → riemannZeta w ≠ 0)
    (hlim : ∃ L : ℂ, Filter.Tendsto
      (fun w : ℂ => L3mellinIntegrand N t w -
        ((-(M1U_val N : ℂ) / (t : ℂ)) * ((w - 1) ^ 2)⁻¹ +
          L3meanConcrete N t * (w - 1)⁻¹))
      (nhdsWithin 1 ({1}ᶜ)) (nhds L)) :
    rectBoundary (L3mellinIntegrand N t) a (7 / 2 : ℝ) T =
      (2 * Real.pi * Complex.I) * L3meanConcrete N t := by
  obtain ⟨L, hL⟩ := hlim
  set c1 : ℂ := -(M1U_val N : ℂ) / (t : ℂ)
  set c2 : ℂ := L3meanConcrete N t
  let P1 : ℂ → ℂ := fun w => c1 * ((w - 1) ^ 2)⁻¹
  let P2 : ℂ → ℂ := fun w => c2 * (w - 1)⁻¹
  let P : ℂ → ℂ := fun w => P1 w + P2 w
  let g : ℂ → ℂ := fun w => if w = 1 then L else L3mellinIntegrand N t w - P w
  have hP1_cont : ∀ {s : Set ℂ}, (1 : ℂ) ∉ s → ContinuousOn P1 s := by
    intro s hs w hw
    have hne : w - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hs (h ▸ hw))
    exact (continuousAt_const.mul (((continuousAt_id.sub continuousAt_const).pow 2).inv₀ (pow_ne_zero 2 hne))).continuousWithinAt
  have hP2_cont : ∀ {s : Set ℂ}, (1 : ℂ) ∉ s → ContinuousOn P2 s := by
    intro s hs w hw
    have hne : w - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hs (h ▸ hw))
    exact (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀ hne)).continuousWithinAt
  have hP_rect : rectBoundary P a (7 / 2 : ℝ) T = (2 * Real.pi * Complex.I) * c2 := by
    have h1 : rectBoundary (fun w : ℂ => ((w - 1) ^ 2)⁻¹) a (7 / 2 : ℝ) T = 0 := by
      have h := rectBoundary_inv_sub_sq_eq_zero (1 : ℂ) (a := a) (b := (7 / 2 : ℝ)) (T := T)
        (by simp [ha1]) (by simp; norm_num) (by simp; linarith) (by simp; linarith)
      simpa [one_div] using h
    have h2 : rectBoundary (fun w : ℂ => (w - 1)⁻¹) a (7 / 2 : ℝ) T = 2 * Real.pi * Complex.I := by
      have h := rectBoundary_inv_sub_real_eq_two_pi_I (1 : ℝ) (a := a) (b := (7 / 2 : ℝ)) (T := T)
        ha1 (by norm_num) (by linarith)
      simpa [one_div] using h
    have hadd := rectBoundary_add P1 P2 a (7 / 2 : ℝ) T
      ((hP1_cont (s := {w | w.im = -T}) (by simp; linarith)).comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn (fun x _ => by simp)).intervalIntegrable
      ((hP1_cont (s := {w | w.im = T}) (by simp; linarith)).comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn (fun x _ => by simp)).intervalIntegrable
      ((hP1_cont (s := {w | w.re = 7 / 2}) (by simp; norm_num)).comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn (fun y _ => by simp)).intervalIntegrable
      ((hP1_cont (s := {w | w.re = a}) (by simp; linarith)).comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn (fun y _ => by simp)).intervalIntegrable
      ((hP2_cont (s := {w | w.im = -T}) (by simp; linarith)).comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn (fun x _ => by simp)).intervalIntegrable
      ((hP2_cont (s := {w | w.im = T}) (by simp; linarith)).comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn (fun x _ => by simp)).intervalIntegrable
      ((hP2_cont (s := {w | w.re = 7 / 2}) (by simp; norm_num)).comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn (fun y _ => by simp)).intervalIntegrable
      ((hP2_cont (s := {w | w.re = a}) (by simp; linarith)).comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn (fun y _ => by simp)).intervalIntegrable
    have hsm1 : rectBoundary P1 a (7 / 2 : ℝ) T = c1 * rectBoundary (fun w : ℂ => ((w - 1) ^ 2)⁻¹) a (7 / 2 : ℝ) T := by
      simpa [P1, smul_eq_mul] using rectBoundary_smul c1 (fun w : ℂ => ((w - 1) ^ 2)⁻¹) a (7 / 2 : ℝ) T
    have hsm2 : rectBoundary P2 a (7 / 2 : ℝ) T = c2 * rectBoundary (fun w : ℂ => (w - 1)⁻¹) a (7 / 2 : ℝ) T := by
      simpa [P2, smul_eq_mul] using rectBoundary_smul c2 (fun w : ℂ => (w - 1)⁻¹) a (7 / 2 : ℝ) T
    calc rectBoundary P a (7 / 2 : ℝ) T
        = rectBoundary P1 a (7 / 2 : ℝ) T + rectBoundary P2 a (7 / 2 : ℝ) T := hadd
      _ = c1 * 0 + c2 * (2 * Real.pi * Complex.I) := by rw [hsm1, hsm2, h1, h2]
      _ = (2 * Real.pi * Complex.I) * c2 := by ring
  have hg_diff : ∀ w : ℂ, a ≤ w.re → w.re ≤ (7 / 2 : ℝ) → |w.im| ≤ T → w ≠ 1 →
      DifferentiableAt ℂ g w := by
    intro w hre1 hre2 him hw1
    have hζ : riemannZeta w ≠ 0 := hζ_ne w hre1 hre2 him hw1
    have hL3_diff : DifferentiableAt ℂ (L3mellinIntegrand N t) w := by
      unfold L3mellinIntegrand
      have hΓ : DifferentiableAt ℂ Complex.Gamma w := by
        refine Complex.differentiableAt_Gamma w fun n h => ?_
        have hre := congrArg Complex.re h; simp at hre; linarith
      have hM : DifferentiableAt ℂ (M_le_U N) w := by
        unfold M_le_U
        refine DifferentiableAt.fun_sum fun d hd => ?_
        have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hd).1; omega)
        exact (differentiableAt_const _).mul (DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl hd0))
      have hLV : DifferentiableAt ℂ (L_le_V N) w := by
        unfold L_le_V
        refine DifferentiableAt.fun_sum fun e he => ?_
        have he0 : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp he).1; omega)
        exact (differentiableAt_const _).mul (DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl he0))
      have hζ_diff : DifferentiableAt ℂ riemannZeta w := differentiableAt_riemannZeta hw1
      have hζ'_diff : DifferentiableAt ℂ (deriv riemannZeta) w := by
        have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
        have hdiff_on : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
          fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt
        exact (hdiff_on.deriv hopen).differentiableAt (hopen.mem_nhds hw1)
      have hmero : DifferentiableAt ℂ (L3meromorphic N) w := by
        unfold L3meromorphic
        exact ((((differentiableAt_const 1).div hζ_diff hζ).sub hM).mul
          (((hζ'_diff.div hζ_diff hζ).neg).sub hLV)).mul hζ_diff
      have ht_diff : DifferentiableAt ℂ (fun z : ℂ => ((t : ℝ) : ℂ) ^ (-z)) w :=
        DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl (Complex.ofReal_ne_zero.mpr ht.ne'))
      exact (hΓ.mul hmero).mul ht_diff
    have hP_diff : DifferentiableAt ℂ P w := by
      have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
      have h1 : DifferentiableAt ℂ P1 w :=
        (differentiableAt_const c1).mul (((differentiableAt_id.sub (differentiableAt_const 1)).pow 2).inv (pow_ne_zero 2 hw1'))
      have h2 : DifferentiableAt ℂ P2 w :=
        (differentiableAt_const c2).mul ((differentiableAt_id.sub (differentiableAt_const 1)).inv hw1')
      exact h1.add h2
    have hev : g =ᶠ[nhds w] fun z => L3mellinIntegrand N t z - P z := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hw1] with z hz
      dsimp only [g]; rw [if_neg (Set.mem_compl_singleton_iff.mp hz)]
    exact (hL3_diff.sub hP_diff).congr_of_eventuallyEq hev
  have hg_cont : ContinuousOn g (Complex.re ⁻¹' Set.Icc a (7 / 2 : ℝ) ∩ Complex.im ⁻¹' Set.Icc (-T) T) := by
    intro w hw
    by_cases hw1 : w = 1
    · subst hw1
      have htend : ContinuousWithinAt g ({1}ᶜ) 1 := by
        have heq : Set.EqOn g (fun z => L3mellinIntegrand N t z - P z) ({1}ᶜ) := by
          intro z hz; simp [g, Set.mem_compl_singleton_iff.mp hz]
        have h1 : Filter.Tendsto (fun z => L3mellinIntegrand N t z - P z) (nhdsWithin 1 ({1}ᶜ)) (nhds (g 1)) := by
          simpa [g, P, P1, P2, c1, c2] using hL
        exact (h1.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin heq.symm))
      exact (continuousWithinAt_compl_self.mp htend).continuousWithinAt
    · exact (hg_diff w hw.1.1 hw.1.2 (abs_le.mpr hw.2) hw1).continuousAt.continuousWithinAt
  have hg_rect : rectBoundary g a (7 / 2 : ℝ) T = 0 := by
    refine rectBoundary_eq_zero_off_countable g a (7 / 2 : ℝ) T {1} (Set.countable_singleton 1) ?_ ?_
    · refine hg_cont.mono fun w hw => ?_
      rw [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hw
      exact ⟨hw.1, hw.2⟩
    · intro w hw
      have hne : w ≠ 1 := hw.2
      have hmem := hw.1
      rw [Complex.mem_reProdIm, min_eq_left (by linarith : a ≤ 7 / 2), max_eq_right (by linarith : a ≤ 7 / 2),
        min_eq_left (by linarith : -T ≤ T), max_eq_right (by linarith : -T ≤ T)] at hmem
      exact hg_diff w hmem.1.1.le hmem.1.2.le (abs_le.mpr ⟨hmem.2.1.le, hmem.2.2.le⟩) hne
  have hcongr : rectBoundary g a (7 / 2 : ℝ) T =
      rectBoundary (fun w => L3mellinIntegrand N t w - P w) a (7 / 2 : ℝ) T := by
    refine rectBoundary_congr g (fun w => L3mellinIntegrand N t w - P w) a (7 / 2 : ℝ) T ?_ ?_ ?_ ?_
    · intro x _; have hne : (x : ℂ) + -(T : ℂ) * Complex.I ≠ 1 := by
        intro h; have := congrArg Complex.im h; simp at this; linarith
      dsimp only [g]; rw [if_neg hne]
    · intro x _; have hne : (x : ℂ) + (T : ℂ) * Complex.I ≠ 1 := by
        intro h; have := congrArg Complex.im h; simp at this; linarith
      simp [g, hne]
    · intro y _; have hne : ((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp at this; norm_num at this
      dsimp only [g]; rw [if_neg hne]
    · intro y _; have hne : (a : ℂ) + (y : ℂ) * Complex.I ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      simp [g, hne]
  have hP_cont : ∀ {s : Set ℂ}, (1 : ℂ) ∉ s → ContinuousOn P s := fun hs =>
    (hP1_cont hs).add (hP2_cont hs)
  have hsub : rectBoundary (fun w => L3mellinIntegrand N t w - P w) a (7 / 2 : ℝ) T =
      rectBoundary (L3mellinIntegrand N t) a (7 / 2 : ℝ) T - rectBoundary P a (7 / 2 : ℝ) T := by
    have hcont_P_bot : ContinuousOn (fun x : ℝ => P ((x : ℂ) + -(T : ℂ) * Complex.I)) (Set.uIcc a (7 / 2 : ℝ)) :=
      (hP_cont (s := {w | w.im = -T}) (by simp; linarith)).comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn (fun x _ => by simp)
    have hcont_P_top : ContinuousOn (fun x : ℝ => P ((x : ℂ) + (T : ℂ) * Complex.I)) (Set.uIcc a (7 / 2 : ℝ)) :=
      (hP_cont (s := {w | w.im = T}) (by simp; linarith)).comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn (fun x _ => by simp)
    have hcont_P_right : ContinuousOn (fun y : ℝ => P (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) (Set.uIcc (-T) T) :=
      (hP_cont (s := {w | w.re = 7 / 2}) (by simp; norm_num)).comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn (fun y _ => by simp)
    have hcont_P_left : ContinuousOn (fun y : ℝ => P ((a : ℂ) + (y : ℂ) * Complex.I)) (Set.uIcc (-T) T) :=
      (hP_cont (s := {w | w.re = a}) (by simp; linarith)).comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn (fun y _ => by simp)
    have hcont_g_bot : ContinuousOn (fun x : ℝ => g ((x : ℂ) + -(T : ℂ) * Complex.I)) (Set.uIcc a (7 / 2 : ℝ)) :=
      hg_cont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn (fun x hx => by
        rw [Set.uIcc_of_le (by linarith)] at hx; exact ⟨⟨by simp [hx.1], by simp [hx.2]⟩, ⟨by simp, by simp; linarith⟩⟩)
    have hcont_g_top : ContinuousOn (fun x : ℝ => g ((x : ℂ) + (T : ℂ) * Complex.I)) (Set.uIcc a (7 / 2 : ℝ)) :=
      hg_cont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn (fun x hx => by
        rw [Set.uIcc_of_le (by linarith)] at hx; exact ⟨⟨by simp [hx.1], by simp [hx.2]⟩, ⟨by simp; linarith, by simp⟩⟩)
    have hcont_g_right : ContinuousOn (fun y : ℝ => g (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) (Set.uIcc (-T) T) :=
      hg_cont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn (fun y hy => by
        rw [Set.uIcc_of_le (by linarith)] at hy; exact ⟨⟨by simp; linarith, by simp⟩, ⟨by simp [hy.1], by simp [hy.2]⟩⟩)
    have hcont_g_left : ContinuousOn (fun y : ℝ => g ((a : ℂ) + (y : ℂ) * Complex.I)) (Set.uIcc (-T) T) :=
      hg_cont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn (fun y hy => by
        rw [Set.uIcc_of_le (by linarith)] at hy; exact ⟨⟨by simp, by simp; linarith⟩, ⟨by simp [hy.1], by simp [hy.2]⟩⟩)
    have hL3_int1 : IntervalIntegrable (fun x : ℝ => L3mellinIntegrand N t ((x : ℂ) + -(T : ℂ) * Complex.I)) MeasureTheory.volume a (7 / 2 : ℝ) := by
      refine (hcont_g_bot.add hcont_P_bot).intervalIntegrable.congr ?_
      intro x _; have hne : (x : ℂ) + -(T : ℂ) * Complex.I ≠ 1 := by
        intro h; have := congrArg Complex.im h; simp at this; linarith
      dsimp only [Pi.add_apply, g]; rw [if_neg hne]; ring
    have hL3_int2 : IntervalIntegrable (fun x : ℝ => L3mellinIntegrand N t ((x : ℂ) + (T : ℂ) * Complex.I)) MeasureTheory.volume a (7 / 2 : ℝ) := by
      refine (hcont_g_top.add hcont_P_top).intervalIntegrable.congr ?_
      intro x _; have hne : (x : ℂ) + (T : ℂ) * Complex.I ≠ 1 := by
        intro h; have := congrArg Complex.im h; simp at this; linarith
      dsimp only [Pi.add_apply, g]; rw [if_neg hne]; ring
    have hL3_int3 : IntervalIntegrable (fun y : ℝ => L3mellinIntegrand N t (((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) MeasureTheory.volume (-T) T := by
      refine (hcont_g_right.add hcont_P_right).intervalIntegrable.congr ?_
      intro y _; have hne : ((7 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp at this; norm_num at this
      dsimp only [Pi.add_apply, g]; rw [if_neg hne]; ring
    have hL3_int4 : IntervalIntegrable (fun y : ℝ => L3mellinIntegrand N t ((a : ℂ) + (y : ℂ) * Complex.I)) MeasureTheory.volume (-T) T := by
      refine (hcont_g_left.add hcont_P_left).intervalIntegrable.congr ?_
      intro y _; have hne : (a : ℂ) + (y : ℂ) * Complex.I ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      simp [g, hne]
    exact rectBoundary_sub (L3mellinIntegrand N t) P a (7 / 2 : ℝ) T
      hL3_int1 hL3_int2 hL3_int3 hL3_int4
      hcont_P_bot.intervalIntegrable hcont_P_top.intervalIntegrable
      hcont_P_right.intervalIntegrable hcont_P_left.intervalIntegrable
  rw [hcongr, hsub, hP_rect] at hg_rect
  exact sub_eq_zero.mp hg_rect

/-- Analytic Laurent limit of `L3mellinIntegrand N t w` at the double pole `w = 1`:
subtracting `(-(M1U (paramP N)) / t) * (w - 1)⁻² + L3meanConcrete N t * (w - 1)⁻¹`
removes the singularity at `w = 1`. -/
lemma tendsto_L3mellinIntegrand_sub_principal_at_one
    (N : ℕ) (t : ℝ) (ht : 0 < t) :
    ∃ L : ℂ, Filter.Tendsto
      (fun w : ℂ =>
        L3mellinIntegrand N t w -
          ((-(M1U_val N : ℂ) / (t : ℂ)) * ((w - 1) ^ 2)⁻¹ +
            L3meanConcrete N t * (w - 1)⁻¹))
      (nhdsWithin 1 ({1}ᶜ)) (nhds L) := by
  -- Holomorphic extension `f w = (w - 1) * ζ(w)` near `w = 1`, with `f 1 = 1`.
  let f : ℂ → ℂ := fun w => if w = 1 then 1 else (w - 1) * riemannZeta w
  have hf_cont1 : ContinuousAt f 1 := by
    rw [← continuousWithinAt_compl_self]
    have hres : Filter.Tendsto (fun w : ℂ => (w - 1) * riemannZeta w) (nhdsWithin 1 ({1}ᶜ)) (nhds (f 1)) := by
      simpa [f] using riemannZeta_residue_one
    exact hres.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin (fun w hw => by
      dsimp only [f]; rw [if_neg (Set.mem_compl_singleton_iff.mp hw)]))
  have hf_diffOn : DifferentiableOn ℂ f (Metric.ball 1 (1 / 2)) := by
    rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))]
    refine ⟨?_, hf_cont1⟩
    intro w hw
    have hw1 : w ≠ 1 := Set.mem_compl_singleton_iff.mp hw.2
    have hdiff : DifferentiableAt ℂ (fun z => (z - 1) * riemannZeta z) w :=
      (differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hw1)
    have hev : f =ᶠ[nhds w] fun z => (z - 1) * riemannZeta z := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hw1] with z hz
      dsimp only [f]; rw [if_neg (Set.mem_compl_singleton_iff.mp hz)]
    exact (hdiff.congr_of_eventuallyEq hev).differentiableWithinAt
  have hf_ana : AnalyticAt ℂ f 1 :=
    hf_diffOn.analyticAt (Metric.isOpen_ball.mem_nhds (by norm_num))
  have hf_diff1 : DifferentiableAt ℂ f 1 := hf_ana.differentiableAt
  have hf1 : f 1 = 1 := by simp [f]
  have hf_ne1 : f 1 ≠ 0 := by simp [hf1]
  have hf'_ana : AnalyticAt ℂ (deriv f) 1 := hf_ana.deriv
  -- Analyticity of `Gamma`, `t^(-w)`, `M_le_U N`, `L_le_V N` at `w = 1`.
  have hΓ_ana : AnalyticAt ℂ Complex.Gamma 1 := by
    have hdiff : DifferentiableOn ℂ Complex.Gamma (Metric.ball 1 (1 / 2)) := by
      intro w hw
      have hre : 0 < w.re := by
        have h1 : ‖w - 1‖ < 1 / 2 := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hw
        have h2 : |w.re - 1| ≤ ‖w - 1‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - 1)
        linarith [(abs_lt.mp (lt_of_le_of_lt h2 h1)).1]
      exact (Complex.differentiableAt_Gamma w (fun m => by
        intro hm; have := congrArg Complex.re hm; simp at this; linarith)).differentiableWithinAt
    exact hdiff.analyticAt (Metric.isOpen_ball.mem_nhds (by norm_num))
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpow_ana : AnalyticAt ℂ (fun w : ℂ => (t : ℂ) ^ (-w)) 1 := by
    have heq : (fun w : ℂ => (t : ℂ) ^ (-w)) = fun w => Complex.exp (Complex.log (t : ℂ) * (-w)) := by
      ext w; rw [Complex.cpow_def_of_ne_zero ht_ne]
    rw [heq]
    exact ((analyticAt_const.mul analyticAt_id.neg).cexp)
  have hM_ana : AnalyticAt ℂ (M_le_U N) 1 := by
    unfold M_le_U
    refine Finset.analyticAt_fun_sum _ (fun d hd => ?_)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
    have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
    have heq : (fun w : ℂ => (moebius d : ℂ) * (d : ℂ) ^ (-w)) =
        fun w => (moebius d : ℂ) * Complex.exp (Complex.log (d : ℂ) * (-w)) := by
      ext w; rw [Complex.cpow_def_of_ne_zero hd_ne]
    rw [heq]
    exact analyticAt_const.mul ((analyticAt_const.mul analyticAt_id.neg).cexp)
  have hL_ana : AnalyticAt ℂ (L_le_V N) 1 := by
    unfold L_le_V
    refine Finset.analyticAt_fun_sum _ (fun e he => ?_)
    have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp he).1
    have he_ne : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he_pos.ne'
    have heq : (fun w : ℂ => (vonMangoldt e : ℂ) * (e : ℂ) ^ (-w)) =
        fun w => (vonMangoldt e : ℂ) * Complex.exp (Complex.log (e : ℂ) * (-w)) := by
      ext w; rw [Complex.cpow_def_of_ne_zero he_ne]
    rw [heq]
    exact analyticAt_const.mul ((analyticAt_const.mul analyticAt_id.neg).cexp)
  -- Define `H w` so that `L3mellinIntegrand N t w = H w / (w - 1)^2` on a punctured nhd of `1`.
  let A : ℂ → ℂ := fun w => Complex.Gamma w * (t : ℂ) ^ (-w)
  let B : ℂ → ℂ := fun w => (w - 1) - M_le_U N w * f w
  let C : ℂ → ℂ := fun w => 1 - (w - 1) * (deriv f w / f w + L_le_V N w)
  let H : ℂ → ℂ := fun w => A w * B w * C w
  have hA_ana : AnalyticAt ℂ A 1 := hΓ_ana.mul hpow_ana
  have hB_ana : AnalyticAt ℂ B 1 := (analyticAt_id.sub analyticAt_const).sub (hM_ana.mul hf_ana)
  have hC_ana : AnalyticAt ℂ C 1 :=
    analyticAt_const.sub ((analyticAt_id.sub analyticAt_const).mul ((hf'_ana.div hf_ana hf_ne1).add hL_ana))
  have hH_ana : AnalyticAt ℂ H 1 := (hA_ana.mul hB_ana).mul hC_ana
  -- Compute `M_le_U N 1`, `deriv (M_le_U N) 1`, `L_le_V N 1`.
  have hM1 : M_le_U N 1 = (M1U_val N : ℂ) := by
    unfold M_le_U M1U_val
    push_cast
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Complex.cpow_neg_one, div_eq_mul_inv]
  have hM1' : HasDerivAt (M_le_U N) (M1U_deriv N : ℂ) 1 := by
    unfold M_le_U M1U_deriv
    have hsum : HasDerivAt
        (fun w : ℂ => ∑ d ∈ Finset.Icc 1 (Nat.floor (vaughanU N)), (moebius d : ℂ) * (d : ℂ) ^ (-w))
        (∑ d ∈ Finset.Icc 1 (Nat.floor (vaughanU N)),
          (moebius d : ℂ) * (-(Complex.log (d : ℂ)) * (d : ℂ)⁻¹)) 1 := by
      refine HasDerivAt.fun_sum (fun d hd => ?_)
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
      have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
      have h1 : HasDerivAt (fun w : ℂ => (d : ℂ) ^ (-w)) (-(Complex.log (d : ℂ)) * (d : ℂ)⁻¹) 1 := by
        have heq : (fun w : ℂ => (d : ℂ) ^ (-w)) = fun w => Complex.exp (Complex.log (d : ℂ) * (-w)) := by
          ext w; rw [Complex.cpow_def_of_ne_zero hd_ne]
        rw [heq]
        have hd1 : HasDerivAt (fun w : ℂ => Complex.log (d : ℂ) * (-w)) (Complex.log (d : ℂ) * (-1)) 1 :=
          (hasDerivAt_id 1).neg.const_mul (Complex.log (d : ℂ))
        have h2 := hd1.cexp
        have hval : Complex.exp (Complex.log (d : ℂ) * (-1)) * (Complex.log (d : ℂ) * (-1)) =
            -(Complex.log (d : ℂ)) * (d : ℂ)⁻¹ := by
          rw [← Complex.cpow_def_of_ne_zero hd_ne, Complex.cpow_neg_one]; ring
        rwa [hval] at h2
      exact h1.const_mul (moebius d : ℂ)
    convert hsum using 1
    push_cast
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
    simp [div_eq_mul_inv, mul_assoc]
  have hL1 : L_le_V N 1 = (L1V N : ℂ) := by
    unfold L_le_V L1V
    push_cast
    refine Finset.sum_congr rfl (fun e he => ?_)
    rw [Complex.cpow_neg_one, div_eq_mul_inv]
  -- Compute `A 1`, `HasDerivAt A _ 1`, `B 1`, `HasDerivAt B _ 1`, `C 1`, `HasDerivAt C _ 1`.
  have hΓ_deriv1 : HasDerivAt Complex.Gamma (-Real.eulerMascheroniConstant : ℂ) 1 := by
    have hd : HasDerivAt Complex.Gamma (deriv Complex.Gamma 1) 1 := hΓ_ana.differentiableAt.hasDerivAt
    have hdig : Complex.digamma 1 = -Real.eulerMascheroniConstant := Complex.digamma_one
    unfold Complex.digamma logDeriv at hdig
    simp only [Pi.div_apply, Complex.Gamma_one, div_one] at hdig
    rwa [hdig] at hd
  have hpow_deriv1 : HasDerivAt (fun w : ℂ => (t : ℂ) ^ (-w)) (-(Complex.log (t : ℂ)) * (t : ℂ)⁻¹) 1 := by
    have heq : (fun w : ℂ => (t : ℂ) ^ (-w)) = fun w => Complex.exp (Complex.log (t : ℂ) * (-w)) := by
      ext w; rw [Complex.cpow_def_of_ne_zero ht_ne]
    rw [heq]
    have hd1 : HasDerivAt (fun w : ℂ => Complex.log (t : ℂ) * (-w)) (Complex.log (t : ℂ) * (-1)) 1 :=
      (hasDerivAt_id 1).neg.const_mul (Complex.log (t : ℂ))
    have h2 := hd1.cexp
    have hval : Complex.exp (Complex.log (t : ℂ) * (-1)) * (Complex.log (t : ℂ) * (-1)) =
        -(Complex.log (t : ℂ)) * (t : ℂ)⁻¹ := by
      rw [← Complex.cpow_def_of_ne_zero ht_ne, Complex.cpow_neg_one]; ring
    rwa [hval] at h2
  have hA1 : A 1 = (t : ℂ)⁻¹ := by simp [A, Complex.cpow_neg_one]
  have hA_deriv : HasDerivAt A ((Complex.log (1 / (t : ℂ)) - Real.eulerMascheroniConstant) / (t : ℂ)) 1 := by
    have h1 := hΓ_deriv1.fun_mul hpow_deriv1
    have hlog_inv : Complex.log (1 / (t : ℂ)) = -Complex.log (t : ℂ) := by
      rw [one_div, ← Complex.ofReal_inv, ← Complex.ofReal_log (inv_nonneg.mpr ht.le),
        Real.log_inv, Complex.ofReal_neg, Complex.ofReal_log ht.le]
    have hval : (-Real.eulerMascheroniConstant : ℂ) * (t : ℂ) ^ (-(1 : ℂ)) +
        Complex.Gamma 1 * (-(Complex.log (t : ℂ)) * (t : ℂ)⁻¹) =
        (Complex.log (1 / (t : ℂ)) - Real.eulerMascheroniConstant) / (t : ℂ) := by
      rw [Complex.Gamma_one, Complex.cpow_neg_one, hlog_inv]; ring
    rwa [hval] at h1
  have hB1 : B 1 = -(M1U_val N : ℂ) := by simp [B, hM1, hf1]
  have hB_deriv : HasDerivAt B (1 - (M1U_deriv N : ℂ) - (M1U_val N : ℂ) * deriv f 1) 1 := by
    have h1 : HasDerivAt (fun w : ℂ => w - 1) 1 1 := (hasDerivAt_id 1).sub_const 1
    have h2 : HasDerivAt (fun w : ℂ => M_le_U N w * f w)
        ((M1U_deriv N : ℂ) * f 1 + M_le_U N 1 * deriv f 1) 1 :=
      hM1'.fun_mul hf_diff1.hasDerivAt
    have h3 : HasDerivAt B (1 - ((M1U_deriv N : ℂ) * f 1 + M_le_U N 1 * deriv f 1)) 1 :=
      h1.fun_sub h2
    have hval : 1 - ((M1U_deriv N : ℂ) * f 1 + M_le_U N 1 * deriv f 1) =
        1 - (M1U_deriv N : ℂ) - (M1U_val N : ℂ) * deriv f 1 := by
      rw [hM1, hf1]; ring
    rwa [hval] at h3
  have hC1 : C 1 = 1 := by simp [C]
  have hC_deriv : HasDerivAt C (-(deriv f 1 + (L1V N : ℂ))) 1 := by
    have hquot_diff : DifferentiableAt ℂ (fun w => deriv f w / f w + L_le_V N w) 1 :=
      (hf'_ana.div hf_ana hf_ne1).add hL_ana |>.differentiableAt
    have h1 : HasDerivAt (fun w : ℂ => (w - 1) * (deriv f w / f w + L_le_V N w))
        (1 * (deriv f 1 / f 1 + L_le_V N 1) + (1 - 1) * deriv (fun w => deriv f w / f w + L_le_V N w) 1) 1 :=
      ((hasDerivAt_id 1).sub_const 1).fun_mul hquot_diff.hasDerivAt
    have h2 : HasDerivAt C (-(1 * (deriv f 1 / f 1 + L_le_V N 1) +
        (1 - 1) * deriv (fun w => deriv f w / f w + L_le_V N w) 1)) 1 :=
      h1.const_sub (1 : ℂ)
    convert h2 using 1
    rw [hf1, div_one, hL1]; ring
  -- Hence `H 1` and `deriv H 1`.
  have hH1 : H 1 = -(M1U_val N : ℂ) / (t : ℂ) := by
    simp [H, hA1, hB1, hC1, div_eq_mul_inv, mul_comm]
  have hH_deriv : HasDerivAt H (L3meanConcrete N t) 1 := by
    have h1 := (hA_deriv.fun_mul hB_deriv).fun_mul hC_deriv
    have hval :
        (((Complex.log (1 / (t : ℂ)) - Real.eulerMascheroniConstant) / (t : ℂ)) * B 1 +
          A 1 * (1 - (M1U_deriv N : ℂ) - (M1U_val N : ℂ) * deriv f 1)) * C 1 +
          A 1 * B 1 * (-(deriv f 1 + (L1V N : ℂ))) = L3meanConcrete N t := by
      unfold L3meanConcrete c0N
      rw [hA1, hB1, hC1]
      push_cast
      field_simp [ht_ne]
      ring
    rwa [hval] at h1
  -- Taylor expansion of analytic `H` at `w = 1`: `(H w - H 1 - H'(1)(w-1)) / (w-1)^2 → H''(1)/2`.
  have hH_taylor : ∃ L : ℂ, Filter.Tendsto
      (fun w : ℂ => (H w - H 1 - L3meanConcrete N t * (w - 1)) / (w - 1) ^ 2)
      (nhdsWithin 1 ({1}ᶜ)) (nhds L) := by
    let Q : ℂ → ℂ := fun w => if w = 1 then L3meanConcrete N t else (H w - H 1) / (w - 1)
    have hQ_cont1 : ContinuousAt Q 1 := by
      rw [← continuousWithinAt_compl_self]
      have hsl : Filter.Tendsto (fun w => (H w - H 1) / (w - 1)) (nhdsWithin 1 ({1}ᶜ)) (nhds (Q 1)) := by
        simpa [Q] using (hasDerivAt_iff_tendsto_slope.mp hH_deriv).congr (fun w => by simp [slope_def_field, div_eq_inv_mul])
      exact hsl.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin (fun w hw => by
        dsimp only [Q]; rw [if_neg (Set.mem_compl_singleton_iff.mp hw)]))
    have hH_ev_diff : ∀ᶠ w in nhds (1 : ℂ), DifferentiableAt ℂ H w :=
      hH_ana.eventually_analyticAt.mono (fun _ hz => hz.differentiableAt)
    obtain ⟨r, hr, hH_diffOn⟩ := Metric.eventually_nhds_iff_ball.mp hH_ev_diff
    have hQ_diffOn : DifferentiableOn ℂ Q (Metric.ball 1 r) := by
      rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))]
      refine ⟨?_, hQ_cont1⟩
      intro w hw
      have hw1 : w ≠ 1 := Set.mem_compl_singleton_iff.mp hw.2
      have hdiff : DifferentiableAt ℂ (fun z => (H z - H 1) / (z - 1)) w :=
        ((hH_diffOn w hw.1).sub (differentiableAt_const _)).div
          (differentiableAt_id.sub (differentiableAt_const 1)) (sub_ne_zero.mpr hw1)
      have hev : Q =ᶠ[nhds w] fun z => (H z - H 1) / (z - 1) := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hw1] with z hz
        dsimp only [Q]; rw [if_neg (Set.mem_compl_singleton_iff.mp hz)]
      exact (hdiff.congr_of_eventuallyEq hev).differentiableWithinAt
    have hQ_diff1 : DifferentiableAt ℂ Q 1 :=
      hQ_diffOn.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    refine ⟨deriv Q 1, ?_⟩
    have hsl := hasDerivAt_iff_tendsto_slope.mp hQ_diff1.hasDerivAt
    refine hsl.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin (fun w hw => ?_))
    have hw1 : w ≠ 1 := Set.mem_compl_singleton_iff.mp hw
    have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
    simp only [slope_def_field, Q, if_neg hw1, if_true]
    field_simp [hw1']
  -- Finally, on a punctured neighborhood of `1`, `L3mellinIntegrand N t w = H w / (w - 1)^2`.
  obtain ⟨L, hL⟩ := hH_taylor
  refine ⟨L, hL.congr' ?_⟩
  have hf_ne_ev : ∀ᶠ w in nhds 1, f w ≠ 0 :=
    hf_ana.continuousAt.eventually_ne hf_ne1
  have hball_ev : ∀ᶠ w in nhds 1, w ∈ Metric.ball (1 : ℂ) (1 / 2) :=
    Metric.isOpen_ball.mem_nhds (by norm_num)
  filter_upwards [nhdsWithin_le_nhds hf_ne_ev, nhdsWithin_le_nhds hball_ev, self_mem_nhdsWithin] with w hfw hwb hw1
  have hw1_ne : w ≠ 1 := Set.mem_compl_singleton_iff.mp hw1
  have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr hw1_ne
  have hfw_eq : f w = (w - 1) * riemannZeta w := by simp [f, hw1_ne]
  have hζ_ne : riemannZeta w ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hfw_eq; exact hfw hfw_eq
  have hζ_eq : riemannZeta w = f w / (w - 1) := by
    rw [hfw_eq]; field_simp [hw1']
  have hf'_eq : deriv f w = riemannZeta w + (w - 1) * deriv riemannZeta w := by
    have hev : f =ᶠ[nhds w] fun z => (z - 1) * riemannZeta z := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hw1_ne] with z hz
      dsimp only [f]; rw [if_neg (Set.mem_compl_singleton_iff.mp hz)]
    rw [hev.deriv_eq]
    have hd := ((hasDerivAt_id w).sub_const 1).fun_mul (differentiableAt_riemannZeta hw1_ne).hasDerivAt
    simpa [one_mul] using hd.deriv
  have hlogd : -(deriv riemannZeta w / riemannZeta w) = 1 / (w - 1) - deriv f w / f w := by
    rw [hf'_eq, hfw_eq]
    field_simp [hw1', hζ_ne]
    ring
  have hL3_eq : L3mellinIntegrand N t w = H w / (w - 1) ^ 2 := by
    simp only [L3mellinIntegrand, L3meromorphic_eq_cancel N w hζ_ne, H, A, B, C]
    rw [hlogd, hζ_eq]
    field_simp [hw1']; ring
  rw [hL3_eq, hH1]
  field_simp [hw1']; ring

/-- In the half-width VK rectangle `[a, 7/2] × [-T, T]` (`w ≠ 1`), `ζ(w) ≠ 0`. -/
lemma riemannZeta_ne_zero_in_half_VK (hVK_ax : ZetaZeroVKRegion) {a T : ℝ}
    (ha_half : (1 / 2 : ℝ) ≤ a) (hT : 1 ≤ T)
    (ha_VK : 1 - (1 / 2 : ℝ) * min (delta0 hVK_ax) (cVK hVK_ax / vkF (T + 3)) ≤ a)
    {w : ℂ} (hre1 : a ≤ w.re) (him : |w.im| ≤ T) :
    riemannZeta w ≠ 0 := by
  by_cases hre_ge1 : 1 ≤ w.re
  · exact riemannZeta_ne_zero_of_one_le_re hre_ge1
  · push_neg at hre_ge1
    have hre_pos : 0 < w.re := by linarith
    intro hζ0
    have hmem : w ∈ zetaZerosUpTo (T + 3) :=
      mem_zetaZerosUpTo.mpr ⟨hζ0, ⟨by linarith, by linarith⟩, abs_le.mp (him.trans (by linarith))⟩
    have hbd : w.re ≤ 1 - min (delta0 hVK_ax) (cVK hVK_ax / vkF (T + 3)) :=
      hVK_spec hVK_ax (T + 3) (by linarith) w hmem
    have hmin_pos : 0 < min (delta0 hVK_ax) (cVK hVK_ax / vkF (T + 3)) := by
      refine lt_min (hdelta0 hVK_ax) (div_pos (hcVK hVK_ax) ?_)
      unfold vkF
      have h3 : (3 : ℝ) ≤ T + 3 := by linarith
      have hlog1 : (1 : ℝ) < Real.log (T + 3) := by
        have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3
        linarith [Real.log_three_gt_d9]
      exact mul_pos (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_pos_of_pos (Real.log_pos hlog1) _)
    linarith

/-- Unconditional 4-segment contour bound for `‖L3t N t - L3meanConcrete N t‖` on any
half-width VK rectangle `[a, 7/2] × [-T, T]`, parameterized over `ZetaZeroVKRegion` and
`ZetaVKRegionBounds`. -/
theorem norm_L3t_sub_L3meanConcrete_le
    (hVK_ax : ZetaZeroVKRegion) (hB : ZetaVKRegionBounds hVK_ax) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 3 ≤ N → ∀ {t a T : ℝ},
      0 < t → (1 / 2 : ℝ) ≤ a → a < 1 → 1 ≤ T →
      1 - (1 / 2 : ℝ) * min (delta0 hVK_ax) (cVK hVK_ax / vkF (T + 3)) ≤ a →
      ‖L3t N t - L3meanConcrete N t‖ ≤
        C * ((vaughanU N) ^ (2 * (1 - a)) * (logN N) ^ 3 * (1 / (1 - a) + 1) ^ 2 * t ^ (-a)
          + (vaughanU N) ^ (2 * (1 - a)) * (logN N) ^ 3 * (Real.log (T + 2) + 2) ^ 2 *
              max (t ^ (-a)) (t ^ (-(7 / 2 : ℝ))) * Real.exp (-(Real.pi / 4) * T)
          + t ^ (-(7 / 2 : ℝ)) * Real.exp (-(Real.pi / 4) * T)
          + (4 / t) ^ 2 * (Real.exp (-t / 2)) ^ (N + 1) / (1 - Real.exp (-t / 2))) := by
  obtain ⟨Cv, hCv, hv_bd⟩ := norm_L3vertSeg_VK_uniform_le hVK_ax hB
  obtain ⟨Ch, hCh, hh_bd⟩ := norm_L3horizSeg_VK_exp_le hVK_ax hB
  set Cr : ℝ := (4 / (Real.pi ^ 2)) * (∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) *
      (512 * Real.sqrt (2 * Real.pi))
  have hCr_nn : 0 ≤ Cr := by
    dsimp [Cr]
    have hts : 0 ≤ ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := tsum_nonneg fun n => by positivity
    positivity
  set C : ℝ := max (max ((2 * Real.pi)⁻¹ * Cv) ((2 * Real.pi)⁻¹ * (2 * Ch))) (max Cr 1)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨C, hC_pos, fun {N} hN3 {t a T} ht ha_half ha1 hT ha_VK => ?_⟩
  have hrect : rectBoundary (L3mellinIntegrand N t) a (7 / 2 : ℝ) T =
      (2 * Real.pi * Complex.I) * L3meanConcrete N t :=
    rectBoundary_L3mellinIntegrand_eq_of_tendsto_one N ht ha_half ha1 hT
      (fun w hre1 _ him _ => riemannZeta_ne_zero_in_half_VK hVK_ax ha_half hT ha_VK hre1 him)
      (tendsto_L3mellinIntegrand_sub_principal_at_one N t ht)
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
  have hdecomp : L3t N t - L3meanConcrete N t =
      (L3tInf N t - (2 * Real.pi * Complex.I)⁻¹ * L3vertSeg N t (7 / 2 : ℝ) T)
      + (2 * Real.pi * Complex.I)⁻¹ * L3vertSeg N t a T
      + (2 * Real.pi * Complex.I)⁻¹ * (L3horizSeg N t a (7 / 2 : ℝ) T - L3horizSeg N t a (7 / 2 : ℝ) (-T))
      - L3tTail N t := by
    have hmean : L3meanConcrete N t =
        (2 * Real.pi * Complex.I)⁻¹ *
          (L3horizSeg N t a (7 / 2 : ℝ) (-T) - L3horizSeg N t a (7 / 2 : ℝ) T
            + L3vertSeg N t (7 / 2 : ℝ) T - L3vertSeg N t a T) := by
      have h := congrArg (fun z => (2 * Real.pi * Complex.I)⁻¹ * z) hrect
      rw [inv_mul_cancel_left₀ h2piI] at h
      rw [← h]
      congr 1
      unfold rectBoundary L3horizSeg L3vertSeg
      simp only [smul_eq_mul, Complex.ofReal_neg]
    rw [hmean, show L3t N t = L3tInf N t - L3tTail N t by rw [L3tInf_eq_L3t_add_tail N ht]; ring]
    ring
  have hnorm_inv : ‖((2 * Real.pi * Complex.I : ℂ)⁻¹)‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have htail := norm_L3tTail_le N ht
  have hright := norm_L3tInf_sub_vertSeg_seven_halves_le N ht hT
  have hU_ge1 : (1 : ℝ) ≤ vaughanU N := by
    unfold vaughanU arcCutoff
    exact Real.one_le_sqrt.mpr (Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) _))
  have hmax_eq : max (1 : ℝ) ((vaughanU N) ^ (1 - a)) ^ 2 = (vaughanU N) ^ (2 * (1 - a)) := by
    rw [max_eq_right (Real.one_le_rpow hU_ge1 (by linarith)), ← Real.rpow_natCast,
      ← Real.rpow_mul (vaughanU_pos N).le]
    ring_nf
  have hvert := hv_bd hN3 ht ha_half ha1 hT ha_VK
  have hTpos : 0 < T := by linarith
  have hhor_pos := hh_bd hN3 ht ha_half (by linarith) (show (1 : ℝ) ≤ |T| by rw [abs_of_pos hTpos]; exact hT)
    (by rwa [abs_of_pos hTpos])
  have hhor_neg := hh_bd hN3 ht ha_half (by linarith) (show (1 : ℝ) ≤ |-T| by rw [abs_neg, abs_of_pos hTpos]; exact hT)
    (by rwa [abs_neg, abs_of_pos hTpos])
  rw [hmax_eq] at hhor_pos hhor_neg
  have hhor_sub : ‖L3horizSeg N t a (7 / 2 : ℝ) T - L3horizSeg N t a (7 / 2 : ℝ) (-T)‖ ≤
      2 * Ch * ((vaughanU N) ^ (2 * (1 - a)) * (logN N) ^ 3 * (Real.log (T + 2) + 2) ^ 2 *
        max (t ^ (-a)) (t ^ (-(7 / 2 : ℝ))) * Real.exp (-(Real.pi / 4) * T)) := by
    rw [abs_of_pos hTpos] at hhor_pos
    rw [abs_neg, abs_of_pos hTpos] at hhor_neg
    calc ‖L3horizSeg N t a (7 / 2 : ℝ) T - L3horizSeg N t a (7 / 2 : ℝ) (-T)‖
        ≤ ‖L3horizSeg N t a (7 / 2 : ℝ) T‖ + ‖L3horizSeg N t a (7 / 2 : ℝ) (-T)‖ := norm_sub_le _ _
      _ ≤ Ch * ((vaughanU N) ^ (2 * (1 - a)) * (logN N) ^ 3 * (Real.log (T + 2) + 2) ^ 2 *
            max (t ^ (-a)) (t ^ (-(7 / 2 : ℝ))) * Real.exp (-(Real.pi / 4) * T)) +
          Ch * ((vaughanU N) ^ (2 * (1 - a)) * (logN N) ^ 3 * (Real.log (T + 2) + 2) ^ 2 *
            max (t ^ (-a)) (t ^ (-(7 / 2 : ℝ))) * Real.exp (-(Real.pi / 4) * T)) :=
          add_le_add (by simpa [mul_assoc] using hhor_pos) (by simpa [mul_assoc] using hhor_neg)
      _ = 2 * Ch * ((vaughanU N) ^ (2 * (1 - a)) * (logN N) ^ 3 * (Real.log (T + 2) + 2) ^ 2 *
            max (t ^ (-a)) (t ^ (-(7 / 2 : ℝ))) * Real.exp (-(Real.pi / 4) * T)) := by ring
  have hC1 : (2 * Real.pi)⁻¹ * Cv ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2 : (2 * Real.pi)⁻¹ * (2 * Ch) ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC3 : Cr ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC4 : (1 : ℝ) ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have h1_nn : 0 ≤ (vaughanU N) ^ (2 * (1 - a)) * (logN N) ^ 3 * (1 / (1 - a) + 1) ^ 2 * t ^ (-a) := by
    have hL_nn : 0 ≤ logN N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (vaughanU_pos N).le _) (pow_nonneg hL_nn 3))
      (sq_nonneg _)) (Real.rpow_nonneg ht.le _)
  have h2_nn : 0 ≤ (vaughanU N) ^ (2 * (1 - a)) * (logN N) ^ 3 * (Real.log (T + 2) + 2) ^ 2 *
      max (t ^ (-a)) (t ^ (-(7 / 2 : ℝ))) * Real.exp (-(Real.pi / 4) * T) := by
    have hL_nn : 0 ≤ logN N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (vaughanU_pos N).le _) (pow_nonneg hL_nn 3))
      (sq_nonneg _)) (le_trans (Real.rpow_nonneg ht.le _) (le_max_left _ _))) (Real.exp_pos _).le
  have h3_nn : 0 ≤ t ^ (-(7 / 2 : ℝ)) * Real.exp (-(Real.pi / 4) * T) := by positivity
  have h4_nn : 0 ≤ (4 / t) ^ 2 * (Real.exp (-t / 2)) ^ (N + 1) / (1 - Real.exp (-t / 2)) := by
    have h1 : 0 < 1 - Real.exp (-t / 2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    positivity
  rw [hdecomp]
  calc ‖(L3tInf N t - (2 * Real.pi * Complex.I)⁻¹ * L3vertSeg N t (7 / 2 : ℝ) T)
        + (2 * Real.pi * Complex.I)⁻¹ * L3vertSeg N t a T
        + (2 * Real.pi * Complex.I)⁻¹ * (L3horizSeg N t a (7 / 2 : ℝ) T - L3horizSeg N t a (7 / 2 : ℝ) (-T))
        - L3tTail N t‖
      ≤ ‖L3tInf N t - (2 * Real.pi * Complex.I)⁻¹ * L3vertSeg N t (7 / 2 : ℝ) T‖
        + ‖(2 * Real.pi * Complex.I)⁻¹ * L3vertSeg N t a T‖
        + ‖(2 * Real.pi * Complex.I)⁻¹ * (L3horizSeg N t a (7 / 2 : ℝ) T - L3horizSeg N t a (7 / 2 : ℝ) (-T))‖
        + ‖L3tTail N t‖ := by
        have htri1 := norm_sub_le
          ((L3tInf N t - (2 * Real.pi * Complex.I)⁻¹ * L3vertSeg N t (7 / 2 : ℝ) T)
            + (2 * Real.pi * Complex.I)⁻¹ * L3vertSeg N t a T
            + (2 * Real.pi * Complex.I)⁻¹ * (L3horizSeg N t a (7 / 2 : ℝ) T - L3horizSeg N t a (7 / 2 : ℝ) (-T)))
          (L3tTail N t)
        have htri2 := norm_add_le
          ((L3tInf N t - (2 * Real.pi * Complex.I)⁻¹ * L3vertSeg N t (7 / 2 : ℝ) T)
            + (2 * Real.pi * Complex.I)⁻¹ * L3vertSeg N t a T)
          ((2 * Real.pi * Complex.I)⁻¹ * (L3horizSeg N t a (7 / 2 : ℝ) T - L3horizSeg N t a (7 / 2 : ℝ) (-T)))
        have htri3 := norm_add_le
          (L3tInf N t - (2 * Real.pi * Complex.I)⁻¹ * L3vertSeg N t (7 / 2 : ℝ) T)
          ((2 * Real.pi * Complex.I)⁻¹ * L3vertSeg N t a T)
        linarith
    _ ≤ Cr * (t ^ (-(7 / 2 : ℝ)) * Real.exp (-(Real.pi / 4) * T))
        + ((2 * Real.pi)⁻¹ * Cv) * ((vaughanU N) ^ (2 * (1 - a)) * (logN N) ^ 3 * (1 / (1 - a) + 1) ^ 2 * t ^ (-a))
        + ((2 * Real.pi)⁻¹ * (2 * Ch)) * ((vaughanU N) ^ (2 * (1 - a)) * (logN N) ^ 3 * (Real.log (T + 2) + 2) ^ 2 *
            max (t ^ (-a)) (t ^ (-(7 / 2 : ℝ))) * Real.exp (-(Real.pi / 4) * T))
        + 1 * ((4 / t) ^ 2 * (Real.exp (-t / 2)) ^ (N + 1) / (1 - Real.exp (-t / 2))) := by
        rw [norm_mul, norm_mul, hnorm_inv]
        have hv' : (2 * Real.pi)⁻¹ * ‖L3vertSeg N t a T‖ ≤
            ((2 * Real.pi)⁻¹ * Cv) * ((vaughanU N) ^ (2 * (1 - a)) * (logN N) ^ 3 * (1 / (1 - a) + 1) ^ 2 * t ^ (-a)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using hvert) (by positivity)
        have hh' : (2 * Real.pi)⁻¹ * ‖L3horizSeg N t a (7 / 2 : ℝ) T - L3horizSeg N t a (7 / 2 : ℝ) (-T)‖ ≤
            ((2 * Real.pi)⁻¹ * (2 * Ch)) * ((vaughanU N) ^ (2 * (1 - a)) * (logN N) ^ 3 * (Real.log (T + 2) + 2) ^ 2 *
              max (t ^ (-a)) (t ^ (-(7 / 2 : ℝ))) * Real.exp (-(Real.pi / 4) * T)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hhor_sub (by positivity)
        have hr' : ‖L3tInf N t - (2 * Real.pi * Complex.I)⁻¹ * L3vertSeg N t (7 / 2 : ℝ) T‖ ≤
            Cr * (t ^ (-(7 / 2 : ℝ)) * Real.exp (-(Real.pi / 4) * T)) := by
          simpa [Cr, mul_assoc] using hright
        linarith
    _ ≤ C * (t ^ (-(7 / 2 : ℝ)) * Real.exp (-(Real.pi / 4) * T))
        + C * ((vaughanU N) ^ (2 * (1 - a)) * (logN N) ^ 3 * (1 / (1 - a) + 1) ^ 2 * t ^ (-a))
        + C * ((vaughanU N) ^ (2 * (1 - a)) * (logN N) ^ 3 * (Real.log (T + 2) + 2) ^ 2 *
            max (t ^ (-a)) (t ^ (-(7 / 2 : ℝ))) * Real.exp (-(Real.pi / 4) * T))
        + C * ((4 / t) ^ 2 * (Real.exp (-t / 2)) ^ (N + 1) / (1 - Real.exp (-t / 2))) := by
        gcongr
    _ = C * ((vaughanU N) ^ (2 * (1 - a)) * (logN N) ^ 3 * (1 / (1 - a) + 1) ^ 2 * t ^ (-a)
          + (vaughanU N) ^ (2 * (1 - a)) * (logN N) ^ 3 * (Real.log (T + 2) + 2) ^ 2 *
              max (t ^ (-a)) (t ^ (-(7 / 2 : ℝ))) * Real.exp (-(Real.pi / 4) * T)
          + t ^ (-(7 / 2 : ℝ)) * Real.exp (-(Real.pi / 4) * T)
          + (4 / t) ^ 2 * (Real.exp (-t / 2)) ^ (N + 1) / (1 - Real.exp (-t / 2))) := by ring

/-! ## Complex-ray extension of `L3t` and `L3meanConcrete` (`Re z > 0`) -/

/-- Complex-argument Laplace sum `L3z N z = ∑_{1 ≤ n ≤ N} Λ₃(n) e^{-n z}` (`Re z > 0`). -/
def L3z (N : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (vaughanLambda3 N n : ℂ) * Complex.exp (-(n : ℂ) * z)

/-- Concrete mean term `L3meanConcreteZ N z` for complex `z` with `Re z > 0`. -/
def L3meanConcreteZ (N : ℕ) (z : ℂ) : ℂ :=
  ((M1U_val N : ℂ) * Complex.log z + (c0N N : ℂ)) / z

/-- Complex-argument Mellin integrand `w ↦ Γ(w) · L3meromorphic N w · z^{-w}`. -/
def L3mellinIntegrandZ (N : ℕ) (z w : ℂ) : ℂ :=
  Complex.Gamma w * L3meromorphic N w * z ^ (-w)

/-- Vertical contour segment `∫_{-T}^T L3mellinIntegrandZ N z (σ + i y) · i dy`. -/
def L3vertSegZ (N : ℕ) (z : ℂ) (σ T : ℝ) : ℂ :=
  Complex.I * ∫ y : ℝ in (-T)..T, L3mellinIntegrandZ N z ((σ : ℂ) + (y : ℂ) * Complex.I)

/-- Horizontal contour segment `∫_a^b L3mellinIntegrandZ N z (x + i h) dx`. -/
def L3horizSegZ (N : ℕ) (z : ℂ) (a b h : ℝ) : ℂ :=
  ∫ x : ℝ in a..b, L3mellinIntegrandZ N z ((x : ℂ) + (h : ℂ) * Complex.I)

/-- On the positive real axis, `L3meanConcreteZ N (t : ℂ) = L3meanConcrete N t`. -/
lemma L3meanConcreteZ_ofReal (N : ℕ) {t : ℝ} (ht : 0 < t) :
    L3meanConcreteZ N (t : ℂ) = L3meanConcrete N t := by
  unfold L3meanConcreteZ L3meanConcrete
  congr 1
  have hlog : Complex.log (1 / (t : ℂ)) = -Complex.log (t : ℂ) := by
    rw [one_div, ← Complex.ofReal_inv, ← Complex.ofReal_log (inv_nonneg.mpr ht.le),
      ← Complex.ofReal_log ht.le, Real.log_inv, Complex.ofReal_neg]
  rw [hlog]; ring

/-- Norm of `z ^ (-w)` for `z = r * exp (I * φ)` with `0 < r` and `|φ| < π / 2`. -/
lemma norm_ray_cpow_neg {r φ : ℝ} (hr : 0 < r) (hφ : |φ| < Real.pi / 2) (w : ℂ) :
    ‖((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ^ (-w)‖ =
      r ^ (-w.re) * Real.exp (φ * w.im) := by
  have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hprod : (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) =
      Complex.exp (Complex.log (r : ℂ) + Complex.I * (φ : ℂ)) := by
    rw [Complex.exp_add, Complex.exp_log hrne]
  have hlog_eq : Complex.log (r : ℂ) = ((Real.log r : ℝ) : ℂ) :=
    (Complex.ofReal_log hr.le).symm
  have him : (Complex.log (r : ℂ) + Complex.I * (φ : ℂ)).im ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [hlog_eq]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add, Set.mem_Ioc]
    exact ⟨by linarith [(abs_lt.mp hφ).1, Real.pi_pos], by linarith [(abs_lt.mp hφ).2, Real.pi_pos]⟩
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hrne (Complex.exp_ne_zero _)),
    hprod, Complex.log_exp him.1 him.2, hlog_eq, Complex.norm_exp]
  have hre : (((Real.log r : ℝ) : ℂ) + Complex.I * (φ : ℂ)) * (-w) =
      ((Real.log r * (-w.re) + φ * w.im : ℝ) : ℂ) +
        Complex.I * ((Real.log r * (-w.im) - φ * w.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp <;> ring
  rw [hre]
  have hre' : ((((Real.log r * (-w.re) + φ * w.im : ℝ) : ℂ) +
      Complex.I * ((Real.log r * (-w.im) - φ * w.re : ℝ) : ℂ))).re =
      Real.log r * (-w.re) + φ * w.im := by simp
  rw [hre', Real.exp_add, ← Real.rpow_def_of_pos hr]

end Goldbach
