import Goldbach.Definitions
import Goldbach.Chapter8_CharacterDecomposition
import Goldbach.PNTEffectiveMain
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Chapter 3: Theorems Cited in This Paper

Literature layer (paper §3.1–3.9). These are the *external* results the paper
cites rather than proves. Deep analytic results (zero-free region, Siegel–Walfisz,
effective Mertens) are stated as axioms (genuine external assumptions); the
elementary identities (Möbius convolution, Ramanujan sum, Parseval, Dirichlet
kernel, character orthogonality, Gauss sums) are provable and left as
`theorem` placeholders to be filled from Mathlib.
-/

open scoped BigOperators
open Classical

noncomputable section

/-- `f = O(g)` (as `x → ∞`): there exist `C > 0` and `x₀` with `|f x| ≤ C·|g x|` for all `x ≥ x₀`. -/
def BigO (f g : ℝ → ℝ) : Prop :=
  ∃ C x₀ : ℝ, 0 < C ∧ ∀ x : ℝ, x₀ ≤ x → |f x| ≤ C * |g x|

/-- `f = O(g)` for `ℕ`-valued asymptotics (as `N → ∞`): `∃ C > 0, ∀ᶠ N, |f N| ≤ C·g N`. -/
def natBigO (f g : ℕ → ℝ) : Prop :=
  BigO (fun x : ℝ => f (Nat.floor x)) (fun x : ℝ => g (Nat.floor x))

lemma BigO_add {f1 f2 g : ℝ → ℝ} (h1 : BigO f1 g) (h2 : BigO f2 g) :
    BigO (fun x => f1 x + f2 x) g := by
  rcases h1 with ⟨C1, x1, hC1, h1⟩
  rcases h2 with ⟨C2, x2, hC2, h2⟩
  refine ⟨C1 + C2, max x1 x2, by positivity, ?_⟩
  intro x hx
  have hx1 : x1 ≤ x := le_of_max_le_left hx
  have hx2 : x2 ≤ x := le_of_max_le_right hx
  calc
    |f1 x + f2 x| ≤ |f1 x| + |f2 x| := abs_add_le _ _
    _ ≤ C1 * |g x| + C2 * |g x| := add_le_add (h1 x hx1) (h2 x hx2)
    _ = (C1 + C2) * |g x| := by ring

lemma BigO_sub {f1 f2 g : ℝ → ℝ} (h1 : BigO f1 g) (h2 : BigO f2 g) :
    BigO (fun x => f1 x - f2 x) g := by
  rcases h1 with ⟨C1, x1, hC1, h1⟩
  rcases h2 with ⟨C2, x2, hC2, h2⟩
  refine ⟨C1 + C2, max x1 x2, by positivity, ?_⟩
  intro x hx
  have hx1 : x1 ≤ x := le_of_max_le_left hx
  have hx2 : x2 ≤ x := le_of_max_le_right hx
  calc
    |f1 x - f2 x| ≤ |f1 x| + |f2 x| := by
      simpa [sub_eq_add_neg, abs_neg] using (abs_add_le (f1 x) (-f2 x))
    _ ≤ C1 * |g x| + C2 * |g x| := add_le_add (h1 x hx1) (h2 x hx2)
    _ = (C1 + C2) * |g x| := by ring

lemma BigO_const_mul_left (c : ℝ) {f g : ℝ → ℝ} (h : BigO f g) :
    BigO (fun x => c * f x) g := by
  rcases h with ⟨C, x₀, hC, h⟩
  refine ⟨|c| * C + 1, x₀, by positivity, ?_⟩
  intro x hx
  calc
    |c * f x| = |c| * |f x| := abs_mul _ _
    _ ≤ |c| * (C * |g x|) := mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg c)
    _ ≤ (|c| * C + 1) * |g x| := by
      nlinarith [abs_nonneg (g x)]

lemma BigO_trans {f g h : ℝ → ℝ} (hfg : BigO f g) (hgh : BigO (fun x => |g x|) h) :
    BigO f h := by
  rcases hfg with ⟨C1, x1, hC1, hfg⟩
  rcases hgh with ⟨C2, x2, hC2, hgh⟩
  refine ⟨C1 * C2, max x1 x2, by positivity, ?_⟩
  intro x hx
  have hx1 : x1 ≤ x := le_of_max_le_left hx
  have hx2 : x2 ≤ x := le_of_max_le_right hx
  have hghx : |g x| ≤ C2 * |h x| := by simpa [abs_abs] using (hgh x hx2)
  calc
    |f x| ≤ C1 * |g x| := hfg x hx1
    _ ≤ C1 * (C2 * |h x|) := mul_le_mul_of_nonneg_left hghx (le_of_lt hC1)
    _ = (C1 * C2) * |h x| := by ring

/-- Standard estimate (Appendix F): `e^{-√log x} = O((log x)^{-4})`
    (exponential decay dominates the polynomial `(log x)⁻⁴`). Proved via
    `Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8` + substitution `u = √log x`. -/
theorem exp_neg_sqrt_log_isBigO :
    BigO (fun x => Real.exp (-Real.sqrt (Real.log x))) (fun x => (Real.log x) ^ (-4 : ℝ)) := by
  have hev : ∀ᶠ u in Filter.atTop, u^8 * Real.exp (-u) < 1 := by
    have hten : Filter.Tendsto (fun u : ℝ => u^8 * Real.exp (-u)) Filter.atTop (nhds 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8
    have h : ∀ᶠ u in Filter.atTop, |u^8 * Real.exp (-u)| < 1 := by
      simpa [Filter.eventually_atTop, dist_eq_norm, sub_zero] using
        ((Metric.tendsto_atTop.mp hten) 1 (by norm_num))
    exact h.mono (fun u hu => lt_of_le_of_lt (le_abs_self _) hu)
  have hsqrt : Filter.Tendsto (fun x : ℝ => Real.sqrt (Real.log x)) Filter.atTop Filter.atTop := by
    change Filter.Tendsto ((fun x : ℝ => √x) ∘ Real.log) Filter.atTop Filter.atTop
    exact Filter.Tendsto.comp Real.tendsto_sqrt_atTop Real.tendsto_log_atTop
  have hx : ∀ᶠ x in Filter.atTop, (Real.sqrt (Real.log x))^8 * Real.exp (-Real.sqrt (Real.log x)) < 1 :=
    hsqrt.eventually hev
  rcases (Filter.eventually_atTop.mp hx) with ⟨a, ha⟩
  refine ⟨1, max (Real.exp 8) a, by norm_num, ?_⟩
  intro x hx₀
  have hx_a : a ≤ x := le_of_max_le_right hx₀
  have hx_exp : Real.exp 8 ≤ x := le_of_max_le_left hx₀
  have hxpos : 0 < x := by linarith [Real.exp_pos 8, hx_exp]
  have hlog : 8 ≤ Real.log x := by
    rw [← Real.exp_log hxpos] at hx_exp
    exact Real.exp_le_exp.mp hx_exp
  have hlogpos : 0 < Real.log x := by linarith [hlog]
  have hsq : (Real.sqrt (Real.log x))^8 = (Real.log x)^4 := by
    rw [show (Real.sqrt (Real.log x))^8 = ((Real.sqrt (Real.log x))^2)^4 from by ring_nf]
    simp [Real.sq_sqrt hlogpos.le]
  have hlt : (Real.log x)^4 * Real.exp (-Real.sqrt (Real.log x)) < 1 := by
    rw [← hsq]
    exact ha x hx_a
  have hmain : Real.exp (-Real.sqrt (Real.log x)) ≤ (Real.log x) ^ (-4 : ℝ) := by
    rw [Real.rpow_neg hlogpos.le]
    rw [inv_eq_one_div]
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogpos 4)]
    simpa [mul_comm] using (le_of_lt hlt)
  simpa [one_mul] using (calc
    |Real.exp (-Real.sqrt (Real.log x))| = Real.exp (-Real.sqrt (Real.log x)) := abs_of_pos (Real.exp_pos _)
    _ ≤ (Real.log x) ^ (-4 : ℝ) := hmain
    _ = |(Real.log x) ^ (-4 : ℝ)| := by rw [abs_of_pos (Real.rpow_pos_of_pos hlogpos (-4 : ℝ))])

/-- Standard estimate (Appendix F), general `c > 0`: `e^{-c√log x} = O((log x)^{-4})`. -/
theorem exp_neg_c_sqrt_log_isBigO (c : ℝ) (hc : 0 < c) :
    BigO (fun x => Real.exp (-c * Real.sqrt (Real.log x))) (fun x => (Real.log x) ^ (-4 : ℝ)) := by
  have hc8 : 0 < c^8 := pow_pos hc 8
  have hev : ∀ᶠ u in Filter.atTop, u^8 * Real.exp (-u) < c^8 := by
    have hten : Filter.Tendsto (fun u : ℝ => u^8 * Real.exp (-u)) Filter.atTop (nhds 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8
    have h : ∀ᶠ u in Filter.atTop, |u^8 * Real.exp (-u)| < c^8 := by
      simpa [Filter.eventually_atTop, dist_eq_norm, sub_zero] using
        ((Metric.tendsto_atTop.mp hten) (c^8) hc8)
    exact h.mono (fun u hu => lt_of_le_of_lt (le_abs_self _) hu)
  have hsqrt : Filter.Tendsto (fun x : ℝ => Real.sqrt (Real.log x)) Filter.atTop Filter.atTop := by
    change Filter.Tendsto ((fun x : ℝ => √x) ∘ Real.log) Filter.atTop Filter.atTop
    exact Filter.Tendsto.comp Real.tendsto_sqrt_atTop Real.tendsto_log_atTop
  have hscaled : Filter.Tendsto (fun x : ℝ => c * Real.sqrt (Real.log x)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc hsqrt
  have hx : ∀ᶠ x in Filter.atTop, (c * Real.sqrt (Real.log x))^8 * Real.exp (-(c * Real.sqrt (Real.log x))) < c^8 :=
    hscaled.eventually hev
  rcases (Filter.eventually_atTop.mp hx) with ⟨a, ha⟩
  refine ⟨1, max (Real.exp 8) a, by norm_num, ?_⟩
  intro x hx₀
  have hx_a : a ≤ x := le_of_max_le_right hx₀
  have hx_exp : Real.exp 8 ≤ x := le_of_max_le_left hx₀
  have hxpos : 0 < x := by linarith [Real.exp_pos 8, hx_exp]
  have hlog : 8 ≤ Real.log x := by
    rw [← Real.exp_log hxpos] at hx_exp
    exact Real.exp_le_exp.mp hx_exp
  have hlogpos : 0 < Real.log x := by linarith [hlog]
  have hsq : (Real.sqrt (Real.log x))^8 = (Real.log x)^4 := by
    rw [show (Real.sqrt (Real.log x))^8 = ((Real.sqrt (Real.log x))^2)^4 from by ring_nf]
    simp [Real.sq_sqrt hlogpos.le]
  have hlt : (Real.log x)^4 * Real.exp (-c * Real.sqrt (Real.log x)) < 1 := by
    have hlt0 : (c * Real.sqrt (Real.log x))^8 * Real.exp (-(c * Real.sqrt (Real.log x))) < c^8 := ha x hx_a
    have hlt1 : c^8 * ((Real.sqrt (Real.log x))^8 * Real.exp (-c * Real.sqrt (Real.log x))) < c^8 := by
      rw [mul_pow] at hlt0
      rw [mul_assoc] at hlt0
      simpa [neg_mul] using hlt0
    have hlt2 : (Real.sqrt (Real.log x))^8 * Real.exp (-c * Real.sqrt (Real.log x)) < 1 := by
      nlinarith [hlt1, hc8]
    have hlt3 : (Real.log x)^4 * Real.exp (-c * Real.sqrt (Real.log x)) < 1 := by
      simpa [hsq] using hlt2
    exact hlt3
  have hmain : Real.exp (-c * Real.sqrt (Real.log x)) ≤ (Real.log x) ^ (-4 : ℝ) := by
    rw [Real.rpow_neg hlogpos.le]
    rw [inv_eq_one_div]
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogpos 4)]
    simpa [mul_comm] using (le_of_lt hlt)
  simpa [one_mul] using (calc
    |Real.exp (-c * Real.sqrt (Real.log x))| = Real.exp (-c * Real.sqrt (Real.log x)) := abs_of_pos (Real.exp_pos _)
    _ ≤ (Real.log x) ^ (-4 : ℝ) := hmain
    _ = |(Real.log x) ^ (-4 : ℝ)| := by rw [abs_of_pos (Real.rpow_pos_of_pos hlogpos (-4 : ℝ))])

/-- `BigO f g → BigO (h·f) (h·g)` (pointwise multiplication by the same function `h`). -/
lemma BigO_mul_left {f g h : ℝ → ℝ} (hf : BigO f g) :
    BigO (fun x => h x * f x) (fun x => h x * g x) := by
  rcases hf with ⟨C, x₀, hC, hf⟩
  refine ⟨C, x₀, hC, ?_⟩
  intro x hx
  calc
    |h x * f x| = |h x| * |f x| := abs_mul _ _
    _ ≤ |h x| * (C * |g x|) := mul_le_mul_of_nonneg_left (hf x hx) (abs_nonneg (h x))
    _ = C * |h x * g x| := by rw [abs_mul]; ring

/-- The prime counting function `π(x)`. -/
def primeCount (x : ℝ) : ℝ :=
  ((Finset.range (⌊x⌋₊ + 1)).filter (fun n => Nat.Prime n ∧ (n : ℝ) ≤ x)).card

/-- Chebyshev `θ(x) = ∑_{p ≤ x} log p`. -/
def chebyshevTheta (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime), Real.log (p : ℝ)

/-- Chebyshev `ψ(x) = ∑_{n ≤ x} Λ(n)`. -/
def chebyshevPsi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1), vonMangoldt n

/-- Mertens `M(x) = ∑_{n ≤ x} μ(n)`. -/
def mertensM (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1), moebius n

/-! ## §3.1 Prime number theorem (effective zero-free region) -/

/-- Corollary 2.2 (prime number theorem): `ψ(x) = x + O(x e^{-c√log x})` etc. Proved from VK zero-free region. -/
theorem pnt_effective :
    ∃ c : ℝ, 0 < c ∧
      BigO (fun x => chebyshevPsi x - x) (fun x => x * Real.exp (-c * Real.sqrt (Real.log x))) ∧
      BigO (fun x => chebyshevTheta x - x) (fun x => x * Real.exp (-c * Real.sqrt (Real.log x))) ∧
      BigO (fun x => mertensM x) (fun x => x * Real.exp (-c * Real.sqrt (Real.log x))) :=
  Goldbach.PNTEffective.pnt_effective_proved

/-! ## §3.2 Third-order expansion of the PNT -/


/-! ## §3.3 Siegel–Walfisz -/

/-- Chebyshev ψ in an arithmetic progression: ψ(x;q,a) = Σ_{n≤x, n≡a (mod q)} Λ(n). -/
def chebyshevPsiAP (x : ℝ) (q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun n => n % q = a % q), vonMangoldt n


/-- Theorem 3.6 (Siegel–Walfisz; original L47795): for any `A > 0`, `q ≤ (log N)^{2A}`, `(a,q)=1`,
`ψ(N;q,a) = N/φ(q) + O_A(N exp(−c_A√log N))`, where `c_A > 0` depends on `A` and is **ineffective**.
Classical unconditional theorem (Siegel [8], Walfisz [12]); external axiom (approved by the user).

**Note**: since `q` varies with `N` in `q ≤ (log N)^{2A}`, the `BigO` form cannot express this,
so we use the **explicit inequality** form (constant `C`; the threshold is guaranteed jointly by `N ≥ 2` and `q ≤ (log N)^{2A}`). -/
axiom siegel_walfisz :
    ∀ A : ℝ, 0 < A →
      ∃ cA : ℝ, 0 < cA ∧ ∃ C : ℝ, 0 < C ∧
        ∀ q a : ℕ, Nat.Coprime a q → 2 ≤ q →
          ∀ N : ℕ, 2 ≤ N → (q : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 * A) →
            |chebyshevPsiAP (N : ℝ) q a - (N : ℝ) / (Nat.totient q : ℝ)|
              ≤ C * (N : ℝ) * Real.exp (-cA * Real.sqrt (Real.log (N : ℝ)))

/-- Dirichlet-character twisted von Mangoldt sum: Σ_{n≤x} χ(n)Λ(n). -/
def dirichletCharLSum (χ : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1), χ n * (vonMangoldt n : ℂ)

/-! ## §3.3 VK pointwise bound (for the faithful form see `Chapter9a_VKUniform`)

The old axiom (an over-broad form for arbitrary `χ : ℕ → ℂ`, false for the principal character) has been deleted;
the faithful version (original Theorem 3.7: `q ≤ P`, `χ ≠ χ₀`, at most one Siegel exception)
is defined in `Goldbach/VK.vinogradov_korobov_L_bound` (`Chapter9a_VKUniform.lean`).
-/

/-! ## §3.4 Parseval -/

/-- The n-th Fourier coefficient `aₙ = ∫₀¹ f(x)e(−nx)dx` (placeholder, deferred). -/
def unitFourierCoeff (f : ℝ → ℂ) (n : ℤ) : ℂ := realIntegral (fun x => f x * e (-(n : ℝ) * x))



/-! ## §3.5 Dirichlet kernel and Dirichlet's theorem -/

/-- The Dirichlet kernel `D_J(α) = ∑_{|k|≤J} e(kα) = ∑_{k=-J}^{J} e(kα)` (Theorem 2.10). -/
def dirichletKernel (J : ℕ) (α : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (2 * J + 1), e (((k : ℤ) - (J : ℤ) : ℝ) * α)
/-- (e x).re = cos(2πx) (Euler formula, real part). -/
lemma e_re (x : ℝ) : (e x).re = Real.cos (2 * Real.pi * x) := by
  rw [e]
  rw [show 2 * Real.pi * Complex.I * x = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I from by
    push_cast
    ring]
  rw [Complex.exp_ofReal_mul_I_re]

lemma dirichletKernel_re (J : ℕ) (α : ℝ) :
    (dirichletKernel J α).re = ∑ k ∈ Finset.range (2 * J + 1), Real.cos (2 * Real.pi * (((k : ℤ) - (J : ℤ) : ℝ) * α)) := by
  unfold dirichletKernel
  simp [e_re, Complex.add_re]



/-- (e x).im = sin(2πx) (Euler formula, imaginary part). -/
lemma e_im (x : ℝ) : (e x).im = Real.sin (2 * Real.pi * x) := by
  rw [e]
  rw [show 2 * Real.pi * Complex.I * x = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I from by
    push_cast
    ring]
  rw [Complex.exp_ofReal_mul_I_im]

/-- e(x/2)² = e(x) (half-angle, Fourier kernel square). -/
lemma e_half_sq (x : ℝ) : e (x / 2) ^ 2 = e x := by
  rw [pow_two]
  rw [e_add]
  congr 1
  ring

/-- (e(−x)).re = (e x).re (real part even symmetry). -/
lemma e_re_neg (x : ℝ) : (e (-x)).re = (e x).re := by
  rw [e_re, e_re]
  rw [← Real.cos_neg]
  congr 1
  ring

/-- (e(−x)).im = −(e x).im (imaginary part odd symmetry). -/
lemma e_im_neg (x : ℝ) : (e (-x)).im = -(e x).im := by
  rw [e_im, e_im]
  rw [← Real.sin_neg]
  congr 1
  ring

/-- e(x+1) = e(x) (periodicity, key for Fourier analysis). -/
lemma e_add_one (x : ℝ) : e (x + 1) = e x := by
  rw [e, e]
  push_cast
  ring_nf
  rw [Complex.exp_add]
  have h1 : Complex.exp (Real.pi * Complex.I * 2) = 1 := by
    rw [show (Real.pi * Complex.I * 2) = (2 * Real.pi * Complex.I) from by ring]
    simpa using (Complex.exp_int_mul_two_pi_mul_I 1)
  rw [h1]
  ring

/-- The norm of e(x) is always 1. -/
lemma e_norm (x : ℝ) : ‖e x‖ = 1 := by
  rw [e]
  simp [Complex.norm_exp]

/-- The normSq of e(x) is always 1. -/
lemma e_normSq (x : ℝ) : Complex.normSq (e x) = 1 := by
  rw [Complex.normSq_eq_norm_sq]
  rw [e_norm x]
  norm_num

/-- e(x)·e(−x) = 1 (unit modulus). -/
lemma e_mul_e_neg (x : ℝ) : e x * e (-x) = 1 := by
  rw [e_add]
  simp [e]

/-- e(−(x·y)) = e((−x)·y) (neg_mul alignment). -/
lemma e_neg_mul (x y : ℝ) : e (-(x * y)) = e ((-x) * y) := by
  congr 1
  ring

/-- e(−x) = (e x)⁻¹ (complex exponential reciprocal). -/
lemma e_inv (x : ℝ) : e (-x) = (e x)⁻¹ := by
  exact eq_inv_of_mul_eq_one_right (e_mul_e_neg x)

/-- e(x−y) = e(x)/e(y) (complex exponential difference). -/
lemma e_sub (x y : ℝ) : e (x - y) = e x / e y := by
  rw [sub_eq_add_neg, ← e_add, e_inv y]
  rfl

/-- e(x)−1 = e(x/2)·(e(x/2)−e(−x/2)) (sine decomposition, key for kernel integrals/bounds). -/
lemma e_sub_one_factor (x : ℝ) : e x - 1 = e (x / 2) * (e (x / 2) - e (-(x / 2))) := by
  rw [mul_sub]
  rw [e_add]
  rw [e_mul_e_neg (x / 2)]
  ring_nf

/-- ‖(x : ℂ)‖ = |x| (complex norm of a real). -/
lemma norm_ofReal_eq_abs (x : ℝ) : ‖(x : ℂ)‖ = |x| := by
  rw [Complex.norm_def, Complex.normSq_ofReal]
  rw [← pow_two]
  exact Real.sqrt_sq_eq_abs x



/-- e(x)^n = e(n·x) (power homomorphism). -/
lemma e_pow (x : ℝ) (n : ℕ) : e x ^ n = e ((n : ℝ) * x) := by
  rw [e, e]
  push_cast
  rw [← Complex.exp_nat_mul (2 * Real.pi * Complex.I * x) n]
  congr 1
  ring



/-- e(x) ≠ 0 (complex exponential nonzero). -/
lemma e_ne_zero (x : ℝ) : e x ≠ 0 := by
  rw [e]
  exact Complex.exp_ne_zero _

/-- e(x+n) = e(x) (ℕ periodicity). -/
lemma e_add_nat (x : ℝ) (n : ℕ) : e (x + (n : ℝ)) = e x := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      rw [e_add_one (x + (n : ℝ))]
      exact ih

/-- e(x+n) = e(x) (ℤ periodicity). -/
lemma e_add_int (x : ℝ) (n : ℤ) : e (x + (n : ℝ)) = e x := by
  rw [← e_add]
  have hn : e ((n : ℤ) : ℝ) = 1 := by
    rw [e]
    rw [show (2 * Real.pi * Complex.I * ((n : ℤ) : ℝ)) = ((n : ℤ) * (2 * Real.pi * Complex.I)) from by
      push_cast
      ring
    ]
    exact Complex.exp_int_mul_two_pi_mul_I n
  rw [hn]
  ring

/-- Dirichlet kernel at J=0: D_0(α) = e(0) = 1. -/
lemma dirichletKernel_zero (α : ℝ) : dirichletKernel 0 α = (1 : ℂ) := by
  unfold dirichletKernel
  simp [e]
/-- The geometric-series form of the Dirichlet kernel (for `e α ≠ 1`). -/
lemma dirichletKernel_geom (J : ℕ) (α : ℝ) (hα : e α ≠ 1) :
    dirichletKernel J α = e (-(J : ℝ) * α) * (e (((2 * J + 1 : ℕ) : ℝ) * α) - 1) / (e α - 1) := by
  unfold dirichletKernel
  rw [Finset.sum_congr rfl (fun k hk => by
    show e (((k : ℤ) - (J : ℤ) : ℝ) * α) = e ((k : ℝ) * α) * e (-(J : ℝ) * α)
    rw [show e (((k : ℤ) - (J : ℤ) : ℝ) * α) = e ((k : ℝ) * α + (-(J : ℝ) * α)) from by congr 1; push_cast; ring]
    rw [e_add]
  )]
  rw [← Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun k hk => e_nat_mul k α)]
  rw [geom_sum_eq hα (2 * J + 1)]
  rw [← e_nat_mul (2 * J + 1) α]
  ring_nf

/-- `e(x) - e(-x) = 2i·sin(2πx)` (sin bridge, `Complex.sin` form). -/
lemma e_sub_e_neg_sin (x : ℝ) : e x - e (-x) = (2 * Complex.I) * Complex.sin (2 * Real.pi * x) := by
  unfold e
  rw [Complex.sin]
  ring_nf
  rw [Complex.I_sq]
  have h : Complex.exp (↑Real.pi * Complex.I * ↑(-x) * 2) = Complex.exp (-(↑Real.pi * Complex.I * ↑x * 2)) := by
    congr 1
    push_cast
    ring
  rw [h]
  ring_nf



/-- `e(x) - e(-x) = 2i·sin(2πx)` (sin bridge, `Real.sin` form). -/
lemma e_sub_e_neg (x : ℝ) : e x - e (-x) = (2 * Complex.I) * (Real.sin (2 * Real.pi * x) : ℂ) := by
  rw [e_sub_e_neg_sin]
  congr 1
  simp [Complex.sin]
/-- ‖e(x)−1‖ ≤ 2π|x| (key bound for |v(β)| ≤ N). -/
lemma e_sub_one_norm_le (x : ℝ) : ‖e x - 1‖ ≤ 2 * Real.pi * |x| := by
  rw [e_sub_one_factor x]
  rw [norm_mul, e_norm (x / 2)]
  rw [e_sub_e_neg (x / 2)]
  rw [norm_mul, norm_mul]
  rw [norm_ofReal_eq_abs]
  norm_num [Complex.norm_I]
  rw [show 2 * Real.pi * (x / 2) = Real.pi * x from by ring]
  have hs : |Real.sin (Real.pi * x)| ≤ |Real.pi * x| := Real.abs_sin_le_abs
  nlinarith [hs, show |Real.pi * x| = Real.pi * |x| from by rw [abs_mul, abs_of_pos Real.pi_pos]]
/-- ‖e x − e y‖ ≤ 2π|x−y| (Lipschitz continuity, continuity modulus of the major-arc estimate). -/
lemma e_lipschitz (x y : ℝ) : ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
  rw [show e x - e y = e y * (e (x - y) - 1) from by
    rw [e_sub x y]
    field_simp [show e y ≠ 0 from by rw [e]; exact Complex.exp_ne_zero _]
  ]
  rw [norm_mul, e_norm y]
  simpa using e_sub_one_norm_le (x - y)




/-- Theorem 2.10 (Dirichlet kernel closed form): `D_J(α) = sin(π(2J+1)α)/sin(πα)`. -/
theorem dirichlet_kernel_closed_form (J : ℕ) (α : ℝ) (hα : e α ≠ 1) :
    dirichletKernel J α = (Real.sin (Real.pi * ((2 * J + 1 : ℕ) : ℝ) * α) / Real.sin (Real.pi * α) : ℂ) := by
  rw [dirichletKernel_geom J α hα]
  have hnum : e (-(J : ℝ) * α) * (e (((2 * J + 1 : ℕ) : ℝ) * α) - 1) = e (((J + 1 : ℕ) : ℝ) * α) - e (-(J : ℝ) * α) := by
    rw [mul_sub, mul_one]
    congr 1
    rw [e_add]
    congr 1
    push_cast
    ring
  rw [hnum]
  have hJ1 : e (((J + 1 : ℕ) : ℝ) * α) = e (α / 2) * e (((2 * J + 1 : ℕ) : ℝ) / 2 * α) := by
    rw [e_add]
    congr 1
    push_cast
    ring
  have hJ2 : e (-(J : ℝ) * α) = e (α / 2) * e (-(((2 * J + 1 : ℕ) : ℝ) / 2 * α)) := by
    rw [e_add]
    congr 1
    push_cast
    ring
  rw [hJ1, hJ2]
  rw [← mul_sub]
  rw [e_sub_e_neg]
  rw [show Real.sin (2 * Real.pi * (((2 * J + 1 : ℕ) : ℝ) / 2 * α)) = Real.sin (Real.pi * ((2 * J + 1 : ℕ) : ℝ) * α) from by
    congr 1
    push_cast
    ring
  ]
  have hden : e α - 1 = e (α / 2) * (2 * Complex.I * (Real.sin (Real.pi * α) : ℂ)) := by
    have h1 : e α = e (α / 2) * e (α / 2) := by
      rw [e_add]
      congr 1
      ring
    have h1neg : (1 : ℂ) = e (α / 2) * e (-(α / 2)) := by
      rw [e_add]
      simp [e]
    rw [h1, h1neg]
    rw [← mul_sub]
    rw [e_sub_e_neg]
    congr 1
    ring
  rw [hden]
  field_simp [show e (α / 2) ≠ 0 from by rw [e]; exact Complex.exp_ne_zero _,
    show (2 * Complex.I : ℂ) ≠ 0 from by norm_num [Complex.I_ne_zero],
    show (Real.sin (Real.pi * α) : ℂ) ≠ 0 from by
      intro hsin
      have hsin0 : Real.sin (Real.pi * α) = 0 := by exact_mod_cast (congrArg Complex.re hsin)
      rcases (Real.sin_eq_zero_iff.mp hsin0) with ⟨n, hn⟩
      have hαn : α = (n : ℝ) := by
        nlinarith [hn, Real.pi_pos]
      have he : e α = 1 := by
        rw [hαn, e]
        rw [show 2 * Real.pi * Complex.I * (n : ℝ) = (n : ℤ) * (2 * Real.pi * Complex.I) from by
          push_cast
          ring
        ]
        exact Complex.exp_int_mul_two_pi_mul_I (n : ℤ)
      exact hα he
  ]
/-! The Dirichlet–Dini convergence theorem is **not** used as an axiom.  As originally stated here
(the interval integral `∫₀¹` without periodicity/endpoint compatibility) it is false — the classical
limit is `(g(0⁺)+g(1⁻))/2`, so e.g. `g(x)=x`, `g(0)=0` gives `1/2`, not `g(0)`.  The only place where
the convolution vanishing was needed (Theorem 17.3(i), `kappa_zero_moment_regularized`) is now proved
directly from the Riemann–Lebesgue lemma in Chapter 17. -/

/-! ## §3.6 Möbius convolution -/

/-! ## §3.7 Ramanujan sums -/

/-! ## §3.7 Ramanujan sums — declared in Chapter 10 (Definition 3.13 / Lemma 3.14). -/

/-! ## §3.8 Dirichlet characters and Gauss sums -/

/-! ## §3.8 Dirichlet characters and Gauss sums — declared in Chapter 8 (Theorems 3.15–3.17). -/

/-! ## §3.9 Mertens function and M₁(U) -/

/-! Mertens' third theorem is **proved** (no longer an axiom) in `Goldbach.Mertens`:
`Goldbach.Mertens.mertens_third_theorem`. -/

end
