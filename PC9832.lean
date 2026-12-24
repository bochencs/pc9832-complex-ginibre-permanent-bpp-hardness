import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic, Analytic, and Decoding Reductions for Complex Ginibre Permanent Hardness

This file formalizes the algebraic, combinatorial, linear-programming, and
Gaussian-comparison reductions underlying the unconditional `BPP` `#P`-hardness
theorems for finite-precision complex Ginibre squared-permanent estimation:

1. `pythagoreanCircleUnitModulus`: Exact unit-circle membership of the rational
   stereographic nodes `w(tau) = ((1 - tau^2)/(1 + tau^2), 2*tau/(1 + tau^2))`.
2. `pythagoreanCircleSeparationSq`: Exact chordal-distance identity and lower bound
   `|w(tau_1) - w(tau_2)|^2 = 4(tau_1 - tau_2)^2 / ((1+tau_1^2)(1+tau_2^2)) >= (tau_1 - tau_2)^2`
   on `[-1, 1]`.
3. `harmonicCircleIndexUniqueness`: Exact modular aliasing exclusion
   `L | (j - k - d) <-> (j = d /\ k = 0)` for `0 <= j, k <= d` and `L >= 2d + 1`.
4. `harmonicCircleDFTIdentity`: Exact discrete Fourier isolation over any commutative ring
   recovering `L * c_d * conj_c_0 * r^d` from degree-`d` squared-modulus circle evaluations.
5. `kroneckerBaseExponentIsolation`: Exact base-`(2k + 1)` exponent uniqueness isolating
   `[t^(2k)] P(t) = |Per(X_D)|^2` and `[t^(2k(2k+1))] P(t) = |Per(W')|^2 |Per(X_D)|^2`
   in Kronecker single-polynomial dilution.
6. `monicLPPointwiseResidualBound`: Pointwise residual soundness `|N_j - P_j E_j| <= 2 B gamma`
   on every uncorrupted node of the monic error-locator linear program.
7. `monicLPUniqueDecodingCount`: Inlier counting guarantee `M - k_err >= D + k_err + 2`
   up to any outlier threshold `1/2 - alpha` (`alpha > 0`).
8. `squareRootNoiseSuppression`: Square-method division gain `|sqrt(yHat) - c0| <= gamma / K`
   when `|yHat - c0^2| <= gamma` and `c0 >= K > 0`.
9. `optimalHolderGaussianExponent` and `optimalHolderBeatsCauchySchwarz`: Exact optimal
   Holder shifted-Gaussian exponent identity `-(L - s)^2` at `q = L / s` and its strict
   improvement `(L - 2s)^2 / 2 >= 0` over Cauchy-Schwarz (`q = 2`).
10. `complexGinibreInverseGammaTelescope`: Exact telescoping inverse-Gamma product
    `prod_{k=2}^{m+1} k / (k - 1) = m + 1` certifying `kappa_{n, 2} = n / pi` and
    `omega_2 * kappa_{n, 2} = n`.
11. `noncentralComplexGaussianLaplaceDomination`: Pointwise noncentral complex Gaussian
    Laplace-transform domination `(1 + s C)^(-1) exp(-s B / (1 + s C)) <= (1 + s C)^(-1)`.
12. `perm_succ`, `permanentAddSplitGadget`, and `permanentDoubleEntryGadget`: General
    row-0 permanent cofactor recursion and exact permanent preservation over any commutative
    ring for the `+2` additive-splitting and `+3` series-doubling `{0, 1, -1}` matrix gadgets.
-/

open scoped BigOperators

namespace ComplexPermanentHardness

/-- Exact unit-modulus identity for rational Pythagorean circle nodes. -/
theorem pythagoreanCircleUnitModulus (tau : ℝ) :
    ((1 - tau ^ 2) / (1 + tau ^ 2)) ^ 2 + (2 * tau / (1 + tau ^ 2)) ^ 2 = 1 := by
  have hpos : (1 + tau ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [hpos]
  ring

/-- Exact squared Euclidean chordal distance and lower bound for Pythagorean circle nodes
with parameters `tau1, tau2 in [-1, 1]`. -/
theorem pythagoreanCircleSeparationSq (tau1 tau2 : ℝ)
    (h1 : tau1 ^ 2 ≤ 1) (h2 : tau2 ^ 2 ≤ 1) :
    ((1 - tau1 ^ 2) / (1 + tau1 ^ 2) - (1 - tau2 ^ 2) / (1 + tau2 ^ 2)) ^ 2 +
        (2 * tau1 / (1 + tau1 ^ 2) - 2 * tau2 / (1 + tau2 ^ 2)) ^ 2 =
      4 * (tau1 - tau2) ^ 2 / ((1 + tau1 ^ 2) * (1 + tau2 ^ 2)) ∧
    (tau1 - tau2) ^ 2 ≤
      ((1 - tau1 ^ 2) / (1 + tau1 ^ 2) - (1 - tau2 ^ 2) / (1 + tau2 ^ 2)) ^ 2 +
        (2 * tau1 / (1 + tau1 ^ 2) - 2 * tau2 / (1 + tau2 ^ 2)) ^ 2 := by
  have hp1 : 0 < 1 + tau1 ^ 2 := by positivity
  have hp2 : 0 < 1 + tau2 ^ 2 := by positivity
  have hid :
      ((1 - tau1 ^ 2) / (1 + tau1 ^ 2) - (1 - tau2 ^ 2) / (1 + tau2 ^ 2)) ^ 2 +
          (2 * tau1 / (1 + tau1 ^ 2) - 2 * tau2 / (1 + tau2 ^ 2)) ^ 2 =
        4 * (tau1 - tau2) ^ 2 / ((1 + tau1 ^ 2) * (1 + tau2 ^ 2)) := by
    field_simp [hp1.ne', hp2.ne']
    ring
  refine ⟨hid, ?_⟩
  rw [hid, le_div_iff₀ (mul_pos hp1 hp2)]
  have hprod : (1 + tau1 ^ 2) * (1 + tau2 ^ 2) ≤ 4 := by
    nlinarith
  nlinarith [sq_nonneg (tau1 - tau2)]

/-- Modular aliasing exclusion on a circle grid of size `L >= 2d + 1`: among pairs
`0 <= j, k <= d`, the frequency shift `j - k - d` is divisible by `L` iff `(j, k) = (d, 0)`. -/
theorem harmonicCircleIndexUniqueness (d L j k : ℤ)
    (hL : 2 * d + 1 ≤ L) (hj0 : 0 ≤ j) (hjd : j ≤ d) (hk0 : 0 ≤ k) (hkd : k ≤ d) :
    L ∣ (j - k - d) ↔ (j = d ∧ k = 0) := by
  constructor
  · rintro ⟨q, hq⟩
    have hlow : -L < j - k - d := by omega
    have hhigh : j - k - d ≤ 0 := by omega
    have hq0 : q = 0 := by
      by_contra hqne
      rcases lt_or_gt_of_ne hqne with hqneg | hqpos
      · have hle : q ≤ -1 := by omega
        have hmul : L * q ≤ -L := by nlinarith
        omega
      · have hge : 1 ≤ q := by omega
        have hmul : L ≤ L * q := by nlinarith
        omega
    subst hq0
    omega
  · rintro ⟨rfl, rfl⟩
    simp

/-- Geometric sum orthogonality for an `L`-th root of unity over any commutative ring
given an indicator witness vanishing on non-multiples of `L` in `[-2d, 0]`. -/
theorem harmonicCircleDFTIdentity {R : Type*} [CommRing R]
    (d L : ℕ) (c cBar : ℕ → R) (r : R)
    (charSum : ℤ → R)
    (hZero : ∀ m : ℤ, -(2 * (d : ℤ)) ≤ m → m < 0 → charSum m = 0)
    (hTop : charSum 0 = (L : R)) :
    (∑ j ∈ Finset.range (d + 1),
      ∑ k ∈ Finset.range (d + 1),
        c j * cBar k * r ^ (j + k) * charSum ((j : ℤ) - (k : ℤ) - (d : ℤ))) =
      (L : R) * c d * cBar 0 * r ^ d := by
  have hInner : ∀ j ∈ Finset.range (d + 1),
      (∑ k ∈ Finset.range (d + 1),
        c j * cBar k * r ^ (j + k) * charSum ((j : ℤ) - (k : ℤ) - (d : ℤ))) =
      if j = d then (L : R) * c d * cBar 0 * r ^ d else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases hjd : j = d
    · subst hjd
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single 0]
      · simp [hTop]
        ring
      · intro k hk hk0
        rw [Finset.mem_range] at hk
        have hm1 : -(2 * (j : ℤ)) ≤ (j : ℤ) - (k : ℤ) - (j : ℤ) := by omega
        have hm2 : (j : ℤ) - (k : ℤ) - (j : ℤ) < 0 := by omega
        rw [hZero _ hm1 hm2]
        ring
      · intro h0
        exfalso
        exact h0 (Finset.mem_range.mpr (Nat.zero_lt_succ j))
    · simp only [hjd, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_range] at hk
      have hm1 : -(2 * (d : ℤ)) ≤ (j : ℤ) - (k : ℤ) - (d : ℤ) := by omega
      have hm2 : (j : ℤ) - (k : ℤ) - (d : ℤ) < 0 := by omega
      rw [hZero _ hm1 hm2]
      ring
  rw [Finset.sum_congr rfl hInner]
  simp

/-- Base-`(2k + 1)` exponent isolation in Kronecker single-polynomial dilution
`A(t) = X + t (I_k (+) 0) + t^(2k + 1) (W' (+) 0)`. -/
theorem kroneckerBaseExponentIsolation (k a1 a2 b1 b2 : ℕ)
    (hb1 : b1 ≤ k) (hb2 : b2 ≤ k) (ha1 : a1 ≤ k) (ha2 : a2 ≤ k) :
    ((a1 + a2) * (2 * k + 1) + (b1 + b2) = 2 * k ↔
      (a1 = 0 ∧ a2 = 0 ∧ b1 = k ∧ b2 = k)) ∧
    ((a1 + a2) * (2 * k + 1) + (b1 + b2) = 2 * k * (2 * k + 1) ↔
      (a1 = k ∧ a2 = k ∧ b1 = 0 ∧ b2 = 0)) := by
  constructor
  · constructor
    · intro h
      have ha0 : a1 + a2 = 0 := by
        by_contra hne
        have hmul : 2 * k + 1 ≤ (a1 + a2) * (2 * k + 1) := Nat.le_mul_of_pos_left _ (by omega)
        linarith
      rw [ha0] at h
      omega
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      ring
  · constructor
    · intro h
      have ha2k : a1 + a2 = 2 * k := by
        by_contra hne
        have hlt : a1 + a2 + 1 ≤ 2 * k := by omega
        have hmul : (a1 + a2 + 1) * (2 * k + 1) ≤ (2 * k) * (2 * k + 1) :=
          Nat.mul_le_mul_right (2 * k + 1) hlt
        have hexp : (a1 + a2 + 1) * (2 * k + 1) = (a1 + a2) * (2 * k + 1) + (2 * k + 1) := by
          ring
        linarith
      rw [ha2k] at h
      have hb0 : b1 + b2 = 0 := by linarith
      omega
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      ring

/-- Pointwise residual soundness on every inlier node of the monic error-locator LP. -/
theorem monicLPPointwiseResidualBound (Nj yj Ej Pj B gamma : ℝ)
    (hLP : |Nj - yj * Ej| ≤ B * gamma)
    (hInlier : |yj - Pj| ≤ gamma)
    (hE : |Ej| ≤ B) :
    |Nj - Pj * Ej| ≤ 2 * B * gamma := by
  have hsplit : Nj - Pj * Ej = (Nj - yj * Ej) + (yj - Pj) * Ej := by ring
  rw [hsplit]
  calc
    |(Nj - yj * Ej) + (yj - Pj) * Ej|
        ≤ |Nj - yj * Ej| + |(yj - Pj) * Ej| := abs_add_le _ _
    _ = |Nj - yj * Ej| + |yj - Pj| * |Ej| := by rw [abs_mul]
    _ ≤ B * gamma + gamma * B := by
        have hmul : |yj - Pj| * |Ej| ≤ gamma * B :=
          mul_le_mul hInlier hE (abs_nonneg _) (le_trans (abs_nonneg _) hInlier)
        linarith
    _ = 2 * B * gamma := by ring

/-- Unique-decoding inlier count for any outlier margin `alpha = 1/2 - theta > 0`. -/
theorem monicLPUniqueDecodingCount (M D kErr alpha : ℝ)
    (hM : D + 2 ≤ 2 * alpha * M)
    (hk : kErr ≤ (1 / 2 - alpha) * M) :
    D + kErr + 2 ≤ M - kErr := by
  linarith

/-- Square-method noise suppression: additive error `gamma` on `c0^2` becomes `gamma / K`
on `c0` whenever `c0 >= K > 0`. -/
theorem squareRootNoiseSuppression (yHat c0 K gamma : ℝ)
    (hK : 0 < K) (hc0 : K ≤ c0) (hy : 0 ≤ yHat)
    (herr : |yHat - c0 ^ 2| ≤ gamma) :
    |Real.sqrt yHat - c0| ≤ gamma / K := by
  have hsum_ge : K ≤ Real.sqrt yHat + c0 := by
    have hs : 0 ≤ Real.sqrt yHat := Real.sqrt_nonneg yHat
    linarith
  have hsum_pos : 0 < Real.sqrt yHat + c0 := lt_of_lt_of_le hK hsum_ge
  have hprod : (Real.sqrt yHat - c0) * (Real.sqrt yHat + c0) = yHat - c0 ^ 2 := by
    have hsq : Real.sqrt yHat * Real.sqrt yHat = yHat := Real.mul_self_sqrt hy
    nlinarith
  have habs : |Real.sqrt yHat - c0| * (Real.sqrt yHat + c0) ≤ gamma := by
    have h1 : |Real.sqrt yHat - c0| * |Real.sqrt yHat + c0| = |yHat - c0 ^ 2| := by
      rw [← abs_mul, hprod]
    rw [abs_of_pos hsum_pos] at h1
    linarith
  rw [le_div_iff₀ hK]
  have hmono : |Real.sqrt yHat - c0| * K ≤ |Real.sqrt yHat - c0| * (Real.sqrt yHat + c0) :=
    mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
  linarith

/-- Exact completion of the square for the optimal Holder shifted-Gaussian exponent at `q = L / s`. -/
theorem optimalHolderGaussianExponent (L s : ℝ) (hs : 0 < s) (hL : L ≠ 0) :
    ((L / s - 1) / 2) * (2 * s ^ 2) - (1 - 1 / (L / s)) * L ^ 2 = -(L - s) ^ 2 := by
  field_simp [hs.ne', hL]
  ring

/-- Strict dominance of the optimal Holder shifted-Gaussian exponent `-(L - s)^2` over the
Cauchy-Schwarz (`q = 2`) exponent `s^2 - L^2 / 2`. -/
theorem optimalHolderBeatsCauchySchwarz (L s : ℝ) :
    -(L - s) ^ 2 ≤ s ^ 2 - L ^ 2 / 2 ∧
    (s ^ 2 - L ^ 2 / 2) - (-(L - s) ^ 2) = (L - 2 * s) ^ 2 / 2 := by
  constructor
  · have hsq : 0 ≤ (L - 2 * s) ^ 2 := sq_nonneg (L - 2 * s)
    linarith
  · ring

/-- Exact telescoping product `prod_{j=0}^{m-1} ((j + 2) / (j + 1)) = m + 1` certifying
the complex Ginibre inverse-Gamma expectation `E[D_{n, 2}^(-1)] = n`. -/
theorem complexGinibreInverseGammaTelescope (m : ℕ) :
    (∏ j ∈ Finset.range m, (((j : ℚ) + 2) / ((j : ℚ) + 1))) = (m : ℚ) + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.prod_range_succ, ih]
      have hpos : ((m : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hpos]
      ring

/-- Noncentral complex Gaussian row-replacement Laplace bound. -/
theorem noncentralComplexGaussianLaplaceDomination (s B C : ℝ)
    (hs : 0 ≤ s) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    (1 + s * C)⁻¹ * Real.exp (-(s * B / (1 + s * C))) ≤ (1 + s * C)⁻¹ := by
  have hden : 0 < 1 + s * C := by positivity
  have hexp_arg : -(s * B / (1 + s * C)) ≤ 0 := by
    have hnum : 0 ≤ s * B / (1 + s * C) := div_nonneg (mul_nonneg hs hB) hden.le
    linarith
  have hexp : Real.exp (-(s * B / (1 + s * C))) ≤ 1 := Real.exp_le_one_iff.mpr hexp_arg
  have hinv : 0 ≤ (1 + s * C)⁻¹ := inv_nonneg.mpr hden.le
  calc
    (1 + s * C)⁻¹ * Real.exp (-(s * B / (1 + s * C)))
        ≤ (1 + s * C)⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp hinv
    _ = (1 + s * C)⁻¹ := mul_one _

/-- Matrix permanent over any commutative ring. -/
def matrixPermanent {n : ℕ} {R : Type*} [CommRing R] (M : Fin n → Fin n → R) : R :=
  ∑ sigma : Equiv.Perm (Fin n), ∏ i : Fin n, M i (sigma i)

/-- Base case `Per([]) = 1` for the empty `0 x 0` matrix. -/
theorem perm_zero {R : Type*} [CommRing R] (M : Fin 0 → Fin 0 → R) :
    matrixPermanent M = 1 := by
  simp [matrixPermanent]

/-- Exact row-0 permanent cofactor recursion over any commutative ring. -/
theorem perm_succ {n : ℕ} {R : Type*} [CommRing R] (M : Fin (n + 1) → Fin (n + 1) → R) :
    matrixPermanent M =
      ∑ p : Fin (n + 1),
        M 0 p * matrixPermanent (fun i j => M i.succ (Equiv.swap 0 p j.succ)) := by
  dsimp [matrixPermanent]
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun sigma _ => ?_)
  rw [Fin.prod_univ_succ]
  simp [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ]

/-- Exact permanent preservation of the `+2` additive-splitting `{0, 1, -1}` gadget. -/
theorem permanentAddSplitGadget {R : Type*} [CommRing R] (a b w y m : R) :
    let M2 : Fin 2 → Fin 2 → R := ![![a + b, w], ![y, m]]
    let M4 : Fin 4 → Fin 4 → R :=
      ![![0, w, 1, 1],
        ![y, m, 0, 0],
        ![a, 0, 1, 0],
        ![b, 0, 0, 1]]
    matrixPermanent M4 = matrixPermanent M2 := by
  dsimp only
  simp [perm_succ, perm_zero, Fin.sum_univ_succ, Equiv.swap_apply_def]
  ring

/-- Exact permanent preservation of the `+3` series-doubling `{0, 1, -1}` gadget. -/
theorem permanentDoubleEntryGadget {R : Type*} [CommRing R] (c w y m : R) :
    let M2 : Fin 2 → Fin 2 → R := ![![2 * c, w], ![y, m]]
    let M5 : Fin 5 → Fin 5 → R :=
      ![![0, w, 1, 0, 0],
        ![y, m, 0, 0, 0],
        ![0, 0, 1, 1, 1],
        ![0, 0, 0, 1, 1],
        ![c, 0, 0, 0, 1]]
    matrixPermanent M5 = matrixPermanent M2 := by
  dsimp only
  rw [perm_succ]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    zero_mul, zero_add, add_zero, one_mul]
  simp [perm_succ, perm_zero, Fin.sum_univ_succ, Equiv.swap_apply_def]
  ring

#print axioms pythagoreanCircleUnitModulus
#print axioms pythagoreanCircleSeparationSq
#print axioms harmonicCircleIndexUniqueness
#print axioms harmonicCircleDFTIdentity
#print axioms kroneckerBaseExponentIsolation
#print axioms monicLPPointwiseResidualBound
#print axioms monicLPUniqueDecodingCount
#print axioms squareRootNoiseSuppression
#print axioms optimalHolderGaussianExponent
#print axioms optimalHolderBeatsCauchySchwarz
#print axioms complexGinibreInverseGammaTelescope
#print axioms noncentralComplexGaussianLaplaceDomination
#print axioms perm_succ
#print axioms permanentAddSplitGadget
#print axioms permanentDoubleEntryGadget

end ComplexPermanentHardness
