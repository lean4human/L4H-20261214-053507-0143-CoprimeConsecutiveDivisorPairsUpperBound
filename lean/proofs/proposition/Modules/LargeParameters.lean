import Mathlib

open Filter Finset
open scoped Topology Asymptotics

namespace DivisorPairs

theorem log_prime_limit :
    ∀ᶠ m : ℕ in atTop, Real.log ((m ^ 4 : ℕ) : ℝ) ≤ (m : ℝ) * Real.log 2 := by
  have hc : 0 < Real.log 2 / 4 := by positivity
  have he := (Asymptotics.isLittleO_iff.mp Real.isLittleO_log_id_atTop hc)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he, eventually_ge_atTop 1]
    with m hm hm1
  have hcast : 1 ≤ (m : ℝ) := by exact_mod_cast hm1
  change ‖Real.log (m : ℝ)‖ ≤ Real.log 2 / 4 * ‖(m : ℝ)‖ at hm
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hcast), Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (m : ℝ))] at hm
  push_cast
  rw [Real.log_pow]
  norm_num
  linarith

theorem eventual_prime_count :
    ∀ᶠ m : ℕ in atTop, 3 * m ^ 2 ≤ (Nat.primesLE (m ^ 4)).card := by
  filter_upwards [log_prime_limit, eventually_ge_atTop 8] with m hm hm8
  let x : ℝ := m
  let P : ℕ := m ^ 4
  have h8 : 8 ≤ x := by dsimp [x]; exact_mod_cast hm8
  have hP : (P : ℝ) = x ^ 4 := by simp [P, x]
  have hp : 1 < (P : ℝ) := by rw [hP]; nlinarith [pow_le_pow_left₀ (by norm_num : 0 ≤ (8 : ℝ)) h8 4]
  have hlog := Real.log_pos hp
  have hbound : Real.log (P : ℝ) ≤ x * Real.log 2 := hm
  have hplus : Real.log ((P : ℝ) + 1) ≤ (x + 1) * Real.log 2 := by
    calc
      _ ≤ Real.log (2 * (P : ℝ)) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + Real.log (P : ℝ) :=
        Real.log_mul (by norm_num) (by positivity)
      _ ≤ _ := by nlinarith
  have hx : (3 * x ^ 2) * x + (x + 1) ≤ x ^ 4 := by
    have hcube : 1 ≤ x ^ 3 := one_le_pow₀ (by linarith : 1 ≤ x)
    have hcubex : x ≤ x ^ 3 := by
      calc
        x = x * 1 := (mul_one x).symm
        _ ≤ x * x ^ 2 := mul_le_mul_of_nonneg_left
          (one_le_pow₀ (by linarith : 1 ≤ x)) (by positivity)
        _ = x ^ 3 := by ring
    have hmul := mul_le_mul_of_nonneg_right (show 5 ≤ x by linarith)
      (show 0 ≤ x ^ 3 by positivity)
    nlinarith [hmul]
  have hnum : (3 * x ^ 2) * Real.log (P : ℝ) ≤ (P : ℝ) * Real.log 2 -
      Real.log ((P : ℝ) + 1) := by
    have hmult := mul_le_mul_of_nonneg_left hbound (show 0 ≤ 3 * x ^ 2 by positivity)
    have hscaled := mul_le_mul_of_nonneg_right hx (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    have hscaled' : (3 * x ^ 2) * (x * Real.log 2) + (x + 1) * Real.log 2 ≤
        (P : ℝ) * Real.log 2 := by
      rw [hP]
      nlinarith only [hscaled]
    linarith only [hmult, hscaled', hplus]
  have hcheb := (le_div_iff₀ hlog).mpr hnum |>.trans (Chebyshev.pi_ge P)
  rw [← Nat.primesLE_card_eq_primeCounting] at hcheb
  exact_mod_cast (show (3 : ℝ) * (m : ℝ) ^ 2 ≤ ((Nat.primesLE P).card : ℝ) from hcheb)

theorem eventual_pow_five_le_two_pow :
    ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ 5 ≤ (2 : ℝ) ^ m := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 5 (show (1 : ℝ) < 2 by norm_num)
  have hh := h.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hh] with m hm
  exact le_of_lt (by simpa using (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ m)).mp hm)

theorem eventual_rpow_comparison :
    ∀ᶠ m : ℕ in atTop, ((m : ℝ) ^ 5) ^ ((1 : ℝ) / 6) ≤
      (m - 1 : ℕ) * Real.log 2 := by
  have he : Tendsto (fun m : ℕ => (m : ℝ) ^ (-(1 / 6) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have he' := he.eventually (eventually_lt_nhds (show (0 : ℝ) < Real.log 2 / 2 by positivity))
  filter_upwards [he', eventually_ge_atTop 2] with m hm hm2
  let x : ℝ := m
  have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast hm2
  have hx0 : 0 < x := by linarith
  have heq : (x ^ (5 : ℕ)) ^ ((1 : ℝ) / 6) = x * x ^ (-(1 / 6) : ℝ) := by
    calc
      _ = x ^ ((5 : ℝ) * (1 / 6)) := by
        rw [Real.rpow_mul hx0.le]
        congr 1
        exact (Real.rpow_natCast x 5).symm
      _ = x ^ ((1 : ℝ) + -(1 / 6)) := by norm_num
      _ = _ := by rw [Real.rpow_add hx0, Real.rpow_one]
  change x ^ (-(1 / 6) : ℝ) < _ at hm
  change (x ^ (5 : ℕ)) ^ ((1 : ℝ) / 6) ≤ (↑(m - 1) : ℝ) * Real.log 2
  rw [heq, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  change x * x ^ (-(1 / 6) : ℝ) ≤ (x - 1) * Real.log 2
  calc
    _ ≤ x * (Real.log 2 / 2) := mul_le_mul_of_nonneg_left hm.le hx0.le
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ Real.log 2 by positivity)]

end DivisorPairs
