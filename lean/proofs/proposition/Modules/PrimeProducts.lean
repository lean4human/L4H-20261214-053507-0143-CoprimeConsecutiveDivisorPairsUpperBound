import SquarefreeCounts
import LargeParameters

open Filter Finset
open scoped Topology

namespace DivisorPairs

private def product (m : ℕ) : ℕ := ∏ p ∈ Nat.primesLE (m ^ 4), p

private theorem product_sq (m : ℕ) : Squarefree (product m) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    apply Nat.coprime_iff_isRelPrime.mp
    apply (Nat.prime_of_mem_primesLE hp).coprime_iff_not_dvd.mpr
    intro h
    have heq := ((Nat.prime_of_mem_primesLE hq).dvd_iff_eq
      (Nat.prime_of_mem_primesLE hp).ne_one).mp h
    exact hpq heq.symm
  · exact fun _ hp => (Nat.prime_of_mem_primesLE hp).squarefree

private theorem product_factors (m : ℕ) :
    (product m).primeFactors = Nat.primesLE (m ^ 4) :=
  Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primesLE hp

private theorem product_lower (m : ℕ) :
    2 ^ (product m).primeFactors.card ≤ product m := by
  rw [product_factors]
  calc
    _ = ∏ _p ∈ Nat.primesLE (m ^ 4), 2 := (Finset.prod_const _).symm
    _ ≤ _ := Finset.prod_le_prod fun _ hp => Nat.two_le_of_mem_primesLE hp

private theorem count_lower {n m : ℕ} (hn : Squarefree n)
    (hstep : 1 ≤ m) (hle : m ≤ n.primeFactors.card)
    (hlog : Real.log (n : ℝ) ≤ (m : ℝ) ^ 5)
    (hsmall : (m : ℝ) ^ 5 ≤ (2 : ℝ) ^ m)
    (hbudget : m ^ 2 + m + 3 ≤ n.primeFactors.card)
    (hshort : (shortGaps n (2 ^ (m ^ 2))).card ≤
      (coprimeIndices n).card * 2 ^ (n.primeFactors.card - m)) :
    (2 : ℝ) ^ (m - 1 : ℕ) ≤ (coprimeIndices n).card := by
  let k := n.primeFactors.card
  let B : ℝ := (2 : ℝ) ^ (m ^ 2)
  have hB : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hBpow : (B + 1) * Real.log (n : ℝ) ≤ (2 : ℝ) ^ (m ^ 2 + m + 1) := by
    calc
      _ ≤ (B + 1) * (2 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left (hlog.trans hsmall) (by positivity)
      _ ≤ (B * 2) * (2 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by unfold B; simp [pow_add]; ring
  have hmargin : (B + 1) * Real.log (n : ℝ) + 1 ≤ (2 : ℝ) ^ (k - 1) := by
    have hnormal : (1 : ℝ) ≤ (2 : ℝ) ^ (m ^ 2 + m + 1) := one_le_pow₀ (by norm_num)
    calc
      _ ≤ (2 : ℝ) ^ (m ^ 2 + m + 1) + (2 : ℝ) ^ (m ^ 2 + m + 1) :=
        add_le_add hBpow hnormal
      _ = (2 : ℝ) ^ (m ^ 2 + m + 2) := by rw [show m ^ 2 + m + 2 = (m ^ 2 + m + 1) + 1 by omega, pow_succ]; ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by change m ^ 2 + m + 2 ≤ n.primeFactors.card - 1; omega)
  have hs := shortGap_count n (2 ^ (m ^ 2)) hn.ne_zero
  unfold size at hs
  rw [squarefree_divisor_count hn] at hs
  have hpos : 1 ≤ (2 : ℕ) ^ k := one_le_pow₀ (by norm_num)
  rw [Nat.cast_sub hpos, Nat.cast_pow] at hs
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at hs
  change (2 : ℝ) ^ k - 1 ≤ ((shortGaps n (2 ^ (m ^ 2))).card : ℝ) +
    ((↑((2 : ℕ) ^ (m ^ 2)) : ℝ) + 1) * Real.log (n : ℝ) at hs
  push_cast at hs
  change (2 : ℝ) ^ k - 1 ≤ ((shortGaps n (2 ^ (m ^ 2))).card : ℝ) +
    (B + 1) * Real.log (n : ℝ) at hs
  have hshortR : ((shortGaps n (2 ^ (m ^ 2))).card : ℝ) ≤
      (coprimeIndices n).card * (2 : ℝ) ^ (k - m) := by exact_mod_cast hshort
  have hk : k - 1 + 1 = k := by change n.primeFactors.card - 1 + 1 = _; omega
  have hdouble : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
    rw [← pow_succ, hk]
  have hcount : (2 : ℝ) ^ (k - 1) ≤ (coprimeIndices n).card * (2 : ℝ) ^ (k - m) := by
    linarith only [hs, hmargin, hshortR, hdouble]
  have hsplit : m - 1 + (k - m) = k - 1 := by dsimp [k] at *; omega
  rw [← hsplit, pow_add] at hcount
  exact le_of_mul_le_mul_right hcount (by positivity : (0 : ℝ) < 2 ^ (k - m))

theorem eventual_primorial_counterexamples :
    ∀ᶠ m : ℕ in atTop, m ≤ product m ∧
      Real.exp (Real.log (product m : ℝ) ^ ((1 : ℝ) / 6)) ≤
        (coprimeIndices (product m)).card := by
  filter_upwards [log_prime_limit, eventual_prime_count, eventual_pow_five_le_two_pow,
    eventual_rpow_comparison, eventually_ge_atTop 2] with m hlogP hcard hsmall hcompare hm
  let n := product m
  let P : ℕ := m ^ 4
  let k := n.primeFactors.card
  have hn : Squarefree n := product_sq m
  have hk : 3 * m ^ 2 ≤ k := by simpa [k, n, product_factors] using hcard
  have hkP : k ≤ P := by
    unfold k n P
    rw [product_factors, Nat.primesLE_eq_filter_Icc_one]
    exact (card_filter_le _ _).trans (by simp)
  have hP : 0 < P := by positivity
  have hPfactor : ∀ q ∈ n.primeFactors, q ≤ P := by
    intro q hq
    rw [show n.primeFactors = Nat.primesLE P from product_factors m] at hq
    exact Nat.le_of_mem_primesLE hq
  have hlogPr : Real.log (P : ℝ) ≤ m := by
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hmul := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith)
      (show (0 : ℝ) ≤ m by positivity)
    exact hlogP.trans (by simpa using hmul)
  have hnLog : Real.log (n : ℝ) ≤ (m : ℝ) ^ 5 := by
    have hprod := bound_prime_product hn hPfactor
    have hnr : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn.ne_zero
    calc
      _ ≤ Real.log ((P : ℝ) ^ k) :=
        Real.log_le_log hnr (by exact_mod_cast hprod)
      _ = k * Real.log (P : ℝ) := Real.log_pow _ _
      _ ≤ (P : ℝ) * (m : ℝ) := mul_le_mul (by exact_mod_cast hkP) hlogPr
        (Real.log_natCast_nonneg P) (by positivity)
      _ = _ := by dsimp [P]; push_cast; ring
  have hB : P ^ m ≤ (2 : ℕ) ^ (m ^ 2) := by
    have hli : Real.log ((P : ℝ) ^ m) ≤ Real.log ((2 : ℝ) ^ (m ^ 2)) := by
      rw [Real.log_pow, Real.log_pow]
      push_cast
      have hmpos : (0 : ℝ) ≤ m := by positivity
      have hm' := mul_le_mul_of_nonneg_left hlogP hmpos
      nlinarith only [hm']
    exact_mod_cast (Real.log_le_log_iff (by positivity : 0 < (P : ℝ) ^ m)
      (by positivity : 0 < (2 : ℝ) ^ (m ^ 2))).mp hli
  have hbudget : m ^ 2 + m + 3 ≤ k := by
    have hb : (4 : ℕ) ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
    have hlin : m ≤ m ^ 2 := Nat.le_self_pow (by decide) _
    omega
  have hmle : m ≤ k := by omega
  have hcount := count_lower hn (by omega) hmle hnLog hsmall hbudget
    (short_gap_fiber_bound hn hP hPfactor hB)
  refine ⟨?_, ?_⟩
  · exact (Nat.lt_two_pow_self (n := m)).le.trans
      ((Nat.pow_le_pow_right (by decide) hmle).trans (product_lower m))
  · calc
      _ ≤ Real.exp (((m : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 6)) := by
        exact Real.exp_le_exp.mpr (Real.rpow_le_rpow (Real.log_natCast_nonneg n)
          hnLog (by norm_num))
      _ ≤ Real.exp ((m - 1 : ℕ) * Real.log 2) := Real.exp_le_exp.mpr hcompare
      _ = (2 : ℝ) ^ (m - 1 : ℕ) := by rw [← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ _ := hcount

theorem falsifies_upper (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ Real.exp (Real.log (n : ℝ) ^ ((1 : ℝ) / 6)) ≤
      (coprimeIndices n).card := by
  obtain ⟨m, hm⟩ := (eventual_primorial_counterexamples.and (eventually_ge_atTop N)).exists
  exact ⟨product m, hm.2.trans hm.1.1, hm.1.2⟩

end DivisorPairs
