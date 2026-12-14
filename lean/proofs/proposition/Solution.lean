import Target
import PrimeProducts

/--
Erdős and Tenenbaum proved the maximal-order lower bound in 1989.
The argument here uses their decreasing coprime-pair reduction and bounds
the large gaps over the entire divisor list. The exponent one sixth suffices.
-/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro proposed
  change ∀ e : ℝ, 0 < e → ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
    ((Finset.univ.filter (fun i : Fin (n.divisors.card - 1) =>
      Nat.Coprime (Nat.nth (· ∣ n) i) (Nat.nth (· ∣ n) ((i : ℕ) + 1)))).card : ℝ) <
        Real.exp (Real.log (n : ℝ) ^ e) at proposed
  obtain ⟨N, _, purported⟩ := proposed (1 / 6) (by norm_num)
  obtain ⟨n, hN, fn⟩ := DivisorPairs.falsifies_upper N
  rw [DivisorPairs.coprimeIndex_card] at fn
  exact (not_lt_of_ge fn) (purported n hN)
