import Mathlib

def wishpool_target_prop : Prop := (
(let tauPerp : ℕ → ℕ := fun n =>
   (Finset.univ.filter (fun i : Fin (n.divisors.card - 1) =>
     Nat.Coprime (Nat.nth (· ∣ n) i) (Nat.nth (· ∣ n) ((i : ℕ) + 1)))).card
 ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
   (tauPerp n : ℝ) < Real.exp (Real.log (n : ℝ) ^ ε))
)
