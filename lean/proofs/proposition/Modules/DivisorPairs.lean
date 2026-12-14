import Mathlib

open Finset

namespace DivisorPairs

noncomputable def indexed (n i : ℕ) : ℕ := Nat.nth (· ∣ n) i

def size (n : ℕ) : ℕ := n.divisors.card - 1

private theorem finite_divides {n : ℕ} (hn : n ≠ 0) :
    (Set.ofPred (· ∣ n)).Finite :=
  (n.divisors.finite_toSet).subset fun _ hx => Nat.mem_divisors.mpr ⟨hx, hn⟩

private theorem finset_divides {n : ℕ} (hn : n ≠ 0) :
    (finite_divides hn).toFinset = n.divisors := by
  ext d
  simp [Nat.mem_divisors, hn]

theorem dvd_indexed {n i : ℕ} (hn : n ≠ 0) (hi : i < n.divisors.card) :
    indexed n i ∣ n := by
  apply Nat.nth_mem_of_lt_card (finite_divides hn)
  rwa [finset_divides hn]

theorem indexed_pos {n i : ℕ} (hn : n ≠ 0) (hi : i < n.divisors.card) :
    0 < indexed n i := Nat.pos_of_dvd_of_pos (dvd_indexed hn hi) (Nat.pos_of_ne_zero hn)

theorem indexed_lt {n i j : ℕ} (hn : n ≠ 0) (hij : i < j)
    (hj : j < n.divisors.card) : indexed n i < indexed n j := by
  apply Nat.nth_lt_nth_of_lt_card (finite_divides hn) hij
  rwa [finset_divides hn]

theorem index_exists {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) :
    ∃ i < n.divisors.card, indexed n i = d := by
  simpa only [indexed, finset_divides hn] using Nat.exists_lt_card_finite_nth_eq (finite_divides hn) hd

noncomputable def gap (n i : ℕ) : ℝ :=
  Real.log (indexed n (i + 1) : ℝ) - Real.log (indexed n i : ℝ)

theorem gap_pos {n i : ℕ} (hn : n ≠ 0) (hi : i < size n) : 0 < gap n i := by
  have hp : i + 1 < n.divisors.card := by simp only [size] at hi; omega
  apply sub_pos.mpr
  exact Real.log_lt_log (by exact_mod_cast indexed_pos hn (by omega : i < n.divisors.card))
    (by exact_mod_cast indexed_lt hn (Nat.lt_succ_self i) hp)

private theorem cancelled_pair {n i : ℕ} (hn : n ≠ 0) (hi : i < size n)
    (hc : ¬ Nat.Coprime (indexed n i) (indexed n (i + 1))) :
    ∃ j < i, j < size n ∧ indexed n j ∣ indexed n i ∧ gap n j ≤ gap n i := by
  let a := indexed n i
  let b := indexed n (i + 1)
  let g := a.gcd b
  have hib : i + 1 < n.divisors.card := by simp only [size] at hi; omega
  have hia : i < n.divisors.card := by omega
  have hapos : 0 < a := indexed_pos hn hia
  have hbpos : 0 < b := indexed_pos hn hib
  have hab : a < b := indexed_lt hn (Nat.lt_succ_self i) hib
  have hg : 1 < g := by
    have hgp : 0 < g := Nat.gcd_pos_of_pos_left b hapos
    change g ≠ 1 at hc
    omega
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hap : a / g < a := Nat.div_lt_self hapos hg
  have hdiv : a / g ∣ a := ⟨g, (Nat.div_mul_cancel hga).symm⟩
  obtain ⟨j, hj, heq⟩ := index_exists hn (hdiv.trans (dvd_indexed hn hia))
  have hjlt : j < i := by
    exact Nat.lt_of_nth_lt_nth_of_lt_card (finite_divides hn)
      (show indexed n j < indexed n i by simpa [heq] using hap)
      (by rwa [finset_divides hn])
  have hjb : j + 1 < n.divisors.card := by omega
  have hgpos : 0 < g := by omega
  have hmul : a / g * g < b / g * g := by
    rwa [Nat.div_mul_cancel hga, Nat.div_mul_cancel hgb]
  have hpairs : a / g < b / g := lt_of_mul_lt_mul_right hmul (by omega : 0 ≤ g)
  have hbdiv : b / g ∣ n :=
    (show b / g ∣ b from ⟨g, (Nat.div_mul_cancel hgb).symm⟩).trans (dvd_indexed hn hib)
  have hbound : indexed n (j + 1) ≤ b / g := by
    by_contra! h
    exact (not_le_of_gt (show indexed n j < b / g by rwa [heq]))
      (Nat.le_nth_of_lt_nth_succ h hbdiv)
  have haj : 0 < a / g := by rw [← heq]; exact indexed_pos hn hj
  have hbj : 0 < b / g := by omega
  have halog : Real.log (a : ℝ) = Real.log (a / g : ℕ) + Real.log (g : ℝ) := by
    rw [← Real.log_mul (by exact_mod_cast haj.ne') (by exact_mod_cast hgpos.ne'),
      ← Nat.cast_mul, Nat.div_mul_cancel hga]
  have hblog : Real.log (b : ℝ) = Real.log (b / g : ℕ) + Real.log (g : ℝ) := by
    rw [← Real.log_mul (by exact_mod_cast hbj.ne') (by exact_mod_cast hgpos.ne'),
      ← Nat.cast_mul, Nat.div_mul_cancel hgb]
  have hlelog : Real.log (indexed n (j + 1) : ℝ) ≤ Real.log (b / g : ℕ) :=
    Real.log_le_log (by exact_mod_cast indexed_pos hn hjb) (by exact_mod_cast hbound)
  refine ⟨j, hjlt, hjlt.trans hi, heq ▸ ?_, ?_⟩
  · simpa only [heq] using hdiv
  · unfold gap
    change Real.log (indexed n (j + 1) : ℝ) - Real.log (indexed n j : ℝ) ≤
      Real.log (b : ℝ) - Real.log (a : ℝ)
    rw [heq, hblog, halog]
    linarith

theorem reduce_to_coprime {n i : ℕ} (hn : n ≠ 0) (hi : i < size n) :
    ∃ j < size n, Nat.Coprime (indexed n j) (indexed n (j + 1)) ∧
      indexed n j ∣ indexed n i ∧ gap n j ≤ gap n i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hc : Nat.Coprime (indexed n i) (indexed n (i + 1))
    · exact ⟨i, hi, hc, dvd_refl _, le_rfl⟩
    · obtain ⟨j, hji, hj, hdvd, hgap⟩ := cancelled_pair hn hi hc
      obtain ⟨k, hk, hcop, hkd, hkg⟩ := ih j hji hj
      exact ⟨k, hk, hcop, hkd.trans hdvd, hkg.trans hgap⟩

end DivisorPairs
