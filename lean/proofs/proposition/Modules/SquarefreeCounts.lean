import GapCounting

open Finset

namespace DivisorPairs

theorem squarefree_divisor_count {n : ℕ} (hn : Squarefree n) :
    n.divisors.card = 2 ^ n.primeFactors.card := by
  rw [Nat.card_divisors hn.ne_zero, ← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree hn (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)]

theorem quotient_factor_count {n a : ℕ} (hn : Squarefree n) (ha : a ∣ n) :
    (n / a).primeFactors.card = n.primeFactors.card - a.primeFactors.card := by
  have hn' : n / a * a = n := Nat.div_mul_cancel ha
  have hcop : (n / a).Coprime a :=
    Nat.coprime_of_squarefree_mul (by rwa [hn'])
  have hcard := Finset.card_union_of_disjoint hcop.disjoint_primeFactors
  rw [← hcop.primeFactors_mul, hn'] at hcard
  omega

theorem count_multiples {n a : ℕ} (hn : Squarefree n) (ha : a ∣ n) (s : Finset ℕ)
    (hs : ∀ i ∈ s, i < size n ∧ a ∣ indexed n i) :
    s.card ≤ 2 ^ (n.primeFactors.card - a.primeFactors.card) := by
  have hzero := hn.ne_zero
  have hquo : n / a ≠ 0 := by
    intro h
    have hc := Nat.div_mul_cancel ha
    rw [h, zero_mul] at hc
    exact hzero hc.symm
  have hcount := squarefree_divisor_count (Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd ha) hn)
  rw [quotient_factor_count hn ha] at hcount
  rw [← hcount]
  refine card_le_card_of_injOn (fun i => indexed n i / a) ?_ ?_
  · intro i hi
    obtain ⟨hib, hia⟩ := hs i hi
    have hi' : i < n.divisors.card := by unfold size at hib; omega
    have hd := dvd_indexed hzero hi'
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_div hia hd, hquo⟩
  · intro i hi j hj heq
    obtain ⟨hib, hia⟩ := hs i hi
    obtain ⟨hjb, hja⟩ := hs j hj
    have hi' : i < n.divisors.card := by unfold size at hib; omega
    have hj' : j < n.divisors.card := by unfold size at hjb; omega
    change indexed n i / a = indexed n j / a at heq
    have huv := congrArg (· * a) heq
    rw [Nat.div_mul_cancel hia, Nat.div_mul_cancel hja] at huv
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (ne_of_lt (indexed_lt hzero h hj') huv)
    · exact h
    · exact False.elim (ne_of_gt (indexed_lt hzero h hi') huv)

theorem bound_prime_product {a P : ℕ} (ha : Squarefree a)
    (hP : ∀ p ∈ a.primeFactors, p ≤ P) :
    a ≤ P ^ a.primeFactors.card := by
  calc
    a = ∏ p ∈ a.primeFactors, p := (Nat.prod_primeFactors_of_squarefree ha).symm
    _ ≤ ∏ _p ∈ a.primeFactors, P := prod_le_prod hP
    _ = _ := Finset.prod_const _

theorem short_gap_fiber_bound {n P B depth : ℕ} (hn : Squarefree n)
    (hPpos : 0 < P) (hP : ∀ p ∈ n.primeFactors, p ≤ P) (hB : P ^ depth ≤ B) :
    (shortGaps n B).card ≤ (coprimeIndices n).card * 2 ^ (n.primeFactors.card - depth) := by
  classical
  have hzero := hn.ne_zero
  let reduce (i : ℕ) : ℕ := if hi : i < size n then (reduce_to_coprime hzero hi).choose else 0
  have hreduce (i) (hi : i < size n) :
      reduce i < size n ∧ Nat.Coprime (indexed n (reduce i)) (indexed n (reduce i + 1)) ∧
        indexed n (reduce i) ∣ indexed n i ∧ gap n (reduce i) ≤ gap n i := by
    simpa only [reduce, dite_eq_left hi] using (reduce_to_coprime hzero hi).choose_spec
  let large := (coprimeIndices n).filter fun j => B < indexed n j
  have hmaps (i) (hi : i ∈ shortGaps n B) : reduce i ∈ large := by
    obtain ⟨hir, higap⟩ := mem_filter.mp hi
    obtain ⟨hjr, hjcop, _, hjgap⟩ := hreduce i (mem_range.mp hir)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hjr, hjcop⟩, ?_⟩
    exact lt_of_not_ge fun hab => (not_lt_of_ge (gap_ge_inv hzero hjr hab))
      (hjgap.trans_lt higap)
  rw [card_eq_sum_card_fiberwise hmaps]
  calc
    _ ≤ ∑ _j ∈ large, 2 ^ (n.primeFactors.card - depth) := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨hjcop, hjB⟩ := mem_filter.mp hj
      have hj' := mem_range.mp (mem_filter.mp hjcop).1
      have hja := dvd_indexed hzero (by unfold size at hj'; omega : j < n.divisors.card)
      have hsq := Squarefree.squarefree_of_dvd hja hn
      have hPj := fun p hp => hP p (Nat.primeFactors_mono hja hn.ne_zero hp)
      have hdepth : depth ≤ (indexed n j).primeFactors.card := by
        by_contra! hc
        exact (not_le_of_gt hjB) ((bound_prime_product hsq hPj).trans
          ((Nat.pow_le_pow_right hPpos hc.le).trans hB))
      apply le_trans (count_multiples hn hja _ ?_)
        (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hdepth _))
      intro i hi
      obtain ⟨hic, hieq⟩ := mem_filter.mp hi
      have hir := mem_range.mp (mem_filter.mp hic).1
      exact ⟨hir, hieq ▸ (hreduce i hir).2.2.1⟩
    _ = large.card * 2 ^ (n.primeFactors.card - depth) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))

end DivisorPairs
