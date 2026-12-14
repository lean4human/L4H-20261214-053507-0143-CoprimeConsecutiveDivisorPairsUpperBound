import DivisorPairs

open Finset

namespace DivisorPairs

noncomputable def coprimeIndices (n : ℕ) : Finset ℕ :=
  (range (size n)).filter fun i => Nat.Coprime (indexed n i) (indexed n (i + 1))

noncomputable def shortGaps (n B : ℕ) : Finset ℕ :=
  (range (size n)).filter fun i => gap n i < ((B : ℝ) + 1)⁻¹

theorem gap_sum_le (n : ℕ) (hn : n ≠ 0) :
    ∑ i ∈ range (size n), gap n i ≤ Real.log n := by
  have hcard : 0 < n.divisors.card :=
    card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩
  have hlast : size n < n.divisors.card := by unfold size; omega
  have hu := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (dvd_indexed hn hlast)
  have hl := indexed_pos hn hcard
  unfold gap
  rw [Finset.sum_range_sub (fun i => Real.log (indexed n i : ℝ))]
  have hupper : Real.log (indexed n (size n) : ℝ) ≤ Real.log n :=
    Real.log_le_log (by exact_mod_cast indexed_pos hn hlast) (by exact_mod_cast hu)
  have hlower : 0 ≤ Real.log (indexed n 0 : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hl)
  linarith

theorem gap_ge_inv {n i B : ℕ} (hn : n ≠ 0) (hi : i < size n)
    (hB : indexed n i ≤ B) :
    ((B : ℝ) + 1)⁻¹ ≤ gap n i := by
  have hij : i + 1 < n.divisors.card := by unfold size at hi; omega
  have ha : 0 < indexed n i := indexed_pos hn (by omega)
  have hab : indexed n i + 1 ≤ indexed n (i + 1) :=
    indexed_lt hn (Nat.lt_succ_self _) hij
  let a : ℝ := indexed n i
  have haR : 0 < a := by dsimp [a]; exact_mod_cast ha
  have hstep : Real.log (a + 1) ≤ Real.log (indexed n (i + 1) : ℝ) :=
    Real.log_le_log (by positivity) (by dsimp [a]; exact_mod_cast hab)
  have hsmall := Real.one_sub_inv_le_log_of_pos (show 0 < (a + 1) / a by positivity)
  rw [Real.log_div (by positivity) haR.ne'] at hsmall
  have hs : (a + 1)⁻¹ ≤ Real.log (a + 1) - Real.log a := by
    convert hsmall using 1
    field_simp
    ring
  calc
    _ ≤ (a + 1)⁻¹ := by
      apply inv_anti₀ (by positivity)
      have hc : a ≤ (B : ℝ) := by dsimp [a]; exact_mod_cast hB
      linarith
    _ ≤ _ := hs
    _ ≤ _ := by unfold gap; dsimp [a] at *; linarith

theorem shortGap_count (n B : ℕ) (hn : n ≠ 0) :
    (size n : ℝ) ≤ (shortGaps n B).card + ((B : ℝ) + 1) * Real.log n := by
  let longGaps := (range (size n)).filter fun i => ((B : ℝ) + 1)⁻¹ ≤ gap n i
  have htotal : (shortGaps n B).card + longGaps.card = size n := by
    simpa [shortGaps, longGaps, not_lt] using
      (Finset.card_filter_add_card_filter_not
        (s := range (size n)) (fun i => gap n i < ((B : ℝ) + 1)⁻¹))
  have hlong : (longGaps.card : ℝ) * ((B : ℝ) + 1)⁻¹ ≤ Real.log n := by
    calc
      _ = ∑ _i ∈ longGaps, ((B : ℝ) + 1)⁻¹ := by simp
      _ ≤ ∑ i ∈ longGaps, gap n i :=
        sum_le_sum fun _ hi => (mem_filter.mp hi).2
      _ ≤ ∑ i ∈ range (size n), gap n i := by
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun i hi _ => (gap_pos hn (mem_range.mp hi)).le)
      _ ≤ _ := gap_sum_le n hn
  have hproduct : (longGaps.card : ℝ) ≤ ((B : ℝ) + 1) * Real.log n := by
    rw [mul_comm]
    apply (div_le_iff₀ (by positivity : 0 < (B : ℝ) + 1)).mp
    simpa [div_eq_mul_inv] using hlong
  have htotalR : ((shortGaps n B).card : ℝ) + (longGaps.card : ℝ) = (size n : ℝ) := by
    exact_mod_cast htotal
  linarith

theorem coprimeIndex_card (n : ℕ) :
    (coprimeIndices n).card =
      (univ.filter (fun i : Fin (n.divisors.card - 1) =>
        Nat.Coprime (Nat.nth (· ∣ n) i) (Nat.nth (· ∣ n) ((i : ℕ) + 1)))).card := by
  symm
  refine card_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr i.isLt, (mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ h => Fin.ext h
  · intro i hi
    obtain ⟨hib, hip⟩ := mem_filter.mp hi
    simp only [mem_range] at hib
    exact ⟨⟨i, hib⟩, by simp [indexed] at hip ⊢; exact hip, rfl⟩

end DivisorPairs
