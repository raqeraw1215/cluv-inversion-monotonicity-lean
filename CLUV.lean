import CLUV.Ceiling

namespace CLUV

/-- The unresolved statement after the three complete depth results
and the saturation of the tail condition at depth n-1. -/
theorem remaining_iff : GeneralMonotonicity ↔
    ∀ i n k : ℕ, 3 ≤ i → i < n → countAt i n k ≤ countAt i (n+1) k := by
  refine ⟨fun h i n k _ _ => h i n k, ?_⟩
  intro h i n k
  by_cases hs : i ≤ 2
  · exact monotonicity_le_two hs n k
  by_cases hi : i < n
  · exact h i n k (by omega) hi
  have hu : countAt (n-1) n k ≤ countAt (n-1) (n+1) k := by
    by_cases hn : n-1 ≤ 2
    · exact monotonicity_le_two hn n k
    exact h (n-1) n k (by omega) (by omega)
  rw [countAt_eq_count1324 (i := n-1) (n := n) (by omega),
    countAt_eq_count1324 (i := n-1) (n := n+1) (by omega)] at hu
  rw [countAt_eq_count1324 (i := i) (n := n) (by omega),
    countAt_eq_count1324 (i := i) (n := n+1) (by omega)]
  exact hu

theorem remainingInterior_iff : GeneralMonotonicity ↔
    ∀ i n k : ℕ, 3 ≤ i → i < n → k+2 ≤ n.choose 2 →
      countAt i n k ≤ countAt i (n+1) k := by
  refine ⟨fun h i n k _ _ _ => h i n k, ?_⟩
  intro h
  apply remaining_iff.mpr
  intro i n k hi hn
  by_cases hk : k+2 ≤ n.choose 2
  · exact h i n k hi hn hk
  exact monotonicity_top i n k (by omega)

end CLUV
