import CLUV.Lift

/-!
Two branches where the decoder can recover the source without checking
either end of the new code.
-/

namespace CLUV
open Finset

/-- Insert a diagonal digit at position s. -/
private def insertFull (s : ℕ) (e : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < s then e i else if i = s then s else e (i-1)

private theorem wt_insertFull {m s : ℕ} (hs : s ≤ m) (e : ℕ → ℕ) :
    wt (m+1) (insertFull s e) = wt m e + s := by
  rw [wt_split (s := s) _ (by omega), wt_split e hs]
  have h₀ : wt s (insertFull s e) = wt s e :=
    wt_eq fun i hi => by simp [insertFull, hi]
  rw [h₀, show m+1-s = (m-s)+1 by omega]
  have h₁ : wt ((m-s)+1) (fun i => insertFull s e (s+i)) =
      wt (m-s) (fun i => e (s+i)) + s := by
    unfold wt
    rw [sum_range_succ']
    congr 1
    · apply sum_congr rfl
      intro i _
      change insertFull s e (s+(i+1)) = e (s+i)
      rw [show s+(i+1) = s+i+1 by omega]
      simp [insertFull, show ¬s+i+1 < s by omega, show s+i+1 ≠ s by omega]
    · simp [insertFull]
  rw [h₁]
  omega

theorem growA {m s : ℕ} {e : ℕ → ℕ} (v : Valid m 0 s e) : Growth m 0 s e := by
  obtain ⟨_, hs, hd, hc⟩ := v
  have hbound : ∀ j, s ≤ j → j < m → s ≤ e j := by
    intro j hj hm
    by_cases h : s = 0
    · omega
    have := hc 0 (Nat.zero_le _) (by omega) (by omega)
    have := hd.2 s j hj hm
    omega
  refine ⟨0, 0, insertFull s e, easy (by omega) (by omega) le_rfl ?_, ?_, ?_⟩
  · constructor
    · intro i hi
      unfold insertFull
      split
      · exact hd.1 i (by omega)
      split
      · omega
      · have := hd.1 (i-1) (by omega)
        omega
    · intro i j hij hj
      unfold insertFull
      split
      · have := hd.1 i (by omega)
        split
        · exact hd.2 i j hij (by omega)
        split
        · omega
        · have := hbound (j-1) (by omega) (by omega)
          omega
      · split
        · split
          · omega
          split
          · exact le_rfl
          · exact hbound (j-1) (by omega) (by omega)
        · split
          · omega
          split
          · omega
          · exact hd.2 _ _ (by omega) (by omega)
  · rw [wt_insertFull hs]
    omega
  · intro f hf
    have hlast : Nat.findGreatest (fun i => f i = i) m = s := by
      refine Nat.findGreatest_eq_iff.mpr ⟨hs, fun _ => ?_, ?_⟩
      · simp [hf s hs, insertFull]
      · intro j hj hm
        have := hd.1 (j-1) (by omega)
        rw [hf j hm]
        simp [insertFull, hj.ne', Nat.not_lt.mpr hj.le]
        omega
    simp only [recover, if_true, hlast, pack_eq, true_and]
    intro i hi
    split
    · rename_i hil
      simp [hf i hi.le, insertFull, hil]
    · rename_i hil
      simp [hf (i+1) hi, insertFull, show ¬i+1 < s by omega, show i+1 ≠ s by omega]

/-- Lower the digit at the marked ascent to its immediate predecessor. -/
private def flattenAt (s : ℕ) (e : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = s then e (s-1) else e i

private theorem wt_flattenAt {m s : ℕ} {e : ℕ → ℕ} (hs : s < m)
    (hj : e s = e (s-1)+1) : wt m e = wt m (flattenAt s e) + 1 := by
  have h : wt m e = wt m (fun i => flattenAt s e i + if i = s then 1 else 0) := by
    apply wt_eq
    intro i _
    by_cases hi : i = s <;> simp [hi, flattenAt, hj]
  rw [h]
  simp [wt, sum_add_distrib]
  rw [sum_eq_single_of_mem s (mem_range.mpr hs)]
  · simp
  · intro i _ hi
    simp [hi]

theorem growE {m r s : ℕ} {e : ℕ → ℕ} (v : Valid m r s e) (hr : 0 < r)
    (hl : r+1 < s) (hs : s < m) (hj : e s = e (s-1)+1) : Growth m r s e := by
  obtain ⟨_, _, hd, hc⟩ := v
  have hf : Digits m (flattenAt s e) := by
    constructor
    · intro i hi
      have := hd.1 i hi
      unfold flattenAt
      split
      · subst i
        omega
      · assumption
    · intro i j hij hm
      unfold flattenAt
      split
      · split
        · exact le_rfl
        · exact hd.2 _ _ (by omega) hm
      · split
        · exact hd.2 _ _ (by omega) (by omega)
        · exact hd.2 _ _ hij hm
  refine ⟨r+1, s, front (flattenAt s e), ⟨by omega, by omega, dig_front hf 0 (by omega), ?_⟩,
    ?_, ?_⟩
  · intro i hi hil _
    have := hc (i-1) (by omega) (by omega) hs
    simp only [front, flattenAt, if_neg (show i ≠ 0 by omega), if_neg (show s ≠ 0 by omega),
      if_neg (show i-1 ≠ s by omega), if_neg (show s-1 ≠ s by omega)]
    omega
  · rw [wt_front]
    have := wt_flattenAt hs hj
    omega
  · intro f he
    simp only [recover, Nat.succ_ne_zero, if_false, hl, if_true, Nat.add_sub_cancel, pack_eq,
      true_and]
    intro i hi
    rw [he (i+1) hi, front_succ]
    by_cases h : i = s <;> simp [flattenAt, h, hj]

end CLUV

