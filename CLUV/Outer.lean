import CLUV.Lift

/-!
Branches B, C, D and F output a pair with second rank at most first rank.
For positive first rank, the two possible extreme digits record which
inverse operation to perform.
-/

namespace CLUV
open Finset
variable {m r s : ℕ} {e : ℕ → ℕ}

/-- Branch B. The new tail begins with a minimum. -/
theorem growB (v : Valid m r s e) (hr : 0 < r) (hl : s ≤ r) : Growth m r s e := by
  obtain ⟨ha, hb, hd, _⟩ := v
  refine ⟨r, s, front e, easy (by omega) (by omega) hl (dig_front hd 0 (by decide)), ?_, ?_⟩
  · rw [wt_front]
  · intro f hf
    have nt : ¬(0 < m ∧ f m = m) := by
      rintro ⟨hm, he⟩
      have := hd.1 (m-1) (by omega)
      rw [hf m le_rfl, front, if_neg (by omega)] at he
      omega
    have ni : ¬(0 < m ∧ f 1 = 1) := by
      rintro ⟨hm, he⟩
      have := hd.1 0 hm
      rw [hf 1 hm, front_succ] at he
      omega
    rw [recover, if_neg hr.ne', if_neg (not_lt_of_ge hl), if_neg nt, if_neg ni, pack_eq]
    exact ⟨rfl, rfl, fun i hi => (hf (i+1) hi).trans (front_succ e i)⟩

/-- Branch C. The second input rank was the maximum possible. -/
theorem growC (v : Valid m r m e) (hr : 0 < r) (hl : r < m) : Growth m r m e := by
  refine ⟨r, 0, top m e, easy (by omega) (by omega) (by omega) (dig_top v.2.2.1), ?_, ?_⟩
  · rw [wt_top]
    omega
  · intro f hf
    have ht : 0 < m ∧ f m = m := ⟨by omega, by simp [hf m le_rfl, top]⟩
    rw [recover, if_neg hr.ne', if_neg (by omega), if_pos ht, if_pos rfl, pack_eq]
    exact ⟨rfl, rfl, fun i hi => by simp [hf i hi.le, top, hi.ne]⟩

private def raiseBefore (s : ℕ) (e : ℕ → ℕ) (i : ℕ) :=
  if i < s then e i + 1 else e i

private theorem wt_raise (e : ℕ → ℕ) (hs : s ≤ m) :
    wt m (raiseBefore s e) = wt m e + s := by
  have hl : wt s (raiseBefore s e) = wt s (inc e) := by
    apply wt_eq
    intro i hi
    simp [raiseBefore, inc, hi]
  rw [wt_split (raiseBefore s e) hs, wt_split e hs, hl, wt_inc]
  simp only [raiseBefore, Nat.not_lt.mpr (Nat.le_add_right s _), if_false]
  omega

private theorem dig_raise (hd : Digits m e) (hs : s < m) (hpos : 0 < s)
    (hj : e (s-1) < e s) : Digits (m+1) (front (raiseBefore s e)) := by
  constructor
  · rintro (_|i) hi
    · simp
    · rw [front_succ]
      have := hd.1 i (by omega)
      unfold raiseBefore
      split <;> omega
  · rintro (_|i) (_|j) hij hjm
    · exact le_rfl
    · simp
    · omega
    rw [front_succ, front_succ]
    have := hd.2 i j (by omega) (by omega)
    unfold raiseBefore
    split <;> split
    · omega
    · have := hd.2 i (s-1) (by omega) (by omega)
      have := hd.2 s j (by omega) (by omega)
      omega
    · omega
    · omega

/-- Branch D. Raising the first s digits consumes exactly the second rank. -/
theorem growD (v : Valid m r s e) (hr : 0 < r) (hl : s = r+1) (hs : s < m) :
    Growth m r s e := by
  obtain ⟨_, _, hd, hc⟩ := v
  have hj := hc (s-1) (by omega) (by omega) hs
  refine ⟨r, 0, front (raiseBefore s e),
    easy (by omega) (by omega) (by omega) (dig_raise hd hs (by omega) (by omega)), ?_, ?_⟩
  · rw [wt_front, wt_raise e hs.le]
    omega
  · intro f hf
    have nt : ¬(0 < m ∧ f m = m) := by
      rintro ⟨hm, he⟩
      have := hd.1 (m-1) (by omega)
      rw [hf m le_rfl, front, if_neg (by omega), raiseBefore, if_neg (by omega)] at he
      omega
    have hi : 0 < m ∧ f 1 = 1 := by
      have := hd.1 0 (by omega)
      refine ⟨by omega, ?_⟩
      rw [hf 1 (by omega), front_succ, raiseBefore, if_pos (by omega)]
      omega
    rw [recover, if_neg hr.ne', if_neg (by omega), if_neg nt, if_pos hi, if_pos rfl, pack_eq]
    refine ⟨rfl, hl.symm, ?_⟩
    intro i him
    simp only [hf (i+1) him, front_succ, raiseBefore]
    split <;> split <;> omega

private def lowerFrom (s : ℕ) (e : ℕ → ℕ) (i : ℕ) :=
  if i < s then e i else e i - 2

private theorem dig_lower (hd : Digits m e) (hs : s < m)
    (hj : e (s-1)+2 ≤ e s) : Digits m (lowerFrom s e) := by
  constructor
  · intro i hi
    have := hd.1 i hi
    unfold lowerFrom
    split <;> omega
  · intro i j hij hjm
    have := hd.2 i j hij hjm
    unfold lowerFrom
    split <;> split
    · omega
    · have := hd.2 i (s-1) (by omega) (by omega)
      have := hd.2 s j (by omega) hjm
      omega
    · omega
    · omega

private theorem wt_lower (hd : Digits m e) (hs : s < m) (hj : e (s-1)+2 ≤ e s) :
    wt m e = wt m (lowerFrom s e) + (m-s) + (m-s) := by
  have hl : wt s e = wt s (lowerFrom s e) := by
    apply wt_eq
    intro i hi
    simp [lowerFrom, hi]
  have ht : wt (m-s) (fun i => e (s+i)) =
      wt (m-s) (inc (inc (fun i => lowerFrom s e (s+i)))) := by
    apply wt_eq
    intro i hi
    have := hd.2 s (s+i) (by omega) (by omega)
    simp only [inc, lowerFrom, if_neg (by omega : ¬ s+i < s)]
    omega
  rw [wt_split e hs.le, wt_split (lowerFrom s e) hs.le, hl, ht, wt_inc, wt_inc]
  omega

/-- Branch F. Sort the two positive ranks. Record the comparison in the tail. -/
theorem growF (v : Valid m r s e) (hr : 0 < r) (hl : r+1 < s) (hs : s < m)
    (hj : e (s-1)+2 ≤ e s) : Growth m r s e := by
  have hd := v.2.2.1
  have hz := dig_lower hd hs hj
  have hw := wt_lower hd hs hj
  have he : ∀ i, s ≤ i → i < m → 2 ≤ e i := by
    intro i hi him
    have := hd.2 _ _ hi him
    omega
  by_cases ho : r ≤ m-s
  · refine ⟨m-s, r, top m (lowerFrom s e),
      easy (by omega) (by omega) ho (dig_top hz), ?_, ?_⟩
    · rw [wt_top]
      omega
    · intro f hf
      have ht : 0 < m ∧ f m = m := ⟨by omega, by simp [hf m le_rfl, top]⟩
      rw [recover, if_neg (by omega), if_neg (by omega), if_pos ht, if_neg hr.ne', pack_eq]
      refine ⟨rfl, by omega, ?_⟩
      intro i hi
      rw [show m - (m-s) = s by omega, hf i hi.le, top, if_neg hi.ne]
      by_cases h : i < s
      · simp [lowerFrom, h]
      · have := he i (by omega) hi
        simp [lowerFrom, h]
        omega
  · refine ⟨r, m-s, front (inc (lowerFrom s e)),
      easy (by omega) (by omega) (by omega) (dig_front hz 1 le_rfl), ?_, ?_⟩
    · rw [wt_front, wt_inc]
      omega
    · intro f hf
      have nt : ¬(0 < m ∧ f m = m) := by
        rintro ⟨hm, hm'⟩
        have := he (m-1) (by omega) (by omega)
        have := hd.1 (m-1) (by omega)
        rw [hf m le_rfl, front, if_neg (by omega), inc, lowerFrom, if_neg (by omega)] at hm'
        omega
      have hi : 0 < m ∧ f 1 = 1 := by
        have := hz.1 0 (by omega)
        refine ⟨by omega, ?_⟩
        rw [hf 1 (by omega), front_succ, inc]
        omega
      rw [recover, if_neg hr.ne', if_neg (by omega), if_neg nt, if_pos hi, if_neg (by omega),
        pack_eq]
      refine ⟨rfl, by omega, ?_⟩
      intro i him
      rw [show m - (m-s) = s by omega, hf (i+1) him, front_succ, inc]
      by_cases h : i < s
      · simp [lowerFrom, h]
      · have := he i (by omega) him
        simp [lowerFrom, h]
        omega

end CLUV
