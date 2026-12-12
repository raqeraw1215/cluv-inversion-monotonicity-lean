import CLUV.Joint
import Mathlib.Data.Nat.Choose.Basic

namespace CLUV
open List

/-- Pairs that are not inversions, also defined for lists with ties. -/
def deficit : List ℕ → ℕ
  | [] => 0
  | a :: p => (p.filter (fun x => decide (a ≤ x))).length + deficit p

private theorem split_filter (a : ℕ) (p : List ℕ) :
    (p.filter (· < a)).length + (p.filter (fun x => decide (a ≤ x))).length = p.length := by
  induction p with
  | nil => simp
  | cons x p ih =>
    by_cases hx : x < a
    · simp [hx, not_le.mpr hx]; omega
    · simp [hx, le_of_not_gt hx]; omega

theorem inv_add_deficit (p : List ℕ) : inv p + deficit p = p.length.choose 2 := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    rw [inv, deficit, length_cons, Nat.choose_succ_succ, Nat.choose_one_right]
    change inv t + deficit t = t.length.choose (Nat.succ 1) at ih
    have := split_filter a t
    omega

theorem deficit_sublist {p q : List ℕ} (h : p <+ q) : deficit p ≤ deficit q := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => rw [deficit]; omega
  | cons₂ a hs ih =>
    rw [deficit, deficit]
    exact Nat.add_le_add (hs.filter _).length_le ih

theorem av213_of_deficit {p : List ℕ} (h : deficit p ≤ 1) : Av213 p := by
  intro x y z hs hy hx
  have h' := (deficit_sublist hs).trans h
  simp [deficit, not_le.mpr hy, hx.le, (hy.trans hx).le] at h'

/-- At most one increasing pair in the source forces 213-avoidance
in the entire word. The target need only contain the depth-zero fiber. -/
theorem monotonicity_top (i n k : ℕ) (h : n.choose 2 ≤ k+1) :
    countAt i n k ≤ countAt i (n+1) k := by
  refine le_trans (b := countAt 0 n k) ?_ <|
    le_trans (monotonicity_le_one (i := 0) (by decide) n k) ?_
  · apply Finset.card_le_card
    intro p hp
    obtain ⟨hp, hg, hk⟩ := mem_fiberAt.mp hp
    have hlen := hp.length_eq.trans length_range
    have hv := inv_add_deficit p
    rw [hlen, hk] at hv
    exact mem_fiberAt.mpr ⟨hp, ⟨hg.1, by rw [drop_zero]; exact av213_of_deficit (by omega)⟩, hk⟩
  · apply Finset.card_le_card
    intro p hp
    obtain ⟨hp, ⟨ha, ht⟩, hk⟩ := mem_fiberAt.mp hp
    rw [drop_zero] at ht
    exact mem_fiberAt.mpr ⟨hp, ⟨ha, fun x y z hs => ht x y z (hs.trans (drop_sublist _ _))⟩, hk⟩

end CLUV
