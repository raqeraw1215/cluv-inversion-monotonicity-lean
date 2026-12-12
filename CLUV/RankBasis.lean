import CLUV.Depth

/-!
Iterated left extension in normalized coordinates. The letter inserted
at the front can have any rank from zero to the previous length.
-/

namespace CLUV
open List

def bumpRank (r x : ℕ) : ℕ := if x < r then x else x + 1

theorem bumpRank_injective (r : ℕ) : Function.Injective (bumpRank r) := by
  intro x y h
  unfold bumpRank at h
  split_ifs at h <;> omega

/-- Rank zero is the minimum. Thus the permutation 213 is `[1,0,2]`. -/
def rankBasis : ℕ → List ℕ → Prop
  | 0 => fun w => w = [1,0,2]
  | i + 1 => fun w => ∃ t r, rankBasis i t ∧ r ≤ t.length ∧ w = r :: t.map (bumpRank r)

theorem insert_rank_perm {t : List ℕ} {r n : ℕ} (hp : t.Perm (range n)) (hr : r ≤ n) :
    (r :: t.map (bumpRank r)).Perm (range (n+1)) := by
  have hl := hp.length_eq.trans length_range
  have hd : (r :: t.map (bumpRank r)).Nodup := by
    refine nodup_cons.mpr ⟨?_, (nodup_range.perm hp.symm).map (bumpRank_injective r)⟩
    intro h
    obtain ⟨x, _, hx⟩ := mem_map.mp h
    unfold bumpRank at hx
    split at hx <;> omega
  apply Subperm.perm_of_length_le _ (by simp [hl])
  apply subperm_of_subset hd
  intro x hx
  apply mem_range.mpr
  rcases mem_cons.mp hx with rfl | h
  · omega
  obtain ⟨y, hy, rfl⟩ := mem_map.mp h
  have := mem_range.mp (hp.mem_iff.mp hy)
  unfold bumpRank
  split <;> omega

theorem rankBasis_perm {w : List ℕ} {i : ℕ} (hw : rankBasis i w) :
    w.Perm (range (i+3)) := by
  induction i generalizing w with
  | zero =>
    change w = [1,0,2] at hw
    rw [hw]
    exact Perm.swap 0 1 [2]
  | succ i ih =>
    obtain ⟨t, r, ht, hr, rfl⟩ := hw
    have hp := ih ht
    exact insert_rank_perm hp (by rwa [hp.length_eq, length_range] at hr)

/-- Standardization inserts the first letter at its rank among the others. -/
theorem standardize_cons {a : ℕ} {t : List ℕ} (ha : a ∉ t) :
    standardize (a :: t) = rankIn t a :: (standardize t).map (bumpRank (rankIn t a)) := by
  unfold standardize
  rw [map_cons, map_map]
  congr 1
  · simp [rankIn]
  apply map_congr_left
  intro x hx
  simp only [Function.comp_apply, bumpRank]
  have hne : a ≠ x := fun h => ha (h ▸ hx)
  rcases lt_or_gt_of_ne hne with hax | hxa
  · have h : rankIn t a ≤ rankIn t x := by
      have h' := rankIn_lt (mem_cons_self (a := a) (l := t)) hax
      simp only [rankIn, filter_cons, decide_eq_true_eq, if_pos hax, lt_self_iff_false,
        if_false, length_cons] at h'
      exact Nat.le_of_lt_succ h'
    rw [if_neg (not_lt_of_ge h)]
    simp [rankIn, hax]
  · rw [if_pos (rankIn_lt hx hxa)]
    simp [rankIn, not_lt_of_ge hxa.le]

/-- A selected subword represents an iterated extension exactly when
its standardization belongs to the explicit normalized basis. -/
theorem rankBasis_standardize_iff {w : List ℕ} (hw : w.Nodup) (i : ℕ) :
    rankBasis i (standardize w) ↔ basis i w := by
  induction i generalizing w with
  | zero =>
    rw [rankBasis, basis]
    constructor
    · intro h
      unfold standardize at h
      obtain ⟨x, l, rfl, hx, hl⟩ := map_eq_cons_iff.mp h
      obtain ⟨y, u, rfl, hy, hu⟩ := map_eq_cons_iff.mp hl
      obtain ⟨z, rfl, hz⟩ := map_eq_singleton_iff.mp hu
      refine ⟨x, y, z, rfl, ?_, ?_⟩
      · exact (rankIn_lt_iff (p := [x,y,z]) (x := y) (y := x)
          (by simp) (by simp)).mp (by rw [hy,hx]; decide)
      · exact (rankIn_lt_iff (p := [x,y,z]) (x := x) (y := z)
          (by simp) (by simp)).mp (by rw [hx,hz]; decide)
    · rintro ⟨x, y, z, rfl, hy, hx⟩
      simp [standardize, rankIn, hy, hx, hy.trans hx, not_lt_of_ge hy.le,
        not_lt_of_ge hx.le, not_lt_of_ge (hy.trans hx).le]
  | succ i ih =>
    cases w with
    | nil => simp [rankBasis, basis, leftExtend, standardize]
    | cons a t =>
      obtain ⟨ha, ht⟩ := nodup_cons.mp hw
      rw [standardize_cons ha, rankBasis, basis]
      constructor
      · rintro ⟨s, r, hs, _, he⟩
        obtain ⟨rfl, hmap⟩ := cons.inj he
        have hst := map_injective_iff.mpr (bumpRank_injective _) hmap
        exact ⟨a, t, rfl, ha, (ih ht).mp (hst.symm ▸ hs)⟩
      · intro h
        have hb : basis i t := by simpa [leftExtend, ha] using h
        refine ⟨standardize t, rankIn t a, (ih ht).mpr hb, ?_, rfl⟩
        rw [standardize, length_map]
        exact length_filter_le _ _

/-- The class stated entirely with classical normalized patterns. -/
theorem goodAt_iff_rankBasis {p : List ℕ} (hp : p.Nodup) (i : ℕ) :
    GoodAt i p ↔ Av1324 p ∧ Avoid (fun w => rankBasis i (standardize w)) p := by
  rw [goodAt_iff_basis hp]
  apply and_congr_right
  intro _
  exact ⟨fun h w hw hB => h w hw ((rankBasis_standardize_iff (hp.sublist hw) i).mp hB),
    fun h w hw hB => h w hw ((rankBasis_standardize_iff (hp.sublist hw) i).mpr hB)⟩

end CLUV
