import CLUV.Core

/-!
Two prefix ranks. Inserting a head of rank r raises every old
letter at least r by one and leaves the other letters fixed.
-/

namespace CLUV
open List

private def liftRank (r x : ℕ) : ℕ := if x < r then x else x + 1

private theorem liftRank_lt (r x y : ℕ) :
    liftRank r x < liftRank r y ↔ x < y := by
  unfold liftRank
  split_ifs <;> omega

private theorem liftRank_inj (r : ℕ) : Function.Injective (liftRank r) := by
  intro x y h
  have := liftRank_lt r x y
  have := liftRank_lt r y x
  omega

private def withHead (r : ℕ) (p : List ℕ) : List ℕ := r :: p.map (liftRank r)

private theorem withHead_perm {n r : ℕ} {t : List ℕ} (hr : r ≤ n) (ht : t.Perm (range n)) :
    (withHead r t).Perm (range (n+1)) := by
  have hd : (withHead r t).Nodup := by
    refine nodup_cons.mpr ⟨?_, (nodup_range.perm ht.symm).map (liftRank_inj r)⟩
    intro h
    obtain ⟨x, _, hx⟩ := mem_map.mp h
    unfold liftRank at hx
    split at hx <;> omega
  apply Subperm.perm_of_length_le _ (by simp [withHead, ht.length_eq])
  apply subperm_of_subset hd
  intro x hx
  apply mem_range.mpr
  rcases mem_cons.mp hx with rfl | hx
  · omega
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
  have := mem_range.mp (ht.mem_iff.mp hy)
  unfold liftRank
  split <;> omega

private theorem split_head {p : List ℕ} {n : ℕ} (hp : p.Perm (range (n+1))) :
    ∃ r t, r ≤ n ∧ t.Perm (range n) ∧ p = withHead r t := by
  have hl := hp.length_eq.trans length_range
  cases p with
  | nil => simp at hl
  | cons r t =>
    have hn := nodup_cons.mp (nodup_range.perm hp.symm)
    have hr := mem_range.mp (hp.mem_iff.mp mem_cons_self)
    have ht : t.length = n := Nat.succ.inj hl
    refine ⟨r, standardize t, by omega, ht ▸ standardize_perm hn.2, ?_⟩
    unfold withHead standardize
    rw [map_map]
    apply congrArg (cons r)
    conv => lhs; rw [← map_id t]
    apply map_congr_left
    intro x hx
    have hne : r ≠ x := fun h => hn.1 (h ▸ hx)
    have h := count_lt_perm hp (mem_cons_of_mem r hx)
    simp only [filter_cons, decide_eq_true_eq] at h
    change x = liftRank r (rankIn t x)
    unfold rankIn liftRank
    split at h
    · rw [length_cons] at h
      split <;> omega
    · split <;> omega

private theorem withHead_eq {t u : List ℕ} {r a : ℕ} :
    withHead r t = withHead a u ↔ r = a ∧ t = u := by
  unfold withHead
  rw [cons.injEq]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, map_injective_iff.mpr (liftRank_inj _) h⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-- The first letter has rank r. The second has rank s after deletion
of the first. The remaining letters have relative order t. -/
def Prefix (p : List ℕ) (r s : ℕ) (t : List ℕ) : Prop :=
  p = withHead r (withHead s t)

theorem split_exists {p : List ℕ} {m : ℕ} (hp : p.Perm (range (m+2))) :
    ∃ r s t, r ≤ m+1 ∧ s ≤ m ∧ t.Perm (range m) ∧ Prefix p r s t := by
  obtain ⟨r, u, hr, hu, rfl⟩ := split_head hp
  obtain ⟨s, t, hs, ht, rfl⟩ := split_head hu
  exact ⟨r, s, t, hr, hs, ht, rfl⟩

theorem join_exists {r s m : ℕ} {t : List ℕ} (hr : r ≤ m+1) (hs : s ≤ m)
    (ht : t.Perm (range m)) : ∃ p, p.Perm (range (m+2)) ∧ Prefix p r s t :=
  ⟨_, withHead_perm hr (withHead_perm hs ht), rfl⟩

theorem prefix_unique {p q t u : List ℕ} {r s a b : ℕ}
    (hp : Prefix p r s t) (hq : Prefix q a b u) :
    p = q ↔ r = a ∧ s = b ∧ t = u := by
  unfold Prefix at hp hq
  rw [hp, hq, withHead_eq, withHead_eq]

private theorem av213_map_iff {t : List ℕ} {f : ℕ → ℕ}
    (hf : ∀ x y, f x < f y ↔ x < y) : Av213 (t.map f) ↔ Av213 t := by
  constructor
  · intro h x y z hw hy hx
    exact h _ _ _ (hw.map f) ((hf y x).mpr hy) ((hf x z).mpr hx)
  · intro h x y z hw hy hx
    obtain ⟨w, hw', he⟩ := sublist_map_iff.mp hw
    obtain ⟨a, l, rfl, rfl, hl⟩ := map_eq_cons_iff.mp he.symm
    obtain ⟨b, u, rfl, rfl, hu⟩ := map_eq_cons_iff.mp hl
    obtain ⟨c, rfl, rfl⟩ := map_eq_singleton_iff.mp hu
    exact h a b c hw' ((hf b a).mp hy) ((hf a c).mp hx)

private theorem gap_lift (r s x y : ℕ) :
    (r < liftRank r (liftRank s x) ∧ liftRank r (liftRank s x) < liftRank r s ∧
      liftRank r s < liftRank r (liftRank s y)) ↔ (r ≤ x ∧ x < s ∧ s ≤ y) := by
  rw [liftRank_lt, liftRank_lt]
  unfold liftRank
  split_ifs <;> omega

theorem prefix_good {p t : List ℕ} {r s : ℕ} (hp : Prefix p r s t) :
    Good p ↔ Av213 t ∧ Gap r s t := by
  unfold Prefix withHead at hp
  rw [hp, map_cons, good_cons_iff, av213_map_iff (liftRank_lt r),
    av213_map_iff (liftRank_lt s), map_map]
  apply and_congr_right
  intro _
  constructor
  · intro h x y hw hr hx hy
    obtain ⟨ha, hb, hc⟩ := (gap_lift r s x y).mpr ⟨hr, hx, hy⟩
    exact h _ _ (hw.map (liftRank r ∘ liftRank s)) ha hb hc
  · intro h x y hw ha hb hc
    obtain ⟨w, hw', he⟩ := sublist_map_iff.mp hw
    obtain ⟨u, l, rfl, rfl, hl⟩ := map_eq_cons_iff.mp he.symm
    obtain ⟨v, rfl, rfl⟩ := map_eq_singleton_iff.mp hl
    obtain ⟨hr, hx, hy⟩ := (gap_lift r s u v).mp ⟨ha, hb, hc⟩
    exact h u v hw' hr hx hy

theorem prefix_inv {p t : List ℕ} {r s m : ℕ} (hp : p.Perm (range (m+2)))
    (h : Prefix p r s t) : inv p = r+s+inv t := by
  unfold Prefix withHead at h
  rw [h, map_cons] at hp ⊢
  have he := inv_two hp
  rw [inv_map_of_lt_iff (fun x _ y _ => liftRank_lt r x y),
      inv_map_of_lt_iff (fun x _ y _ => liftRank_lt s x y)] at he
  have hb : r + liftRank r s = r + s + (if r < liftRank r s then 1 else 0) := by
    unfold liftRank
    split_ifs <;> omega
  omega

end CLUV

