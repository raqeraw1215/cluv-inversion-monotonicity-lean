import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Range
import Mathlib.Data.List.Nodup

namespace CLUV
open List

/-- Count the pairs in decreasing order by their first position. -/
def inv : List ℕ → ℕ
  | [] => 0
  | a :: t => (t.filter (· < a)).length + inv t

theorem count_lt_perm {x n : ℕ} {p : List ℕ} (hp : p.Perm (range n)) (hx : x ∈ p) :
    (p.filter (· < x)).length = x := by
  have hxn := mem_range.mp (hp.mem_iff.mp hx)
  have hf : (p.filter (· < x)).Perm (range x) := by
    apply (perm_ext_iff_of_nodup ((nodup_range.perm hp.symm).filter _) nodup_range).mpr
    intro y
    simp only [mem_filter, hp.mem_iff, mem_range, decide_eq_true_eq]
    omega
  exact hf.length_eq.trans length_range

theorem inv_cons_perm {a : ℕ} {t : List ℕ} {n : ℕ} (hp : (a :: t).Perm (range n)) :
    inv (a :: t) = a + inv t := by
  have h := count_lt_perm hp (mem_cons_self (a := a))
  simp only [filter_cons, decide_eq_true_eq, lt_self_iff_false, if_false] at h
  rw [inv, h]

theorem inv_two {a b : ℕ} {t : List ℕ} {n : ℕ} (hp : (a :: b :: t).Perm (range n)) :
    inv (a :: b :: t) + (if a < b then 1 else 0) = a + b + inv t := by
  have h := count_lt_perm hp (mem_cons_of_mem a (mem_cons_self (a := b)))
  rw [inv_cons_perm hp, inv]
  by_cases hab : a < b <;> simp [hab] at h ⊢ <;> omega

theorem inv_map_of_lt_iff {f : ℕ → ℕ} {p : List ℕ}
    (h : ∀ x ∈ p, ∀ y ∈ p, f x < f y ↔ x < y) : inv (p.map f) = inv p := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    rw [map_cons, inv, inv, filter_map, length_map, ih (fun x hx y hy =>
      h x (mem_cons_of_mem a hx) y (mem_cons_of_mem a hy))]
    congr 2
    apply filter_congr
    intro x hx
    simp [h x (mem_cons_of_mem a hx) a mem_cons_self]

/-- Zero-based rank among the letters of a word. -/
def rankIn (p : List ℕ) (x : ℕ) := (p.filter (· < x)).length

def standardize (p : List ℕ) := p.map (rankIn p)

theorem rankIn_lt {p : List ℕ} {x y : ℕ} (hx : x ∈ p) (hxy : x < y) :
    rankIn p x < rankIn p y := by
  unfold rankIn
  have h : (p.filter (· < y)).filter (· < x) = p.filter (· < x) := by
    rw [filter_filter]
    apply filter_congr
    intro z _
    rw [Bool.eq_iff_iff, Bool.and_eq_true]
    simp only [decide_eq_true_eq]
    omega
  rw [← h]
  exact length_filter_lt_length_iff_exists.mpr
    ⟨x, mem_filter.mpr ⟨hx, decide_eq_true hxy⟩, by simp⟩

theorem rankIn_lt_iff {p : List ℕ} {x y : ℕ} (hx : x ∈ p) (hy : y ∈ p) :
    rankIn p x < rankIn p y ↔ x < y := by
  refine ⟨fun h => ?_, rankIn_lt hx⟩
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hxy
  · exact absurd h (lt_irrefl _)
  · exact absurd h (not_lt_of_ge (rankIn_lt hy hyx).le)

theorem standardize_perm {p : List ℕ} (hp : p.Nodup) :
    (standardize p).Perm (range p.length) := by
  have hd : (standardize p).Nodup := by
    apply hp.map_on
    intro x hx y hy h
    have := rankIn_lt_iff hx hy
    have := rankIn_lt_iff hy hx
    omega
  apply Subperm.perm_of_length_le _ (by simp [standardize])
  apply subperm_of_subset hd
  intro r hr
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hr
  exact mem_range.mpr (length_filter_lt_length_iff_exists.mpr ⟨x, hx, by simp⟩)

theorem inv_standardize (p : List ℕ) : inv (standardize p) = inv p :=
  inv_map_of_lt_iff (fun _ hx _ hy => rankIn_lt_iff hx hy)

theorem inv_two_standardized {a b : ℕ} {t : List ℕ} {n : ℕ}
    (hp : (a :: b :: t).Perm (range n)) :
    inv (a :: b :: t) + (if a < b then 1 else 0) = a + b + inv (standardize t) := by
  rw [inv_standardize, inv_two hp]

private theorem count_get_lt (p : List ℕ) (x : ℕ) :
    ((finRange p.length).filter (fun i => p.get i < x)).length =
    (p.filter (· < x)).length := by
  have h : (finRange p.length).map p.get = p := by
    apply List.ext_getElem <;> simp
  have h' := congrArg (fun t : List ℕ => (t.filter (· < x)).length) h
  simpa only [filter_map, length_map, Function.comp_def] using h'

/-- Sum, over the first index, the number of larger indices with smaller entry. -/
theorem inv_eq_index_count (p : List ℕ) :
    inv p =
      ((finRange p.length).map fun i =>
        ((finRange p.length).filter fun j => i < j ∧ p.get j < p.get i).length).sum := by
  induction p with
  | nil => simp [inv]
  | cons a t ih =>
    rw [inv, ih, (show finRange (a :: t).length = _ from finRange_succ (n := t.length)),
      map_cons, sum_cons]
    congr 1
    · simp [filter_map, Function.comp_def]
      exact (count_get_lt t a).symm
    · rw [map_map]
      congr 1
      apply map_congr_left
      intro i _
      simp [filter_map, Function.comp_def]

end CLUV
