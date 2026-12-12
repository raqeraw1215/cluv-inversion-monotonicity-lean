import Mathlib.Data.List.Perm.Basic

/-!
Classical occurrences are arbitrary subsequences. A list of distinct
natural numbers represents a pattern by its relative order.
-/

namespace CLUV
open List

def Av213 (t : List ℕ) : Prop :=
  ∀ x y z, [x, y, z] <+ t → y < x → x < z → False

def Av1324 (p : List ℕ) : Prop :=
  ∀ a b x y, [a, b, x, y] <+ p → a < x → x < b → b < y → False

def Good (p : List ℕ) : Prop :=
  Av1324 p ∧ Av213 (p.drop 2)

/-- Under tail avoidance, a witness for 1324 must select both initial entries.
The two nontrivial comparisons in its last three entries already suffice. -/
theorem forced_prefix {u v a b x y : ℕ} {t : List ℕ} (ht : Av213 t)
    (h : [u, v, x, y] <+ a :: b :: t) (hx : x < v) (hy : v < y) :
    u = a ∧ v = b ∧ [x, y] <+ t := by
  cases h with
  | cons _ h => exact (ht v x y h.tail hx hy).elim
  | cons₂ _ h =>
    cases h with
    | cons _ h => exact (ht v x y h hx hy).elim
    | cons₂ _ h => exact ⟨rfl, rfl, h⟩

theorem good_cons_iff {a b : ℕ} {t : List ℕ} :
    Good (a :: b :: t) ↔
      Av213 t ∧ (∀ x y, [x, y] <+ t → a < x → x < b → b < y → False) := by
  constructor
  · intro hp
    exact ⟨hp.2, fun x y h => hp.1 a b x y ((h.cons₂ b).cons₂ a)⟩
  · rintro ⟨ht, hpair⟩
    refine ⟨?_, ht⟩
    intro u v x y h hux hxv hvy
    obtain ⟨rfl, rfl, hxy⟩ := forced_prefix ht h hxv hvy
    exact hpair x y hxy hux hxv hvy

theorem good_of_desc {a b : ℕ} {t : List ℕ} (hab : b < a) (ht : Av213 t) :
    Good (a :: b :: t) := by
  refine good_cons_iff.mpr ⟨ht, ?_⟩
  intro x y _ hax hxb _
  exact Nat.lt_asymm hab (Nat.lt_trans hax hxb)


/-- Left extension on representatives. The new first letter is unrestricted
except for distinctness. Its rank among the selected letters is therefore
unrestricted as well. -/
def leftExtend (P : List ℕ → Prop) (w : List ℕ) : Prop :=
  ∃ a t, w = a :: t ∧ a ∉ t ∧ P t

/-- All representatives of the patterns in the iterated left-extension basis.
There is no requirement to use consecutive labels in a selected subword. -/
def basis : ℕ → List ℕ → Prop
  | 0 => fun w => ∃ x y z, w = [x, y, z] ∧ y < x ∧ x < z
  | i + 1 => leftExtend (basis i)

def Avoid (P : List ℕ → Prop) (p : List ℕ) : Prop :=
  ∀ w, w <+ p → P w → False

theorem avoid_leftExtend_cons_iff {P : List ℕ → Prop} {a : ℕ} {t : List ℕ}
    (ha : a ∉ t) : Avoid (leftExtend P) (a :: t) ↔ Avoid P t := by
  constructor
  · intro h w hw hP
    exact h (a :: w) (hw.cons₂ a) ⟨a, w, rfl, fun ha' => ha (hw.mem ha'), hP⟩
  · rintro h w hw ⟨b, s, rfl, _, hs⟩
    exact h s hw.tail hs

theorem avoid_basis_iff {p : List ℕ} (hp : p.Nodup) (i : ℕ) :
    Avoid (basis i) p ↔ Av213 (p.drop i) := by
  induction i generalizing p with
  | zero =>
    rw [drop_zero]
    constructor
    · intro h x y z hw hy hx
      exact h _ hw ⟨x, y, z, rfl, hy, hx⟩
    · rintro h w hw ⟨x, y, z, rfl, hy, hx⟩
      exact h x y z hw hy hx
  | succ i ih =>
    cases p with
    | nil => simp [Avoid, basis, leftExtend, Av213]
    | cons a t =>
      obtain ⟨ha, ht⟩ := nodup_cons.mp hp
      rw [basis, avoid_leftExtend_cons_iff ha, ih ht, drop_succ_cons]

/-- The exact class of Problem 8.2. -/
theorem good_iff_basis_two {p : List ℕ} (hp : p.Nodup) :
    Good p ↔ Av1324 p ∧ Avoid (basis 2) p := by
  rw [avoid_basis_iff hp]
  rfl

end CLUV

