import CLUV.SmallDepth
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
A joint state keeps both a position threshold and a value threshold.
The first-letter recurrence is proved by an equivalence of fibers.
-/

namespace CLUV
open List

/-- A 213 in the value subword has its smallest letter at least j. -/
def High213 (j : ℕ) (p : List ℕ) : Prop :=
  ∀ x y z, [x, y, z] <+ p → j ≤ y → y < x → x < z → False

def Joint (i j : ℕ) (p : List ℕ) : Prop := GoodAt i p ∧ High213 j p

private theorem head_lt_bump (a x : ℕ) : a < bumpRank a x ↔ a ≤ x := by
  unfold bumpRank
  split <;> omega

theorem head_av1324 (a : ℕ) (p : List ℕ) :
    Av1324 (a :: p.map (bumpRank a)) ↔ Av1324 p ∧ High213 a p := by
  constructor
  · intro h
    constructor
    · intro x y z w hs h₁ h₂ h₃
      exact h _ _ _ _ ((hs.map (bumpRank a)).cons a)
        ((bumpRank_lt_iff _ _ _).mpr h₁) ((bumpRank_lt_iff _ _ _).mpr h₂)
        ((bumpRank_lt_iff _ _ _).mpr h₃)
    · intro x y z hs ha h₁ h₂
      exact h _ _ _ _ ((hs.map (bumpRank a)).cons₂ a) ((head_lt_bump _ _).mpr ha)
        ((bumpRank_lt_iff _ _ _).mpr h₁) ((bumpRank_lt_iff _ _ _).mpr h₂)
  · rintro ⟨hp, hh⟩ x y z w hs h₁ h₂ h₃
    cases hs with
    | cons _ hs =>
      obtain ⟨l, hl, he⟩ := sublist_map_iff.mp hs
      obtain ⟨u, r, rfl, rfl, hu⟩ := map_eq_cons_iff.mp he.symm
      obtain ⟨v, t, rfl, rfl, hv⟩ := map_eq_cons_iff.mp hu
      obtain ⟨b, s, rfl, rfl, hb⟩ := map_eq_cons_iff.mp hv
      obtain ⟨c, rfl, rfl⟩ := map_eq_singleton_iff.mp hb
      exact hp u v b c hl ((bumpRank_lt_iff _ _ _).mp h₁)
        ((bumpRank_lt_iff _ _ _).mp h₂) ((bumpRank_lt_iff _ _ _).mp h₃)
    | cons₂ _ hs =>
      obtain ⟨l, hl, he⟩ := sublist_map_iff.mp hs
      obtain ⟨v, t, rfl, rfl, hv⟩ := map_eq_cons_iff.mp he.symm
      obtain ⟨b, s, rfl, rfl, hb⟩ := map_eq_cons_iff.mp hv
      obtain ⟨c, rfl, rfl⟩ := map_eq_singleton_iff.mp hb
      exact hh v b c hl ((head_lt_bump _ _).mp h₁)
        ((bumpRank_lt_iff _ _ _).mp h₂) ((bumpRank_lt_iff _ _ _).mp h₃)

theorem head_goodAt_iff (i a : ℕ) (p : List ℕ) :
    GoodAt (i+1) (a :: p.map (bumpRank a)) ↔ Joint i a p := by
  unfold Joint GoodAt
  rw [head_av1324, drop_succ_cons, ← map_drop, av213_bump]
  exact and_right_comm

theorem head_joint_iff {a j : ℕ} (ha : a ≤ j) (i : ℕ) (p : List ℕ) :
    Joint (i+1) j (a :: p.map (bumpRank a)) ↔ Joint i a p := by
  refine ⟨fun h => (head_goodAt_iff _ _ _).mp h.1, fun h => ⟨(head_goodAt_iff _ _ _).mpr h, ?_⟩⟩
  intro x y z hs hy h₁ h₂
  cases hs with
  | cons _ hs =>
    obtain ⟨l, hl, he⟩ := sublist_map_iff.mp hs
    obtain ⟨v, t, rfl, rfl, hv⟩ := map_eq_cons_iff.mp he.symm
    obtain ⟨b, s, rfl, rfl, hb⟩ := map_eq_cons_iff.mp hv
    obtain ⟨c, rfl, rfl⟩ := map_eq_singleton_iff.mp hb
    have : a ≤ b := by unfold bumpRank at hy; split at hy <;> omega
    exact h.2 v b c hl this ((bumpRank_lt_iff _ _ _).mp h₁)
      ((bumpRank_lt_iff _ _ _).mp h₂)
  | cons₂ _ hs => omega

noncomputable def jointFiber (i a n k : ℕ) : Finset (List ℕ) := by
  classical
  exact ((range n).permutations.toFinset.filter fun p => Joint i a p ∧ inv p = k)

theorem mem_jointFiber {i a n k : ℕ} {p : List ℕ} :
    p ∈ jointFiber i a n k ↔ p.Perm (range n) ∧ Joint i a p ∧ inv p = k := by
  simp only [jointFiber, Finset.mem_filter, mem_toFinset, mem_permutations]

/-- The first-rank sum is truncated at k to avoid truncated subtraction
introducing spurious terms of degree zero. -/
theorem first_rank_sum (i n k : ℕ) :
    countAt (i+1) (n+1) k =
      ∑ a ∈ Finset.range (min n k + 1), (jointFiber i a n (k-a)).card := by
  classical
  unfold countAt
  symm
  rw [← Finset.card_sigma (σ := fun _ : ℕ => List ℕ)]
  refine Finset.card_bij (fun u _ => u.1 :: u.2.map (bumpRank u.1)) ?_ ?_ ?_
  · rintro ⟨a, p⟩ hu
    simp only [Finset.mem_sigma, Finset.mem_range, mem_jointFiber] at hu
    obtain ⟨ha, hp, hg, hk⟩ := hu
    have he := insert_rank_perm hp (r := a) (by omega)
    refine mem_fiberAt.mpr ⟨he, (head_goodAt_iff _ _ _).mpr hg, ?_⟩
    rw [inv_cons_perm he, inv_map_of_lt_iff (fun x _ y _ => bumpRank_lt_iff a x y)]
    omega
  · rintro ⟨a,p⟩ _ ⟨b,t⟩ _ he
    change a :: p.map (bumpRank a) = b :: t.map (bumpRank b) at he
    obtain ⟨rfl, he⟩ := cons.inj he
    have ht := map_injective_iff.mpr (bumpRank_injective a) he
    rw [ht]
  · intro p hp
    obtain ⟨hp, hg, hk⟩ := mem_fiberAt.mp hp
    cases p with
    | nil => have := hp.length_eq; simp at this
    | cons a t =>
      obtain ⟨ha, ht, he⟩ := remove_rank hp
      refine ⟨⟨a, standardize t⟩, ?_, congrArg (cons a) he.symm⟩
      rw [inv_cons_perm hp] at hk
      refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (show a < min n k + 1 by omega), ?_⟩
      refine mem_jointFiber.mpr ⟨ht, (head_goodAt_iff _ _ _).mp ?_, ?_⟩
      · exact he ▸ hg
      · change inv (standardize t) = k - a
        rw [inv_standardize]
        omega

end CLUV
