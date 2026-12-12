import CLUV.Fibers

/-!
The depth parameter in Conjecture 4.4 counts the positions discarded
before imposing 213-avoidance. All permutation entries are zero-based.
The sublist relation selects arbitrary positions in strictly increasing
order. No adjacency of those positions is required.
-/

namespace CLUV
open List

/-- The two restrictions defining the class at depth `i`. -/
def GoodAt (i : ℕ) (p : List ℕ) : Prop := Av1324 p ∧ Av213 (p.drop i)

/-- The last part of an occurrence can be preceded by `i` selected entries
exactly when it occurs after discarding the first `i` positions. -/
theorem selected_prefix_iff {α : Type*} (i : ℕ) (a : α) (q p : List α) :
    (∃ u : List α, u.length = i ∧ u ++ (a :: q) <+ p) ↔ a :: q <+ p.drop i := by
  induction i generalizing p with
  | zero => simp
  | succ i ih =>
    cases p with
    | nil => simp
    | cons b t =>
      rw [drop_succ_cons, ← ih]
      constructor
      · rintro ⟨u, hu, hs⟩
        cases u with
        | nil => simp at hu
        | cons c u => exact ⟨u, Nat.succ.inj hu, hs.tail⟩
      · rintro ⟨u, hu, hs⟩
        exact ⟨b :: u, by simp [hu], hs.cons₂ b⟩

theorem goodAt_iff_selected (i : ℕ) (p : List ℕ) :
    GoodAt i p ↔ Av1324 p ∧
      (∀ (u : List ℕ) (x y z : ℕ), u.length = i →
        u ++ [x, y, z] <+ p → y < x → x < z → False) := by
  unfold GoodAt
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h u x y z hu hs
    exact h x y z ((selected_prefix_iff i x [y,z] p).mp ⟨u, hu, hs⟩)
  · intro h x y z hs
    obtain ⟨u, hu, he⟩ := (selected_prefix_iff i x [y,z] p).mpr hs
    exact h u x y z hu he

theorem goodAt_iff_basis {p : List ℕ} (hp : p.Nodup) (i : ℕ) :
    GoodAt i p ↔ Av1324 p ∧ Avoid (basis i) p := by
  rw [avoid_basis_iff hp]
  rfl

/-- The finite fiber of permutations with a specified inversion count. -/
noncomputable def fiberAt (i n k : ℕ) : Finset (List ℕ) := by
  classical
  exact (range n).permutations.toFinset.filter (fun p => GoodAt i p ∧ inv p = k)

theorem mem_fiberAt {i n k : ℕ} {p : List ℕ} :
    p ∈ fiberAt i n k ↔ p.Perm (range n) ∧ GoodAt i p ∧ inv p = k := by
  simp only [fiberAt, Finset.mem_filter, mem_toFinset, mem_permutations]

noncomputable def countAt (i n k : ℕ) := (fiberAt i n k).card

/-- An independent count using iterated left extensions. -/
noncomputable def basisCountAt (i n k : ℕ) : ℕ := by
  classical
  exact ((range n).permutations.toFinset.filter fun p =>
    Av1324 p ∧ Avoid (basis i) p ∧ inv p = k).card

theorem basisCountAt_eq (i n k : ℕ) : basisCountAt i n k = countAt i n k := by
  classical
  unfold basisCountAt countAt fiberAt
  congr 1
  apply Finset.filter_congr
  intro p hp
  have h : p.Perm (range n) := mem_permutations.mp (mem_toFinset.mp hp)
  rw [goodAt_iff_basis (nodup_range.perm h.symm), and_assoc]

/-- The unrestricted fiber omits the tail condition. -/
noncomputable def fiber1324 (n k : ℕ) : Finset (List ℕ) := by
  classical
  exact (range n).permutations.toFinset.filter (fun p => Av1324 p ∧ inv p = k)

theorem mem_fiber1324 {n k : ℕ} {p : List ℕ} :
    p ∈ fiber1324 n k ↔ p.Perm (range n) ∧ Av1324 p ∧ inv p = k := by
  simp only [fiber1324, Finset.mem_filter, mem_toFinset, mem_permutations]

noncomputable def count1324 (n k : ℕ) := (fiber1324 n k).card

theorem goodAt_iff_short_tail {i : ℕ} {p : List ℕ} (h : p.length ≤ i + 2) :
    GoodAt i p ↔ Av1324 p := by
  refine ⟨And.left, fun hp => ⟨hp, ?_⟩⟩
  intro x y z hs
  have := hs.length_le
  simp only [length_cons, length_nil, length_drop] at this
  omega

theorem fiberAt_eq_fiber1324 {n i : ℕ} (hn : n ≤ i + 2) (k : ℕ) :
    fiberAt i n k = fiber1324 n k := by
  ext p
  rw [mem_fiberAt, mem_fiber1324]
  refine and_congr_right fun hp => ?_
  rw [goodAt_iff_short_tail (i := i) (p := p) (by rwa [hp.length_eq, length_range])]

theorem countAt_eq_count1324 {n i : ℕ} (hn : n ≤ i + 2) (k : ℕ) :
    countAt i n k = count1324 n k :=
  congrArg Finset.card (fiberAt_eq_fiber1324 hn k)

/-- CLUV Conjecture 4.4 in the tail formulation. -/
def GeneralMonotonicity : Prop := ∀ i n k : ℕ, countAt i n k ≤ countAt i (n+1) k

/-- The unrestricted conjecture for 1324-avoidance. -/
def UnrestrictedMonotonicity : Prop := ∀ n k : ℕ, count1324 n k ≤ count1324 (n+1) k

theorem general_iff_basis : GeneralMonotonicity ↔
    ∀ i n k : ℕ, basisCountAt i n k ≤ basisCountAt i (n+1) k := by
  simp only [GeneralMonotonicity, basisCountAt_eq]

/-- At the step from `n` to `n+1`, depth `n-1` already makes both
tail tests vacuous. Truncated subtraction also handles `n = 0`. -/
theorem unrestricted_iff_diagonal : UnrestrictedMonotonicity ↔
    ∀ n k : ℕ, countAt (n-1) n k ≤ countAt (n-1) (n+1) k := by
  unfold UnrestrictedMonotonicity
  apply forall_congr'
  intro n
  apply forall_congr'
  intro k
  rw [countAt_eq_count1324 (n := n) (i := n-1) (by omega),
      countAt_eq_count1324 (n := n+1) (i := n-1) (by omega)]

/-- A conditional implication. The all-depth conjecture is the premise. -/
theorem general_implies_unrestricted (h : GeneralMonotonicity) : UnrestrictedMonotonicity :=
  unrestricted_iff_diagonal.mpr fun n k => h (n-1) n k

end CLUV
