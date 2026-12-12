import CLUV.RankBasis
import CLUV.B2

/-!
At depths zero and one, the 213 restriction already implies 1324-avoidance.
The usual left-extension argument then gives the desired injection.
At depth two we invoke the separate proof in CLUV.B2.
-/

namespace CLUV
open List

theorem bumpRank_lt_iff (r x y : ℕ) : bumpRank r x < bumpRank r y ↔ x < y := by
  unfold bumpRank
  split_ifs <;> omega

theorem av213_bump (r : ℕ) (t : List ℕ) :
    Av213 (t.map (bumpRank r)) ↔ Av213 t := by
  constructor
  · intro h x y z hw hy hx
    exact h _ _ _ (hw.map (bumpRank r))
      ((bumpRank_lt_iff _ _ _).mpr hy) ((bumpRank_lt_iff _ _ _).mpr hx)
  · intro h x y z hw hy hx
    obtain ⟨w, hw', he⟩ := sublist_map_iff.mp hw
    obtain ⟨a, l, rfl, rfl, hl⟩ := map_eq_cons_iff.mp he.symm
    obtain ⟨b, u, rfl, rfl, hu⟩ := map_eq_cons_iff.mp hl
    obtain ⟨c, rfl, rfl⟩ := map_eq_singleton_iff.mp hu
    exact h a b c hw' ((bumpRank_lt_iff _ _ _).mp hy) ((bumpRank_lt_iff _ _ _).mp hx)

theorem standardize_of_perm {p : List ℕ} {n : ℕ} (hp : p.Perm (range n)) :
    standardize p = p := by
  unfold standardize
  conv => rhs; rw [← map_id p]
  apply map_congr_left
  exact fun _ hx => count_lt_perm hp hx

theorem remove_rank {a m : ℕ} {t : List ℕ} (hp : (a :: t).Perm (range (m+1))) :
    a ≤ m ∧ (standardize t).Perm (range m) ∧ t = (standardize t).map (bumpRank a) := by
  obtain ⟨ha, ht⟩ := nodup_cons.mp (nodup_range.perm hp.symm)
  have hl : t.length = m := Nat.succ.inj (hp.length_eq.trans length_range)
  have h := cons.inj ((standardize_of_perm hp).symm.trans (standardize_cons ha))
  exact ⟨Nat.le_of_lt_succ (mem_range.mp (hp.mem_iff.mp mem_cons_self)),
    hl ▸ standardize_perm ht, by rw [h.1]; exact h.2⟩

/-- Insert a minimum in the standardized suffix and restore each
preceding rank in reverse order. For a short word, append a maximum. -/
def extendTail : ℕ → List ℕ → List ℕ
  | 0, p => 0 :: p.map (bumpRank 0)
  | _ + 1, [] => [0]
  | i + 1, a :: t => a :: (extendTail i (standardize t)).map (bumpRank a)

/-- For any depth, the map preserves the 213 tail condition and inversions.
This lemma alone makes no assertion about the additional 1324 condition. -/
theorem extendTail_spec {i n : ℕ} {p : List ℕ}
    (hp : p.Perm (range n)) (ha : Av213 (p.drop i)) :
    (extendTail i p).Perm (range (n+1)) ∧ Av213 ((extendTail i p).drop i) ∧
      inv (extendTail i p) = inv p := by
  induction i generalizing n p with
  | zero =>
    rw [extendTail, drop_zero]
    rw [drop_zero] at ha
    have he := insert_rank_perm hp (Nat.zero_le n)
    refine ⟨he, ?_, ?_⟩
    · intro x y z hw hy hx
      cases hw with
      | cons _ hs => exact (av213_bump 0 p).mpr ha x y z hs hy hx
      | cons₂ _ _ => omega
    · rw [inv_cons_perm he, zero_add]
      exact inv_map_of_lt_iff fun x _ y _ => bumpRank_lt_iff 0 x y
  | succ i ih =>
    cases n with
    | zero =>
      obtain rfl := perm_nil.mp hp
      rw [extendTail]
      exact ⟨Perm.refl _, by simp [Av213], rfl⟩
    | succ n =>
      cases p with
      | nil => have := hp.length_eq; simp at this
      | cons a t =>
        obtain ⟨hr, ht, he⟩ := remove_rank hp
        rw [drop_succ_cons, he, ← map_drop, av213_bump] at ha
        obtain ⟨hp', ha', hv⟩ := ih ht ha
        have hq := insert_rank_perm hp' (Nat.le_succ_of_le hr)
        rw [extendTail, drop_succ_cons, ← map_drop, av213_bump]
        refine ⟨hq, ha', ?_⟩
        rw [inv_cons_perm hq, inv_cons_perm hp,
          inv_map_of_lt_iff (fun x _ y _ => bumpRank_lt_iff a x y), hv, inv_standardize]

theorem extendTail_inj {n : ℕ} {p q : List ℕ} (i : ℕ)
    (hp : p.Perm (range n)) (hq : q.Perm (range n))
    (he : extendTail i p = extendTail i q) : p = q := by
  induction i generalizing n p q with
  | zero =>
    rw [extendTail, extendTail] at he
    exact map_injective_iff.mpr (bumpRank_injective 0) (cons.inj he).2
  | succ i ih =>
    cases n with
    | zero => exact (perm_nil.mp hp).trans (perm_nil.mp hq).symm
    | succ n =>
      cases p with
      | nil => have := hp.length_eq; simp at this
      | cons a t =>
        cases q with
        | nil => have := hq.length_eq; simp at this
        | cons b u =>
          rw [extendTail, extendTail] at he
          obtain ⟨rfl, he⟩ := cons.inj he
          obtain ⟨_, ht, ht'⟩ := remove_rank hp
          obtain ⟨_, hu, hu'⟩ := remove_rank hq
          have hs := ih ht hu (map_injective_iff.mpr (bumpRank_injective a) he)
          exact congrArg (cons a) (ht'.trans ((congrArg (map (bumpRank a)) hs).trans hu'.symm))

theorem goodAt_iff_tail_of_le_one {i : ℕ} (hi : i ≤ 1) (p : List ℕ) :
    GoodAt i p ↔ Av213 (p.drop i) := by
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  intro a b x y hw _ hxb hby
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [drop_zero] at h
    exact h b x y (hw.tail.trans (tail_sublist p)) hxb hby
  · rw [← show p.tail = p.drop 1 by cases p <;> rfl] at h
    exact h b x y hw.tail hxb hby

theorem monotonicity_le_one {i : ℕ} (hi : i ≤ 1) (n k : ℕ) :
    countAt i n k ≤ countAt i (n+1) k := by
  unfold countAt
  apply Finset.card_le_card_of_injOn (extendTail i)
  · intro p hp
    obtain ⟨hp, hg, hk⟩ := mem_fiberAt.mp hp
    obtain ⟨hq, hqg, hv⟩ := extendTail_spec hp hg.2
    exact mem_fiberAt.mpr ⟨hq, (goodAt_iff_tail_of_le_one hi _).mpr hqg, hv.trans hk⟩
  · intro p hp q hq
    exact extendTail_inj i (mem_fiberAt.mp hp).1 (mem_fiberAt.mp hq).1

/-- The tail-only construction sends 132 to 1324 at depth two.
The extra restriction requires a separate argument from this depth on. -/
theorem extendTail_counterexample :
    GoodAt 2 [0,2,1] ∧ ¬ GoodAt 2 (extendTail 2 [0,2,1]) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a b x y hs
    have := hs.length_le
    simp at this
  · intro x y z hs
    have := hs.length_le
    simp at this
  · intro h
    exact h.1 0 2 1 3 (Sublist.refl _) (by decide) (by decide) (by decide)

theorem countAt_two (n k : ℕ) : countAt 2 n k = c n k := by
  unfold countAt c
  apply congrArg Finset.card
  ext p
  rw [mem_fiberAt, mem_fiber]
  rfl

/-- Unconditional monotonicity at the first three depths, for every size
and every inversion number. -/
theorem monotonicity_le_two {i : ℕ} (hi : i ≤ 2) (n k : ℕ) :
    countAt i n k ≤ countAt i (n+1) k := by
  rcases hi.eq_or_lt with rfl | hi
  · simpa only [countAt_two] using monotonicity n k
  · exact monotonicity_le_one (by omega) n k

theorem basisMonotonicity_le_two {i : ℕ} (hi : i ≤ 2) (n k : ℕ) :
    basisCountAt i n k ≤ basisCountAt i (n+1) k := by
  simpa only [basisCountAt_eq] using monotonicity_le_two hi n k

end CLUV
