import CLUV.Fibers
import CLUV.Prefix
import CLUV.Tail
import CLUV.Interior
import CLUV.Outer

/-!
An inversion-preserving injection for the two-entry restriction.
The counting theorem at the end uses the original permutation fibers.
-/

namespace CLUV
open List

theorem grow {m r s : ℕ} {e : ℕ → ℕ} (v : Valid m r s e) : Growth m r s e := by
  by_cases hr : r = 0
  · subst r
    exact growA v
  have hp : 0 < r := by omega
  by_cases hl : s ≤ r
  · exact growB v hp hl
  by_cases ht : s = m
  · subst s
    exact growC v hp (by omega)
  have hs : s < m := lt_of_le_of_ne v.2.1 ht
  by_cases ha : s = r+1
  · exact growD v hp ha hs
  have hj := v.2.2.2 (s-1) (by omega) (by omega) hs
  by_cases hj' : e s = e (s-1)+1
  · exact growE v hp (by omega) hs hj'
  · exact growF v hp (by omega) hs (by omega)

def InClass (n : ℕ) (p : List ℕ) : Prop := p.Perm (range n) ∧ Good p

private def Rep (m : ℕ) (p : List ℕ) (r s : ℕ) (e : ℕ → ℕ) : Prop :=
  ∃ t, t.Perm (range m) ∧ Prefix p r s t ∧ Enc t e

private theorem rep_eq {m : ℕ} {p q : List ℕ} {r s a b : ℕ} {e d : ℕ → ℕ}
    (h : Rep m p r s e) (h' : Rep m q a b d) :
    p = q ↔ pack m r s e = pack m a b d := by
  obtain ⟨t, ht, hp, he⟩ := h
  obtain ⟨u, hu, hq, hd⟩ := h'
  rw [prefix_unique hp hq, enc_unique ht hu he hd, pack_eq]

/-- Reading any representation of the image recovers the input code. -/
private def Link (m : ℕ) (p q : List ℕ) : Prop :=
  ∃ r s e a b d, Rep m p r s e ∧ Rep (m+1) q a b d ∧
    ∀ f, (∀ i ≤ m, f i = d i) → recover m a b f = pack m r s e

private theorem link_injective {m : ℕ} {p p' q : List ℕ}
    (h : Link m p q) (h' : Link m p' q) : p = p' := by
  obtain ⟨r, s, e, a, b, d, h1, h2, h3⟩ := h
  obtain ⟨r', s', e', a', b', d', h1', h2', h3'⟩ := h'
  obtain ⟨rfl, rfl, he⟩ := pack_eq.mp ((rep_eq h2 h2').mp rfl)
  exact (rep_eq h1 h1').mpr ((h3 d (fun _ _ => rfl)).symm.trans (h3' d (fun i hi => he i (by omega))))

private theorem extend_word {m : ℕ} {p : List ℕ} (hp : InClass (m+2) p) :
    ∃ q, InClass (m+1+2) q ∧ inv q = inv p ∧ Link m p q := by
  obtain ⟨r, s, t, hr, hs, ht, hpre⟩ := split_exists hp.1
  obtain ⟨ha, hg⟩ := (prefix_good hpre).mp hp.2
  obtain ⟨e, he, hd⟩ := encode_exists ht ha
  have hv : Valid m r s e := ⟨hr, hs, hd, (enc_gap ht ha he hs).mp hg⟩
  obtain ⟨a, b, d, ⟨hu, hb, hd', hc⟩, hw, hrec⟩ := grow hv
  obtain ⟨u, ht', ha', he'⟩ := decode_exists hd'
  obtain ⟨q, hq, hpre'⟩ := join_exists hu hb ht'
  refine ⟨q, ⟨hq, (prefix_good hpre').mpr ⟨ha', (enc_gap ht' ha' he' hb).mpr hc⟩⟩, ?_,
    r, s, e, a, b, d, ⟨t, ht, hpre, he⟩, ⟨u, ht', hpre', he'⟩, hrec⟩
  rw [prefix_inv hq hpre', prefix_inv hp.1 hpre, enc_inv ht he, enc_inv ht' he']
  exact hw

/-- A single injection works simultaneously at every inversion count. -/
theorem injection (n : ℕ) :
    ∃ φ : List ℕ → List ℕ,
      (∀ p, InClass n p → InClass (n+1) (φ p) ∧ inv (φ p) = inv p) ∧
      Set.InjOn φ {p | InClass n p} := by
  classical
  by_cases hn : n < 2
  · refine ⟨fun p => p ++ [n], ?_, fun _ _ _ _ h => append_cancel_right h⟩
    intro p hp
    have he : p.Perm (range n) := hp.1
    refine ⟨⟨by rw [range_succ]; exact he.append_right _, ?_⟩, ?_⟩
    · apply good_short
      simp only [length_append, he.length_eq, length_range, length_cons, length_nil]
      omega
    · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
      · obtain rfl := perm_nil.mp he
        rfl
      · obtain rfl := perm_singleton.mp he
        rfl
  obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  let φ (p : List ℕ) := if h : InClass (m+2) p then (extend_word h).choose else []
  have hφ : ∀ p, InClass (m+2) p →
      InClass (m+1+2) (φ p) ∧ inv (φ p) = inv p ∧ Link m p (φ p) := by
    intro p hp
    simp only [φ, dif_pos hp]
    exact (extend_word hp).choose_spec
  refine ⟨φ, fun p hp => ⟨(hφ p hp).1, (hφ p hp).2.1⟩, ?_⟩
  intro p hp q hq he
  exact link_injective (he ▸ (hφ p hp).2.2 : Link m p (φ q)) (hφ q hq).2.2

/-- Problem 8.2 of Claesson, Linusson, Ulfarsson and Verkama. -/
theorem monotonicity (n k : ℕ) : c n k ≤ c (n+1) k := by
  obtain ⟨φ, lands, inj⟩ := injection n
  unfold c
  apply Finset.card_le_card_of_injOn φ
  · intro p hp
    obtain ⟨hp, hg, hk⟩ := mem_fiber.mp hp
    obtain ⟨⟨hq, hqg⟩, hw⟩ := lands p ⟨hp, hg⟩
    exact mem_fiber.mpr ⟨hq, hqg, hw.trans hk⟩
  · intro p hp q hq
    obtain ⟨hp, hg, _⟩ := mem_fiber.mp hp
    obtain ⟨hq, hg', _⟩ := mem_fiber.mp hq
    exact inj (x₁ := p) (x₂ := q) ⟨hp, hg⟩ ⟨hq, hg'⟩

/-- Count in the paper's basis notation, using the same inversion fibers. -/
noncomputable def basisCount (n k : ℕ) : ℕ := by
  classical
  exact ((range n).permutations.toFinset.filter fun p =>
    Av1324 p ∧ Avoid (basis 2) p ∧ inv p = k).card

theorem basisCount_eq (n k : ℕ) : basisCount n k = c n k := by
  classical
  unfold basisCount c fiber
  congr 1
  apply Finset.filter_congr
  intro p hp
  have h : p.Perm (range n) := mem_permutations.mp (mem_toFinset.mp hp)
  rw [good_iff_basis_two (nodup_range.perm h.symm), and_assoc]

theorem problem_8_2 (n k : ℕ) : basisCount n k ≤ basisCount (n+1) k := by
  simpa only [basisCount_eq] using monotonicity n k

end CLUV
