import CLUV.Core

/-!
A permutation is encoded by value. Digit i is the number of letters smaller
than i to its right. This file proves the coding and the cut condition.
-/

namespace CLUV
open List

/-- The digit indexed by a letter of the word. -/
def rightDigit : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: t, i => if a = i then (t.filter (· < i)).length else rightDigit t i

/-- Values of the code outside the alphabet are immaterial. -/
def Enc (t : List ℕ) (e : ℕ → ℕ) : Prop := ∀ i ∈ t, e i = rightDigit t i

private theorem rd_split {l u : List ℕ} {i : ℕ} (hn : i ∉ l) :
    rightDigit (l ++ i :: u) i = (u.filter (· < i)).length := by
  induction l with
  | nil => simp [rightDigit]
  | cons a l ih =>
    simp only [mem_cons, not_or] at hn
    simp [rightDigit, Ne.symm hn.1, ih hn.2]

private theorem enc_at {l u : List ℕ} {i m : ℕ} {e : ℕ → ℕ}
    (hp : (l ++ i :: u).Perm (range m)) (he : Enc (l ++ i :: u) e) :
    e i = (u.filter (· < i)).length := by
  have hn := nodup_append.mp (nodup_range.perm hp.symm)
  exact (he i (by simp)).trans (rd_split (fun h => hn.2.2 i h i mem_cons_self rfl))

private theorem enc_before {l u : List ℕ} {i m : ℕ} {e : ℕ → ℕ}
    (hp : (l ++ i :: u).Perm (range m)) (he : Enc (l ++ i :: u) e) :
    (l.filter (· < i)).length + e i = i := by
  have h := count_lt_perm (x := i) hp (by simp)
  rw [enc_at hp he]
  simpa [filter_append] using h

private theorem filter_lt_mono {i j : ℕ} (hij : i < j) (u : List ℕ) :
    (u.filter (· < i)).length ≤ (u.filter (· < j)).length := by
  have h : (u.filter (· < j)).filter (· < i) = u.filter (· < i) := by
    rw [filter_filter]
    apply filter_congr
    intro a _
    rw [Bool.eq_iff_iff, Bool.and_eq_true]
    simp only [decide_eq_true_eq]
    omega
  rw [← h]
  exact length_filter_le _ _

private theorem split_sel {x : ℕ} {xs t : List ℕ} (h : x :: xs <+ t) :
    ∃ l u, t = l ++ x :: u ∧ xs <+ u := by
  induction t with
  | nil => simp at h
  | cons a t ih =>
    cases h with
    | cons _ h =>
      obtain ⟨l, u, rfl, hu⟩ := ih h
      exact ⟨a :: l, u, rfl, hu⟩
    | cons₂ _ h => exact ⟨[], t, rfl, h⟩

private theorem take_pair {x y : ℕ} {l u : List ℕ} (hx : x ∈ l) (hy : y ∈ u) :
    [x,y] <+ l ++ u :=
  (singleton_sublist.mpr hx).append (singleton_sublist.mpr hy)

private theorem rd_insert {i m : ℕ} {l u : List ℕ} (h : i < m) :
    rightDigit (l ++ m :: u) i = rightDigit (l ++ u) i := by
  induction l with
  | nil => simp [rightDigit, Nat.ne_of_gt h]
  | cons a l ih =>
    simp [rightDigit, ih, filter_append, Nat.not_lt_of_ge h.le]

private theorem max_perm (m : ℕ) (l u : List ℕ) :
    (l ++ m :: u).Perm (range (m + 1)) ↔ (l ++ u).Perm (range m) := by
  have h : (m :: (l ++ u)).Perm (l ++ m :: u) := perm_cons_append_cons m (.refl _)
  have g : (range (m+1)).Perm (m :: range m) := by
    rw [range_succ]
    exact perm_append_comm
  exact ⟨fun p => ((h.trans p).trans g).cons_inv,
    fun p => (h.symm.trans (p.cons m)).trans g.symm⟩

private theorem max_enc {m : ℕ} {l u : List ℕ} {e : ℕ → ℕ}
    (hp : (l ++ u).Perm (range m)) :
    Enc (l ++ m :: u) e ↔ Enc (l ++ u) e ∧ e m = u.length := by
  have hl : m ∉ l := fun h => absurd (mem_range.mp (hp.mem_iff.mp (mem_append_left _ h)))
    (lt_irrefl _)
  have hu : u.filter (· < m) = u := filter_eq_self.mpr fun _ h =>
    decide_eq_true (mem_range.mp (hp.mem_iff.mp (mem_append_right _ h)))
  have hr : rightDigit (l ++ m :: u) m = u.length := by rw [rd_split hl, hu]
  constructor
  · intro he
    refine ⟨?_, (he m (by simp)).trans hr⟩
    intro i hi
    exact (he i (by simp at hi ⊢; tauto)).trans (rd_insert (mem_range.mp (hp.mem_iff.mp hi)))
  · rintro ⟨he, hm⟩ i hi
    by_cases h : i = m
    · exact h.symm ▸ hm.trans hr.symm
    have hi' : i ∈ l ++ u := by simpa [h] using hi
    exact (he i hi').trans (rd_insert (mem_range.mp (hp.mem_iff.mp hi'))).symm

private theorem inv_insert {m : ℕ} {l u : List ℕ} (hp : (l ++ u).Perm (range m)) :
    inv (l ++ m :: u) = inv (l ++ u) + u.length := by
  have h : ∀ i ∈ l ++ u, i < m := fun _ hi => mem_range.mp (hp.mem_iff.mp hi)
  clear hp
  induction l with
  | nil =>
    have hh : u.filter (· < m) = u := filter_eq_self.mpr fun _ hx => decide_eq_true (h _ hx)
    simp [inv, hh, Nat.add_comm]
  | cons a l ih =>
    have h' : ∀ i ∈ l ++ u, i < m := fun _ hi => h _ (mem_cons_of_mem a hi)
    have ham := h a mem_cons_self
    simp [inv, filter_append, Nat.not_lt_of_ge ham.le, ih h', Nat.add_assoc]

theorem enc_inv {m : ℕ} {t : List ℕ} {e : ℕ → ℕ} (hp : t.Perm (range m)) (he : Enc t e) :
    inv t = wt m e := by
  induction m generalizing t with
  | zero =>
    have : t = [] := by simpa using hp
    simp [this, inv, wt]
  | succ m ih =>
    obtain ⟨l, u, rfl⟩ := append_of_mem (hp.mem_iff.mpr (mem_range.mpr (Nat.lt_succ_self m)))
    have hp' := (max_perm m l u).mp hp
    obtain ⟨he', hm⟩ := (max_enc hp').mp he
    rw [inv_insert hp', ih hp' he']
    simp [wt, Finset.sum_range_succ, hm]

theorem enc_unique {m : ℕ} {t u : List ℕ} {e f : ℕ → ℕ}
    (ht : t.Perm (range m)) (hu : u.Perm (range m)) (he : Enc t e) (hf : Enc u f) :
    t = u ↔ (∀ i < m, e i = f i) := by
  constructor
  · rintro rfl i hi
    have h := ht.mem_iff.mpr (mem_range.mpr hi)
    exact (he i h).trans (hf i h).symm
  · intro h
    induction m generalizing t u with
    | zero => simp at ht hu; simp [ht, hu]
    | succ m ih =>
      obtain ⟨l, a, rfl⟩ := append_of_mem (ht.mem_iff.mpr (mem_range.mpr (Nat.lt_succ_self m)))
      obtain ⟨k, b, rfl⟩ := append_of_mem (hu.mem_iff.mpr (mem_range.mpr (Nat.lt_succ_self m)))
      have hp := (max_perm m l a).mp ht
      have hq := (max_perm m k b).mp hu
      obtain ⟨he', ha⟩ := (max_enc hp).mp he
      obtain ⟨hf', hb⟩ := (max_enc hq).mp hf
      have eq := ih hp hq he' hf' (fun i hi => h i (by omega))
      have len := congrArg List.length eq
      have hm := h m (by omega)
      simp only [length_append] at len
      obtain ⟨rfl, rfl⟩ := append_inj eq (by omega)
      rfl

/-- A smaller letter before a larger one cannot have a still smaller
letter between them. Thus its right digit is no greater. -/
private theorem digits_of_avoid {t : List ℕ} {m : ℕ} {e : ℕ → ℕ}
    (hp : t.Perm (range m)) (ha : Av213 t) (he : Enc t e) : Digits m e := by
  constructor
  · intro i hi
    obtain ⟨l, u, rfl⟩ := append_of_mem (hp.mem_iff.mpr (mem_range.mpr hi))
    have h := enc_before hp he
    omega
  · intro i j hij hj
    rcases hij.eq_or_lt with rfl | h
    · exact Nat.le_refl _
    obtain ⟨l, u, rfl⟩ := append_of_mem (hp.mem_iff.mpr (mem_range.mpr hj))
    have hi := hp.mem_iff.mpr (mem_range.mpr (h.trans hj))
    rw [enc_at hp he]
    rcases mem_append.mp hi with hil | hiu
    · obtain ⟨a, b, rfl⟩ := append_of_mem hil
      rw [append_assoc, cons_append] at hp he
      rw [enc_at hp he]
      have hb : b.filter (· < i) = [] := by
        apply filter_eq_nil_iff.mpr
        intro x hx hxi
        have hpair : [x,j] <+ b ++ j :: u := take_pair hx mem_cons_self
        have htr : [i,x,j] <+ (a ++ i :: b) ++ j :: u := by
          rw [append_assoc, cons_append]
          exact sublist_append_of_sublist_right (hpair.cons₂ i)
        exact ha i x j htr (of_decide_eq_true hxi) h
      simpa [filter_append, hb, Nat.not_lt_of_ge h.le] using filter_lt_mono h u
    · obtain ⟨a, b, rfl⟩ := append_of_mem ((mem_cons.mp hiu).resolve_left h.ne)
      have hi' : e i = (b.filter (· < i)).length := by
        apply enc_at (l := l ++ j :: a) (m := m)
        · simpa only [append_assoc, cons_append] using hp
        · simpa only [append_assoc, cons_append] using he
      simp only [hi', filter_append, filter_cons, decide_eq_true_eq, h, if_true, length_append,
        length_cons]
      have := filter_lt_mono h b
      omega

theorem encode_exists {m : ℕ} {t : List ℕ} (hp : t.Perm (range m)) (ha : Av213 t) :
    ∃ e, Enc t e ∧ Digits m e := by
  have he : Enc t (rightDigit t) := fun _ _ => rfl
  exact ⟨_, he, digits_of_avoid hp ha he⟩

private theorem split_last_gt {t : List ℕ} {x : ℕ} (h : ∃ z ∈ t, x < z) :
    ∃ a z b, t = a ++ z :: b ∧ x < z ∧ ∀ w ∈ b, w ≤ x := by
  induction t with
  | nil => simp at h
  | cons y t ih =>
    by_cases ht : ∃ z ∈ t, x < z
    · obtain ⟨a, z, b, rfl, hz, hb⟩ := ih ht
      exact ⟨y :: a, z, b, rfl, hz, hb⟩
    · obtain ⟨z, hz, hxz⟩ := h
      have hzy := (mem_cons.mp hz).resolve_right (fun hz' => ht ⟨z, hz', hxz⟩)
      subst z
      exact ⟨[], y, t, rfl, hxz, fun w hw => le_of_not_gt (fun h' => ht ⟨w, hw, h'⟩)⟩

/-- In a 213, replace its last letter by the last letter greater than
the first. Everything following that letter is smaller than the first,
and the middle letter gives a strict drop in the digits. -/
private theorem avoid_of_digits {t : List ℕ} {m : ℕ} {e : ℕ → ℕ}
    (hp : t.Perm (range m)) (he : Enc t e) (hd : Digits m e) : Av213 t := by
  intro x y z h hy hx
  obtain ⟨l, u, rfl, hu⟩ := split_sel h
  obtain ⟨a, v, rfl, hv⟩ := split_sel hu
  obtain ⟨b, w, c, rfl, hw, hc⟩ := split_last_gt ⟨z, singleton_sublist.mp hv, hx⟩
  have hnm := nodup_append.mp (nodup_range.perm hp.symm)
  have hnc : x ∉ c := by
    intro hcx
    exact (nodup_cons.mp hnm.2.1).1 (by simp [hcx])
  have hf : c.filter (· < x) = c := by
    apply filter_eq_self.mpr
    intro i hi
    have hne : i ≠ x := fun hix => hnc (hix ▸ hi)
    exact decide_eq_true (lt_of_le_of_ne (hc i hi) hne)
  have hwm : w < m := mem_range.mp (hp.mem_iff.mp (by simp))
  have hwc : e w = (c.filter (· < w)).length := by
    apply enc_at (l := l ++ x :: (a ++ y :: b)) (m := m)
    · simpa only [append_assoc, cons_append] using hp
    · simpa only [append_assoc, cons_append] using he
  have hd' := hd.2 x w hw.le hwm
  have he' := enc_at hp he
  simp [filter_append, hy, Nat.not_lt_of_ge hw.le, hf] at he'
  have hle := length_filter_le (fun i => decide (i < w)) c
  omega

private theorem build_digits {m : ℕ} {e : ℕ → ℕ} (hb : ∀ i < m, e i ≤ i) :
    ∃ t, t.Perm (range m) ∧ Enc t e := by
  induction m with
  | zero => exact ⟨[], .refl _, fun _ h => (not_mem_nil h).elim⟩
  | succ m ih =>
    obtain ⟨t, hp, he⟩ := ih (fun i hi => hb i (by omega))
    let l := t.take (m - e m)
    let u := t.drop (m - e m)
    have hcat : l ++ u = t := take_append_drop _ _
    have hp' : (l ++ u).Perm (range m) := hcat.symm ▸ hp
    refine ⟨l ++ m :: u, (max_perm _ _ _).mpr hp', (max_enc hp').mpr ⟨hcat.symm ▸ he, ?_⟩⟩
    have hlen := hp.length_eq.trans length_range
    have h := hb m (by omega)
    simp only [u, length_drop, hlen]
    omega

theorem decode_exists {m : ℕ} {e : ℕ → ℕ} (hd : Digits m e) :
    ∃ t, t.Perm (range m) ∧ Av213 t ∧ Enc t e := by
  obtain ⟨t, hp, he⟩ := build_digits hd.1
  exact ⟨t, hp, avoid_of_digits hp he hd, he⟩

/-- The quantity i minus its right digit counts smaller letters before i.
Under the gap condition, those before s are also before each i in the
middle range. Conversely a forbidden pair forces i to precede s, since
otherwise s and that pair form a 213. -/
theorem enc_gap {m r s : ℕ} {t : List ℕ} {e : ℕ → ℕ} (hp : t.Perm (range m))
    (ha : Av213 t) (he : Enc t e) (hs : s ≤ m) : Gap r s t ↔ Cut m r s e := by
  constructor
  · intro hg i hri his hsm
    obtain ⟨l, u, rfl⟩ := append_of_mem (hp.mem_iff.mpr (mem_range.mpr hsm))
    have hn : ∀ x ∈ l, x < s → x < r := by
      intro x hx hxs
      exact lt_of_not_ge fun hxr => hg x s (take_pair hx mem_cons_self) hxr hxs (le_refl s)
    have hi := hp.mem_iff.mpr (mem_range.mpr (his.trans hsm))
    have hiu := (mem_cons.mp ((mem_append.mp hi).resolve_left (fun h =>
      (Nat.not_lt_of_ge hri) (hn i h his)))).resolve_left his.ne
    obtain ⟨a, b, rfl⟩ := append_of_mem hiu
    have hf : l.filter (· < s) = l.filter (· < i) := by
      apply filter_congr
      intro x hx
      have hx' := hn x hx
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      omega
    have hb := enc_before hp he
    have hi' : ((l ++ s :: a).filter (· < i)).length + e i = i := by
      apply enc_before (u := b) (m := m)
      · simpa only [append_assoc, cons_append] using hp
      · simpa only [append_assoc, cons_append] using he
    rw [hf] at hb
    rw [filter_append, length_append] at hi'
    omega
  · intro hc x y h hxr hxs hsy
    have hym := mem_range.mp (hp.mem_iff.mp (h.mem (by simp : y ∈ [x,y])))
    have hsm : s < m := by omega
    obtain ⟨l, u, rfl, hu⟩ := split_sel h
    have hs' := hp.mem_iff.mpr (mem_range.mpr hsm)
    have hnu : s ∉ l := by
      intro hsl
      have htr : [s,x,y] <+ l ++ x :: u :=
        (singleton_sublist.mpr hsl).append (hu.cons₂ x)
      have hne := (nodup_append.mp (nodup_range.perm hp.symm)).2.2 s hsl y
        (mem_cons_of_mem x (singleton_sublist.mp hu))
      exact ha s x y htr hxs (lt_of_le_of_ne hsy hne)
    obtain ⟨a, b, rfl⟩ := append_of_mem
      ((mem_cons.mp ((mem_append.mp hs').resolve_left hnu)).resolve_left hxs.ne')
    have hx' := enc_before hp he
    have hs'' : ((l ++ x :: a).filter (· < s)).length + e s = s := by
      apply enc_before (u := b) (m := m)
      · simpa only [append_assoc, cons_append] using hp
      · simpa only [append_assoc, cons_append] using he
    simp [filter_append, hxs] at hs''
    have hle := filter_lt_mono hxs l
    have hc' := hc x hxr hxs hsm
    omega

end CLUV
