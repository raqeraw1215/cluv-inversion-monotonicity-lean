import CLUV.Core
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Card

namespace CLUV
open List

/-- A word contains precisely the entries of the zero-based alphabet,
each once. The empty word is included. -/
abbrev PermWord (n : ℕ) := {p : List ℕ // p.Perm (range n)}

theorem word_length {n : ℕ} (p : PermWord n) : p.val.length = n :=
  p.property.length_eq.trans length_range

private def readEntry {n : ℕ} (p : PermWord n) (i : Fin n) : Fin n :=
  ⟨p.val.get (i.cast (word_length p).symm),
   mem_range.mp (p.property.mem_iff.mp (get_mem _ _))⟩

private theorem readEntry_bijective {n : ℕ} (p : PermWord n) :
    Function.Bijective (readEntry p) := by
  constructor
  · intro i j h
    have hd := nodup_range.perm p.property.symm
    have h' := hd.get_inj_iff.mp (congrArg Fin.val h)
    exact Fin.ext (congrArg (@Fin.val p.val.length) h')
  · intro x
    obtain ⟨i, hi⟩ := mem_iff_get.mp (p.property.mem_iff.mpr (mem_range.mpr x.isLt))
    refine ⟨i.cast (word_length p), Fin.ext ?_⟩
    exact hi

/-- Reading a word in position order gives a permutation of `Fin n`.
The inverse lists the values of the permutation in that same order. -/
noncomputable def wordEquiv (n : ℕ) : PermWord n ≃ Equiv.Perm (Fin n) where
  toFun p := Equiv.ofBijective (readEntry p) (readEntry_bijective p)
  invFun σ := ⟨(finRange n).map (fun i => (σ i).val), by
    simpa only [map_map, Function.comp_def, map_coe_finRange] using
      (σ.map_finRange_perm.map Fin.val)⟩
  left_inv p := by
    apply Subtype.ext
    change (finRange n).map (fun i => (readEntry p i).val) = p.val
    apply List.ext_getElem
    · simp [word_length]
    · intro i hi hi'
      simp [readEntry]
  right_inv σ := by
    apply Equiv.ext
    intro i
    apply Fin.ext
    change ((finRange n).map (fun j => (σ j).val)).get _ = (σ i).val
    simp

theorem wordEquiv_get {n : ℕ} (p : PermWord n) (i : Fin n) :
    (wordEquiv n p i).val = p.val.get (i.cast (word_length p).symm) := rfl

/-- A fiber of the two independent avoidance predicates and the inversion count. -/
noncomputable def fiber (n k : ℕ) : Finset (List ℕ) := by
  classical
  exact (range n).permutations.toFinset.filter (fun p => Good p ∧ inv p = k)

theorem mem_fiber {n k : ℕ} {p : List ℕ} :
    p ∈ fiber n k ↔ p.Perm (range n) ∧ Good p ∧ inv p = k := by
  simp only [fiber, Finset.mem_filter, mem_toFinset, mem_permutations]

noncomputable def c (n k : ℕ) := (fiber n k).card

theorem good_short {p : List ℕ} (hp : p.length ≤ 2) : Good p := by
  constructor
  · intro a b x y h
    have := h.length_le
    simp only [length_cons, length_nil] at this
    omega
  · intro x y z h
    have := h.length_le
    simp only [length_cons, length_nil, length_drop] at this
    omega

end CLUV
