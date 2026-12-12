import CLUV.Core
import Mathlib.Data.Nat.Find

/-!
The rank pair and the tail code grow together. Digits outside the stated
length have no meaning. The decoder works for every extension of its input.
-/

namespace CLUV
open Finset

def Valid (m r s : ℕ) (e : ℕ → ℕ) : Prop :=
  r ≤ m + 1 ∧ s ≤ m ∧ Digits m e ∧ Cut m r s e

def pack (m r s : ℕ) (e : ℕ → ℕ) : ℕ × ℕ × (ℕ → ℕ) :=
  (r, s, fun i => if i < m then e i else 0)

theorem pack_eq {m r s a b : ℕ} {e d : ℕ → ℕ} :
    pack m r s e = pack m a b d ↔ r = a ∧ s = b ∧ ∀ i < m, e i = d i := by
  simp only [pack, Prod.mk.injEq]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h i hi
    simpa [hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i < m
    · simp [hi, h i hi]
    · simp [hi]

/-- Decode in the image. The last two nontrivial tests distinguish
a final maximal digit from a simultaneous increase of all the digits. -/
def recover (m a b : ℕ) (d : ℕ → ℕ) : ℕ × ℕ × (ℕ → ℕ) :=
  if a = 0 then
    let j := Nat.findGreatest (fun i => d i = i) m
    pack m 0 j (fun i => if i < j then d i else d (i+1))
  else if a < b then
    pack m (a-1) b (fun i => if i = b then d (i+1) + 1 else d (i+1))
  else if 0 < m ∧ d m = m then
    if b = 0 then pack m a m d
    else pack m b (m-a) (fun i => if i < m-a then d i else d i + 2)
  else if 0 < m ∧ d 1 = 1 then
    if b = 0 then pack m a (a+1) (fun i => if i < a+1 then d (i+1)-1 else d (i+1))
    else pack m a (m-b) (fun i => if i < m-b then d (i+1)-1 else d (i+1)+1)
  else pack m a b (fun i => d (i+1))

def Growth (m r s : ℕ) (e : ℕ → ℕ) : Prop :=
  ∃ a b d, Valid (m+1) a b d ∧ a+b+wt (m+1) d = r+s+wt m e ∧
    ∀ f, (∀ i ≤ m, f i = d i) → recover m a b f = pack m r s e

def front (e : ℕ → ℕ) (i : ℕ) := if i = 0 then 0 else e (i-1)
def top (m : ℕ) (e : ℕ → ℕ) (i : ℕ) := if i = m then m else e i
def inc (e : ℕ → ℕ) (i : ℕ) := e i + 1

@[simp] theorem front_zero (e : ℕ → ℕ) : front e 0 = 0 := rfl
@[simp] theorem front_succ (e : ℕ → ℕ) (i : ℕ) : front e (i+1) = e i := by
  simp [front]

variable {m r s : ℕ} {e : ℕ → ℕ}

theorem dig_front (hd : Digits m e) (z : ℕ) (hz : z ≤ 1) :
    Digits (m+1) (front fun i => e i + z) := by
  constructor
  · rintro (_|i) hi
    · simp
    · rw [front_succ]
      have := hd.1 i (by omega)
      omega
  · rintro (_|i) (_|j) hij hj
    · exact le_rfl
    · simp
    · omega
    · rw [front_succ, front_succ]
      exact Nat.add_le_add_right (hd.2 i j (by omega) (by omega)) _

theorem dig_top (hd : Digits m e) : Digits (m+1) (top m e) := by
  constructor
  · intro i hi
    unfold top
    split
    · omega
    · exact hd.1 i (by omega)
  · intro i j hij hj
    unfold top
    split
    · split <;> omega
    · split
      · have := hd.1 i (by omega)
        omega
      · exact hd.2 _ _ hij (by omega)

theorem wt_front (m : ℕ) (e : ℕ → ℕ) : wt (m+1) (front e) = wt m e := by
  unfold wt
  rw [sum_range_succ']
  simp

theorem wt_top (m : ℕ) (e : ℕ → ℕ) : wt (m+1) (top m e) = wt m e + m := by
  unfold wt
  rw [sum_range_succ]
  congr 1
  · apply sum_congr rfl
    intro i hi
    simp [top, (mem_range.mp hi).ne]
  · simp [top]

theorem wt_inc (m : ℕ) (e : ℕ → ℕ) : wt m (inc e) = wt m e + m := by
  simp [wt, inc, sum_add_distrib]

theorem wt_split (e : ℕ → ℕ) (hs : s ≤ m) :
    wt m e = wt s e + wt (m-s) (fun i => e (s+i)) := by
  unfold wt
  simpa only [Nat.add_sub_of_le hs] using sum_range_add e s (m-s)

theorem wt_eq {f : ℕ → ℕ} (h : ∀ i < m, e i = f i) : wt m e = wt m f :=
  sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem easy {a b : ℕ} {d : ℕ → ℕ} (ha : a ≤ m+1) (hb : b ≤ m)
    (hle : b ≤ a) (hd : Digits m d) : Valid m a b d :=
  ⟨ha, hb, hd, fun i hi hj _ => by omega⟩

end CLUV
