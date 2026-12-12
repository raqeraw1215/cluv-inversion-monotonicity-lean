import CLUV.Patterns
import CLUV.Inversions
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range

namespace CLUV
open List

def Gap (r s : ℕ) (t : List ℕ) : Prop :=
  ∀ x y, [x,y] <+ t → r ≤ x → x < s → s ≤ y → False

def Digits (m : ℕ) (e : ℕ → ℕ) : Prop :=
  (∀ i < m, e i ≤ i) ∧ (∀ i j, i ≤ j → j < m → e i ≤ e j)

def wt (m : ℕ) (e : ℕ → ℕ) := ∑ i ∈ Finset.range m, e i

def Cut (m r s : ℕ) (e : ℕ → ℕ) : Prop :=
  ∀ i, r ≤ i → i < s → s < m → e i + s ≤ e s + i

end CLUV
