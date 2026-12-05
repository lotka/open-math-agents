import OMAStatements.S_oeis_a195673

/-!
Shorter proof. Original first-solve credit: @xor2k (PR #39122).
The recurrence proof distributes the sums under subtraction before proving the
two index shifts, so neither indexed sum is restated as an intermediate claim.
-/

namespace OMA.S_oeis_a195673
open Finset Polynomial

private theorem support (p q : ℤ) : ∀ j k, j < k → T p q j k = 0
  | 0, k, h => by simp [T, show k ≠ 0 by omega]
  | 1, k, h => by simp [T, show k ≠ 0 by omega]
  | n+2, k, h => by
    simp [T, show 2 ≤ k by omega, support p q (n+1) k (by omega),
      support p q n (k-2) (by omega)]

private theorem rec_poly (p q : ℤ) (n : ℕ) :
    poly p q (n+2) = X * poly p q (n+1) - poly p q n := by
  simp only [poly, T, C_sub, sub_mul, sum_sub_distrib, mul_sum]
  congr 1
  · rw [sum_range_succ, support p q (n+1) (n+2) (by omega)]
    simp only [map_zero, zero_mul, add_zero]
    apply sum_congr rfl
    intro j h
    rw [show n+2-j = n+1-j+1 by have := mem_range.mp h; omega, pow_succ]
    ring
  · rw [sum_range_succ', sum_range_succ']
    simp

private theorem diff (p q : ℤ) : ∀ n : ℕ,
    poly (p+1) (q+1) n - poly p q n = Chebyshev.S ℤ (n : ℤ)
  | 0 => by simp [poly,T]
  | 1 => by simp [poly,T]; ring
  | n+2 => by
    have h := diff p q (n+1)
    push_cast at h ⊢
    rw [rec_poly, rec_poly, Chebyshev.S_add_two, ← diff p q n, ← h]
    ring

end OMA.S_oeis_a195673


theorem OMA.solution : type_of% @OMA.S_oeis_a195673.main :=
  OMA.S_oeis_a195673.diff

