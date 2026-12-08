import OMAStatements.S_oeis_a322099

namespace SunSquareWitnesses
open OMA.S_oeis_a322099

def Witness (n : ℕ) := ∃ f : Equiv.Perm (Fin n),
    value f 0 < value f (n - 1) ∧
    ∑ k ∈ Finset.range (n - 1),
      (1 : ℚ) / ((value f k : ℚ)^2 - (value f (k+1) : ℚ)^2) = 0

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

private def partialSum (w : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => partialSum w n + w n

private theorem partialSum_eq (w : ℕ → ℚ) (n : ℕ) :
    ∑ k ∈ Finset.range n, w k = partialSum w n := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => rw [Finset.sum_range_succ, ih, partialSum]

private def fromArray {n : ℕ} [NeZero n] (a : Array ℕ) (i : Fin n) : Fin n :=
  Fin.ofNat n (a[i.val]?.getD 0)

private def path37 : Equiv.Perm (Fin 37) where
  toFun := fromArray #[3, 12, 20, 28, 34, 36, 27, 19, 15, 6, 24, 14, 0, 8, 18, 16, 2, 4, 10, 9, 1, 25, 29, 17, 13, 33, 21, 22, 11, 26, 23, 30, 32, 35, 31, 7, 5]
  invFun := fromArray #[12, 20, 16, 0, 17, 36, 9, 35, 13, 19, 18, 28, 1, 24, 11, 8, 15, 23, 14, 7, 2, 26, 27, 30, 10, 21, 29, 6, 3, 22, 31, 34, 32, 25, 4, 33, 5]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified37 : Witness 37 := by
  refine ⟨path37, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path38 : Equiv.Perm (Fin 38) where
  toFun := fromArray #[3, 4, 18, 14, 8, 24, 16, 17, 26, 32, 34, 36, 27, 19, 33, 13, 1, 6, 2, 0, 30, 22, 12, 31, 37, 29, 11, 23, 10, 9, 21, 25, 15, 28, 35, 20, 5, 7]
  invFun := fromArray #[19, 16, 18, 0, 1, 36, 17, 37, 4, 29, 28, 26, 22, 15, 3, 32, 6, 7, 2, 13, 35, 30, 21, 27, 5, 31, 8, 12, 33, 25, 20, 23, 9, 14, 10, 34, 11, 24]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified38 : Witness 38 := by
  refine ⟨path38, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path39 : Equiv.Perm (Fin 39) where
  toFun := fromArray #[3, 13, 10, 18, 16, 38, 30, 22, 32, 20, 28, 33, 9, 19, 36, 37, 31, 27, 21, 12, 34, 15, 25, 29, 17, 11, 23, 2, 4, 1, 6, 24, 14, 0, 8, 26, 35, 7, 5]
  invFun := fromArray #[33, 29, 27, 0, 28, 38, 30, 37, 34, 12, 2, 25, 19, 1, 32, 21, 4, 24, 3, 13, 9, 18, 7, 26, 31, 22, 35, 17, 10, 23, 6, 16, 8, 11, 20, 36, 14, 15, 5]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified39 : Witness 39 := by
  refine ⟨path39, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path40 : Equiv.Perm (Fin 40) where
  toFun := fromArray #[3, 4, 1, 10, 13, 20, 17, 31, 37, 36, 26, 21, 22, 39, 29, 9, 12, 30, 18, 25, 15, 19, 35, 14, 8, 23, 11, 27, 16, 32, 38, 24, 34, 33, 28, 6, 2, 0, 5, 7]
  invFun := fromArray #[37, 2, 36, 0, 1, 38, 35, 39, 24, 15, 3, 26, 16, 4, 23, 20, 28, 6, 18, 21, 5, 11, 12, 25, 31, 19, 10, 27, 34, 14, 17, 7, 29, 33, 32, 22, 9, 8, 30, 13]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified40 : Witness 40 := by
  refine ⟨path40, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path41 : Equiv.Perm (Fin 41) where
  toFun := fromArray #[3, 25, 37, 27, 35, 14, 20, 13, 17, 31, 15, 19, 33, 9, 28, 24, 40, 36, 34, 21, 26, 12, 16, 10, 0, 8, 2, 4, 1, 6, 18, 22, 39, 29, 11, 32, 30, 38, 23, 7, 5]
  invFun := fromArray #[24, 28, 26, 0, 27, 40, 29, 39, 25, 13, 23, 34, 21, 7, 5, 10, 22, 8, 30, 11, 6, 19, 31, 38, 15, 1, 20, 3, 14, 33, 36, 9, 35, 12, 18, 4, 17, 2, 37, 32, 16]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified41 : Witness 41 := by
  refine ⟨path41, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path42 : Equiv.Perm (Fin 42) where
  toFun := fromArray #[3, 4, 1, 6, 2, 0, 30, 40, 38, 35, 23, 15, 11, 26, 28, 25, 9, 33, 13, 18, 14, 32, 34, 12, 36, 27, 16, 17, 21, 22, 31, 39, 19, 24, 37, 10, 20, 41, 29, 8, 5, 7]
  invFun := fromArray #[5, 2, 4, 0, 1, 40, 3, 41, 39, 16, 35, 12, 23, 18, 20, 11, 26, 27, 19, 32, 36, 28, 29, 10, 33, 15, 13, 25, 14, 38, 6, 30, 21, 17, 22, 9, 24, 34, 8, 31, 7, 37]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified42 : Witness 42 := by
  refine ⟨path42, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path43 : Equiv.Perm (Fin 43) where
  toFun := fromArray #[3, 6, 27, 11, 39, 34, 12, 28, 42, 26, 36, 18, 20, 41, 32, 30, 40, 14, 0, 25, 29, 38, 35, 23, 8, 2, 4, 19, 24, 1, 13, 17, 37, 10, 9, 33, 21, 22, 31, 16, 15, 7, 5]
  invFun := fromArray #[18, 29, 25, 0, 26, 42, 1, 41, 24, 34, 33, 3, 6, 30, 17, 40, 39, 31, 11, 27, 12, 36, 37, 23, 28, 19, 9, 2, 7, 20, 15, 38, 14, 35, 5, 22, 10, 32, 21, 4, 16, 13, 8]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified43 : Witness 43 := by
  refine ⟨path43, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path44 : Equiv.Perm (Fin 44) where
  toFun := fromArray #[3, 4, 10, 9, 1, 21, 22, 40, 35, 11, 19, 28, 20, 26, 12, 15, 23, 30, 38, 41, 37, 33, 29, 17, 8, 18, 14, 24, 43, 42, 25, 13, 36, 32, 34, 27, 31, 39, 16, 6, 2, 0, 5, 7]
  invFun := fromArray #[41, 4, 40, 0, 1, 42, 39, 43, 24, 3, 2, 9, 14, 31, 26, 15, 38, 23, 25, 10, 12, 5, 6, 16, 27, 30, 13, 35, 11, 22, 17, 36, 33, 21, 34, 8, 32, 20, 18, 37, 7, 19, 29, 28]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified44 : Witness 44 := by
  refine ⟨path44, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path45 : Equiv.Perm (Fin 45) where
  toFun := fromArray #[3, 25, 28, 26, 35, 31, 39, 40, 21, 22, 30, 0, 8, 2, 4, 34, 41, 37, 27, 1, 17, 38, 32, 16, 24, 6, 14, 11, 15, 10, 9, 29, 18, 13, 33, 43, 36, 12, 20, 23, 44, 42, 19, 7, 5]
  invFun := fromArray #[11, 19, 13, 0, 14, 44, 25, 43, 12, 30, 29, 27, 37, 33, 26, 28, 23, 20, 32, 42, 38, 8, 9, 39, 24, 1, 3, 18, 2, 31, 10, 5, 22, 34, 15, 4, 36, 17, 21, 6, 7, 16, 41, 35, 40]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified45 : Witness 45 := by
  refine ⟨path45, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path46 : Equiv.Perm (Fin 46) where
  toFun := fromArray #[3, 4, 27, 16, 17, 13, 21, 37, 12, 26, 20, 10, 9, 18, 34, 36, 42, 44, 41, 29, 38, 24, 1, 6, 2, 0, 15, 23, 19, 35, 43, 40, 14, 8, 30, 32, 22, 31, 11, 39, 28, 45, 33, 25, 5, 7]
  invFun := fromArray #[25, 22, 24, 0, 1, 44, 23, 45, 33, 12, 11, 38, 8, 5, 32, 26, 3, 4, 13, 28, 10, 6, 36, 27, 21, 43, 9, 2, 40, 19, 34, 37, 35, 42, 14, 29, 15, 7, 20, 39, 31, 18, 16, 30, 17, 41]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified46 : Witness 46 := by
  refine ⟨path46, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path47 : Equiv.Perm (Fin 47) where
  toFun := fromArray #[3, 22, 40, 18, 20, 10, 24, 16, 46, 37, 41, 25, 9, 21, 33, 45, 13, 30, 0, 32, 23, 35, 11, 26, 44, 38, 14, 19, 34, 28, 12, 42, 31, 17, 29, 39, 43, 15, 8, 2, 4, 1, 6, 36, 27, 7, 5]
  invFun := fromArray #[18, 41, 39, 0, 40, 46, 42, 45, 38, 12, 5, 22, 30, 16, 26, 37, 7, 33, 3, 27, 4, 13, 1, 20, 6, 11, 23, 44, 29, 34, 17, 32, 19, 14, 28, 21, 43, 9, 25, 35, 2, 10, 31, 36, 24, 15, 8]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified47 : Witness 47 := by
  refine ⟨path47, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path48 : Equiv.Perm (Fin 48) where
  toFun := fromArray #[3, 4, 26, 20, 28, 12, 19, 35, 43, 46, 27, 11, 8, 23, 47, 39, 36, 13, 25, 42, 10, 9, 41, 34, 44, 18, 29, 32, 16, 17, 21, 1, 6, 2, 0, 33, 37, 45, 30, 31, 22, 15, 40, 38, 24, 14, 5, 7]
  invFun := fromArray #[34, 31, 33, 0, 1, 46, 32, 47, 12, 21, 20, 11, 5, 17, 45, 41, 28, 29, 25, 6, 3, 30, 40, 13, 44, 18, 2, 10, 4, 26, 38, 39, 27, 35, 23, 7, 16, 36, 43, 15, 42, 22, 19, 8, 24, 37, 9, 14]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified48 : Witness 48 := by
  refine ⟨path48, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path49 : Equiv.Perm (Fin 49) where
  toFun := fromArray #[3, 20, 2, 4, 1, 24, 10, 23, 19, 31, 33, 21, 22, 27, 11, 6, 14, 26, 36, 42, 34, 9, 15, 43, 40, 0, 8, 32, 38, 29, 44, 39, 37, 12, 18, 16, 30, 17, 41, 48, 46, 47, 35, 28, 45, 25, 13, 7, 5]
  invFun := fromArray #[25, 4, 2, 0, 3, 48, 15, 47, 26, 21, 6, 14, 33, 46, 16, 22, 35, 37, 34, 8, 1, 11, 12, 7, 5, 45, 17, 13, 43, 29, 36, 9, 27, 10, 20, 42, 18, 32, 28, 31, 24, 38, 19, 23, 30, 44, 40, 41, 39]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified49 : Witness 49 := by
  refine ⟨path49, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path50 : Equiv.Perm (Fin 50) where
  toFun := fromArray #[3, 4, 1, 16, 17, 37, 41, 9, 12, 31, 6, 46, 48, 45, 49, 29, 47, 11, 14, 10, 8, 40, 39, 13, 18, 44, 23, 15, 27, 19, 42, 24, 26, 35, 20, 38, 30, 43, 36, 28, 25, 21, 22, 32, 2, 0, 34, 33, 5, 7]
  invFun := fromArray #[45, 2, 44, 0, 1, 48, 10, 49, 20, 7, 19, 17, 8, 23, 18, 27, 3, 4, 24, 29, 34, 41, 42, 26, 31, 40, 32, 28, 39, 15, 36, 9, 43, 47, 46, 33, 38, 5, 35, 22, 21, 6, 30, 37, 25, 13, 11, 16, 12, 14]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified50 : Witness 50 := by
  refine ⟨path50, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path51 : Equiv.Perm (Fin 51) where
  toFun := fromArray #[3, 13, 21, 22, 36, 25, 9, 37, 33, 42, 43, 31, 39, 15, 12, 18, 16, 34, 49, 45, 28, 0, 8, 38, 24, 10, 19, 27, 48, 46, 50, 47, 44, 32, 14, 26, 2, 4, 1, 29, 41, 17, 11, 20, 6, 30, 23, 35, 40, 7, 5]
  invFun := fromArray #[21, 38, 36, 0, 37, 50, 44, 49, 22, 6, 25, 42, 14, 1, 34, 13, 16, 41, 15, 26, 43, 2, 3, 46, 24, 5, 35, 27, 20, 39, 45, 11, 33, 8, 17, 47, 4, 7, 23, 12, 48, 40, 9, 10, 32, 19, 29, 31, 28, 18, 30]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified51 : Witness 51 := by
  refine ⟨path51, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path52 : Equiv.Perm (Fin 52) where
  toFun := fromArray #[3, 4, 14, 38, 24, 39, 37, 1, 29, 49, 51, 45, 43, 30, 40, 8, 12, 18, 25, 33, 28, 35, 23, 10, 9, 15, 34, 44, 26, 42, 36, 19, 13, 27, 31, 47, 11, 17, 41, 21, 22, 20, 50, 48, 46, 32, 16, 6, 2, 0, 5, 7]
  invFun := fromArray #[49, 7, 48, 0, 1, 50, 47, 51, 15, 24, 23, 36, 16, 32, 2, 25, 46, 37, 17, 31, 41, 39, 40, 22, 4, 18, 28, 33, 20, 8, 13, 34, 45, 19, 26, 21, 30, 6, 3, 5, 14, 38, 29, 12, 27, 11, 44, 35, 43, 9, 42, 10]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified52 : Witness 52 := by
  refine ⟨path52, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path53 : Equiv.Perm (Fin 53) where
  toFun := fromArray #[3, 39, 24, 40, 0, 28, 6, 32, 16, 1, 17, 14, 41, 37, 33, 25, 45, 48, 49, 30, 43, 35, 15, 18, 20, 11, 27, 23, 19, 10, 9, 29, 26, 38, 8, 2, 4, 13, 21, 22, 31, 51, 46, 36, 42, 44, 47, 50, 52, 34, 12, 7, 5]
  invFun := fromArray #[4, 9, 35, 0, 36, 52, 6, 51, 34, 30, 29, 25, 50, 37, 11, 22, 8, 10, 23, 28, 24, 38, 39, 27, 2, 15, 32, 26, 5, 31, 19, 40, 7, 14, 49, 21, 43, 13, 33, 1, 3, 12, 44, 20, 45, 16, 42, 46, 17, 18, 47, 41, 48]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified53 : Witness 53 := by
  refine ⟨path53, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path54 : Equiv.Perm (Fin 54) where
  toFun := fromArray #[3, 4, 1, 13, 24, 18, 12, 2, 0, 30, 34, 36, 25, 37, 41, 21, 22, 9, 29, 32, 20, 10, 8, 26, 6, 11, 27, 51, 43, 35, 48, 49, 39, 50, 53, 45, 52, 42, 19, 15, 33, 28, 38, 40, 23, 44, 31, 47, 46, 16, 17, 14, 5, 7]
  invFun := fromArray #[8, 2, 7, 0, 1, 52, 24, 53, 22, 17, 21, 25, 6, 3, 51, 39, 49, 50, 5, 38, 20, 15, 16, 44, 4, 12, 23, 26, 41, 18, 9, 46, 19, 40, 10, 29, 11, 13, 42, 32, 43, 14, 37, 28, 45, 35, 48, 47, 30, 31, 33, 27, 36, 34]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified54 : Witness 54 := by
  refine ⟨path54, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path55 : Equiv.Perm (Fin 55) where
  toFun := fromArray #[3, 0, 8, 14, 26, 47, 35, 20, 44, 22, 11, 23, 30, 24, 10, 9, 40, 12, 31, 19, 15, 39, 43, 18, 16, 27, 51, 46, 21, 29, 2, 4, 38, 32, 50, 53, 49, 33, 28, 42, 36, 52, 34, 45, 13, 25, 48, 54, 37, 41, 17, 1, 6, 7, 5]
  invFun := fromArray #[1, 51, 30, 0, 31, 54, 52, 53, 2, 15, 14, 10, 17, 44, 3, 20, 24, 50, 23, 19, 7, 28, 9, 11, 13, 45, 4, 25, 38, 29, 12, 18, 33, 37, 42, 6, 40, 48, 32, 21, 16, 49, 39, 22, 8, 43, 27, 5, 46, 36, 34, 26, 41, 35, 47]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified55 : Witness 55 := by
  refine ⟨path55, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path56 : Equiv.Perm (Fin 56) where
  toFun := fromArray #[3, 4, 30, 14, 24, 44, 34, 16, 52, 36, 18, 50, 8, 32, 11, 29, 39, 27, 55, 45, 53, 25, 1, 31, 17, 41, 49, 51, 47, 42, 12, 28, 35, 23, 38, 10, 9, 37, 26, 20, 33, 19, 13, 21, 22, 15, 43, 46, 54, 40, 48, 6, 2, 0, 5, 7]
  invFun := fromArray #[53, 22, 52, 0, 1, 54, 51, 55, 12, 36, 35, 14, 30, 42, 3, 45, 7, 24, 10, 41, 39, 43, 44, 33, 4, 21, 38, 17, 31, 15, 2, 23, 13, 40, 6, 32, 9, 37, 34, 16, 49, 25, 29, 46, 5, 19, 47, 28, 50, 26, 11, 27, 8, 20, 48, 18]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified56 : Witness 56 := by
  refine ⟨path56, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path57 : Equiv.Perm (Fin 57) where
  toFun := fromArray #[3, 11, 35, 18, 16, 39, 31, 33, 21, 25, 29, 53, 41, 38, 32, 56, 54, 37, 49, 45, 9, 40, 48, 46, 43, 24, 10, 23, 14, 26, 2, 4, 1, 6, 19, 27, 15, 22, 51, 55, 30, 52, 44, 50, 20, 34, 12, 28, 36, 47, 42, 0, 8, 17, 13, 7, 5]
  invFun := fromArray #[51, 32, 30, 0, 31, 56, 33, 55, 52, 20, 26, 1, 46, 54, 28, 36, 4, 53, 3, 34, 44, 8, 37, 27, 25, 9, 29, 35, 47, 10, 40, 6, 14, 7, 45, 2, 48, 17, 13, 5, 21, 12, 50, 24, 42, 19, 23, 49, 22, 18, 43, 38, 41, 11, 16, 39, 15]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified57 : Witness 57 := by
  refine ⟨path57, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path58 : Equiv.Perm (Fin 58) where
  toFun := fromArray #[3, 4, 1, 17, 49, 57, 21, 22, 31, 48, 14, 44, 24, 25, 36, 39, 13, 40, 9, 6, 15, 55, 51, 46, 20, 10, 8, 42, 56, 41, 27, 52, 45, 30, 16, 37, 54, 34, 18, 26, 35, 32, 38, 11, 29, 47, 43, 53, 33, 19, 12, 28, 50, 23, 2, 0, 5, 7]
  invFun := fromArray #[55, 2, 54, 0, 1, 56, 19, 57, 26, 18, 25, 43, 50, 16, 10, 20, 34, 3, 38, 49, 24, 6, 7, 53, 12, 13, 39, 30, 51, 44, 33, 8, 41, 48, 37, 40, 14, 35, 42, 15, 17, 29, 27, 46, 11, 32, 23, 45, 9, 4, 52, 22, 31, 47, 36, 21, 28, 5]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified58 : Witness 58 := by
  refine ⟨path58, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path59 : Equiv.Perm (Fin 59) where
  toFun := fromArray #[3, 10, 9, 21, 33, 1, 6, 30, 55, 38, 50, 18, 16, 34, 52, 36, 27, 43, 31, 54, 25, 53, 49, 45, 57, 58, 48, 19, 14, 40, 0, 8, 15, 37, 13, 39, 11, 26, 2, 4, 20, 17, 41, 23, 35, 47, 29, 56, 44, 32, 51, 22, 46, 24, 42, 28, 12, 7, 5]
  invFun := fromArray #[30, 5, 38, 0, 39, 58, 6, 57, 31, 2, 1, 36, 56, 34, 28, 32, 12, 41, 11, 27, 40, 3, 51, 43, 53, 20, 37, 16, 55, 46, 7, 18, 49, 4, 13, 44, 15, 33, 9, 35, 29, 42, 54, 17, 48, 23, 52, 45, 26, 22, 10, 50, 14, 21, 19, 8, 47, 24, 25]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified59 : Witness 59 := by
  refine ⟨path59, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path60 : Equiv.Perm (Fin 60) where
  toFun := fromArray #[3, 4, 1, 10, 8, 35, 56, 42, 13, 49, 33, 52, 58, 20, 17, 57, 45, 37, 6, 9, 25, 24, 44, 18, 29, 41, 34, 28, 30, 46, 15, 40, 54, 39, 31, 16, 12, 21, 22, 48, 55, 23, 43, 59, 47, 32, 14, 38, 53, 50, 26, 11, 51, 19, 27, 36, 2, 0, 5, 7]
  invFun := fromArray #[57, 2, 56, 0, 1, 58, 18, 59, 4, 19, 3, 51, 36, 8, 46, 30, 35, 14, 23, 53, 13, 37, 38, 41, 21, 20, 50, 54, 27, 24, 28, 34, 45, 10, 26, 5, 55, 17, 47, 33, 31, 25, 7, 42, 22, 16, 29, 44, 39, 9, 49, 52, 11, 48, 32, 40, 6, 15, 12, 43]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified60 : Witness 60 := by
  refine ⟨path60, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path61 : Equiv.Perm (Fin 61) where
  toFun := fromArray #[3, 18, 20, 33, 0, 12, 42, 44, 9, 21, 22, 54, 46, 57, 49, 45, 52, 16, 10, 40, 23, 19, 51, 31, 11, 47, 14, 8, 2, 4, 1, 13, 30, 43, 27, 39, 24, 29, 41, 53, 37, 26, 56, 32, 17, 6, 38, 59, 35, 48, 28, 60, 34, 36, 25, 50, 58, 55, 15, 7, 5]
  invFun := fromArray #[4, 30, 28, 0, 29, 60, 45, 59, 27, 8, 18, 24, 5, 31, 26, 58, 17, 44, 1, 21, 2, 9, 10, 20, 36, 54, 41, 34, 50, 37, 32, 23, 43, 3, 52, 48, 53, 40, 46, 35, 19, 38, 6, 33, 7, 15, 12, 25, 49, 14, 55, 22, 16, 39, 11, 57, 42, 13, 56, 47, 51]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified61 : Witness 61 := by
  refine ⟨path61, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path62 : Equiv.Perm (Fin 62) where
  toFun := fromArray #[3, 4, 46, 6, 2, 0, 52, 61, 56, 20, 50, 58, 27, 51, 59, 44, 23, 38, 24, 30, 8, 25, 43, 39, 15, 19, 42, 48, 49, 21, 22, 41, 29, 53, 40, 54, 28, 16, 17, 14, 32, 11, 55, 31, 60, 26, 47, 36, 34, 33, 10, 9, 12, 1, 45, 57, 37, 13, 18, 35, 5, 7]
  invFun := fromArray #[5, 53, 4, 0, 1, 60, 3, 61, 20, 51, 50, 41, 52, 57, 39, 24, 37, 38, 58, 25, 9, 29, 30, 16, 18, 21, 45, 12, 36, 32, 19, 43, 40, 49, 48, 59, 47, 56, 17, 23, 34, 31, 26, 22, 15, 54, 2, 46, 27, 28, 10, 13, 6, 33, 35, 42, 8, 55, 11, 14, 44, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified62 : Witness 62 := by
  refine ⟨path62, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path63 : Equiv.Perm (Fin 63) where
  toFun := fromArray #[3, 30, 12, 15, 31, 1, 29, 41, 52, 61, 45, 55, 59, 35, 19, 51, 43, 42, 46, 27, 11, 44, 26, 36, 17, 37, 16, 0, 33, 10, 9, 6, 28, 32, 24, 25, 53, 13, 21, 22, 56, 62, 60, 50, 48, 40, 58, 39, 54, 34, 57, 49, 18, 20, 8, 2, 4, 14, 38, 23, 47, 7, 5]
  invFun := fromArray #[27, 5, 55, 0, 56, 62, 31, 61, 54, 30, 29, 20, 2, 37, 57, 3, 26, 24, 52, 14, 53, 38, 39, 59, 34, 35, 22, 19, 32, 6, 1, 4, 33, 28, 49, 13, 23, 25, 58, 47, 45, 7, 17, 16, 21, 10, 18, 60, 44, 51, 43, 15, 8, 36, 48, 11, 40, 50, 46, 12, 42, 9, 41]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified63 : Witness 63 := by
  refine ⟨path63, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path64 : Equiv.Perm (Fin 64) where
  toFun := fromArray #[3, 4, 26, 18, 28, 32, 12, 19, 35, 11, 27, 43, 47, 14, 30, 8, 23, 53, 45, 10, 9, 40, 50, 58, 48, 16, 17, 6, 2, 0, 20, 38, 59, 51, 46, 1, 61, 49, 41, 62, 60, 54, 37, 63, 15, 39, 36, 57, 31, 55, 21, 22, 34, 44, 56, 52, 42, 24, 29, 13, 33, 25, 5, 7]
  invFun := fromArray #[29, 35, 28, 0, 1, 62, 27, 63, 15, 20, 19, 9, 6, 59, 13, 44, 25, 26, 3, 7, 30, 50, 51, 16, 57, 61, 2, 10, 4, 58, 14, 48, 5, 60, 52, 8, 46, 42, 31, 45, 21, 38, 56, 11, 53, 18, 34, 12, 24, 37, 22, 33, 55, 17, 41, 49, 54, 47, 23, 32, 40, 36, 39, 43]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified64 : Witness 64 := by
  refine ⟨path64, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path65 : Equiv.Perm (Fin 65) where
  toFun := fromArray #[3, 43, 15, 51, 28, 25, 8, 2, 4, 44, 0, 38, 45, 13, 17, 32, 30, 58, 6, 19, 31, 55, 21, 22, 1, 12, 42, 61, 49, 29, 62, 53, 35, 50, 52, 18, 20, 47, 27, 23, 14, 40, 54, 48, 16, 60, 10, 9, 24, 64, 33, 46, 37, 63, 34, 56, 26, 59, 39, 11, 41, 57, 36, 7, 5]
  invFun := fromArray #[10, 24, 7, 0, 8, 64, 18, 63, 6, 47, 46, 59, 25, 13, 40, 2, 44, 14, 35, 19, 36, 22, 23, 39, 48, 5, 56, 38, 4, 29, 16, 20, 15, 50, 54, 32, 62, 52, 11, 58, 41, 60, 26, 1, 9, 12, 51, 37, 43, 28, 33, 3, 34, 31, 42, 21, 55, 61, 17, 57, 45, 27, 30, 53, 49]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified65 : Witness 65 := by
  refine ⟨path65, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path66 : Equiv.Perm (Fin 66) where
  toFun := fromArray #[3, 4, 1, 13, 25, 37, 61, 65, 52, 54, 40, 48, 58, 55, 15, 39, 31, 36, 53, 50, 60, 38, 20, 14, 49, 9, 46, 57, 32, 62, 56, 44, 64, 45, 30, 28, 2, 0, 10, 8, 16, 17, 33, 29, 18, 12, 21, 22, 6, 24, 42, 26, 59, 51, 43, 63, 34, 41, 47, 11, 19, 35, 27, 23, 5, 7]
  invFun := fromArray #[37, 2, 36, 0, 1, 64, 48, 65, 39, 25, 38, 59, 45, 3, 23, 14, 40, 41, 44, 60, 22, 46, 47, 63, 49, 4, 51, 62, 35, 43, 34, 16, 28, 42, 56, 61, 17, 5, 21, 15, 10, 57, 50, 54, 31, 33, 26, 58, 11, 24, 19, 53, 8, 18, 9, 13, 30, 27, 12, 52, 20, 6, 29, 55, 32, 7]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified66 : Witness 66 := by
  refine ⟨path66, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path67 : Equiv.Perm (Fin 67) where
  toFun := fromArray #[3, 34, 28, 60, 55, 15, 52, 39, 11, 35, 62, 66, 43, 20, 13, 33, 53, 29, 25, 0, 8, 32, 41, 1, 6, 40, 22, 2, 4, 31, 54, 56, 23, 65, 49, 48, 19, 27, 36, 18, 16, 37, 21, 26, 12, 44, 58, 42, 10, 9, 57, 46, 64, 30, 38, 24, 51, 59, 50, 63, 47, 14, 17, 45, 61, 7, 5]
  invFun := fromArray #[19, 23, 27, 0, 28, 66, 24, 65, 20, 49, 48, 8, 44, 14, 61, 5, 40, 62, 39, 36, 13, 42, 26, 32, 55, 18, 43, 37, 2, 17, 53, 29, 21, 15, 1, 9, 38, 41, 54, 7, 25, 22, 47, 12, 45, 63, 51, 60, 35, 34, 58, 56, 6, 16, 30, 4, 31, 50, 46, 57, 3, 64, 10, 59, 52, 33, 11]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified67 : Witness 67 := by
  refine ⟨path67, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path68 : Equiv.Perm (Fin 68) where
  toFun := fromArray #[3, 4, 42, 18, 50, 41, 49, 37, 21, 22, 12, 34, 40, 46, 29, 44, 11, 27, 15, 51, 43, 31, 55, 67, 39, 58, 54, 52, 60, 66, 57, 13, 33, 65, 45, 17, 23, 59, 19, 35, 47, 63, 61, 36, 26, 32, 8, 56, 62, 38, 24, 25, 30, 14, 20, 53, 64, 48, 16, 1, 28, 10, 9, 6, 2, 0, 5, 7]
  invFun := fromArray #[65, 59, 64, 0, 1, 66, 63, 67, 46, 62, 61, 16, 10, 31, 53, 18, 58, 35, 3, 38, 54, 8, 9, 36, 50, 51, 44, 17, 60, 14, 52, 21, 45, 32, 11, 39, 43, 7, 49, 24, 12, 5, 2, 20, 15, 34, 13, 40, 57, 6, 4, 19, 27, 55, 26, 22, 47, 30, 25, 37, 28, 42, 48, 41, 56, 33, 29, 23]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified68 : Witness 68 := by
  refine ⟨path68, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path69 : Equiv.Perm (Fin 69) where
  toFun := fromArray #[3, 19, 51, 37, 21, 22, 40, 12, 6, 60, 58, 39, 49, 9, 57, 67, 42, 24, 54, 64, 46, 66, 34, 28, 30, 17, 45, 23, 59, 35, 11, 44, 56, 14, 29, 53, 65, 62, 26, 41, 48, 10, 27, 31, 18, 55, 43, 20, 38, 68, 32, 50, 63, 47, 61, 52, 36, 16, 25, 0, 8, 2, 4, 1, 13, 33, 15, 7, 5]
  invFun := fromArray #[59, 63, 61, 0, 62, 68, 8, 67, 60, 13, 41, 30, 7, 64, 33, 66, 57, 25, 44, 1, 47, 4, 5, 27, 17, 58, 38, 42, 23, 34, 24, 43, 50, 65, 22, 29, 56, 3, 48, 11, 6, 39, 16, 46, 31, 26, 20, 53, 40, 12, 51, 2, 55, 35, 18, 45, 32, 14, 10, 28, 9, 54, 37, 52, 19, 36, 21, 15, 49]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified69 : Witness 69 := by
  refine ⟨path69, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path70 : Equiv.Perm (Fin 70) where
  toFun := fromArray #[3, 4, 1, 6, 46, 27, 11, 23, 53, 44, 14, 35, 43, 20, 38, 68, 50, 63, 67, 69, 65, 59, 55, 51, 52, 66, 34, 45, 57, 31, 47, 29, 37, 13, 39, 22, 60, 18, 15, 40, 58, 16, 17, 41, 21, 61, 25, 19, 33, 42, 12, 54, 24, 32, 2, 0, 9, 49, 48, 30, 64, 36, 28, 10, 8, 56, 62, 26, 5, 7]
  invFun := fromArray #[55, 2, 54, 0, 1, 68, 3, 69, 64, 56, 63, 6, 50, 33, 10, 38, 41, 42, 37, 47, 13, 44, 35, 7, 52, 46, 67, 5, 62, 31, 59, 29, 53, 48, 26, 11, 61, 32, 14, 34, 39, 43, 49, 12, 9, 27, 4, 30, 58, 57, 16, 23, 24, 8, 51, 22, 65, 28, 40, 21, 36, 45, 66, 17, 60, 20, 25, 18, 15, 19]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified70 : Witness 70 := by
  refine ⟨path70, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

private def path71 : Equiv.Perm (Fin 71) where
  toFun := fromArray #[3, 13, 29, 33, 1, 6, 34, 26, 17, 38, 48, 69, 52, 12, 24, 36, 40, 70, 61, 21, 55, 51, 27, 35, 56, 67, 19, 11, 50, 25, 16, 46, 15, 60, 62, 65, 68, 47, 39, 14, 32, 28, 22, 30, 8, 2, 4, 45, 43, 59, 63, 37, 10, 9, 44, 18, 20, 41, 53, 57, 49, 0, 64, 58, 54, 42, 66, 31, 23, 7, 5]
  invFun := fromArray #[61, 4, 45, 0, 46, 70, 5, 69, 44, 53, 52, 27, 13, 1, 39, 32, 30, 8, 55, 26, 56, 19, 42, 68, 14, 29, 7, 22, 41, 2, 43, 67, 40, 3, 6, 23, 15, 51, 9, 38, 16, 57, 65, 48, 54, 47, 31, 37, 10, 60, 28, 21, 12, 58, 64, 20, 24, 59, 63, 49, 33, 18, 34, 50, 62, 35, 66, 25, 36, 11, 17]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem verified71 : Witness 71 := by
  refine ⟨path71, ?_, ?_⟩
  · decide +kernel
  · rw [partialSum_eq]
    decide +kernel

theorem verified_range (n : ℕ) (lo : 37 ≤ n) (hi : n ≤ 71) : Witness n := by
  interval_cases n
  · exact verified37
  · exact verified38
  · exact verified39
  · exact verified40
  · exact verified41
  · exact verified42
  · exact verified43
  · exact verified44
  · exact verified45
  · exact verified46
  · exact verified47
  · exact verified48
  · exact verified49
  · exact verified50
  · exact verified51
  · exact verified52
  · exact verified53
  · exact verified54
  · exact verified55
  · exact verified56
  · exact verified57
  · exact verified58
  · exact verified59
  · exact verified60
  · exact verified61
  · exact verified62
  · exact verified63
  · exact verified64
  · exact verified65
  · exact verified66
  · exact verified67
  · exact verified68
  · exact verified69
  · exact verified70
  · exact verified71

#print axioms verified_range

end SunSquareWitnesses
