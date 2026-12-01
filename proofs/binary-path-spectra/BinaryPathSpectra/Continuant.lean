import Mathlib

/-!
The matrix definition and its two Laplace expansions are adapted from CydeWeys's
Left to Solve contributions for MO 514920, PRs 121861 and 121947 (Apache-2.0).
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
The two-step determinant recurrence is public here so that the counting argument
can reuse it. The references and commit hashes appear in PRIOR-WORK.md.
-/
namespace BinaryPathSpectra
open Matrix Polynomial

/-- The `n × n` symmetric tridiagonal matrix `H_b` associated with a binary list `b`,
having `b_i ∈ {0, 1}` on the main diagonal and `1` on the super- and subdiagonals. -/
def tridiagMat (b : List Bool) : Matrix (Fin b.length) (Fin b.length) ℤ :=
  fun i j =>
    if i = j then (if b[i] then 1 else 0)
    else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1
    else 0

/-- `distinctCharpolyCount n` is `a_n`, the number of distinct characteristic polynomials
of `H_b` as `b` ranges over `{0, 1}^n`. -/
noncomputable def distinctCharpolyCount (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n → Bool)).image fun b =>
    (tridiagMat (List.ofFn b)).charpoly).card

def bitVal (b : Bool) : ℤ := if b then 1 else 0

private theorem tridiagMat_charmatrix_submatrix_succ (c : Bool) (cs : List Bool) :
    (tridiagMat (c :: cs)).charmatrix.submatrix Fin.succ Fin.succ =
      (tridiagMat cs).charmatrix := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.submatrix_apply, Matrix.charmatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp [tridiagMat]
  · have h1 : (i.succ : Fin (cs.length + 1)) ≠ j.succ := (Fin.succ_injective _).ne hij
    simp [tridiagMat, hij, h1]

private theorem tridiagMat_charmatrix_submatrix_succ_one (c d : Bool) (rest : List Bool) :
    ((tridiagMat (c :: d :: rest)).charmatrix.submatrix Fin.succ
      ((1 : Fin (rest.length + 2)).succAbove)).submatrix Fin.succ Fin.succ =
      (tridiagMat rest).charmatrix := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.submatrix_apply, Matrix.charmatrix_apply]
  have hs1 : (1 : Fin (rest.length + 2)).succAbove j.succ = j.succ.succ := by
    apply Fin.succAbove_of_le_castSucc
    simp [Fin.le_def]
  rw [hs1]
  by_cases hij : i = j
  · subst hij
    simp [tridiagMat]
  · have h1 : (i.succ.succ : Fin (rest.length + 2)) ≠ j.succ.succ := by
      intro h
      exact hij (Fin.succ_injective _ (Fin.succ_injective _ h))
    simp [tridiagMat, hij, h1]

theorem charpoly_tridiagMat_cons_cons (c d : Bool) (rest : List Bool) :
    (tridiagMat (c :: d :: rest)).charpoly =
      (X - C (bitVal c)) * (tridiagMat (d :: rest)).charpoly - (tridiagMat rest).charpoly := by
  dsimp only [Matrix.charpoly]
  rw [Matrix.det_succ_row_zero]
  let M := (tridiagMat (c :: d :: rest)).charmatrix
  change ∑ j : Fin (rest.length + 2),
      (-1 : ℤ[X]) ^ (j : ℕ) * M 0 j * (M.submatrix Fin.succ j.succAbove).det =
      (X - C (bitVal c)) * (tridiagMat (d :: rest)).charmatrix.det -
        (tridiagMat rest).charmatrix.det
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest_zero : ∑ k : Fin rest.length,
      (-1 : ℤ[X]) ^ ((k.succ.succ : Fin (rest.length + 2)) : ℕ) *
        M 0 k.succ.succ * (M.submatrix Fin.succ k.succ.succ.succAbove).det = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have hM0 : M 0 k.succ.succ = 0 := by
      simp only [M, Matrix.charmatrix_apply, Matrix.diagonal_apply, tridiagMat]
      split_ifs <;> simp_all [Fin.ext_iff]
    simp [hM0]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero,
    Fin.val_succ, zero_add, pow_one, neg_mul]
  have hM00 : M 0 0 = X - C (bitVal c) := by
    dsimp only [M]
    rw [Matrix.charmatrix_apply]
    simp [tridiagMat, bitVal]
    cases c <;> simp
  have hM01 : M 0 ((0 : Fin (rest.length + 1)).succ) = -1 := by
    dsimp only [M]
    rw [Matrix.charmatrix_apply, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero 0).symm]
    simp [tridiagMat]
  have hdet0 : (M.submatrix Fin.succ Fin.succ).det = (tridiagMat (d :: rest)).charmatrix.det :=
    congrArg Matrix.det (tridiagMat_charmatrix_submatrix_succ c (d :: rest))
  let N := M.submatrix Fin.succ ((0 : Fin (rest.length + 1)).succ.succAbove)
  have hdet1 : N.det = -(tridiagMat rest).charmatrix.det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hcol0 : ∑ k : Fin rest.length,
        (-1 : ℤ[X]) ^ (k.succ : ℕ) * N k.succ 0 * (N.submatrix k.succ.succAbove Fin.succ).det = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hN : N k.succ 0 = 0 := by
        dsimp only [N, M]
        rw [Matrix.submatrix_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply_ne]
        · simp [tridiagMat, Fin.succAbove]
        · simp [Fin.ext_iff, Fin.succAbove]
      simp [hN]
    have hN00 : N 0 0 = -1 := by
      dsimp only [N, M]
      rw [Matrix.submatrix_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply_ne]
      · simp [tridiagMat, Fin.succAbove]
      · simp [Fin.succAbove]
    have hNsub : (N.submatrix Fin.succ Fin.succ).det = (tridiagMat rest).charmatrix.det :=
      congrArg Matrix.det (tridiagMat_charmatrix_submatrix_succ_one c d rest)
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    rw [hN00, hNsub, hcol0]
    ring
  rw [hM00, hdet0, hM01]
  have hN_eq : M.submatrix Fin.succ ((0 : Fin (rest.length + 1)).succ).succAbove = N := rfl
  simp only [Fin.val_succ] at hrest_zero
  rw [hN_eq, hdet1, hrest_zero]
  ring

end BinaryPathSpectra
