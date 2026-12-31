import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
import KPClusterInertia.Defs

namespace KPClusterInertia

open Matrix BigOperators

private lemma expKernel_castSucc {k : ℕ} (s : Fin (k + 2) → ℝ) (h : ℝ)
    (i j : Fin (k + 1)) :
    expKernel (k + 1) s h i.castSucc j.castSucc =
      expKernel k (fun m => s m.castSucc) h i j := rfl

private lemma expKernel_last_right {k : ℕ} (s : Fin (k + 2) → ℝ) (hs : StrictMono s)
    (h : ℝ) (i : Fin (k + 1)) :
    expKernel (k + 1) s h i.castSucc (Fin.last (k + 1)) =
      Real.exp (-h * (s (Fin.last (k + 1)) - s (Fin.last k).castSucc)) *
        expKernel k (fun m => s m.castSucc) h i (Fin.last k) := by
  have h1 : s i.castSucc ≤ s (Fin.last k).castSucc :=
    hs.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))
  have h2 : s (Fin.last k).castSucc < s (Fin.last (k + 1)) :=
    hs (Fin.castSucc_lt_last (Fin.last k))
  have h3 : s i.castSucc < s (Fin.last (k + 1)) := lt_of_le_of_lt h1 h2
  simp only [expKernel]
  rw [abs_of_neg (sub_neg.mpr h3), abs_of_nonpos (sub_nonpos.mpr h1)]
  rw [← Real.exp_add]
  congr 1
  ring

private lemma expKernel_last_left {k : ℕ} (s : Fin (k + 2) → ℝ) (hs : StrictMono s)
    (h : ℝ) (j : Fin (k + 1)) :
    expKernel (k + 1) s h (Fin.last (k + 1)) j.castSucc =
      Real.exp (-h * (s (Fin.last (k + 1)) - s (Fin.last k).castSucc)) *
        expKernel k (fun m => s m.castSucc) h (Fin.last k) j := by
  have h1 : s j.castSucc ≤ s (Fin.last k).castSucc :=
    hs.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))
  have h2 : s (Fin.last k).castSucc < s (Fin.last (k + 1)) :=
    hs (Fin.castSucc_lt_last (Fin.last k))
  have h3 : s j.castSucc < s (Fin.last (k + 1)) := lt_of_le_of_lt h1 h2
  simp only [expKernel]
  rw [abs_of_pos (sub_pos.mpr h3), abs_of_nonneg (sub_nonneg.mpr h1)]
  rw [← Real.exp_add]
  congr 1
  ring

private lemma expKernel_last_last {k : ℕ} (s : Fin (k + 2) → ℝ) (h : ℝ) :
    expKernel (k + 1) s h (Fin.last (k + 1)) (Fin.last (k + 1)) = 1 := by
  simp [expKernel]

private lemma expInvMat_last_last (k : ℕ) (s : Fin (k + 2) → ℝ) (h : ℝ) :
    expInvMat (k + 1) s h (Fin.last (k + 1)) (Fin.last (k + 1)) =
      1 / (1 - (Real.exp (-h * (s (Fin.last (k + 1)) - s (Fin.last k).castSucc))) ^ 2) := by
  simp [expInvMat]

private lemma expInvMat_last_castSucc (k : ℕ) (s : Fin (k + 2) → ℝ) (h : ℝ) (j' : Fin (k + 1)) :
    expInvMat (k + 1) s h (Fin.last (k + 1)) j'.castSucc =
      if j' = Fin.last k then
        -Real.exp (-h * (s (Fin.last (k + 1)) - s (Fin.last k).castSucc)) *
          (1 / (1 - (Real.exp (-h * (s (Fin.last (k + 1)) - s (Fin.last k).castSucc))) ^ 2))
      else 0 := by
  simp [expInvMat]

private lemma expInvMat_castSucc_last (k : ℕ) (s : Fin (k + 2) → ℝ) (h : ℝ) (i' : Fin (k + 1)) :
    expInvMat (k + 1) s h i'.castSucc (Fin.last (k + 1)) =
      if i' = Fin.last k then
        -Real.exp (-h * (s (Fin.last (k + 1)) - s (Fin.last k).castSucc)) *
          (1 / (1 - (Real.exp (-h * (s (Fin.last (k + 1)) - s (Fin.last k).castSucc))) ^ 2))
      else 0 := by
  simp [expInvMat]

private lemma expInvMat_castSucc_castSucc (k : ℕ) (s : Fin (k + 2) → ℝ) (h : ℝ)
    (i' j' : Fin (k + 1)) :
    expInvMat (k + 1) s h i'.castSucc j'.castSucc =
      expInvMat k (fun m => s m.castSucc) h i' j' +
        if i' = Fin.last k ∧ j' = Fin.last k then
          (Real.exp (-h * (s (Fin.last (k + 1)) - s (Fin.last k).castSucc))) ^ 2 *
            (1 / (1 - (Real.exp (-h * (s (Fin.last (k + 1)) - s (Fin.last k).castSucc))) ^ 2))
        else 0 := by
  simp [expInvMat]

private lemma one_sub_rho_sq_ne_zero {k : ℕ} (s : Fin (k + 2) → ℝ) (hs : StrictMono s)
    {h : ℝ} (hh : 0 < h) :
    1 - (Real.exp (-h * (s (Fin.last (k + 1)) - s (Fin.last k).castSucc))) ^ 2 ≠ 0 := by
  have hd : 0 < s (Fin.last (k + 1)) - s (Fin.last k).castSucc :=
    sub_pos.mpr (hs (Fin.castSucc_lt_last (Fin.last k)))
  have hneg : -h * (s (Fin.last (k + 1)) - s (Fin.last k).castSucc) < 0 := by nlinarith
  have hlt : Real.exp (-h * (s (Fin.last (k + 1)) - s (Fin.last k).castSucc)) < 1 :=
    Real.exp_lt_one_iff.mpr hneg
  have hpos : 0 < Real.exp (-h * (s (Fin.last (k + 1)) - s (Fin.last k).castSucc)) :=
    Real.exp_pos _
  nlinarith

private lemma expInvMat_symm : ∀ (k : ℕ) (s : Fin (k + 1) → ℝ) (h : ℝ),
    (expInvMat k s h).IsSymm
  | 0, _, _ => isSymm_one
  | k + 1, s, h => by
    have ih := expInvMat_symm k (fun m => s m.castSucc) h
    ext i j
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp [expInvMat]
    · simp [expInvMat]
    · simp [expInvMat]
    · simp only [Matrix.transpose_apply, expInvMat_castSucc_castSucc]
      have hsym : expInvMat k (fun m => s m.castSucc) h j' i' =
          expInvMat k (fun m => s m.castSucc) h i' j' := by
        simpa [Matrix.IsSymm, Matrix.ext_iff] using congr_fun (congr_fun ih i') j'
      rw [hsym]
      by_cases h1 : i' = Fin.last k <;> by_cases h2 : j' = Fin.last k <;> simp [h1, h2]

private lemma expKernel_symm (k : ℕ) (s : Fin (k + 1) → ℝ) (h : ℝ) :
    (expKernel k s h).IsSymm := by
  ext i j
  simp [expKernel, abs_sub_comm]

private lemma expInvMat_mul_self : ∀ (k : ℕ) (s : Fin (k + 1) → ℝ), StrictMono s →
    ∀ h : ℝ, 0 < h → expInvMat k s h * expKernel k s h = 1
  | 0, s, _, h, _ => by
    ext i j
    fin_cases i; fin_cases j
    simp [expInvMat, expKernel]
  | k + 1, s, hs, h, hh => by
    let s' : Fin (k + 1) → ℝ := fun m => s m.castSucc
    have hs' : StrictMono s' := fun a b hab => hs (Fin.castSucc_lt_castSucc_iff.mpr hab)
    have ih := expInvMat_mul_self k s' hs' h hh
    let ρ : ℝ := Real.exp (-h * (s (Fin.last (k + 1)) - s (Fin.last k).castSucc))
    let w : ℝ := 1 / (1 - ρ ^ 2)
    have hw_den : 1 - ρ ^ 2 ≠ 0 := one_sub_rho_sq_ne_zero s hs hh
    have hmul : ∀ a b : Fin (k + 1),
        (∑ m : Fin (k + 1), expInvMat k s' h a m * expKernel k s' h m b) =
          if a = b then 1 else 0 := by
      intro a b
      have := congr_fun (congr_fun ih a) b
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    have hdiag : expKernel k s' h (Fin.last k) (Fin.last k) = 1 := by simp [expKernel]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply]
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
    · -- (last, last)
      rw [expInvMat_last_last]
      simp_rw [expInvMat_last_castSucc, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
      rw [expKernel_last_right s hs h (Fin.last k), expKernel_last_last, hdiag]
      change (-ρ * w) * (ρ * 1) + w * 1 = 1
      dsimp [w]
      field_simp [hw_den]
      ring
    · -- (last, castSucc j')
      have hne : Fin.last (k + 1) ≠ j'.castSucc := (Fin.castSucc_lt_last j').ne'
      simp only [hne, ↓reduceIte]
      simp_rw [expInvMat_last_castSucc, expInvMat_last_last, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial, expKernel_castSucc,
        expKernel_last_left s hs h j']
      change (-ρ * w) * expKernel k s' h (Fin.last k) j' +
          w * (ρ * expKernel k s' h (Fin.last k) j') = 0
      ring
    · -- (castSucc i', last)
      have hne : i'.castSucc ≠ Fin.last (k + 1) := (Fin.castSucc_lt_last i').ne
      simp only [hne, ↓reduceIte]
      simp_rw [expInvMat_castSucc_castSucc, expInvMat_castSucc_last, expKernel_last_right s hs h,
        expKernel_last_last, mul_one, add_mul]
      rw [Finset.sum_add_distrib]
      have hsum1 : (∑ x : Fin (k + 1),
          expInvMat k s' h i' x * (ρ * expKernel k s' h x (Fin.last k))) =
          ρ * (∑ x : Fin (k + 1), expInvMat k s' h i' x * expKernel k s' h x (Fin.last k)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      have hsum2 : (∑ x : Fin (k + 1),
          (if i' = Fin.last k ∧ x = Fin.last k then ρ ^ 2 * w else 0) *
            (ρ * expKernel k s' h x (Fin.last k))) =
          if i' = Fin.last k then ρ ^ 2 * w * ρ else 0 := by
        by_cases hi : i' = Fin.last k
        · rw [if_pos hi]
          simp_rw [hi, true_and, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial, hdiag, mul_one]
        · rw [if_neg hi]
          simp [hi]
      rw [hsum1, hsum2, hmul i' (Fin.last k)]
      by_cases hi : i' = Fin.last k
      · simp only [hi, ↓reduceIte]
        have h_alg : ρ + ρ ^ 2 * w * ρ + (-ρ * w) = 0 := by
          dsimp [w]
          field_simp [hw_den]
          ring
        change ρ * 1 + ρ ^ 2 * w * ρ + (-ρ * w) = 0
        linarith [h_alg]
      · simp only [hi, ↓reduceIte]
        ring
    · -- (castSucc i', castSucc j')
      simp only [Fin.castSucc_inj]
      simp_rw [expInvMat_castSucc_castSucc, expInvMat_castSucc_last, expKernel_castSucc,
        expKernel_last_left s hs h j', add_mul]
      rw [Finset.sum_add_distrib]
      have hsum2 : (∑ x : Fin (k + 1),
          (if i' = Fin.last k ∧ x = Fin.last k then ρ ^ 2 * w else 0) *
            expKernel k s' h x j') =
          if i' = Fin.last k then ρ ^ 2 * w * expKernel k s' h (Fin.last k) j' else 0 := by
        by_cases hi : i' = Fin.last k
        · rw [if_pos hi]
          simp_rw [hi, true_and, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]
        · rw [if_neg hi]
          simp [hi]
      rw [hsum2, hmul i' j']
      by_cases hi : i' = Fin.last k
      · simp only [hi, ↓reduceIte]
        change (if Fin.last k = j' then 1 else 0) + ρ ^ 2 * w * expKernel k s' h (Fin.last k) j' +
            (-ρ * w) * (ρ * expKernel k s' h (Fin.last k) j') = if Fin.last k = j' then 1 else 0
        ring
      · simp only [hi, ↓reduceIte]
        ring

private lemma expInvMat_tridiag : ∀ (k : ℕ) (s : Fin (k + 1) → ℝ) (h : ℝ)
    (i j : Fin (k + 1)), i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 → expInvMat k s h i j = 0
  | 0, _, _, i, j, hij => by
    fin_cases i; fin_cases j
    omega
  | k + 1, s, h, i, j, hij => by
    have ih := expInvMat_tridiag k (fun m => s m.castSucc) h
    revert hij
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
    · intro hij
      omega
    · intro hij
      rw [Fin.val_last, Fin.val_castSucc] at hij
      have hne : j' ≠ Fin.last k := by
        intro hjeq
        subst hjeq
        rw [Fin.val_last] at hij
        omega
      rw [expInvMat_last_castSucc, if_neg hne]
    · intro hij
      rw [Fin.val_last, Fin.val_castSucc] at hij
      have hne : i' ≠ Fin.last k := by
        intro hieq
        subst hieq
        rw [Fin.val_last] at hij
        omega
      rw [expInvMat_castSucc_last, if_neg hne]
    · intro hij
      rw [Fin.val_castSucc, Fin.val_castSucc] at hij
      have hij' : i'.1 + 1 < j'.1 ∨ j'.1 + 1 < i'.1 := hij
      have hne : ¬ (i' = Fin.last k ∧ j' = Fin.last k) := by
        rintro ⟨rfl, rfl⟩
        omega
      rw [expInvMat_castSucc_castSucc, if_neg hne, ih i' j' hij', add_zero]

private lemma expInvMat_quad : ∀ (k : ℕ) (s : Fin (k + 1) → ℝ), StrictMono s →
    ∀ h : ℝ, 0 < h → ∀ x : Fin (k + 1) → ℝ,
      x ⬝ᵥ (expInvMat k s h *ᵥ x) = expInvQuad k s h x
  | 0, s, _, h, _, x => by
    simp [dotProduct, Matrix.mulVec, expInvMat, expInvQuad]
    ring
  | k + 1, s, hs, h, hh, x => by
    let s' : Fin (k + 1) → ℝ := fun m => s m.castSucc
    let x' : Fin (k + 1) → ℝ := fun m => x m.castSucc
    have hs' : StrictMono s' := fun a b hab => hs (Fin.castSucc_lt_castSucc_iff.mpr hab)
    have ih := expInvMat_quad k s' hs' h hh x'
    let ρ : ℝ := Real.exp (-h * (s (Fin.last (k + 1)) - s (Fin.last k).castSucc))
    let w : ℝ := 1 / (1 - ρ ^ 2)
    have hw_den : 1 - ρ ^ 2 ≠ 0 := one_sub_rho_sq_ne_zero s hs hh
    have hquad_lhs : x ⬝ᵥ (expInvMat (k + 1) s h *ᵥ x) =
        x' ⬝ᵥ (expInvMat k s' h *ᵥ x') +
          (x (Fin.last (k + 1)) - ρ * x (Fin.last k).castSucc) ^ 2 / (1 - ρ ^ 2) := by
      simp only [dotProduct, Matrix.mulVec]
      rw [Fin.sum_univ_castSucc]
      have hlast : (∑ j : Fin (k + 2), expInvMat (k + 1) s h (Fin.last (k + 1)) j * x j) =
          -ρ * w * x (Fin.last k).castSucc + w * x (Fin.last (k + 1)) := by
        rw [Fin.sum_univ_castSucc]
        simp_rw [expInvMat_last_castSucc, expInvMat_last_last, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]
        rfl
      have hcast : ∀ i' : Fin (k + 1),
          (∑ j : Fin (k + 2), expInvMat (k + 1) s h i'.castSucc j * x j) =
            (∑ j' : Fin (k + 1), expInvMat k s' h i' j' * x' j') +
              (if i' = Fin.last k then ρ ^ 2 * w * x (Fin.last k).castSucc - ρ * w * x (Fin.last (k + 1)) else 0) := by
        intro i'
        rw [Fin.sum_univ_castSucc]
        simp_rw [expInvMat_castSucc_castSucc, expInvMat_castSucc_last, add_mul]
        rw [Finset.sum_add_distrib]
        have hsum_cast : (∑ j' : Fin (k + 1),
            (if i' = Fin.last k ∧ j' = Fin.last k then ρ ^ 2 * w else 0) * x j'.castSucc) =
            if i' = Fin.last k then ρ ^ 2 * w * x (Fin.last k).castSucc else 0 := by
          by_cases hi : i' = Fin.last k
          · rw [if_pos hi]
            simp_rw [hi, true_and, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]
          · rw [if_neg hi]
            simp [hi]
        rw [hsum_cast]
        by_cases hi : i' = Fin.last k
        · simp only [hi, ↓reduceIte]
          change (∑ j' : Fin (k + 1), expInvMat k s' h (Fin.last k) j' * x' j') +
              ρ ^ 2 * w * x (Fin.last k).castSucc + (-ρ * w) * x (Fin.last (k + 1)) =
            (∑ j' : Fin (k + 1), expInvMat k s' h (Fin.last k) j' * x' j') +
              (ρ ^ 2 * w * x (Fin.last k).castSucc - ρ * w * x (Fin.last (k + 1)))
          ring
        · simp only [hi, ↓reduceIte]
          ring
      simp_rw [hcast]
      rw [hlast]
      have hsplit : (∑ i' : Fin (k + 1), x i'.castSucc *
          ((∑ j' : Fin (k + 1), expInvMat k s' h i' j' * x' j') +
            (if i' = Fin.last k then ρ ^ 2 * w * x (Fin.last k).castSucc - ρ * w * x (Fin.last (k + 1)) else 0))) =
          (∑ i' : Fin (k + 1), x' i' * (∑ j' : Fin (k + 1), expInvMat k s' h i' j' * x' j')) +
            x (Fin.last k).castSucc * (ρ ^ 2 * w * x (Fin.last k).castSucc - ρ * w * x (Fin.last (k + 1))) := by
        simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]
        rfl
      rw [hsplit]
      change x' ⬝ᵥ (expInvMat k s' h *ᵥ x') +
          x (Fin.last k).castSucc * (ρ ^ 2 * w * x (Fin.last k).castSucc - ρ * w * x (Fin.last (k + 1))) +
          x (Fin.last (k + 1)) * (-ρ * w * x (Fin.last k).castSucc + w * x (Fin.last (k + 1))) =
        x' ⬝ᵥ (expInvMat k s' h *ᵥ x') +
          (x (Fin.last (k + 1)) - ρ * x (Fin.last k).castSucc) ^ 2 / (1 - ρ ^ 2)
      dsimp [w]
      field_simp [hw_den]
      ring
    have hquad_rhs : expInvQuad (k + 1) s h x =
        expInvQuad k s' h x' +
          (x (Fin.last (k + 1)) - ρ * x (Fin.last k).castSucc) ^ 2 / (1 - ρ ^ 2) := by
      simp only [expInvQuad]
      rw [Fin.sum_univ_castSucc]
      have h0 : x (0 : Fin (k + 2)) = x' (0 : Fin (k + 1)) := rfl
      have hr : ρ ^ 2 = Real.exp (-2 * h * (s (Fin.last (k + 1)) - s (Fin.last k).castSucc)) := by
        dsimp [ρ]
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      have hlast_term :
          (x (Fin.last k).succ - Real.exp (-h * (s (Fin.last k).succ - s (Fin.last k).castSucc)) * x (Fin.last k).castSucc) ^ 2 /
            (1 - Real.exp (-2 * h * (s (Fin.last k).succ - s (Fin.last k).castSucc))) =
          (x (Fin.last (k + 1)) - ρ * x (Fin.last k).castSucc) ^ 2 / (1 - ρ ^ 2) := by
        rw [Fin.succ_last, ← hr]
      rw [h0, hlast_term]
      have hsum_eq : (∑ i : Fin k,
          (x i.castSucc.succ - Real.exp (-h * (s i.castSucc.succ - s i.castSucc.castSucc)) * x i.castSucc.castSucc) ^ 2 /
            (1 - Real.exp (-2 * h * (s i.castSucc.succ - s i.castSucc.castSucc)))) =
          ∑ i : Fin k,
            (x' i.succ - Real.exp (-h * (s' i.succ - s' i.castSucc)) * x' i.castSucc) ^ 2 /
              (1 - Real.exp (-2 * h * (s' i.succ - s' i.castSucc))) :=
        Finset.sum_congr rfl fun i _ => rfl
      rw [hsum_eq]
      ring
    rw [hquad_lhs, hquad_rhs, ih]

theorem exp_kernel_tridiagonal_inverse (k : ℕ) (s : Fin (k + 1) → ℝ) (hs : StrictMono s)
    (h : ℝ) (hh : 0 < h) (x : Fin (k + 1) → ℝ) :
    expInvMat k s h * expKernel k s h = 1 ∧
      expKernel k s h * expInvMat k s h = 1 ∧
      (∀ i j : Fin (k + 1), i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 → expInvMat k s h i j = 0) ∧
      x ⬝ᵥ (expInvMat k s h *ᵥ x) = expInvQuad k s h x := by
  have hL := expInvMat_mul_self k s hs h hh
  have hR : expKernel k s h * expInvMat k s h = 1 := by
    have hT := congr_arg Matrix.transpose hL
    rw [Matrix.transpose_mul, Matrix.transpose_one] at hT
    have hk : (expKernel k s h)ᵀ = expKernel k s h := expKernel_symm k s h
    have hi : (expInvMat k s h)ᵀ = expInvMat k s h := expInvMat_symm k s h
    rwa [hk, hi] at hT
  exact ⟨hL, hR, expInvMat_tridiag k s h, expInvMat_quad k s hs h hh x⟩

end KPClusterInertia
