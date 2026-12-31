import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace KPClusterInertia

noncomputable def expKernel (k : ℕ) (s : Fin (k + 1) → ℝ) (h : ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  fun i j => Real.exp (-h * |s i - s j|)

noncomputable def expInvMat : (k : ℕ) → (Fin (k + 1) → ℝ) → ℝ →
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Nat.rec (motive := fun k => (Fin (k + 1) → ℝ) → ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (fun _ _ => 1)
    (fun k rec s h =>
      let s' : Fin (k + 1) → ℝ := fun i => s i.castSucc
      let B := rec s' h
      let ρ := Real.exp (-h * (s (Fin.last (k + 1)) - s (Fin.last k).castSucc))
      let w := 1 / (1 - ρ ^ 2)
      Matrix.of fun i j =>
        Fin.lastCases
          (Fin.lastCases w (fun j' => if j' = Fin.last k then -ρ * w else 0) j)
          (fun i' =>
            Fin.lastCases
              (if i' = Fin.last k then -ρ * w else 0)
              (fun j' => B i' j' + (if i' = Fin.last k ∧ j' = Fin.last k then ρ ^ 2 * w else 0))
              j)
          i)

noncomputable def expInvQuad (k : ℕ) (s : Fin (k + 1) → ℝ) (h : ℝ)
    (x : Fin (k + 1) → ℝ) : ℝ :=
  (x 0) ^ 2 +
    ∑ i : Fin k,
      (x i.succ - Real.exp (-h * (s i.succ - s i.castSucc)) * x i.castSucc) ^ 2 /
        (1 - Real.exp (-2 * h * (s i.succ - s i.castSucc)))

noncomputable def weightedPathLaplacianQuad (k : ℕ) (s : Fin (k + 1) → ℝ)
    (x : Fin (k + 1) → ℝ) : ℝ :=
  ∑ i : Fin k, (x i.succ - x i.castSucc) ^ 2 / (s i.succ - s i.castSucc)

noncomputable def k2Matrix (β c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![β + c / d, -c / d; -c / d, β + c / d]

theorem exp_kernel_tridiagonal_inverse (k : ℕ) (s : Fin (k + 1) → ℝ) (hs : StrictMono s)
    (h : ℝ) (hh : 0 < h) (x : Fin (k + 1) → ℝ) :
    expInvMat k s h * expKernel k s h = 1 ∧
      expKernel k s h * expInvMat k s h = 1 ∧
      (∀ i j : Fin (k + 1), i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 → expInvMat k s h i j = 0) ∧
      dotProduct x (Matrix.mulVec (expInvMat k s h) x) = expInvQuad k s h x := by
  sorry

theorem gap_stiffness_identity (α k : ℝ) (m : ℕ) (hα : 0 < α) (hk : 0 < k)
    (hsin : 0 < (-1 : ℝ) ^ m * Real.sin k)
    (hdisp : 2 * Real.cos k + α * Real.sin k / k = 2 * (-1 : ℝ) ^ m) :
    k / |Real.sin k| = k ^ 2 / α + α / 4 := by
  sorry

theorem limit_weighted_path_laplacian (k : ℕ) (s : Fin (k + 1) → ℝ) (hs : StrictMono s)
    (x : Fin (k + 1) → ℝ) :
    Filter.Tendsto (fun h : ℝ => (2 * Real.sinh h) * expInvQuad k s h x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (weightedPathLaplacianQuad k s x)) := by
  sorry

theorem k2_exact_inertia_classification (β c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    (0 ≤ β → ∀ x : Fin 2 → ℝ, 0 ≤ dotProduct x (Matrix.mulVec (k2Matrix β c d) x)) ∧
      (-2 * c / d ≤ β ∧ β < 0 →
        (∃ x : Fin 2 → ℝ, x ≠ 0 ∧ dotProduct x (Matrix.mulVec (k2Matrix β c d) x) < 0) ∧
        (∀ V : Submodule ℝ (Fin 2 → ℝ),
          (∀ v ∈ V, v ≠ 0 → dotProduct v (Matrix.mulVec (k2Matrix β c d) v) < 0) →
          Module.finrank ℝ V ≤ 1)) ∧
      (β = -2 * c / d →
        let v : Fin 2 → ℝ := ![1, -1]
        v ≠ 0 ∧ dotProduct v (Matrix.mulVec (k2Matrix β c d) v) = 0) ∧
      (β < -2 * c / d → ∀ x : Fin 2 → ℝ, x ≠ 0 →
        dotProduct x (Matrix.mulVec (k2Matrix β c d) x) < 0) := by
  sorry

theorem negative_sum_survival (k : ℕ) (s : Fin (k + 1) → ℝ) (β : Fin (k + 1) → ℝ)
    (c : ℝ) (hsum : ∑ i, β i < 0) :
    ∃ x : Fin (k + 1) → ℝ,
      x ≠ 0 ∧ (∑ i, β i * (x i) ^ 2) + c * weightedPathLaplacianQuad k s x < 0 := by
  sorry

theorem zero_sum_survival_theorem (k : ℕ) (s : Fin (k + 1) → ℝ) (β : Fin (k + 1) → ℝ)
    (c : ℝ) (hc : 0 ≤ c) (hsum : ∑ i, β i = 0) (hne : β ≠ 0) :
    ∃ x : Fin (k + 1) → ℝ,
      x ≠ 0 ∧ (∑ i, β i * (x i) ^ 2) + c * weightedPathLaplacianQuad k s x < 0 := by
  sorry

theorem positive_sum_high_gap_vanishing (k : ℕ) (s : Fin (k + 1) → ℝ) (hs : StrictMono s)
    (β : Fin (k + 1) → ℝ) (hsum : 0 < ∑ i, β i) :
    ∃ C : ℝ, ∀ c : ℝ, C < c → ∀ x : Fin (k + 1) → ℝ, x ≠ 0 →
      0 < (∑ i, β i * (x i) ^ 2) + c * weightedPathLaplacianQuad k s x := by
  sorry

end KPClusterInertia
