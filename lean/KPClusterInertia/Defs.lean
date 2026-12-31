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

end KPClusterInertia
