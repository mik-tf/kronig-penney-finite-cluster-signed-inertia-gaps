import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic
import KPClusterInertia.Defs

namespace KPClusterInertia

open Filter Topology BigOperators

theorem gap_stiffness_identity (α k : ℝ) (m : ℕ) (hα : 0 < α) (hk : 0 < k)
    (hsin : 0 < (-1 : ℝ) ^ m * Real.sin k)
    (hdisp : 2 * Real.cos k + α * Real.sin k / k = 2 * (-1 : ℝ) ^ m) :
    k / |Real.sin k| = k ^ 2 / α + α / 4 := by
  set u : ℝ := (-1 : ℝ) ^ m * Real.sin k
  set c : ℝ := (-1 : ℝ) ^ m * Real.cos k
  have hsgn_sq : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    simp
  have hcu : c ^ 2 + u ^ 2 = 1 := by
    calc
      c ^ 2 + u ^ 2 = ((-1 : ℝ) ^ m) ^ 2 * (Real.cos k ^ 2 + Real.sin k ^ 2) := by
        dsimp [c, u]; ring
      _ = 1 * 1 := by rw [hsgn_sq, Real.cos_sq_add_sin_sq]
      _ = 1 := one_mul 1
  have hdisp2 : 2 * c + α * u / k = 2 := by
    have hmul := congr_arg (fun t => (-1 : ℝ) ^ m * t) hdisp
    dsimp [c, u]
    calc
      2 * ((-1 : ℝ) ^ m * Real.cos k) + α * ((-1 : ℝ) ^ m * Real.sin k) / k
          = (-1 : ℝ) ^ m * (2 * Real.cos k + α * Real.sin k / k) := by ring
      _ = (-1 : ℝ) ^ m * (2 * (-1 : ℝ) ^ m) := hmul
      _ = 2 * ((-1 : ℝ) ^ m) ^ 2 := by ring
      _ = 2 := by rw [hsgn_sq]; ring
  have habs : |Real.sin k| = u := by
    have hsq : |Real.sin k| ^ 2 = u ^ 2 := by
      rw [sq_abs]
      dsimp [u]
      rw [mul_pow, hsgn_sq, one_mul]
    nlinarith [abs_nonneg (Real.sin k), hsin]
  rw [habs]
  have hu_ne : u ≠ 0 := hsin.ne'
  have hk_ne : k ≠ 0 := hk.ne'
  have hα_ne : α ≠ 0 := hα.ne'
  have hrel : 2 * c * k + α * u = 2 * k := by
    field_simp [hk_ne] at hdisp2
    linarith
  have hpoly : u * (4 * k ^ 2 + α ^ 2) = 4 * α * k := by
    have h1 : (2 * c * k) ^ 2 = (2 * k - α * u) ^ 2 := by
      have : 2 * c * k = 2 * k - α * u := by linarith
      rw [this]
    have h2 : (2 * c * k) ^ 2 = 4 * k ^ 2 * (1 - u ^ 2) := by
      have : c ^ 2 = 1 - u ^ 2 := by linarith
      calc
        (2 * c * k) ^ 2 = 4 * k ^ 2 * c ^ 2 := by ring
        _ = 4 * k ^ 2 * (1 - u ^ 2) := by rw [this]
    have h3 : (2 * k - α * u) ^ 2 = 4 * k ^ 2 * (1 - u ^ 2) := by linarith
    have h4 : u * (u * (4 * k ^ 2 + α ^ 2) - 4 * α * k) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left hu_ne)
  field_simp [hu_ne, hα_ne]
  nlinarith

private lemma tendsto_exp_lin_slope (a : ℝ) :
    Tendsto (fun h : ℝ => (Real.exp (a * h) - 1) / h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds a) := by
  have hlin : HasDerivAt (fun t : ℝ => a * t) a 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (a * t)) (Real.exp (a * 0) * a) 0 :=
    (Real.hasDerivAt_exp _).comp 0 hlin
  have hexp' : HasDerivAt (fun t : ℝ => Real.exp (a * t)) a 0 := by
    simpa using hexp
  have ht := hexp'.tendsto_slope
  have hsub : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin 0 {0}ᶜ :=
    nhdsWithin_mono 0 (fun x hx => ne_of_gt hx)
  have ht' := ht.mono_left hsub
  refine ht'.congr ?_
  intro h
  simp [slope_def_field]

private lemma tendsto_two_sinh_div_id :
    Tendsto (fun h : ℝ => 2 * Real.sinh h / h) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
  have h1 := tendsto_exp_lin_slope 1
  have h2 := tendsto_exp_lin_slope (-1)
  have hsub := h1.sub h2
  have heq : (1 : ℝ) - (-1) = 2 := by norm_num
  rw [heq] at hsub
  refine hsub.congr ?_
  intro h
  rw [Real.sinh_eq]
  ring

private lemma tendsto_one_sub_exp_div_id (d : ℝ) :
    Tendsto (fun h : ℝ => (1 - Real.exp (-2 * h * d)) / h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * d)) := by
  have h1 := (tendsto_exp_lin_slope (-2 * d)).neg
  have heq : -(-2 * d) = 2 * d := by ring
  rw [heq] at h1
  refine h1.congr ?_
  intro h
  have harg : -2 * d * h = -2 * h * d := by ring
  change -((Real.exp (-2 * d * h) - 1) / h) = (1 - Real.exp (-2 * h * d)) / h
  rw [harg]
  ring

private lemma tendsto_edge_coeff (d : ℝ) (hd : 0 < d) :
    Tendsto (fun h : ℝ => (2 * Real.sinh h) / (1 - Real.exp (-2 * h * d)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / d)) := by
  have hnum := tendsto_two_sinh_div_id
  have hden := tendsto_one_sub_exp_div_id d
  have hdiv : Tendsto (fun h : ℝ => (2 * Real.sinh h / h) / ((1 - Real.exp (-2 * h * d)) / h))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / (2 * d))) :=
    hnum.div hden (by positivity)
  have hsimp : (2 : ℝ) / (2 * d) = 1 / d := by field_simp [hd.ne']
  rw [hsimp] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hne : h ≠ 0 := ne_of_gt hh
  field_simp [hne]

private lemma tendsto_edge_sum : ∀ (k : ℕ) (s : Fin (k + 1) → ℝ) (_ : StrictMono s)
    (x : Fin (k + 1) → ℝ),
    Tendsto (fun h : ℝ =>
      ∑ i : Fin k, (2 * Real.sinh h) *
        ((x i.succ - Real.exp (-h * (s i.succ - s i.castSucc)) * x i.castSucc) ^ 2 /
          (1 - Real.exp (-2 * h * (s i.succ - s i.castSucc)))))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (weightedPathLaplacianQuad k s x))
  | 0, s, _, x => by
    simp [weightedPathLaplacianQuad]
  | k + 1, s, hs, x => by
    let s' : Fin (k + 1) → ℝ := fun m => s m.castSucc
    let x' : Fin (k + 1) → ℝ := fun m => x m.castSucc
    have hs' : StrictMono s' := fun a b hab => hs (Fin.castSucc_lt_castSucc_iff.mpr hab)
    have ih := tendsto_edge_sum k s' hs' x'
    set d : ℝ := s (Fin.last k).succ - s (Fin.last k).castSucc
    have hlt_last : (Fin.last k).castSucc < (Fin.last k).succ := Fin.castSucc_lt_succ
    have hd : 0 < d := sub_pos.mpr (hs hlt_last)
    have hc := tendsto_edge_coeff d hd
    have hnum_cont : Continuous (fun h : ℝ =>
        (x (Fin.last k).succ - Real.exp (-h * d) * x (Fin.last k).castSucc) ^ 2) := by
      fun_prop
    have hnum : Tendsto (fun h : ℝ =>
        (x (Fin.last k).succ - Real.exp (-h * d) * x (Fin.last k).castSucc) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((x (Fin.last k).succ - x (Fin.last k).castSucc) ^ 2)) := by
      have ht := hnum_cont.tendsto 0
      simpa using ht.mono_left nhdsWithin_le_nhds
    have hlast_term : Tendsto (fun h : ℝ =>
        (2 * Real.sinh h) *
          ((x (Fin.last k).succ - Real.exp (-h * d) * x (Fin.last k).castSucc) ^ 2 /
            (1 - Real.exp (-2 * h * d))))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((x (Fin.last k).succ - x (Fin.last k).castSucc) ^ 2 / d)) := by
      have hmul := hc.mul hnum
      have heq : (1 / d) * (x (Fin.last k).succ - x (Fin.last k).castSucc) ^ 2 =
          (x (Fin.last k).succ - x (Fin.last k).castSucc) ^ 2 / d := by ring
      rw [heq] at hmul
      refine hmul.congr ?_
      intro h
      ring
    have hadd := ih.add hlast_term
    have hrhs : weightedPathLaplacianQuad k s' x' +
        (x (Fin.last k).succ - x (Fin.last k).castSucc) ^ 2 / d =
        weightedPathLaplacianQuad (k + 1) s x := by
      simp only [weightedPathLaplacianQuad]
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [hrhs] at hadd
    refine hadd.congr ?_
    intro h
    rw [Fin.sum_univ_castSucc]
    rfl

theorem limit_weighted_path_laplacian (k : ℕ) (s : Fin (k + 1) → ℝ) (hs : StrictMono s)
    (x : Fin (k + 1) → ℝ) :
    Tendsto (fun h : ℝ => (2 * Real.sinh h) * expInvQuad k s h x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (weightedPathLaplacianQuad k s x)) := by
  have h0_cont : Continuous (fun h : ℝ => (2 * Real.sinh h) * (x 0) ^ 2) :=
    (Real.continuous_sinh.const_mul 2).mul continuous_const
  have h0 : Tendsto (fun h : ℝ => (2 * Real.sinh h) * (x 0) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have ht := h0_cont.tendsto 0
    simpa [Real.sinh_zero] using ht.mono_left nhdsWithin_le_nhds
  have htot := h0.add (tendsto_edge_sum k s hs x)
  rw [zero_add] at htot
  refine htot.congr ?_
  intro h
  simp only [expInvQuad, mul_add, Finset.mul_sum]

end KPClusterInertia
