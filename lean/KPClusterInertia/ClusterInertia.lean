import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic
import KPClusterInertia.Defs

namespace KPClusterInertia

open Matrix BigOperators

private lemma k2Matrix_quad (β c d : ℝ) (hd : d ≠ 0) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (k2Matrix β c d *ᵥ x) =
      β * (x 0 ^ 2 + x 1 ^ 2) + (c / d) * (x 0 - x 1) ^ 2 := by
  simp [k2Matrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue]
  field_simp [hd]
  ring

private lemma k2Matrix_diag_orth (β c d : ℝ) (hd : d ≠ 0) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (k2Matrix β c d *ᵥ x) =
      β * ((x 0 + x 1) ^ 2 / 2) + (β + 2 * c / d) * ((x 0 - x 1) ^ 2 / 2) := by
  rw [k2Matrix_quad β c d hd x]
  field_simp [hd]
  ring

theorem k2_exact_inertia_classification (β c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    (0 ≤ β → ∀ x : Fin 2 → ℝ, 0 ≤ x ⬝ᵥ (k2Matrix β c d *ᵥ x)) ∧
      (-2 * c / d ≤ β ∧ β < 0 →
        (∃ x : Fin 2 → ℝ, x ≠ 0 ∧ x ⬝ᵥ (k2Matrix β c d *ᵥ x) < 0) ∧
        (∀ V : Submodule ℝ (Fin 2 → ℝ),
          (∀ v ∈ V, v ≠ 0 → v ⬝ᵥ (k2Matrix β c d *ᵥ v) < 0) →
          Module.finrank ℝ V ≤ 1)) ∧
      (β = -2 * c / d →
        let v : Fin 2 → ℝ := ![1, -1]
        v ≠ 0 ∧ v ⬝ᵥ (k2Matrix β c d *ᵥ v) = 0) ∧
      (β < -2 * c / d → ∀ x : Fin 2 → ℝ, x ≠ 0 → x ⬝ᵥ (k2Matrix β c d *ᵥ x) < 0) := by
  have hd_ne : d ≠ 0 := hd.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hβ x
    rw [k2Matrix_quad β c d hd_ne x]
    have h1 : 0 ≤ β * (x 0 ^ 2 + x 1 ^ 2) := mul_nonneg hβ (by positivity)
    have h2 : 0 ≤ (c / d) * (x 0 - x 1) ^ 2 := mul_nonneg (div_nonneg hc.le hd.le) (sq_nonneg _)
    linarith
  · rintro ⟨hlo, hhi⟩
    refine ⟨?_, ?_⟩
    · refine ⟨![1, 1], ?_, ?_⟩
      · intro h0
        have := congr_fun h0 0
        norm_num at this
      · rw [k2Matrix_quad β c d hd_ne ![1, 1]]
        norm_num
        linarith
    · intro V hV
      let u : Fin 2 → ℝ := ![1, -1]
      have hu_ne : u ≠ 0 := by
        intro h0
        have := congr_fun h0 0
        norm_num [u] at this
      have hb2_nn : 0 ≤ β + 2 * c / d := by
        have heq : -2 * c / d = -(2 * c / d) := by ring
        linarith
      have hu_nonneg : 0 ≤ u ⬝ᵥ (k2Matrix β c d *ᵥ u) := by
        rw [k2Matrix_diag_orth β c d hd_ne u]
        have h01 : u 0 + u 1 = 0 := by norm_num [u]
        have h02 : u 0 - u 1 = 2 := by norm_num [u]
        rw [h01, h02]
        nlinarith
      let U : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {u}
      have hU_rank : Module.finrank ℝ U = 1 := finrank_span_singleton hu_ne
      have hdisj : Disjoint V U := by
        rw [Submodule.disjoint_def]
        intro x hxV hxU
        rw [Submodule.mem_span_singleton] at hxU
        rcases hxU with ⟨t, rfl⟩
        by_contra hnz
        have ht0 : t ≠ 0 := by
          intro ht
          subst ht
          exact hnz (zero_smul ℝ u)
        have hneg : (t • u) ⬝ᵥ (k2Matrix β c d *ᵥ (t • u)) < 0 := hV (t • u) hxV hnz
        have hscale : (t • u) ⬝ᵥ (k2Matrix β c d *ᵥ (t • u)) =
            t ^ 2 * (u ⬝ᵥ (k2Matrix β c d *ᵥ u)) := by
          rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
          simp [smul_eq_mul]
          ring
        rw [hscale] at hneg
        have hpos : 0 ≤ t ^ 2 * (u ⬝ᵥ (k2Matrix β c d *ᵥ u)) :=
          mul_nonneg (sq_nonneg t) hu_nonneg
        linarith
      have hsum_rank := Submodule.finrank_sup_add_finrank_inf_eq V U
      have hinf0 : Module.finrank ℝ ↥(V ⊓ U) = 0 := by
        rw [disjoint_iff.mp hdisj, finrank_bot]
      have hle2 : Module.finrank ℝ ↥(V ⊔ U) ≤ 2 := by
        calc
          Module.finrank ℝ ↥(V ⊔ U) ≤ Module.finrank ℝ (Fin 2 → ℝ) := Submodule.finrank_le _
          _ = 2 := by simp
      omega
  · intro hβ
    dsimp only
    refine ⟨?_, ?_⟩
    · intro h0
      have := congr_fun h0 0
      norm_num at this
    · rw [k2Matrix_diag_orth β c d hd_ne ![1, -1], hβ]
      norm_num
      field_simp [hd_ne]
      ring
  · intro hlt x hx
    rw [k2Matrix_diag_orth β c d hd_ne x]
    have hcd_pos : 0 < 2 * c / d := by positivity
    have heq : -2 * c / d = -(2 * c / d) := by ring
    have hβ_neg : β < 0 := by linarith
    have hb2_neg : β + 2 * c / d < 0 := by linarith
    have hsq_pos : 0 < (x 0 + x 1) ^ 2 / 2 + (x 0 - x 1) ^ 2 / 2 := by
      have : (x 0 + x 1) ^ 2 / 2 + (x 0 - x 1) ^ 2 / 2 = x 0 ^ 2 + x 1 ^ 2 := by ring
      rw [this]
      by_contra hle
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      apply hx
      ext i
      fin_cases i <;> assumption
    have h1 : β * ((x 0 + x 1) ^ 2 / 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hβ_neg.le (by positivity)
    have h2 : (β + 2 * c / d) * ((x 0 - x 1) ^ 2 / 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hb2_neg.le (by positivity)
    by_cases ha : (x 0 + x 1) ^ 2 / 2 = 0
    · have hb : 0 < (x 0 - x 1) ^ 2 / 2 := by linarith
      have h2_strict : (β + 2 * c / d) * ((x 0 - x 1) ^ 2 / 2) < 0 := mul_neg_of_neg_of_pos hb2_neg hb
      linarith
    · have ha_pos : 0 < (x 0 + x 1) ^ 2 / 2 := lt_of_le_of_ne (by positivity) (Ne.symm ha)
      have h1_strict : β * ((x 0 + x 1) ^ 2 / 2) < 0 := mul_neg_of_neg_of_pos hβ_neg ha_pos
      linarith

theorem negative_sum_survival (k : ℕ) (s : Fin (k + 1) → ℝ) (β : Fin (k + 1) → ℝ)
    (c : ℝ) (hsum : ∑ i, β i < 0) :
    ∃ x : Fin (k + 1) → ℝ,
      x ≠ 0 ∧ (∑ i, β i * (x i) ^ 2) + c * weightedPathLaplacianQuad k s x < 0 := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · intro h0
    have := congr_fun h0 0
    norm_num at this
  · simp [weightedPathLaplacianQuad, hsum]

theorem zero_sum_survival_theorem (k : ℕ) (s : Fin (k + 1) → ℝ) (β : Fin (k + 1) → ℝ)
    (c : ℝ) (_hc : 0 ≤ c) (hsum : ∑ i, β i = 0) (hne : β ≠ 0) :
    ∃ x : Fin (k + 1) → ℝ,
      x ≠ 0 ∧ (∑ i, β i * (x i) ^ 2) + c * weightedPathLaplacianQuad k s x < 0 := by
  let B2 : ℝ := ∑ i, β i ^ 2
  have hB2_pos : 0 < B2 := by
    obtain ⟨i0, hi0⟩ : ∃ i0, β i0 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    have hle : β i0 ^ 2 ≤ ∑ i, β i ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (β i)) (Finset.mem_univ i0)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi0) hle
  let Q : ℝ := (∑ i, β i ^ 3) + c * weightedPathLaplacianQuad k s β
  let D : ℝ := max 1 Q
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left 1 Q)
  let ε : ℝ := B2 / D
  have hε_pos : 0 < ε := div_pos hB2_pos hD_pos
  let x : Fin (k + 1) → ℝ := fun i => 1 - ε * β i
  have hquad_lap : weightedPathLaplacianQuad k s x =
      ε ^ 2 * weightedPathLaplacianQuad k s β := by
    simp only [weightedPathLaplacianQuad, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [x]
    ring
  have hquad_pot : (∑ i, β i * (x i) ^ 2) =
      (∑ i, β i) - 2 * ε * B2 + ε ^ 2 * (∑ i, β i ^ 3) := by
    have hterm : ∀ i : Fin (k + 1),
        β i * (1 - ε * β i) ^ 2 = β i - 2 * ε * β i ^ 2 + ε ^ 2 * β i ^ 3 := fun i => by ring
    simp_rw [x, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp [B2]
  have hval : (∑ i, β i * (x i) ^ 2) + c * weightedPathLaplacianQuad k s x =
      -2 * ε * B2 + ε ^ 2 * Q := by
    rw [hquad_pot, hquad_lap, hsum, zero_sub]
    dsimp [Q]
    ring
  have hlt : -2 * ε * B2 + ε ^ 2 * Q < 0 := by
    have hQD : Q ≤ D := le_max_right 1 Q
    have h1 : ε ^ 2 * Q ≤ ε ^ 2 * D := mul_le_mul_of_nonneg_left hQD (sq_nonneg ε)
    have h2 : ε ^ 2 * D = ε * B2 := by
      dsimp [ε]
      field_simp [hD_pos.ne']
    have h3 : -2 * ε * B2 + ε ^ 2 * Q ≤ -ε * B2 := by linarith
    have h4 : 0 < ε * B2 := mul_pos hε_pos hB2_pos
    linarith
  have hx_ne : x ≠ 0 := by
    intro hx0
    have hneg : (0 : ℝ) < 0 := by
      have hz : (∑ i, β i * (x i) ^ 2) + c * weightedPathLaplacianQuad k s x = 0 := by
        simp [hx0, weightedPathLaplacianQuad]
      linarith [hz, hlt]
    exact lt_irrefl 0 hneg
  exact ⟨x, hx_ne, by linarith⟩

private lemma path_telescope (k : ℕ) (f : Fin (k + 1) → ℝ) :
    ∀ (j i : Fin (k + 1)), i ≤ j →
      f j - f i = ∑ r : Fin k, if i.1 ≤ r.1 ∧ r.1 < j.1 then f r.succ - f r.castSucc else 0 := by
  intro j
  induction j using Fin.induction with
  | zero =>
    intro i hij
    have hi0 : i = 0 := le_antisymm hij (Fin.zero_le i)
    subst hi0
    simp
  | succ j ih =>
    intro i hij
    by_cases hlt : i ≤ j.castSucc
    · have hj_eq : f j.succ - f i = (f j.succ - f j.castSucc) + (f j.castSucc - f i) := by ring
      rw [hj_eq, ih i hlt]
      have hterm : ∀ r : Fin k,
          (if i.1 ≤ r.1 ∧ r.1 < j.succ.1 then f r.succ - f r.castSucc else 0) =
            (if i.1 ≤ r.1 ∧ r.1 < j.castSucc.1 then f r.succ - f r.castSucc else 0) +
              (if r = j then f r.succ - f r.castSucc else 0) := by
        intro r
        have hij_nat : i.1 ≤ j.1 := hlt
        by_cases hrj : r = j
        · subst hrj
          simp [hij_nat]
        · have hne : r.1 ≠ j.1 := fun h => hrj (Fin.ext h)
          have hlt_iff : (r.1 < j.succ.1) ↔ (r.1 < j.castSucc.1) := by
            simp only [Fin.val_succ, Fin.val_castSucc]
            omega
          rw [if_neg hrj, add_zero]
          simp only [hlt_iff]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]
      ring
    · have heq : i = j.succ := by
        have : j.castSucc < i := lt_of_not_ge hlt
        exact le_antisymm hij this
      subst heq
      simp only [Fin.val_succ, sub_self]
      symm
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [if_neg]
      omega

private lemma path_diff_sq_le (k : ℕ) (s : Fin (k + 1) → ℝ) (hs : StrictMono s)
    (x : Fin (k + 1) → ℝ) (i j : Fin (k + 1)) (hij : i ≤ j) :
    (x j - x i) ^ 2 ≤ (s j - s i) * weightedPathLaplacianQuad k s x := by
  let w : Fin k → ℝ := fun r => if i.1 ≤ r.1 ∧ r.1 < j.1 then 1 else 0
  let u : Fin k → ℝ := fun r => w r * Real.sqrt (s r.succ - s r.castSucc)
  let v : Fin k → ℝ := fun r => w r * ((x r.succ - x r.castSucc) / Real.sqrt (s r.succ - s r.castSucc))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have huv : ∑ r : Fin k, u r * v r = x j - x i := by
    rw [path_telescope k x j i hij]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hlt : r.castSucc < r.succ := Fin.castSucc_lt_succ
    have hd : 0 < s r.succ - s r.castSucc := sub_pos.mpr (hs hlt)
    have hsq : Real.sqrt (s r.succ - s r.castSucc) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
    by_cases hr : i.1 ≤ r.1 ∧ r.1 < j.1
    · simp [u, v, w, hr]
      field_simp [hsq]
    · simp [u, v, w, hr]
  have hu2 : ∑ r : Fin k, u r ^ 2 = s j - s i := by
    rw [path_telescope k s j i hij]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hlt : r.castSucc < r.succ := Fin.castSucc_lt_succ
    have hd : 0 ≤ s r.succ - s r.castSucc := (sub_pos.mpr (hs hlt)).le
    by_cases hr : i.1 ≤ r.1 ∧ r.1 < j.1
    · simp [u, w, hr, Real.sq_sqrt hd]
    · simp [u, w, hr]
  have hv2 : ∑ r : Fin k, v r ^ 2 ≤ weightedPathLaplacianQuad k s x := by
    simp only [weightedPathLaplacianQuad]
    refine Finset.sum_le_sum fun r _ => ?_
    have hlt : r.castSucc < r.succ := Fin.castSucc_lt_succ
    have hd : 0 ≤ s r.succ - s r.castSucc := (sub_pos.mpr (hs hlt)).le
    by_cases hr : i.1 ≤ r.1 ∧ r.1 < j.1
    · dsimp [v, w]
      rw [if_pos hr, one_mul, div_pow, Real.sq_sqrt hd]
    · dsimp [v, w]
      rw [if_neg hr, zero_mul]
      norm_num
      exact div_nonneg (sq_nonneg _) hd
  rw [huv, hu2] at hcs
  have hsd_nn : 0 ≤ s j - s i := sub_nonneg.mpr (hs.monotone hij)
  have hle : (s j - s i) * (∑ r : Fin k, v r ^ 2) ≤
      (s j - s i) * weightedPathLaplacianQuad k s x :=
    mul_le_mul_of_nonneg_left hv2 hsd_nn
  exact le_trans hcs hle

private lemma path_diff_sq_total (k : ℕ) (s : Fin (k + 1) → ℝ) (hs : StrictMono s)
    (x : Fin (k + 1) → ℝ) (i j : Fin (k + 1)) :
    (x i - x j) ^ 2 ≤ (s (Fin.last k) - s 0) * weightedPathLaplacianQuad k s x := by
  have hL_nn : 0 ≤ weightedPathLaplacianQuad k s x := by
    refine Finset.sum_nonneg fun r _ => ?_
    have hlt : r.castSucc < r.succ := Fin.castSucc_lt_succ
    exact div_nonneg (sq_nonneg _) (sub_pos.mpr (hs hlt)).le
  rcases le_total i j with hij | hji
  · have h1 := path_diff_sq_le k s hs x i j hij
    have hgap : s j - s i ≤ s (Fin.last k) - s 0 := by
      have h0 : s 0 ≤ s i := hs.monotone (Fin.zero_le i)
      have hl : s j ≤ s (Fin.last k) := hs.monotone (Fin.le_last j)
      linarith
    have h2 : (s j - s i) * weightedPathLaplacianQuad k s x ≤
        (s (Fin.last k) - s 0) * weightedPathLaplacianQuad k s x :=
      mul_le_mul_of_nonneg_right hgap hL_nn
    have hsq : (x i - x j) ^ 2 = (x j - x i) ^ 2 := by ring
    linarith
  · have h1 := path_diff_sq_le k s hs x j i hji
    have hgap : s i - s j ≤ s (Fin.last k) - s 0 := by
      have h0 : s 0 ≤ s j := hs.monotone (Fin.zero_le j)
      have hl : s i ≤ s (Fin.last k) := hs.monotone (Fin.le_last i)
      linarith
    have h2 : (s i - s j) * weightedPathLaplacianQuad k s x ≤
        (s (Fin.last k) - s 0) * weightedPathLaplacianQuad k s x :=
      mul_le_mul_of_nonneg_right hgap hL_nn
    linarith

theorem positive_sum_high_gap_vanishing (k : ℕ) (s : Fin (k + 1) → ℝ) (hs : StrictMono s)
    (β : Fin (k + 1) → ℝ) (hsum : 0 < ∑ i, β i) :
    ∃ C : ℝ, ∀ c : ℝ, C < c → ∀ x : Fin (k + 1) → ℝ, x ≠ 0 →
      0 < (∑ i, β i * (x i) ^ 2) + c * weightedPathLaplacianQuad k s x := by
  let S : ℝ := ∑ i, β i
  let K : ℝ := (k + 1 : ℝ)
  let B1 : ℝ := ∑ i, |β i|
  let B2 : ℝ := ∑ i, β i ^ 2
  let D : ℝ := s (Fin.last k) - s 0
  let C : ℝ := (K * B2 / S + B1) * D
  refine ⟨C, fun c hc x hx => ?_⟩
  let μ : ℝ := (∑ i, x i) / K
  let y : Fin (k + 1) → ℝ := fun i => x i - μ
  have hK_pos : 0 < K := by positivity
  have hK_ne : K ≠ 0 := hK_pos.ne'
  have hD_nn : 0 ≤ D := sub_nonneg.mpr (hs.monotone (Fin.zero_le (Fin.last k)))
  have hL_nn : 0 ≤ weightedPathLaplacianQuad k s x := by
    refine Finset.sum_nonneg fun r _ => ?_
    have hlt : r.castSucc < r.succ := Fin.castSucc_lt_succ
    exact div_nonneg (sq_nonneg _) (sub_pos.mpr (hs hlt)).le
  have hy_bound : ∀ i : Fin (k + 1), y i ^ 2 ≤ D * weightedPathLaplacianQuad k s x := by
    intro i
    have hy_sum : y i = (∑ j : Fin (k + 1), (x i - x j)) / K := by
      dsimp [y, μ]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hK_ne]
      push_cast
      ring
    rw [hy_sum, div_pow]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin (k + 1) => (1 : ℝ)) (fun j => x i - x j)
    have h1 : (∑ _ : Fin (k + 1), (1 : ℝ) ^ 2) = K := by simp [K]
    have h2 : ∑ j : Fin (k + 1), (x i - x j) ^ 2 ≤ K * (D * weightedPathLaplacianQuad k s x) := by
      calc
        ∑ j : Fin (k + 1), (x i - x j) ^ 2 ≤ ∑ _ : Fin (k + 1), D * weightedPathLaplacianQuad k s x :=
          Finset.sum_le_sum fun j _ => path_diff_sq_total k s hs x i j
        _ = K * (D * weightedPathLaplacianQuad k s x) := by simp [K]
    have hnum : (∑ j : Fin (k + 1), (x i - x j)) ^ 2 ≤ K ^ 2 * (D * weightedPathLaplacianQuad k s x) := by
      have hsq : (∑ j : Fin (k + 1), (1 : ℝ) * (x i - x j)) ^ 2 ≤
          K * (∑ j : Fin (k + 1), (x i - x j) ^ 2) := by
        simpa [h1] using hcs
      have hmul : K * (∑ j : Fin (k + 1), (x i - x j) ^ 2) ≤
          K * (K * (D * weightedPathLaplacianQuad k s x)) :=
        mul_le_mul_of_nonneg_left h2 hK_pos.le
      have hsq' : (∑ j : Fin (k + 1), (x i - x j)) ^ 2 ≤ K * (K * (D * weightedPathLaplacianQuad k s x)) := by
        simpa using le_trans hsq hmul
      linarith
    rw [div_le_iff₀ (sq_pos_of_ne_zero hK_ne)]
    linarith
  have hy2_sum : ∑ i, y i ^ 2 ≤ K * D * weightedPathLaplacianQuad k s x := by
    calc
      ∑ i, y i ^ 2 ≤ ∑ _ : Fin (k + 1), D * weightedPathLaplacianQuad k s x :=
        Finset.sum_le_sum fun i _ => hy_bound i
      _ = K * D * weightedPathLaplacianQuad k s x := by simp [K, mul_assoc]
  by_cases hL0 : weightedPathLaplacianQuad k s x = 0
  · have hy0 : ∀ i, y i = 0 := by
      intro i
      have hsq0 : y i ^ 2 ≤ 0 := by simpa [hL0] using hy_bound i
      nlinarith [sq_nonneg (y i)]
    have hxμ : ∀ i, x i = μ := fun i => sub_eq_zero.mp (hy0 i)
    have hμ_ne : μ ≠ 0 := by
      intro h0
      apply hx
      ext i
      simp [hxμ i, h0]
    have hsum_eq : (∑ i, β i * (x i) ^ 2) + c * weightedPathLaplacianQuad k s x = S * μ ^ 2 := by
      simp_rw [hxμ, ← Finset.sum_mul, hL0, mul_zero, add_zero]
      dsimp [S]
    rw [hsum_eq]
    exact mul_pos hsum (sq_pos_of_ne_zero hμ_ne)
  · have hL_pos : 0 < weightedPathLaplacianQuad k s x := lt_of_le_of_ne hL_nn (Ne.symm hL0)
    have hexpand : (∑ i, β i * (x i) ^ 2) =
        S * μ ^ 2 + 2 * μ * (∑ i, β i * y i) + ∑ i, β i * y i ^ 2 := by
      have hterm : ∀ i, β i * (x i) ^ 2 = β i * μ ^ 2 + 2 * μ * (β i * y i) + β i * y i ^ 2 := by
        intro i
        have hx_eq : x i = μ + y i := by dsimp [y]; ring
        rw [hx_eq]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      dsimp [S]
    have hcross : -(∑ i, β i * y i) ^ 2 / S ≤ S * μ ^ 2 + 2 * μ * (∑ i, β i * y i) := by
      have hsq : 0 ≤ (S * μ + ∑ i, β i * y i) ^ 2 := sq_nonneg _
      have hS_ne : S ≠ 0 := hsum.ne'
      rw [div_le_iff₀ hsum]
      nlinarith
    have hby_sq : (∑ i, β i * y i) ^ 2 ≤ B2 * (∑ i, y i ^ 2) := by
      simpa [B2] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ β y
    have hby_bound : -(B2 * K * D / S) * weightedPathLaplacianQuad k s x ≤ -(∑ i, β i * y i) ^ 2 / S := by
      have h1 : (∑ i, β i * y i) ^ 2 ≤ B2 * (K * D * weightedPathLaplacianQuad k s x) :=
        le_trans hby_sq (mul_le_mul_of_nonneg_left hy2_sum (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have h2 : (∑ i, β i * y i) ^ 2 / S ≤ (B2 * K * D / S) * weightedPathLaplacianQuad k s x := by
        rw [div_le_iff₀ hsum]
        have hS_ne : S ≠ 0 := hsum.ne'
        have hmul_S : B2 * (K * D * weightedPathLaplacianQuad k s x) =
            (B2 * K * D / S) * weightedPathLaplacianQuad k s x * S := by
          field_simp [hS_ne]
        linarith
      have hneg_div : -(∑ i, β i * y i) ^ 2 / S = -((∑ i, β i * y i) ^ 2 / S) := by ring
      linarith
    have hquad_tail : -(B1 * D) * weightedPathLaplacianQuad k s x ≤ ∑ i, β i * y i ^ 2 := by
      have hterm : ∀ i, -( |β i| * (D * weightedPathLaplacianQuad k s x) ) ≤ β i * y i ^ 2 := by
        intro i
        have ha : -|β i| ≤ β i := neg_abs_le (β i)
        have hb : β i * y i ^ 2 ≥ -|β i| * y i ^ 2 := mul_le_mul_of_nonneg_right ha (sq_nonneg _)
        have hc1 : |β i| * y i ^ 2 ≤ |β i| * (D * weightedPathLaplacianQuad k s x) :=
          mul_le_mul_of_nonneg_left (hy_bound i) (abs_nonneg _)
        linarith
      have hsum_eq : -(B1 * D) * weightedPathLaplacianQuad k s x =
          ∑ i, -(|β i| * (D * weightedPathLaplacianQuad k s x)) := by
        dsimp [B1]
        rw [Finset.sum_mul, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum_eq]
      exact Finset.sum_le_sum fun i _ => hterm i
    have htot : (c - C) * weightedPathLaplacianQuad k s x ≤
        (∑ i, β i * (x i) ^ 2) + c * weightedPathLaplacianQuad k s x := by
      have hC_eq : C = B2 * K * D / S + B1 * D := by
        dsimp [C]
        ring
      rw [hexpand, hC_eq]
      linarith
    have hpos : 0 < (c - C) * weightedPathLaplacianQuad k s x := mul_pos (sub_pos.mpr hc) hL_pos
    linarith

end KPClusterInertia
