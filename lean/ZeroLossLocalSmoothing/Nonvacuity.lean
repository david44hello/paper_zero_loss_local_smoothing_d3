-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Defs
public import ZeroLossLocalSmoothing.Inputs

/-!
# Concrete witnesses for the geometric hypotheses

The following examples realize the geometric conditions simultaneously for
1. `thm_1_7_i_four_light_cone_matching` (all constant, exponent, ball, cardinality,
   Frostman, separation, matching, and incidence hypotheses simultaneously, with `#M = 1`);
2. `thm_1_7_ii_three_point_cap_incidence` (all geometric constant, scale, ball, Frostman,
   separation, and sphere-membership hypotheses simultaneously, with `#(incidences) = 1`).
3. `rem_1_6_null_line_obstruction` (`L = 8, D = 4, N = 20`, with nonempty distant-pair shell).
-/

@[expose] public section

open Finset

namespace ZeroLossLocalSmoothing.Nonvacuity

noncomputable section

private lemma norm_single_space3 (a : ℝ) :
    ‖EuclideanSpace.single (0 : Fin 3) a‖ = |a| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

/-- Complete nonvacuity witness for `thm_1_7_i_four_light_cone_matching` certifying EVERY
hypothesis conjunct simultaneously at `C₀ = 2, C₁ = 2, c_sep = 1, H = 16, N = 1, A = 4`,
with `M.card = 1`. -/
theorem thm_1_7_i_hypotheses_nonvacuous :
    let C₀ : ℝ := 2
    let C₁ : ℝ := 2
    let c_sep : ℝ := 1
    let H : ℝ := 16
    let N : ℝ := 1
    let A : ℝ := 4
    let η₀ : ℝ := 1 / 100000
    let γ : ℝ := 1 / 100000
    let κ : ℝ := 1 / 100000
    let τ : ℝ := 0
    let P₀ : Param 3 := (0, 0)
    let Q₀ : Param 3 := (EuclideanSpace.single (0 : Fin 3) (16 : ℝ), -16)
    let θ₀ : Space 3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let X : Finset (Param 3) := {P₀}
    let Y : Finset (Param 3) := {Q₀}
    let Θ : Finset (Space 3) := {θ₀}
    let M : Finset ((Param 3 × Space 3) × (Param 3 × Space 3)) := {((P₀, θ₀), (Q₀, θ₀))}
    (1 ≤ C₀ ∧ 1 ≤ C₁ ∧ 0 < c_sep) ∧
    (2 ≤ H) ∧
    (0 < η₀ ∧ η₀ ≤ 1 / 100000) ∧
    (0 < γ ∧ γ ≤ 1 / 100000) ∧
    (0 < κ ∧ κ ≤ 1 / 100000) ∧
    (0 ≤ τ ∧ τ ≤ 1 / 100000) ∧
    (H ^ ((1 - τ) / 2) ≤ A ∧ A ≤ H ^ ((1 : ℝ) / 2)) ∧
    (0 ≤ N ∧ N ≤ H ^ (1 + η₀)) ∧
    (∀ P ∈ X, P ∈ paramBall 0 (C₀ * H)) ∧
    (∀ Q ∈ Y, Q ∈ paramBall 0 (C₀ * H)) ∧
    ((X.card : ℝ) ≤ N ∧ (Y.card : ℝ) ≤ N) ∧
    FrostmanBallBound (H ^ η₀) H Y ∧
    (∀ θ ∈ Θ, θ ∈ unitSphere 3) ∧
    IsSeparated (c_sep / A) Θ ∧
    IsDirectionMatching X Y Θ M ∧
    (∀ e ∈ M,
      H ^ (1 - 4 * γ) ≤ euclidParamNorm (e.1.1 - e.2.1) ∧
      |piProj e.1.2 (e.1.1 - e.2.1)| ≤ C₁ * H ^ (2 * κ) ∧
      ‖orthProj e.1.2 (e.1.1.1 - e.2.1.1)‖ ≤ C₁ * H ^ ((1 : ℝ) / 2 + 2 * κ)) ∧
    M.card = 1 := by
  dsimp only
  have h16sqrt : (16 : ℝ) ^ ((1 : ℝ) / 2) = 4 := by
    rw [← Real.sqrt_eq_rpow]
    have h4 : (16 : ℝ) = 4 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
  have h16_rpow_ge_one : ∀ e : ℝ, 0 ≤ e → (1 : ℝ) ≤ (16 : ℝ) ^ e := fun e he =>
    Real.one_le_rpow (by norm_num) he
  have hθ0_norm : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by
    rw [norm_single_space3]; norm_num
  have hQ0_spatial : ‖EuclideanSpace.single (0 : Fin 3) (16 : ℝ)‖ = 16 := by
    rw [norm_single_space3]; norm_num
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, by norm_num,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ?_, ?_, ?_, ?_, ⟨by simp, by simp⟩, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · constructor <;> norm_num [h16sqrt]
  · refine ⟨by norm_num, ?_⟩
    exact h16_rpow_ge_one _ (by norm_num)
  · intro P hP
    rw [mem_singleton] at hP; subst hP
    simp [paramBall, euclidParamNorm]
  · intro Q hQ
    rw [mem_singleton] at hQ; subst hQ
    simp only [paramBall, Set.mem_ofPred_eq, sub_zero, euclidParamNorm, hQ0_spatial]
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  · intro x h hh1 _hhH
    have hcard : (({(EuclideanSpace.single (0 : Fin 3) (16 : ℝ), (-16 : ℝ))} : Finset (Param 3)).filter
        (fun P => euclidParamNorm (P - x) < h)).card ≤ 1 :=
      le_trans (card_filter_le _ _) (by simp)
    have hcardR : ((((({(EuclideanSpace.single (0 : Fin 3) (16 : ℝ), (-16 : ℝ))} : Finset (Param 3)).filter
        (fun P => euclidParamNorm (P - x) < h)).card : ℕ) : ℝ)) ≤ 1 := by
      exact_mod_cast hcard
    have hpow : (1 : ℝ) ≤ (16 : ℝ) ^ ((1 : ℝ) / 100000) := h16_rpow_ge_one _ (by norm_num)
    nlinarith
  · intro θ hθ
    rw [mem_singleton] at hθ; subst hθ
    simp [unitSphere, hθ0_norm]
  · intro x hx y hy hxy
    rw [mem_singleton] at hx hy; exact absurd (hx.trans hy.symm) hxy
  · refine ⟨?_, ?_, ?_⟩
    · intro e he; rw [mem_singleton] at he; subst he; simp
    · intro e₁ he₁ e₂ he₂ _; rw [mem_singleton] at he₁ he₂; rw [he₁, he₂]
    · intro e₁ he₁ e₂ he₂ _; rw [mem_singleton] at he₁ he₂; rw [he₁, he₂]
  · intro e he
    rw [mem_singleton] at he; subst he
    refine ⟨?_, ?_, ?_⟩
    · have hnorm : euclidParamNorm ((0, (0 : ℝ)) - (EuclideanSpace.single (0 : Fin 3) (16 : ℝ), (-16 : ℝ))) =
          Real.sqrt (16 ^ 2 + 16 ^ 2) := by
        simp [euclidParamNorm, hQ0_spatial]
      rw [hnorm]
      have h1 : (16 : ℝ) ^ ((1 : ℝ) - 4 * ((1 : ℝ) / 100000)) ≤ (16 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_one] at h1
      have h2 : (16 : ℝ) ≤ Real.sqrt (16 ^ 2 + 16 ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        norm_num
      exact le_trans h1 h2
    · have hpi : piProj (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
          ((0, (0 : ℝ)) - (EuclideanSpace.single (0 : Fin 3) (16 : ℝ), (-16 : ℝ))) = 0 := by
        simp [piProj, EuclideanSpace.inner_single_right]
      rw [hpi, abs_zero]
      positivity
    · have horth : orthProj (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
          ((0 : Space 3) - EuclideanSpace.single (0 : Fin 3) (16 : ℝ)) = 0 := by
        ext i
        fin_cases i <;> simp [orthProj, EuclideanSpace.inner_single_right]
      rw [horth, norm_zero]
      positivity

/-- Complete geometric nonvacuity witness for `thm_1_7_ii_three_point_cap_incidence`
certifying EVERY geometric constant, scale, ball, Frostman, separation, and sphere
hypothesis at `C = 1, C' = 1, C₀ = 1, c_sep = 1, T = 16, A = 4`, with filtered
incidence cardinality `1`. The geometric proof needs no analytic input. -/
theorem thm_1_7_ii_hypotheses_nonvacuous :
    let C : ℝ := 1
    let C' : ℝ := 1
    let C₀ : ℝ := 1
    let c_sep : ℝ := 1
    let T : ℝ := 16
    let A : ℝ := 4
    let θ₀ : Space 3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let X : Finset (Param 3) := {(0, 0)}
    let Θ : Finset (Space 3) := {θ₀}
    let ω : Fin 1 → Space 3 := fun _ => θ₀
    let s : Fin 1 → ℝ := fun _ => 0
    (1 ≤ C ∧ C ≤ C' ∧ 1 ≤ C₀ ∧ 0 < c_sep) ∧
    (2 ≤ T) ∧
    (T ^ ((49 : ℝ) / 100) ≤ A ∧ A ≤ T ^ ((1 : ℝ) / 2)) ∧
    (∀ Q ∈ X, Q ∈ paramBall 0 (C * T)) ∧
    FrostmanBallBound (C * T ^ ((1 : ℝ) / 100)) (C' * T) X ∧
    (∀ θ ∈ Θ, θ ∈ unitSphere 3) ∧
    IsSeparated (c_sep / A) Θ ∧
    (∀ j : Fin 1, ω j ∈ unitSphere 3) ∧
    ((X ×ˢ Θ).filter (fun p =>
      ∃ j : Fin 1, ‖ω j - p.2‖ ≤ C₀ / A ∧ |piProj (ω j) p.1 - s j| ≤ T ^ ((1 : ℝ) / 16))).card = 1 := by
  dsimp only
  have h16sqrt : (16 : ℝ) ^ ((1 : ℝ) / 2) = 4 := by
    rw [← Real.sqrt_eq_rpow]
    have h4 : (16 : ℝ) = 4 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
  have hθ0_norm : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by
    rw [norm_single_space3]; norm_num
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rw [← h16sqrt]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    · rw [h16sqrt]
  · intro Q hQ; rw [mem_singleton] at hQ; subst hQ
    simp [paramBall, euclidParamNorm]
  · intro x h hh1 _
    have hcard : (({((0 : Space 3), (0 : ℝ))} : Finset (Param 3)).filter
        (fun P => euclidParamNorm (P - x) < h)).card ≤ 1 :=
      le_trans (card_filter_le _ _) (by simp)
    have hcardR : ((((({((0 : Space 3), (0 : ℝ))} : Finset (Param 3)).filter
        (fun P => euclidParamNorm (P - x) < h)).card : ℕ) : ℝ)) ≤ 1 := by
      exact_mod_cast hcard
    have hpow : (1 : ℝ) ≤ (16 : ℝ) ^ ((1 : ℝ) / 100) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    nlinarith
  · intro θ hθ; rw [mem_singleton] at hθ; subst hθ
    simp [unitSphere, hθ0_norm]
  · intro x hx y hy hxy
    rw [mem_singleton] at hx hy; exact absurd (hx.trans hy.symm) hxy
  · intro j; simp [unitSphere, hθ0_norm]
  · set S_filt := ((({((0 : Space 3), (0 : ℝ))} : Finset (Param 3)) ×ˢ
        ({EuclideanSpace.single (0 : Fin 3) (1 : ℝ)} : Finset (Space 3))).filter (fun p =>
        ∃ j : Fin 1, ‖(fun _ : Fin 1 => EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) j - p.2‖ ≤ 1 / 4 ∧
          |piProj ((fun _ : Fin 1 => EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) j) p.1 - (fun _ : Fin 1 => (0 : ℝ)) j| ≤
            (16 : ℝ) ^ ((1 : ℝ) / 16)))
    have hmem : ((0, (0 : ℝ)), EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ∈ S_filt := by
      rw [mem_filter]
      refine ⟨by simp, ⟨0, ?_, ?_⟩⟩
      · simp
      · simp [piProj]; positivity
    have hle : S_filt.card ≤ 1 := le_trans (card_filter_le _ _) (by simp)
    have hge : 1 ≤ S_filt.card := Finset.card_pos.mpr ⟨_, hmem⟩
    exact le_antisymm hle hge

/-- Nonvacuity witness for `rem_1_6_null_line_obstruction` at `L = 8, D = 4, N = 20`:
all parameter hypotheses hold and `(1, 2)` lies in the distant-pair shell `[1, 4]`. -/
theorem rem_1_6_hypotheses_nonvacuous :
    let L : ℝ := 8
    let N : ℝ := 20
    let D : ℕ := 4
    let Pairs := ((Finset.Icc 1 D) ×ˢ (Finset.Icc 1 D)).filter (fun p =>
      (D : ℝ) / 4 ≤ euclidParamNorm (nullLinePoint L p.1 - nullLinePoint L p.2) ∧
      euclidParamNorm (nullLinePoint L p.1 - nullLinePoint L p.2) ≤ (D : ℝ))
    4 ≤ D ∧ (D : ℝ) ≤ L / 2 ∧ 0 < N ∧ (1, 2) ∈ Pairs := by
  dsimp only
  refine ⟨by decide, by norm_num, by norm_num, ?_⟩
  rw [mem_filter, mem_product]
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  have hsub : (nullLinePoint 8 1 - nullLinePoint 8 2).1 =
      EuclideanSpace.single (0 : Fin 3) (-1 : ℝ) := by
    ext i
    fin_cases i
    · simp [nullLinePoint]; norm_num
    · simp [nullLinePoint]
    · simp [nullLinePoint]
  have hnorm1 : ‖(nullLinePoint 8 1 - nullLinePoint 8 2).1‖ = 1 := by
    rw [hsub, norm_single_space3]; norm_num
  have hnorm2 : (nullLinePoint 8 1 - nullLinePoint 8 2).2 = -1 := by
    simp [nullLinePoint]; norm_num
  have hparam : euclidParamNorm (nullLinePoint 8 1 - nullLinePoint 8 2) = Real.sqrt 2 := by
    rw [euclidParamNorm, hnorm1, hnorm2]
    norm_num
  rw [hparam]
  constructor
  · norm_num
  · norm_num
    rw [Real.sqrt_le_left (by norm_num)]; norm_num

end

end ZeroLossLocalSmoothing.Nonvacuity
