-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Defs

/-!
# Proof of Remark 1.6 (Null-Line Obstruction in `d = 3`)

Proves unconditionally (zero external inputs, only Lean's three standard axioms) EVERY
claim in Remark 1.6:
- `#S = D` and radii lie in `[L, 2L)`;
- `|P_m - P_{m'}| = √2 |m - m'|`, `‖y_m - y_{m'}‖ = |m - m'| = |r_m - r_{m'}|`;
- `S` is `1`-separated in `ℝ^4` and obeys a uniform `O(1)` Frostman ball bound (`U₀ = 3`);
- pointwise kernel lower bound `K_1(P_m, P_{m'}) ≥ L² / (2 D)` for all `1 ≤ m, m' ≤ D`;
- the distant-pair shell `D/4 ≤ |P_m - P_{m'}| ≤ D` contains `≥ D² / 256` ordered pairs;
- actual mass comparability `L² D ≤ ∑ r_m² ≤ (9/4) L² D`;
- total positive tangency sum `∑ K_1(P_m, P_{m'}) ≥ (1/512) L² D`;
- explicit impossibility of any uniform `D^{-c}` saving (`c > 0`) relative to actual mass.
-/

@[expose] public section

open Finset

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

private lemma nullLine_spatial_dist (L : ℝ) (m₁ m₂ : ℕ) :
    ‖(nullLinePoint L m₁).1 - (nullLinePoint L m₂).1‖ = |(m₁ : ℝ) - (m₂ : ℝ)| := by
  have hsub : (nullLinePoint L m₁).1 - (nullLinePoint L m₂).1 =
      EuclideanSpace.single (0 : Fin 3) ((m₁ : ℝ) - (m₂ : ℝ)) := by
    ext i
    fin_cases i <;> simp [nullLinePoint]
  rw [hsub, EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private lemma nullLine_radius_diff (L : ℝ) (m₁ m₂ : ℕ) :
    (nullLinePoint L m₁).2 - (nullLinePoint L m₂).2 = (m₁ : ℝ) - (m₂ : ℝ) := by
  simp [nullLinePoint]

private lemma nullLine_param_dist (L : ℝ) (m₁ m₂ : ℕ) :
    euclidParamNorm (nullLinePoint L m₁ - nullLinePoint L m₂) =
      Real.sqrt 2 * |(m₁ : ℝ) - (m₂ : ℝ)| := by
  have h1 : (nullLinePoint L m₁ - nullLinePoint L m₂).1 =
      (nullLinePoint L m₁).1 - (nullLinePoint L m₂).1 := rfl
  have h2 : (nullLinePoint L m₁ - nullLinePoint L m₂).2 =
      (nullLinePoint L m₁).2 - (nullLinePoint L m₂).2 := rfl
  rw [euclidParamNorm, h1, h2, nullLine_spatial_dist, nullLine_radius_diff]
  have heq : |(m₁ : ℝ) - (m₂ : ℝ)| ^ 2 + ((m₁ : ℝ) - (m₂ : ℝ)) ^ 2 =
      2 * ((m₁ : ℝ) - (m₂ : ℝ)) ^ 2 := by
    rw [sq_abs]; ring
  rw [heq, Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]

private lemma nullLinePoint_inj (L : ℝ) : Function.Injective (nullLinePoint L) := by
  intro m₁ m₂ h
  have h2 : (nullLinePoint L m₁).2 = (nullLinePoint L m₂).2 := congrArg Prod.snd h
  simp only [nullLinePoint] at h2
  have hm : (m₁ : ℝ) = (m₂ : ℝ) := by linarith
  exact_mod_cast hm

private lemma nullLine_frostman (L : ℝ) (D : ℕ) :
    FrostmanBallBound 3 L ((Finset.Icc 1 D).image (nullLinePoint L)) := by
  intro x h hh1 _hhL
  set S := (Finset.Icc 1 D).image (nullLinePoint L)
  set F := S.filter (fun P => euclidParamNorm (P - x) < h)
  set A := (Finset.Icc 1 D).filter (fun m => euclidParamNorm (nullLinePoint L m - x) < h)
  have hcard_eq : F.card = A.card := by
    have hF : F = A.image (nullLinePoint L) := by
      ext P
      simp only [F, S, A, mem_filter, mem_image]
      constructor
      · rintro ⟨⟨m, hm, rfl⟩, hdist⟩
        exact ⟨m, ⟨hm, hdist⟩, rfl⟩
      · rintro ⟨m, ⟨hm, hdist⟩, rfl⟩
        exact ⟨⟨m, hm, rfl⟩, hdist⟩
    rw [hF, card_image_of_injective _ (nullLinePoint_inj L)]
  rw [hcard_eq]
  by_cases hA : A.Nonempty
  · obtain ⟨m₀, hm₀⟩ := hA
    set mMin := A.min' ⟨m₀, hm₀⟩
    set mMax := A.max' ⟨m₀, hm₀⟩
    have hmin_mem : mMin ∈ A := min'_mem A ⟨m₀, hm₀⟩
    have hmax_mem : mMax ∈ A := max'_mem A ⟨m₀, hm₀⟩
    have hmin_dist : |(L + (mMin : ℝ)) - x.2| < h := by
      have hd := (mem_filter.mp hmin_mem).2
      have hle : |(nullLinePoint L mMin - x).2| ≤ euclidParamNorm (nullLinePoint L mMin - x) := by
        rw [euclidParamNorm]
        calc |(nullLinePoint L mMin - x).2|
            = Real.sqrt ((nullLinePoint L mMin - x).2 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (‖(nullLinePoint L mMin - x).1‖ ^ 2 + (nullLinePoint L mMin - x).2 ^ 2) := by
              apply Real.sqrt_le_sqrt
              linarith [sq_nonneg ‖(nullLinePoint L mMin - x).1‖]
      exact lt_of_le_of_lt hle hd
    have hmax_dist : |(L + (mMax : ℝ)) - x.2| < h := by
      have hd := (mem_filter.mp hmax_mem).2
      have hle : |(nullLinePoint L mMax - x).2| ≤ euclidParamNorm (nullLinePoint L mMax - x) := by
        rw [euclidParamNorm]
        calc |(nullLinePoint L mMax - x).2|
            = Real.sqrt ((nullLinePoint L mMax - x).2 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (‖(nullLinePoint L mMax - x).1‖ ^ 2 + (nullLinePoint L mMax - x).2 ^ 2) := by
              apply Real.sqrt_le_sqrt
              linarith [sq_nonneg ‖(nullLinePoint L mMax - x).1‖]
      exact lt_of_le_of_lt hle hd
    have hdiff : (mMax : ℝ) - (mMin : ℝ) < 2 * h := by
      have h1 := abs_lt.mp hmin_dist
      have h2 := abs_lt.mp hmax_dist
      linarith
    have hsub : A ⊆ Finset.Icc mMin mMax := fun m hm =>
      Finset.mem_Icc.mpr ⟨min'_le A m hm, le_max' A m hm⟩
    have hcard_le : A.card ≤ mMax + 1 - mMin := by
      calc A.card ≤ (Finset.Icc mMin mMax).card := card_le_card hsub
        _ = mMax + 1 - mMin := Nat.card_Icc mMin mMax
    have hmin_le_max : mMin ≤ mMax := min'_le A mMax hmax_mem
    have hcardR : (A.card : ℝ) ≤ (mMax : ℝ) - (mMin : ℝ) + 1 := by
      have h1 : (A.card : ℝ) ≤ ((mMax + 1 - mMin : ℕ) : ℝ) := by exact_mod_cast hcard_le
      have h2 : ((mMax + 1 - mMin : ℕ) : ℝ) = (mMax : ℝ) + 1 - (mMin : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      linarith
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, card_empty, Nat.cast_zero]
    linarith

private lemma kernel_lower_bound_sharp (L N : ℝ) (D : ℕ) (hD : 4 ≤ D) (hDL : (D : ℝ) ≤ L / 2)
    (m₁ m₂ : ℕ) (hm₁ : m₁ ∈ Finset.Icc 1 D) (hm₂ : m₂ ∈ Finset.Icc 1 D) :
    (nullLinePoint L m₁).2 * (nullLinePoint L m₂).2 / (1 + |(m₁ : ℝ) - (m₂ : ℝ)|) ≤
      positiveTangencyKernel N (nullLinePoint L m₁) (nullLinePoint L m₂) := by
  have hDR : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hLpos : 0 < L := by linarith
  have hm1_ge : (1 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast (mem_Icc.mp hm₁).1
  have hm2_ge : (1 : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast (mem_Icc.mp hm₂).1
  unfold positiveTangencyKernel
  dsimp only
  rw [nullLine_spatial_dist]
  set d := |(m₁ : ℝ) - (m₂ : ℝ)|
  have hterm_nonneg : ∀ a : ℝ, 0 ≤ (1 + |a|) ^ (-N) := fun a =>
    Real.rpow_nonneg (by positivity) (-N)
  have hsum_ge_one : (1 : ℝ) ≤
      (1 + |(nullLinePoint L m₁).2 + (nullLinePoint L m₂).2 + d|) ^ (-N) +
      (1 + |(nullLinePoint L m₁).2 + (nullLinePoint L m₂).2 - d|) ^ (-N) +
      (1 + |(nullLinePoint L m₁).2 - (nullLinePoint L m₂).2 + d|) ^ (-N) +
      (1 + |(nullLinePoint L m₁).2 - (nullLinePoint L m₂).2 - d|) ^ (-N) := by
    rw [nullLine_radius_diff]
    by_cases hle : (m₂ : ℝ) ≤ (m₁ : ℝ)
    · have habs : d = (m₁ : ℝ) - (m₂ : ℝ) := abs_of_nonneg (by linarith)
      have h4 : (1 + |(m₁ : ℝ) - (m₂ : ℝ) - d|) ^ (-N) = 1 := by
        rw [habs, sub_self, abs_zero, add_zero, Real.one_rpow]
      linarith [hterm_nonneg ((nullLinePoint L m₁).2 + (nullLinePoint L m₂).2 + d),
                hterm_nonneg ((nullLinePoint L m₁).2 + (nullLinePoint L m₂).2 - d),
                hterm_nonneg ((m₁ : ℝ) - (m₂ : ℝ) + d)]
    · have habs : d = -((m₁ : ℝ) - (m₂ : ℝ)) := abs_of_neg (by linarith)
      have h3 : (1 + |(m₁ : ℝ) - (m₂ : ℝ) + d|) ^ (-N) = 1 := by
        rw [habs, add_neg_cancel, abs_zero, add_zero, Real.one_rpow]
      linarith [hterm_nonneg ((nullLinePoint L m₁).2 + (nullLinePoint L m₂).2 + d),
                hterm_nonneg ((nullLinePoint L m₁).2 + (nullLinePoint L m₂).2 - d),
                hterm_nonneg ((m₁ : ℝ) - (m₂ : ℝ) - d)]
  have hfrac_nonneg : 0 ≤ (nullLinePoint L m₁).2 * (nullLinePoint L m₂).2 /
      (1 + |(m₁ : ℝ) - (m₂ : ℝ)|) := by
    simp only [nullLinePoint]
    positivity
  nlinarith

private lemma kernel_lower_bound (L N : ℝ) (D : ℕ) (hD : 4 ≤ D) (hDL : (D : ℝ) ≤ L / 2)
    (m₁ m₂ : ℕ) (hm₁ : m₁ ∈ Finset.Icc 1 D) (hm₂ : m₂ ∈ Finset.Icc 1 D) :
    L ^ 2 / (2 * (D : ℝ)) ≤ positiveTangencyKernel N (nullLinePoint L m₁) (nullLinePoint L m₂) := by
  have hDR : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hLpos : 0 < L := by linarith
  have hm1_le : (m₁ : ℝ) ≤ (D : ℝ) := by exact_mod_cast (mem_Icc.mp hm₁).2
  have hm2_le : (m₂ : ℝ) ≤ (D : ℝ) := by exact_mod_cast (mem_Icc.mp hm₂).2
  have hm1_ge : (1 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast (mem_Icc.mp hm₁).1
  have hm2_ge : (1 : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast (mem_Icc.mp hm₂).1
  have hnum : L ^ 2 ≤ (nullLinePoint L m₁).2 * (nullLinePoint L m₂).2 := by
    simp only [nullLinePoint]; nlinarith
  have hden_pos : 0 < 1 + |(m₁ : ℝ) - (m₂ : ℝ)| := by positivity
  have hden_le : 1 + |(m₁ : ℝ) - (m₂ : ℝ)| ≤ 2 * (D : ℝ) := by
    have habs_le : |(m₁ : ℝ) - (m₂ : ℝ)| ≤ (D : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hfrac : L ^ 2 / (2 * (D : ℝ)) ≤
      (nullLinePoint L m₁).2 * (nullLinePoint L m₂).2 / (1 + |(m₁ : ℝ) - (m₂ : ℝ)|) := by
    calc L ^ 2 / (2 * (D : ℝ))
        ≤ L ^ 2 / (1 + |(m₁ : ℝ) - (m₂ : ℝ)|) :=
          div_le_div_of_nonneg_left (sq_nonneg L) hden_pos hden_le
      _ ≤ (nullLinePoint L m₁).2 * (nullLinePoint L m₂).2 / (1 + |(m₁ : ℝ) - (m₂ : ℝ)|) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
  exact le_trans hfrac (kernel_lower_bound_sharp L N D hD hDL m₁ m₂ hm₁ hm₂)

/-- Full unconditional proof of Remark 1.6 (`rem_1_6_null_line_obstruction`), including
cardinality, exact distances, pointwise kernel lower bound, shell pair count, actual
mass comparability `L² D ≤ ∑ r_m² ≤ (9/4) L² D`, and impossibility of any uniform
`D^{-c}` saving. -/
theorem rem_1_6_null_line_obstruction_proved :
    ∃ U₀ c_lb : ℝ, 0 < U₀ ∧ 0 < c_lb ∧
      (∀ (L N : ℝ) (D : ℕ),
        4 ≤ D →
        (D : ℝ) ≤ L / 2 →
        0 < N →
        let S : Finset (Param 3) := (Finset.Icc 1 D).image (nullLinePoint L)
        let Pairs := ((Finset.Icc 1 D) ×ˢ (Finset.Icc 1 D)).filter (fun p =>
          (D : ℝ) / 4 ≤ euclidParamNorm (nullLinePoint L p.1 - nullLinePoint L p.2) ∧
          euclidParamNorm (nullLinePoint L p.1 - nullLinePoint L p.2) ≤ (D : ℝ))
        S.card = D ∧
        (∀ P ∈ S, L ≤ P.2 ∧ P.2 < 2 * L) ∧
        IsParamSeparated 1 S ∧
        FrostmanBallBound U₀ L S ∧
        (∀ m₁ ∈ Finset.Icc 1 D, ∀ m₂ ∈ Finset.Icc 1 D,
          euclidParamNorm (nullLinePoint L m₁ - nullLinePoint L m₂) =
            Real.sqrt 2 * |(m₁ : ℝ) - (m₂ : ℝ)| ∧
          ‖(nullLinePoint L m₁).1 - (nullLinePoint L m₂).1‖ = |(m₁ : ℝ) - (m₂ : ℝ)| ∧
          |(nullLinePoint L m₁).2 - (nullLinePoint L m₂).2| = |(m₁ : ℝ) - (m₂ : ℝ)| ∧
          (nullLinePoint L m₁).2 * (nullLinePoint L m₂).2 / (1 + |(m₁ : ℝ) - (m₂ : ℝ)|) ≤
            positiveTangencyKernel N (nullLinePoint L m₁) (nullLinePoint L m₂) ∧
          L ^ 2 / (2 * (D : ℝ)) ≤
            positiveTangencyKernel N (nullLinePoint L m₁) (nullLinePoint L m₂)) ∧
        (D : ℝ) ^ 2 / 256 ≤ (Pairs.card : ℝ) ∧
        (L ^ 2 * (D : ℝ) ≤ ∑ P ∈ S, P.2 ^ 2 ∧
          ∑ P ∈ S, P.2 ^ 2 ≤ (9 / 4 : ℝ) * L ^ 2 * (D : ℝ)) ∧
        c_lb * L ^ 2 * (D : ℝ) ≤
          ∑ p ∈ Pairs,
            positiveTangencyKernel N (nullLinePoint L p.1) (nullLinePoint L p.2)) ∧
      (∀ (N c C : ℝ), 0 < N → 0 < c → 0 < C →
        ∃ (D : ℕ) (L : ℝ), 4 ≤ D ∧ (D : ℝ) ≤ L / 2 ∧
          let S : Finset (Param 3) := (Finset.Icc 1 D).image (nullLinePoint L)
          let Pairs := ((Finset.Icc 1 D) ×ˢ (Finset.Icc 1 D)).filter (fun p =>
            (D : ℝ) / 4 ≤ euclidParamNorm (nullLinePoint L p.1 - nullLinePoint L p.2) ∧
            euclidParamNorm (nullLinePoint L p.1 - nullLinePoint L p.2) ≤ (D : ℝ))
          C * (D : ℝ) ^ (-c) * (∑ P ∈ S, P.2 ^ 2) <
            ∑ p ∈ Pairs,
              positiveTangencyKernel N (nullLinePoint L p.1) (nullLinePoint L p.2)) := by
  have hmain : ∀ (L N : ℝ) (D : ℕ),
      4 ≤ D →
      (D : ℝ) ≤ L / 2 →
      0 < N →
      let S : Finset (Param 3) := (Finset.Icc 1 D).image (nullLinePoint L)
      let Pairs := ((Finset.Icc 1 D) ×ˢ (Finset.Icc 1 D)).filter (fun p =>
        (D : ℝ) / 4 ≤ euclidParamNorm (nullLinePoint L p.1 - nullLinePoint L p.2) ∧
        euclidParamNorm (nullLinePoint L p.1 - nullLinePoint L p.2) ≤ (D : ℝ))
      S.card = D ∧
      (∀ P ∈ S, L ≤ P.2 ∧ P.2 < 2 * L) ∧
      IsParamSeparated 1 S ∧
      FrostmanBallBound 3 L S ∧
      (∀ m₁ ∈ Finset.Icc 1 D, ∀ m₂ ∈ Finset.Icc 1 D,
        euclidParamNorm (nullLinePoint L m₁ - nullLinePoint L m₂) =
          Real.sqrt 2 * |(m₁ : ℝ) - (m₂ : ℝ)| ∧
        ‖(nullLinePoint L m₁).1 - (nullLinePoint L m₂).1‖ = |(m₁ : ℝ) - (m₂ : ℝ)| ∧
        |(nullLinePoint L m₁).2 - (nullLinePoint L m₂).2| = |(m₁ : ℝ) - (m₂ : ℝ)| ∧
        (nullLinePoint L m₁).2 * (nullLinePoint L m₂).2 / (1 + |(m₁ : ℝ) - (m₂ : ℝ)|) ≤
          positiveTangencyKernel N (nullLinePoint L m₁) (nullLinePoint L m₂) ∧
        L ^ 2 / (2 * (D : ℝ)) ≤
          positiveTangencyKernel N (nullLinePoint L m₁) (nullLinePoint L m₂)) ∧
      (D : ℝ) ^ 2 / 256 ≤ (Pairs.card : ℝ) ∧
      (L ^ 2 * (D : ℝ) ≤ ∑ P ∈ S, P.2 ^ 2 ∧
        ∑ P ∈ S, P.2 ^ 2 ≤ (9 / 4 : ℝ) * L ^ 2 * (D : ℝ)) ∧
      (1 / 512 : ℝ) * L ^ 2 * (D : ℝ) ≤
        ∑ p ∈ Pairs,
          positiveTangencyKernel N (nullLinePoint L p.1) (nullLinePoint L p.2) := by
    intro L N D hD hDL hN
    dsimp only
    have hDR : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hLge : 8 ≤ L := by linarith
    have hScard : ((Finset.Icc 1 D).image (nullLinePoint L)).card = D := by
      rw [card_image_of_injective _ (nullLinePoint_inj L), Nat.card_Icc]
      omega
    -- Shell cardinality bound
    set Pairs := ((Finset.Icc 1 D) ×ˢ (Finset.Icc 1 D)).filter (fun p =>
      (D : ℝ) / 4 ≤ euclidParamNorm (nullLinePoint L p.1 - nullLinePoint L p.2) ∧
      euclidParamNorm (nullLinePoint L p.1 - nullLinePoint L p.2) ≤ (D : ℝ))
    have hcard_R : (D : ℝ) ^ 2 / 256 ≤ (Pairs.card : ℝ) := by
      set W_idx := (Finset.Icc 1 (D / 4)) ×ˢ (Finset.Icc (D / 4 + 1) (D / 2))
      let f : ℕ × ℕ → ℕ × ℕ := fun p => (p.1, p.1 + p.2)
      have hf_inj : Function.Injective f := by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
        simp only [f, Prod.mk.injEq] at h
        exact Prod.ext h.1 (by omega)
      have hW_sub : W_idx.image f ⊆ Pairs := by
        intro q hq
        rcases mem_image.mp hq with ⟨⟨m, k⟩, hmk, rfl⟩
        rcases mem_product.mp hmk with ⟨hm, hk⟩
        rcases mem_Icc.mp hm with ⟨hm1, hm2⟩
        rcases mem_Icc.mp hk with ⟨hk1, hk2⟩
        rw [mem_filter, mem_product]
        simp only [f]
        refine ⟨⟨mem_Icc.mpr ⟨hm1, by omega⟩, mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
        rw [nullLine_param_dist]
        have hdiff : |(m : ℝ) - ((m + k : ℕ) : ℝ)| = (k : ℝ) := by
          rw [Nat.cast_add]
          have : (m : ℝ) - ((m : ℝ) + (k : ℝ)) = -(k : ℝ) := by ring
          rw [this, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
        rw [hdiff]
        have hsqrt2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have hk_gt : (D : ℝ) / 4 ≤ (k : ℝ) := by
          have hnat : D < 4 * (D / 4 + 1) := by omega
          have hnatR : (D : ℝ) < 4 * ((D / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
          have hkR : ((D / 4 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          linarith
        have hk_le : (k : ℝ) ≤ (D : ℝ) / 2 := by
          have hnat : 2 * (D / 2) ≤ D := by omega
          have hnatR : 2 * ((D / 2 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hnat
          have hkR : (k : ℝ) ≤ ((D / 2 : ℕ) : ℝ) := by exact_mod_cast hk2
          linarith
        constructor <;> nlinarith
      have hcard_W : (D / 4) * (D / 2 - D / 4) ≤ Pairs.card := by
        have h1 : (W_idx.image f).card ≤ Pairs.card := card_le_card hW_sub
        rw [card_image_of_injective _ hf_inj, card_product, Nat.card_Icc, Nat.card_Icc] at h1
        have ha : D / 4 + 1 - 1 = D / 4 := by omega
        have hb : D / 2 + 1 - (D / 4 + 1) = D / 2 - D / 4 := by omega
        rwa [ha, hb] at h1
      have h1 : (D : ℝ) / 16 ≤ ((D / 4 : ℕ) : ℝ) := by
        have hnat : D ≤ 16 * (D / 4) := by omega
        have hnatR : (D : ℝ) ≤ 16 * ((D / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have h2 : (D : ℝ) / 16 ≤ ((D / 2 - D / 4 : ℕ) : ℝ) := by
        have hnat : D ≤ 16 * (D / 2 - D / 4) := by omega
        have hnatR : (D : ℝ) ≤ 16 * ((D / 2 - D / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have h3 : ((D / 4 : ℕ) : ℝ) * ((D / 2 - D / 4 : ℕ) : ℝ) ≤ (Pairs.card : ℝ) := by
        exact_mod_cast hcard_W
      nlinarith
    refine ⟨hScard, ?_, ?_, nullLine_frostman L D, ?_, hcard_R, ?_, ?_⟩
    · -- Radii in [L, 2L)
      intro P hP
      rcases mem_image.mp hP with ⟨m, hm, rfl⟩
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
      have hmD : (m : ℝ) ≤ (D : ℝ) := by exact_mod_cast (mem_Icc.mp hm).2
      simp only [nullLinePoint]
      constructor <;> linarith
    · -- 1-separated
      intro P hP Q hQ hPQ
      rcases mem_image.mp hP with ⟨m₁, _, rfl⟩
      rcases mem_image.mp hQ with ⟨m₂, _, rfl⟩
      have hne : m₁ ≠ m₂ := fun h => hPQ (by rw [h])
      rw [nullLine_param_dist]
      have hge1 : (1 : ℝ) ≤ |(m₁ : ℝ) - (m₂ : ℝ)| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hnat : m₁ + 1 ≤ m₂ := hlt
          have hr : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hnat
          rw [abs_of_neg (by linarith)]; linarith
        · have hnat : m₂ + 1 ≤ m₁ := hgt
          have hr : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast hnat
          rw [abs_of_pos (by linarith)]; linarith
      have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      nlinarith
    · -- Exact distances + pointwise kernel lower bound
      intro m₁ hm₁ m₂ hm₂
      refine ⟨nullLine_param_dist L m₁ m₂, nullLine_spatial_dist L m₁ m₂, ?_,
        kernel_lower_bound_sharp L N D hD hDL m₁ m₂ hm₁ hm₂,
        kernel_lower_bound L N D hD hDL m₁ m₂ hm₁ hm₂⟩
      rw [nullLine_radius_diff]
    · -- Actual mass comparability: L² D ≤ ∑_{P ∈ S} P.2² ≤ (9/4) L² D
      have hsum_eq : ∑ P ∈ (Finset.Icc 1 D).image (nullLinePoint L), P.2 ^ 2 =
          ∑ m ∈ Finset.Icc 1 D, (L + (m : ℝ)) ^ 2 := by
        rw [sum_image (fun a _ b _ h => nullLinePoint_inj L h)]
        rfl
      rw [hsum_eq]
      have hcard_Icc : ((Finset.Icc 1 D).card : ℝ) = (D : ℝ) := by
        rw [Nat.card_Icc]; exact_mod_cast (show D + 1 - 1 = D by omega)
      constructor
      · calc L ^ 2 * (D : ℝ)
            = ∑ _m ∈ Finset.Icc 1 D, L ^ 2 := by
              rw [sum_const, nsmul_eq_mul, hcard_Icc, mul_comm]
          _ ≤ ∑ m ∈ Finset.Icc 1 D, (L + (m : ℝ)) ^ 2 := by
              apply Finset.sum_le_sum
              intro m hm
              have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
              nlinarith
      · calc ∑ m ∈ Finset.Icc 1 D, (L + (m : ℝ)) ^ 2
            ≤ ∑ _m ∈ Finset.Icc 1 D, (9 / 4 : ℝ) * L ^ 2 := by
              apply Finset.sum_le_sum
              intro m hm
              have hmD : (m : ℝ) ≤ (D : ℝ) := by exact_mod_cast (mem_Icc.mp hm).2
              have hrad : L + (m : ℝ) ≤ (3 / 2 : ℝ) * L := by linarith
              have hrad_nn : 0 ≤ L + (m : ℝ) := by positivity
              nlinarith
          _ = (9 / 4 : ℝ) * L ^ 2 * (D : ℝ) := by
              rw [sum_const, nsmul_eq_mul, hcard_Icc]; ring
    · -- Positive tangency sum lower bound
      have hsum_ge : (Pairs.card : ℝ) * (L ^ 2 / (2 * (D : ℝ))) ≤
          ∑ p ∈ Pairs, positiveTangencyKernel N (nullLinePoint L p.1) (nullLinePoint L p.2) := by
        calc (Pairs.card : ℝ) * (L ^ 2 / (2 * (D : ℝ)))
            = ∑ _p ∈ Pairs, (L ^ 2 / (2 * (D : ℝ))) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ p ∈ Pairs, positiveTangencyKernel N (nullLinePoint L p.1) (nullLinePoint L p.2) := by
              apply Finset.sum_le_sum
              intro p hp
              have hmem := (mem_product.mp (mem_filter.mp hp).1)
              exact kernel_lower_bound L N D hD hDL p.1 p.2 hmem.1 hmem.2
      have hstep : (1 / 512 : ℝ) * L ^ 2 * (D : ℝ) ≤ (Pairs.card : ℝ) * (L ^ 2 / (2 * (D : ℝ))) := by
        have hDpos : (0 : ℝ) < (D : ℝ) := by linarith
        have hrew : ((D : ℝ) ^ 2 / 256) * (L ^ 2 / (2 * (D : ℝ))) = (1 / 512 : ℝ) * L ^ 2 * (D : ℝ) := by
          field_simp [ne_of_gt hDpos]
          ring
        rw [← hrew]
        have hfac_nn : 0 ≤ L ^ 2 / (2 * (D : ℝ)) := by positivity
        exact mul_le_mul_of_nonneg_right hcard_R hfac_nn
      linarith
  refine ⟨3, 1 / 512, by norm_num, by norm_num, hmain, ?_⟩
  -- Explicit impossibility of any uniform D^{-c} power saving
  intro N c C hN hc hC
  -- Choose D large enough so that D^c > 1152 * C (since (9/4) / (1/512) = 1152)
  set M : ℝ := (1152 * C) ^ (1 / c)
  obtain ⟨n, hn⟩ := exists_nat_gt M
  set D : ℕ := max 4 (n + 1)
  refine ⟨D, 2 * (D : ℝ), le_max_left 4 (n + 1), by linarith, ?_⟩
  dsimp only
  have hD4 : 4 ≤ D := le_max_left 4 (n + 1)
  have hDR : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD4
  have hDpos : (0 : ℝ) < (D : ℝ) := by linarith
  have hMlt : M < (D : ℝ) := by
    have h1 : (n : ℝ) < (D : ℝ) := by
      have : n < D := lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right 4 (n + 1))
      exact_mod_cast this
    linarith
  have hM_nn : 0 ≤ M := Real.rpow_nonneg (by positivity) _
  have hDc_gt : 1152 * C < (D : ℝ) ^ c := by
    have hpow := Real.rpow_lt_rpow hM_nn hMlt hc
    have hMc : M ^ c = 1152 * C := by
      dsimp only [M]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hc), Real.rpow_one]
    linarith
  have hDneg_lt : C * (D : ℝ) ^ (-c) < 1 / 1152 := by
    rw [Real.rpow_neg hDpos.le, ← div_eq_mul_inv, div_lt_iff₀ (Real.rpow_pos_of_pos hDpos c)]
    linarith
  have hspec := hmain (2 * (D : ℝ)) N D hD4 (by linarith) hN
  dsimp only at hspec
  have hmass_ub := hspec.2.2.2.2.2.2.1.2
  have hsum_lb := hspec.2.2.2.2.2.2.2
  have hL2D_pos : (0 : ℝ) < (2 * (D : ℝ)) ^ 2 * (D : ℝ) := by positivity
  have h1 : C * (D : ℝ) ^ (-c) * (∑ P ∈ (Finset.Icc 1 D).image (nullLinePoint (2 * (D : ℝ))), P.2 ^ 2)
      ≤ C * (D : ℝ) ^ (-c) * ((9 / 4 : ℝ) * (2 * (D : ℝ)) ^ 2 * (D : ℝ)) := by
    have hfac_nn : 0 ≤ C * (D : ℝ) ^ (-c) := mul_nonneg hC.le (Real.rpow_nonneg hDpos.le _)
    exact mul_le_mul_of_nonneg_left hmass_ub hfac_nn
  have h2 : C * (D : ℝ) ^ (-c) * ((9 / 4 : ℝ) * (2 * (D : ℝ)) ^ 2 * (D : ℝ)) <
      (1 / 512 : ℝ) * (2 * (D : ℝ)) ^ 2 * (D : ℝ) := by
    have hrew : (1 / 512 : ℝ) * (2 * (D : ℝ)) ^ 2 * (D : ℝ) =
        (1 / 1152 : ℝ) * ((9 / 4 : ℝ) * (2 * (D : ℝ)) ^ 2 * (D : ℝ)) := by ring
    rw [hrew]
    exact mul_lt_mul_of_pos_right hDneg_lt (by positivity)
  linarith

end

end ZeroLossLocalSmoothing.Proofs
