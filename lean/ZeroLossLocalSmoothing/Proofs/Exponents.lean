-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Defs

/-!
# Exact Exponent Identities, Density Iteration Recurrence, and Stein--Weiss Weights

Ports the paper's verified algebraic and scaling identities (`LocalSmoothingExponents.lean`)
directly onto the shared definitions in `ZeroLossLocalSmoothing.Defs` (`sDecay`, `pCrit`,
`qCrit`, `sPlus`, `alphaBR`) without external estimates.
-/

@[expose] public section

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

theorem pc_qc_conjugate {d : ℕ} (hd : 3 ≤ d) :
    1 / pCrit d + 1 / qCrit d = 1 := by
  unfold pCrit qCrit
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : (d : ℝ) ≠ 0 := by linarith
  have h2 : (d : ℝ) + 1 ≠ 0 := by linarith
  have h3 : (d : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

theorem single_scale_exponent_identity {d : ℕ} (hd : 3 ≤ d) :
    sDecay d + 1 / qCrit d = ((d : ℝ) - 1) / pCrit d := by
  unfold sDecay pCrit qCrit
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : (d : ℝ) ≠ 0 := by linarith
  have h2 : (d : ℝ) + 1 ≠ 0 := by linarith
  have h3 : (d : ℝ) - 1 ≠ 0 := by linarith
  field_simp

theorem sobolev_critical_dual_identity (d : ℕ) {p q : ℝ}
    (hconj : 1 / p + 1 / q = 1) :
    sPlus d q = alphaBR d p := by
  unfold sPlus alphaBR
  have hqinv : 1 / q = 1 - 1 / p := by linarith
  calc
    ((d : ℝ) - 1) / 2 - (d : ℝ) / q = ((d : ℝ) - 1) / 2 - (d : ℝ) * (1 / q) := by ring
    _ = ((d : ℝ) - 1) / 2 - (d : ℝ) * (1 - 1 / p) := by rw [hqinv]
    _ = (d : ℝ) / p - ((d : ℝ) + 1) / 2 := by ring

theorem high_dim_summability_dichotomy :
    (1 - sDecay 3 = 0) ∧ (∀ d : ℕ, 4 ≤ d → 1 - sDecay d ≤ -(1 : ℝ) / 2) := by
  unfold sDecay
  constructor
  · norm_num
  · intro d hd
    have hdR : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith

theorem global_weighted_wave_exponent (d : ℕ) (q : ℝ) :
    -((d : ℝ) - 1) * (q - 1) + q * ((d : ℝ) - 1) / 2 = ((d : ℝ) - 1) * (1 - q / 2) := by
  ring

theorem single_shell_rescaling_identity (d : ℕ) {q : ℝ} (hq : q ≠ 0) :
    ((d : ℝ) - 1) * (q / 2 - 1) - 1 = q * sPlus d q := by
  unfold sPlus
  field_simp
  ring

theorem off_cube_decay_exponent (d : ℕ) :
    (1 : ℝ) / 2 - (d : ℝ) / 2 = -sDecay d := by
  unfold sDecay
  ring

theorem bochner_riesz_tail_exponent (d : ℕ) (p : ℝ) :
    1 + alphaBR d p + sDecay d = (d : ℝ) / p := by
  unfold alphaBR sDecay
  ring

theorem qc_sub_two_inv {d : ℕ} (hd : 3 ≤ d) :
    1 / (qCrit d - 2) = sDecay d := by
  unfold qCrit sDecay
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h3 : (d : ℝ) - 1 ≠ 0 := by linarith
  have h4 : (2 : ℝ) * (d : ℝ) / ((d : ℝ) - 1) - 2 = 2 / ((d : ℝ) - 1) := by
    field_simp
    ring
  rw [h4]
  field_simp

theorem distribution_compatibility_alg {d : ℕ} (hd : 3 ≤ d) :
    sDecay d * (2 - pCrit d) = pCrit d - 1 := by
  unfold sDecay pCrit
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h2 : (d : ℝ) + 1 ≠ 0 := by linarith
  field_simp
  ring

theorem distribution_compatibility_rpow {d : ℕ} {lam : ℝ} (hd : 3 ≤ d) (hlam : 0 < lam) :
    let E := lam ^ (2 - pCrit d)
    lam ^ (-1 : ℝ) * E ^ (-sDecay d) = lam ^ (-pCrit d) ∧
    lam ^ (-2 : ℝ) * E = lam ^ (-pCrit d) := by
  intro E
  constructor
  · dsimp [E]
    rw [← Real.rpow_mul hlam.le, ← Real.rpow_add hlam]
    congr 1
    have h := distribution_compatibility_alg hd
    linarith
  · dsimp [E]
    rw [← Real.rpow_add hlam]
    congr 1
    ring

/-- The density iteration sequence `m_0^* = 1`, `m_{i+1}^* = ((m_i^*)^2 / E)^{1 / q_c}`. -/
def mStar (d : ℕ) (E : ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => ((mStar d E i) ^ 2 / E) ^ (1 / qCrit d)

theorem mStar_closed_form {d : ℕ} {E : ℝ} (hd : 3 ≤ d) (hE : 0 < E) (i : ℕ) :
    mStar d E i = E ^ (-sDecay d * (1 - (2 / qCrit d) ^ i)) := by
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  induction i with
  | zero =>
    simp [mStar]
  | succ i ih =>
    simp only [mStar, ih]
    have hdiv : (E ^ (-sDecay d * (1 - (2 / qCrit d) ^ i))) ^ 2 / E =
        E ^ (2 * (-sDecay d * (1 - (2 / qCrit d) ^ i)) - 1) := by
      have hsq : (E ^ (-sDecay d * (1 - (2 / qCrit d) ^ i))) ^ 2 =
          E ^ (2 * (-sDecay d * (1 - (2 / qCrit d) ^ i))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hE.le]
        congr 1
        norm_num
        ring
      rw [hsq, Real.rpow_sub hE, Real.rpow_one]
    rw [hdiv, ← Real.rpow_mul hE.le]
    congr 1
    have hq_ne : qCrit d ≠ 0 := by
      unfold qCrit
      have h1 : (0 : ℝ) < (d : ℝ) := by linarith
      have h3 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
      positivity
    have hs_rel : 2 * sDecay d / qCrit d + 1 / qCrit d = sDecay d := by
      unfold sDecay qCrit
      have h1 : (d : ℝ) ≠ 0 := by linarith
      have h3 : (d : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [pow_succ]
    calc
      (2 * (-sDecay d * (1 - (2 / qCrit d) ^ i)) - 1) * (1 / qCrit d)
          = -(2 * sDecay d / qCrit d + 1 / qCrit d) + sDecay d * ((2 / qCrit d) ^ i * (2 / qCrit d)) := by
            field_simp
            ring
      _ = -sDecay d + sDecay d * ((2 / qCrit d) ^ i * (2 / qCrit d)) := by
            rw [hs_rel]
      _ = -sDecay d * (1 - (2 / qCrit d) ^ i * (2 / qCrit d)) := by ring

theorem local_smoothing_2k_cancellation {d : ℕ} {p p1 q q1 θ : ℝ}
    (hconj : 1 / p + 1 / q = 1) (hconj1 : 1 / p1 + 1 / q1 = 1)
    (hinterp : 1 / p = θ + (1 - θ) / p1) :
    θ * ((d : ℝ) / q) + (1 - θ) * (sPlus d q1 - sPlus d q) = 0 ∧
    θ / 2 + (1 - θ) * (1 / p1 - 1 / 2) = 1 / p - 1 / 2 := by
  have hs := sobolev_critical_dual_identity d hconj
  have hs1 := sobolev_critical_dual_identity d hconj1
  have hqinv : 1 / q = 1 - 1 / p := by linarith
  constructor
  · rw [hs, hs1]
    unfold alphaBR
    have hmul : (1 - θ) * (1 / p1) = 1 / p - θ := by
      have : (1 - θ) / p1 = (1 - θ) * (1 / p1) := by ring
      linarith
    calc
      θ * ((d : ℝ) / q) + (1 - θ) * ((d : ℝ) / p1 - ((d : ℝ) + 1) / 2 - ((d : ℝ) / p - ((d : ℝ) + 1) / 2))
          = θ * ((d : ℝ) * (1 / q)) + (d : ℝ) * ((1 - θ) * (1 / p1)) - (1 - θ) * ((d : ℝ) * (1 / p)) := by ring
      _ = θ * ((d : ℝ) * (1 - 1 / p)) + (d : ℝ) * (1 / p - θ) - (1 - θ) * ((d : ℝ) * (1 / p)) := by
            rw [hqinv, hmul]
      _ = 0 := by ring
  · have hmul : (1 - θ) * (1 / p1) = 1 / p - θ := by
      have : (1 - θ) / p1 = (1 - θ) * (1 / p1) := by ring
      linarith
    linarith

theorem local_smoothing_large_cube_decay {d : ℕ} {p p1 q q1 θ : ℝ}
    (hd : 3 ≤ d) (hθ : 0 < θ)
    (hconj : 1 / p + 1 / q = 1) (hconj1 : 1 / p1 + 1 / q1 = 1)
    (hinterp : 1 / p = θ + (1 - θ) / p1) :
    -sPlus d q + (1 - θ) * sPlus d q1 = -θ * sDecay d ∧
    -θ * sDecay d < 0 := by
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hs := sobolev_critical_dual_identity d hconj
  have hs1 := sobolev_critical_dual_identity d hconj1
  have hmul : (1 - θ) * (1 / p1) = 1 / p - θ := by
    have : (1 - θ) / p1 = (1 - θ) * (1 / p1) := by ring
    linarith
  constructor
  · rw [hs, hs1]
    unfold alphaBR sDecay
    calc
      -((d : ℝ) / p - ((d : ℝ) + 1) / 2) + (1 - θ) * ((d : ℝ) / p1 - ((d : ℝ) + 1) / 2)
          = -(d : ℝ) * (1 / p) + (d : ℝ) * ((1 - θ) * (1 / p1)) + θ * (((d : ℝ) + 1) / 2) := by ring
      _ = -(d : ℝ) * (1 / p) + (d : ℝ) * (1 / p - θ) + θ * (((d : ℝ) + 1) / 2) := by rw [hmul]
      _ = -θ * (((d : ℝ) - 1) / 2) := by ring
  · unfold sDecay
    nlinarith

theorem stein_weiss_endpoint_weights {pa pb wa wb : ℝ}
    (hpa_pb : pa ≠ pb) (hwa : 0 < wa) (hwb : 0 < wb) :
    let α := (pa - pb)⁻¹
    (wa ^ α * wb ^ (-α)) ^ pa * (wa ^ (-pb * α) * wb ^ (pa * α)) = wa ∧
    (wa ^ α * wb ^ (-α)) ^ pb * (wa ^ (-pb * α) * wb ^ (pa * α)) = wb := by
  intro α
  have hdiff : pa - pb ≠ 0 := sub_ne_zero.mpr hpa_pb
  have hpa_pb_α : (pa - pb) * α = 1 := mul_inv_cancel₀ hdiff
  constructor
  · rw [Real.mul_rpow (Real.rpow_pos_of_pos hwa _).le (Real.rpow_pos_of_pos hwb _).le,
        ← Real.rpow_mul hwa.le, ← Real.rpow_mul hwb.le]
    calc
      wa ^ (α * pa) * wb ^ (-α * pa) * (wa ^ (-pb * α) * wb ^ (pa * α))
          = (wa ^ (α * pa) * wa ^ (-pb * α)) * (wb ^ (-α * pa) * wb ^ (pa * α)) := by ring
      _ = wa ^ (α * pa + -pb * α) * wb ^ (-α * pa + pa * α) := by
            rw [← Real.rpow_add hwa, ← Real.rpow_add hwb]
      _ = wa ^ ((pa - pb) * α) * wb ^ (0 : ℝ) := by
            congr 2 <;> ring
      _ = wa := by rw [hpa_pb_α, Real.rpow_one, Real.rpow_zero, mul_one]
  · rw [Real.mul_rpow (Real.rpow_pos_of_pos hwa _).le (Real.rpow_pos_of_pos hwb _).le,
        ← Real.rpow_mul hwa.le, ← Real.rpow_mul hwb.le]
    calc
      wa ^ (α * pb) * wb ^ (-α * pb) * (wa ^ (-pb * α) * wb ^ (pa * α))
          = (wa ^ (α * pb) * wa ^ (-pb * α)) * (wb ^ (-α * pb) * wb ^ (pa * α)) := by ring
      _ = wa ^ (α * pb + -pb * α) * wb ^ (-α * pb + pa * α) := by
            rw [← Real.rpow_add hwa, ← Real.rpow_add hwb]
      _ = wa ^ (0 : ℝ) * wb ^ ((pa - pb) * α) := by
            congr 2 <;> ring
      _ = wb := by rw [hpa_pb_α, Real.rpow_one, Real.rpow_zero, one_mul]

theorem stein_weiss_interpolated_exponents {p pa pb ϑ : ℝ}
    (hp : p ≠ 0) (hpa : pa ≠ 0) (hpb : pb ≠ 0) (hpa_pb : pa ≠ pb)
    (hinterp : 1 / p = (1 - ϑ) / pa + ϑ / pb) :
    (p - pb) * (pa - pb)⁻¹ = (1 - ϑ) * (p / pa) ∧
    (pa - p) * (pa - pb)⁻¹ = ϑ * (p / pb) := by
  have hdiff : pa - pb ≠ 0 := sub_ne_zero.mpr hpa_pb
  have hkey : pa * pb = (1 - ϑ) * p * pb + ϑ * p * pa := by
    have h1 := congrArg (fun x => x * (p * pa * pb)) hinterp
    field_simp at h1
    linarith
  constructor
  · field_simp
    nlinarith
  · field_simp
    nlinarith

theorem stein_weiss_besov_weight {d : ℕ} {k p pa pb q qa qb ϑ : ℝ}
    (hp : p ≠ 0) (hpa : pa ≠ 0) (hpb : pb ≠ 0) (hpa_pb : pa ≠ pb)
    (hc : 1 / p + 1 / q = 1) (hca : 1 / pa + 1 / qa = 1) (hcb : 1 / pb + 1 / qb = 1)
    (hinterp : 1 / p = (1 - ϑ) / pa + ϑ / pb) :
    let α := (pa - pb)⁻¹
    let wa := (2 : ℝ) ^ (-k * pa * sPlus d qa)
    let wb := (2 : ℝ) ^ (-k * pb * sPlus d qb)
    (wa ^ α * wb ^ (-α)) ^ p * (wa ^ (-pb * α) * wb ^ (pa * α)) = (2 : ℝ) ^ (-k * p * sPlus d q) := by
  intro α wa wb
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hwa : 0 < wa := Real.rpow_pos_of_pos h2 _
  have hwb : 0 < wb := Real.rpow_pos_of_pos h2 _
  have ⟨he1, he2⟩ := stein_weiss_interpolated_exponents hp hpa hpb hpa_pb hinterp
  have hs := sobolev_critical_dual_identity d hc
  have hsa := sobolev_critical_dual_identity d hca
  have hsb := sobolev_critical_dual_identity d hcb
  have haff : (1 - ϑ) * sPlus d qa + ϑ * sPlus d qb = sPlus d q := by
    rw [hs, hsa, hsb]
    unfold alphaBR
    calc
      (1 - ϑ) * ((d : ℝ) / pa - ((d : ℝ) + 1) / 2) + ϑ * ((d : ℝ) / pb - ((d : ℝ) + 1) / 2)
          = (d : ℝ) * ((1 - ϑ) / pa + ϑ / pb) - ((d : ℝ) + 1) / 2 := by ring
      _ = (d : ℝ) * (1 / p) - ((d : ℝ) + 1) / 2 := by rw [← hinterp]
      _ = (d : ℝ) / p - ((d : ℝ) + 1) / 2 := by ring
  rw [Real.mul_rpow (Real.rpow_pos_of_pos hwa _).le (Real.rpow_pos_of_pos hwb _).le,
      ← Real.rpow_mul hwa.le, ← Real.rpow_mul hwb.le]
  calc
    wa ^ (α * p) * wb ^ (-α * p) * (wa ^ (-pb * α) * wb ^ (pa * α))
        = (wa ^ (α * p) * wa ^ (-pb * α)) * (wb ^ (-α * p) * wb ^ (pa * α)) := by ring
    _ = wa ^ ((p - pb) * α) * wb ^ ((pa - p) * α) := by
          rw [← Real.rpow_add hwa, ← Real.rpow_add hwb]
          congr 2 <;> ring
    _ = wa ^ ((1 - ϑ) * (p / pa)) * wb ^ (ϑ * (p / pb)) := by rw [he1, he2]
    _ = (2 : ℝ) ^ ((-k * pa * sPlus d qa) * ((1 - ϑ) * (p / pa))) *
        (2 : ℝ) ^ ((-k * pb * sPlus d qb) * (ϑ * (p / pb))) := by
          dsimp [wa, wb]
          rw [← Real.rpow_mul h2.le, ← Real.rpow_mul h2.le]
    _ = (2 : ℝ) ^ ((-k * pa * sPlus d qa) * ((1 - ϑ) * (p / pa)) +
                   (-k * pb * sPlus d qb) * (ϑ * (p / pb))) := by
          rw [← Real.rpow_add h2]
    _ = (2 : ℝ) ^ (-k * p * ((1 - ϑ) * sPlus d qa + ϑ * sPlus d qb)) := by
          congr 1
          field_simp
          ring
    _ = (2 : ℝ) ^ (-k * p * sPlus d q) := by rw [haff]

end

end ZeroLossLocalSmoothing.Proofs
