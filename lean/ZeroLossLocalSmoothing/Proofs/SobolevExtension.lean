-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Defs
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The full Sobolev domain of the local smoothing estimate

In the Fourier convention of `Defs`, write Jₛ for the multiplier with
symbol (1 + 4π²|ξ|²)^(s/2). It carries Schwartz space onto itself, with
inverse J₋ₛ. Thus f ↦ Jₛ f identifies the completion for `sobolevNorm`
with all of `L^q`. The extension in these coordinates sends Jₛ f to the
half-wave of f on the time interval [1, 2].
-/

@[expose] public section

open MeasureTheory Set FourierTransform
open scoped ENNReal

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {d : ℕ}

private lemma phase_formula (t : ℝ) :
    ePhase t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
  unfold ePhase
  congr 1
  push_cast
  ring

private lemma phase_unit (t : ℝ) : ‖ePhase t‖ = 1 := by
  rw [phase_formula]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma phase_cont : Continuous ePhase := by
  unfold ePhase
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma schwartz_fourier_eq (f : SchwartzMap (Space d) ℂ) :
    fourierTransform f = ⇑(𝓕 f : SchwartzMap (Space d) ℂ) := by
  rw [SchwartzMap.fourier_coe]
  funext ξ
  rw [Real.fourier_eq']
  unfold fourierTransform
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [phase_formula, show 2 * Real.pi * (-inner ℝ x ξ) = -2 * Real.pi * inner ℝ x ξ by ring,
    smul_eq_mul, mul_comm]

private lemma schwartz_invFourier_eq (g : SchwartzMap (Space d) ℂ) :
    invFourierTransform g = ⇑(𝓕⁻ g : SchwartzMap (Space d) ℂ) := by
  rw [SchwartzMap.fourierInv_coe]
  funext x
  rw [Real.fourierInv_eq']
  unfold invFourierTransform
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  dsimp only
  rw [phase_formula, real_inner_comm, smul_eq_mul, mul_comm]

private def besselSymbol (s : ℝ) (ξ : Space d) : ℂ :=
  ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (s / 2) : ℝ)

private lemma besselSymbol_growth (s : ℝ) :
    (besselSymbol (d := d) s).HasTemperateGrowth := by
  have h : (fun ξ : Space d => (2 * Real.pi) • ξ).HasTemperateGrowth := by fun_prop
  have heq : besselSymbol (d := d) s =
      Complex.ofReal ∘ (fun x : Space d => (1 + ‖x‖ ^ 2) ^ (s / 2)) ∘
        (fun ξ : Space d => (2 * Real.pi) • ξ) := by
    funext ξ
    simp only [Function.comp_apply, besselSymbol, norm_smul, Real.norm_eq_abs,
      abs_of_pos (show 0 < 2 * Real.pi by positivity), mul_pow]
    norm_num
  rw [heq]
  exact Complex.hasTemperateGrowth_ofReal.comp
    ((Function.hasTemperateGrowth_one_add_norm_sq_rpow (Space d) (s / 2)).comp h)

private def besselSchwartz (s : ℝ) :
    SchwartzMap (Space d) ℂ →L[ℂ] SchwartzMap (Space d) ℂ :=
  SchwartzMap.fourierMultiplierCLM ℂ (besselSymbol s)

private lemma besselSchwartz_apply (s : ℝ) (f : SchwartzMap (Space d) ℂ) :
    ⇑(besselSchwartz s f) =
      invFourierTransform (fun ξ => besselSymbol s ξ * fourierTransform f ξ) := by
  rw [besselSchwartz, SchwartzMap.fourierMultiplierCLM_apply, ← schwartz_invFourier_eq,
    SchwartzMap.smulLeftCLM_apply (besselSymbol_growth s), schwartz_fourier_eq]
  rfl

private lemma besselSchwartz_inv (s : ℝ) (f : SchwartzMap (Space d) ℂ) :
    besselSchwartz s (besselSchwartz (-s) f) = f := by
  have hinv : besselSymbol (d := d) s * besselSymbol (-s) = (fun _ => (1 : ℂ)) := by
    funext ξ
    simp only [Pi.mul_apply, besselSymbol, ← Complex.ofReal_mul,
      ← Real.rpow_add (show 0 < 1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 by positivity)]
    rw [show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
  unfold besselSchwartz
  rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply
    (besselSymbol_growth s) (besselSymbol_growth (-s)), hinv,
    SchwartzMap.fourierMultiplierCLM_const, one_smul]
  rfl

/-- The Bessel transform in the project's Fourier convention gives an injective
linear map with dense range and exactly the prescribed Sobolev norm. -/
theorem sobolevNorm_dense_embedding (d : ℕ) (s q : ℝ) (hq : 1 ≤ q) :
    let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
    ∃ J : SchwartzMap (Space d) ℂ →ₗ[ℂ] Lp ℂ (ENNReal.ofReal q) (volume : Measure (Space d)),
      Function.Injective J ∧ DenseRange J ∧
        ∀ f, ‖J f‖ₑ = sobolevNorm s q f ∧
          ⇑(J f) =ᵐ[volume] invFourierTransform (fun ξ =>
            (((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * fourierTransform f ξ) := by
  intro hpq
  have hp : ENNReal.ofReal q ≠ 0 := (zero_lt_one.trans_le (ENNReal.one_le_ofReal.mpr hq)).ne'
  let j := SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal q) (volume : Measure (Space d))
  have hleft : Function.LeftInverse (besselSchwartz (-s) (d := d)) (besselSchwartz s) := by
    intro f
    simpa only [neg_neg] using besselSchwartz_inv (-s) f
  have hright : Function.RightInverse (besselSchwartz (-s) (d := d)) (besselSchwartz s) :=
    besselSchwartz_inv s
  have hj : DenseRange j := SchwartzMap.denseRange_toLpCLM ENNReal.ofReal_ne_top
  have hij : Function.Injective j := SchwartzMap.injective_toLp hp volume
  refine ⟨j.toLinearMap.comp (besselSchwartz s).toLinearMap, hij.comp hleft.injective,
    hj.comp hright.surjective.denseRange j.continuous, fun f => ?_⟩
  have hae : ⇑(j (besselSchwartz s f)) =ᵐ[volume]
      invFourierTransform (fun ξ => besselSymbol s ξ * fourierTransform f ξ) := by
    rw [← besselSchwartz_apply]
    exact (besselSchwartz s f).coeFn_toLp hp volume
  exact ⟨(Lp.eNorm_def _).trans (eLpNorm_congr_ae hae), hae⟩

/-- Two continuous linear maps agreeing on the Bessel images of Schwartz data
coincide on the whole domain. No common bound on their operator norms is needed. -/
theorem sobolev_extension_ext {q : ℝ} [hp : Fact (1 ≤ ENNReal.ofReal q)] (s : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S T : Lp ℂ (ENNReal.ofReal q) (volume : Measure (Space d)) →L[ℂ] E}
    (h : ∀ (f : SchwartzMap (Space d) ℂ) (v : Lp ℂ (ENNReal.ofReal q) (volume : Measure (Space d))),
      ⇑v =ᵐ[volume] invFourierTransform (fun ξ =>
        (((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * fourierTransform f ξ) →
      S v = T v) : S = T := by
  obtain ⟨J, _, hdense, hJ⟩ := sobolevNorm_dense_embedding d s q (ENNReal.one_le_ofReal.mp hp.out)
  exact DFunLike.coe_injective (hdense.equalizer S.continuous T.continuous
    (funext fun f => h f (J f) (hJ f).2))

/-- Every Schwartz input has an `L^q` representative in Bessel coordinates. -/
theorem sobolev_bessel_memLp (s : ℝ) {q : ℝ} (hq : 0 < q) (f : SchwartzMap (Space d) ℂ) :
    MemLp (invFourierTransform (fun ξ =>
      (((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * fourierTransform f ξ))
      (ENNReal.ofReal q) volume := by
  have h := (besselSchwartz s f).memLp (ENNReal.ofReal q) (ENNReal.ofReal_pos.mpr hq).ne' volume
  rw [besselSchwartz_apply] at h
  exact h

/-- The Sobolev norm is finite for every Schwartz input, for any order. -/
theorem sobolevNorm_schwartz_lt_top (s q : ℝ) (f : SchwartzMap (Space d) ℂ) :
    sobolevNorm s q f < ⊤ := by
  have h := (besselSchwartz s f).eLpNorm_lt_top (ENNReal.ofReal q) volume
  rw [besselSchwartz_apply] at h
  exact h

private def waveKernel (f : SchwartzMap (Space d) ℂ) (z : Param d) (ξ : Space d) : ℂ :=
  ePhase (z.2 * ‖ξ‖) * fourierTransform f ξ * ePhase (inner ℝ z.1 ξ)

private lemma waveKernel_continuous (f : SchwartzMap (Space d) ℂ) :
    Continuous (fun w : Param d × Space d => waveKernel f w.1 w.2) := by
  unfold waveKernel
  rw [schwartz_fourier_eq]
  exact ((phase_cont.comp ((continuous_snd.comp continuous_fst).mul continuous_snd.norm)).mul
    ((𝓕 f : SchwartzMap (Space d) ℂ).continuous.comp continuous_snd)).mul
    (phase_cont.comp ((continuous_fst.comp continuous_fst).inner continuous_snd))

private lemma waveKernel_integrable (f : SchwartzMap (Space d) ℂ) (z : Param d) :
    Integrable (waveKernel f z) volume := by
  have hc : Continuous (waveKernel f z) :=
    (waveKernel_continuous f).comp (continuous_const.prodMk continuous_id)
  refine (𝓕 f : SchwartzMap (Space d) ℂ).integrable.norm.mono' hc.aestronglyMeasurable
    (.of_forall fun ξ => ?_)
  simp only [waveKernel, schwartz_fourier_eq, norm_mul, phase_unit, one_mul, mul_one, le_refl]

/-- Joint measurability in both space and time, before restricting the time interval. -/
theorem halfWave_schwartz_stronglyMeasurable (f : SchwartzMap (Space d) ℂ) :
    StronglyMeasurable (fun z : Param d => halfWave z.2 f z.1) :=
  (waveKernel_continuous f).stronglyMeasurable.integral_prod_right' (ν := volume)

private lemma halfWave_schwartz_add (f g : SchwartzMap (Space d) ℂ) (z : Param d) :
    halfWave z.2 (⇑(f + g)) z.1 = halfWave z.2 f z.1 + halfWave z.2 g z.1 := by
  change (∫ ξ, waveKernel (f + g) z ξ) = (∫ ξ, waveKernel f z ξ) + ∫ ξ, waveKernel g z ξ
  rw [← integral_add (waveKernel_integrable f z) (waveKernel_integrable g z)]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [waveKernel, schwartz_fourier_eq, FourierTransform.fourier_add]
  simp [mul_add, add_mul]

private lemma halfWave_schwartz_smul (c : ℂ) (f : SchwartzMap (Space d) ℂ) (z : Param d) :
    halfWave z.2 (⇑(c • f)) z.1 = c • halfWave z.2 f z.1 := by
  change (∫ ξ, waveKernel (c • f) z ξ) = c • ∫ ξ, waveKernel f z ξ
  rw [← integral_smul]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [waveKernel, schwartz_fourier_eq, FourierTransform.fourier_smul]
  simp [smul_eq_mul]
  ring

/-- The scalar estimate supplies the finiteness part of `MemLp`. -/
theorem halfWave_memLp_of_sobolev_bound {s q C : ℝ} (hq : 0 < q)
    (f : SchwartzMap (Space d) ℂ)
    (h : eLpNorm (fun z : Param d => halfWave z.2 f z.1) (ENNReal.ofReal q)
        (volume.prod (volume.restrict (Icc 1 2))) ≤ ENNReal.ofReal C * sobolevNorm s q f) :
    MemLp (fun z : Param d => halfWave z.2 f z.1) (ENNReal.ofReal q)
      (volume.prod (volume.restrict (Icc 1 2))) :=
  (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hq)).2
    (h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (sobolevNorm_schwartz_lt_top s q f)))

private def waveToLp {p : ℝ≥0∞} {μ : Measure (Param d)}
    (h : ∀ f : SchwartzMap (Space d) ℂ, MemLp (fun z : Param d => halfWave z.2 f z.1) p μ) :
    SchwartzMap (Space d) ℂ →ₗ[ℂ] Lp ℂ p μ where
  toFun f := (h f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_forall (halfWave_schwartz_add f g))
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_forall (halfWave_schwartz_smul c f))

/-- The full-domain half-wave estimate, for any order where the Schwartz estimate holds.
The input `v` is the Bessel transform of `f` in `L^q`. By `sobolevNorm_dense_embedding`,
this domain realizes the Sobolev completion. The operator norm has the same bound
as the original estimate. -/
theorem halfWave_sobolev_extension {s q C : ℝ} (hq : 1 ≤ q) (hC : 0 ≤ C)
    (h : ∀ f : SchwartzMap (Space d) ℂ,
      eLpNorm (fun z : Param d => halfWave z.2 f z.1) (ENNReal.ofReal q)
        (volume.prod (volume.restrict (Icc 1 2))) ≤ ENNReal.ofReal C * sobolevNorm s q f) :
    let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
    ∃! T : Lp ℂ (ENNReal.ofReal q) (volume : Measure (Space d)) →L[ℂ]
        Lp ℂ (ENNReal.ofReal q) ((volume : Measure (Space d)).prod (volume.restrict (Icc 1 2 : Set ℝ))),
      ‖T‖ ≤ C ∧ ∀ (f : SchwartzMap (Space d) ℂ)
        (v : Lp ℂ (ENNReal.ofReal q) (volume : Measure (Space d))),
        ⇑v =ᵐ[volume] invFourierTransform (fun ξ =>
          (((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * fourierTransform f ξ) →
        ⇑(T v) =ᵐ[volume.prod (volume.restrict (Icc 1 2))] (fun z => halfWave z.2 f z.1) := by
  intro hpq
  obtain ⟨J, _, hdense, hJ⟩ := sobolevNorm_dense_embedding d s q hq
  have hmem := fun f => halfWave_memLp_of_sobolev_bound (zero_lt_one.trans_le hq) f (h f)
  let W := waveToLp hmem
  have hnorm (f : SchwartzMap (Space d) ℂ) : ‖W f‖ ≤ C * ‖J f‖ := by
    have he : ‖W f‖ₑ ≤ ENNReal.ofReal C * ‖J f‖ₑ := by
      rw [(hJ f).1]
      exact (Lp.eNorm_toLp (hmem f)).trans_le (h f)
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top) he
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, toReal_eNorm, toReal_eNorm] at hr
  refine existsUnique_of_exists_of_unique
    ⟨W.extendOfNorm J, LinearMap.opNorm_extendOfNorm_le hdense hC hnorm, ?_⟩ ?_
  · intro f v hv
    have heq : v = J f := Lp.ext (hv.trans (hJ f).2.symm)
    rw [heq, LinearMap.extendOfNorm_eq hdense ⟨C, hnorm⟩]
    exact (hmem f).coeFn_toLp
  · rintro S T ⟨_, hS⟩ ⟨_, hT⟩
    apply sobolev_extension_ext s
    intro f v hv
    exact Lp.ext ((hS f v hv).trans (hT f v hv).symm)

/-- The "in particular" assertion of Theorem 1.2(i), in Bessel coordinates.
The two input inequalities are precisely the scalar Schwartz estimates for one
fixed partition. Their constants give the product bound on the completed domain. -/
theorem thm_1_2_i_sobolev_extension (hd : 3 ≤ d) {q : ℝ} (hqc : qCrit d < q)
    (part : RadialDyadicPartition d) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (h : ∀ f : SchwartzMap (Space d) ℂ,
      eLpNorm (fun z : Param d => halfWave z.2 f z.1) (ENNReal.ofReal q)
        (volume.prod (volume.restrict (Icc 1 2))) ≤
        ENNReal.ofReal C₁ * besovNorm part (sPlus d q) q q f ∧
      besovNorm part (sPlus d q) q q f ≤ ENNReal.ofReal C₂ * sobolevNorm (sPlus d q) q f) :
    let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr (by
      have h3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      refine le_trans ?_ hqc.le
      rw [qCrit, le_div_iff₀ (by linarith)]
      linarith)⟩
    ∃! T : Lp ℂ (ENNReal.ofReal q) (volume : Measure (Space d)) →L[ℂ]
        Lp ℂ (ENNReal.ofReal q) ((volume : Measure (Space d)).prod (volume.restrict (Icc 1 2 : Set ℝ))),
      ‖T‖ ≤ C₁ * C₂ ∧ ∀ (f : SchwartzMap (Space d) ℂ)
        (v : Lp ℂ (ENNReal.ofReal q) (volume : Measure (Space d))),
        ⇑v =ᵐ[volume] invFourierTransform (fun ξ =>
          (((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (sPlus d q / 2) : ℝ) : ℂ) * fourierTransform f ξ) →
        ⇑(T v) =ᵐ[volume.prod (volume.restrict (Icc 1 2))] (fun z => halfWave z.2 f z.1) := by
  intro hpq
  refine halfWave_sobolev_extension (d := d) (s := sPlus d q)
    (ENNReal.one_le_ofReal.mp hpq.out) (mul_pos hC₁ hC₂).le (fun f => ?_)
  rw [ENNReal.ofReal_mul hC₁.le, mul_assoc]
  exact (h f).1.trans (mul_le_mul_right (h f).2 _)

end
end ZeroLossLocalSmoothing.Proofs
