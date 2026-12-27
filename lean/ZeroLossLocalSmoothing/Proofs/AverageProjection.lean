-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Proofs.WideContact3D
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Average projection multiplicity in dimension three

The continuous Archimedes formula integrates a piecewise linear majorant
of a latitude strip and gives the total area of the sphere. The linear ball
bound cancels the inverse distance in each shell, leaving one logarithm in
the first moment.
-/

public section

open MeasureTheory Set

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

private abbrev Directions := Metric.sphere (0 : Space 3) 1
private abbrev σ := (volume : Measure (Space 3)).toSphere

variable (hArch : ∀ (e₁ e₂ ν : Space 3),
    ‖e₁‖ = 1 → ‖e₂‖ = 1 → ‖ν‖ = 1 →
    inner ℝ e₁ e₂ = 0 → inner ℝ e₁ ν = 0 → inner ℝ e₂ ν = 0 →
    ∀ (f : Space 3 → ℂ), Continuous f →
    (∫ ω : Metric.sphere (0 : Space 3) 1, f (ω : Space 3)
        ∂(volume : Measure (Space 3)).toSphere) =
      ∫ u in (-1 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (u • ν + Real.sqrt (1 - u ^ 2) • (Real.cos θ • e₁ + Real.sin θ • e₂)))

include hArch in
private lemma latitude_integral (ν : Space 3) (hν : ‖ν‖ = 1)
    (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ ω : Directions, g (inner ℝ ν (ω : Space 3)) ∂σ) =
      2 * Real.pi * ∫ u in (-1 : ℝ)..1, g u := by
  obtain ⟨e₁, e₂, he₁, he₂, hν1, hν2, h12⟩ :=
    exists_orthonormal_tangent_frame ν (by simpa [unitSphere] using hν)
  have ha := hArch e₁ e₂ ν he₁ he₂ hν h12
    ((real_inner_comm _ _).trans hν1) ((real_inner_comm _ _).trans hν2)
    (fun x => (g (inner ℝ ν x) : ℂ)) (by fun_prop)
  simp only [inner_add_right, real_inner_smul_right, hν1, hν2,
    real_inner_self_eq_norm_sq, hν, one_pow, mul_one, mul_zero, add_zero,
    intervalIntegral.integral_const, sub_zero, Complex.real_smul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_inj] at ha
  exact ha

include hArch in
private lemma sphere_area : σ.real univ = 4 * Real.pi := by
  let ν : Space 3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have ha := latitude_integral hArch ν (by simp [ν]) (fun _ => 1) continuous_const
  rw [integral_const, smul_eq_mul, mul_one, intervalIntegral.integral_const,
    smul_eq_mul] at ha
  linarith

/-- A continuous majorant of the indicator of the closed strip of half-width h. -/
private def cutoff (h x : ℝ) : ℝ := max 0 (min 1 (2 - |x| / h))

private lemma continuous_cutoff (h : ℝ) : Continuous (cutoff h) := by
  unfold cutoff
  fun_prop

private lemma cutoff_integral {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (t : ℝ) :
    (∫ u in (-1 : ℝ)..1, cutoff h (t + r * u)) ≤ 4 * h / r := by
  -- Bound the integral by the full support interval, even if a pole clips it.
  let a := (-2 * h - t) / r
  let b := (2 * h - t) / r
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hr.le
  let F := (Icc a b).indicator (fun _ => (1 : ℝ))
  have hF : Integrable F volume :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  calc
    _ ≤ ∫ u in Ioc (-1 : ℝ) 1, F u := by
      refine integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ => le_max_left _ _) hF.integrableOn
        (Filter.Eventually.of_forall fun u => ?_)
      change cutoff h (t + r * u) ≤ (Icc a b).indicator (fun _ => (1 : ℝ)) u
      by_cases hu : u ∈ Icc a b
      · rw [indicator_of_mem hu]
        exact max_le zero_le_one (min_le_left _ _)
      · rw [indicator_of_notMem hu]
        have hu' : 2 * h ≤ |t + r * u| := by
          by_contra! hlt
          obtain ⟨hl, hu'⟩ := abs_lt.mp hlt
          exact hu ⟨(div_le_iff₀ hr).mpr (by linarith), (le_div_iff₀ hr).mpr (by linarith)⟩
        exact max_le le_rfl ((min_le_right _ _).trans
          (sub_nonpos.mpr ((le_div_iff₀ hh).mpr hu')))
    _ ≤ ∫ u, F u := setIntegral_le_integral hF
      (Filter.Eventually.of_forall fun _ => indicator_nonneg (fun _ _ => zero_le_one) _)
    _ = 4 * h / r := by
      unfold F
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Icc_of_le hab]
      unfold a b
      ring

private def hit (h : ℝ) (P : Param 3) (ω : Directions) : ℝ :=
  if |piProj (ω : Space 3) P| ≤ h then 1 else 0

private lemma hit_integrable (h : ℝ) (P : Param 3) : Integrable (hit h P) σ := by
  have hm : MeasurableSet {ω : Directions | |piProj (ω : Space 3) P| ≤ h} := by
    unfold piProj
    exact measurableSet_le (by fun_prop) measurable_const
  convert (integrable_const (μ := σ) (1 : ℝ)).indicator hm using 1
  funext ω
  simp [hit, indicator]

private def stripArea (h : ℝ) (P : Param 3) := ∫ ω, hit h P ω ∂σ

include hArch in
private lemma stripArea_le (h : ℝ) (P : Param 3) :
    stripArea h P ≤ 4 * Real.pi := by
  calc
    _ ≤ ∫ _ : Directions, (1 : ℝ) ∂σ := by
      refine integral_mono (hit_integrable h P) (integrable_const _) (fun ω => ?_)
      unfold hit
      split <;> simp
    _ = _ := by rw [integral_const, smul_eq_mul, mul_one, sphere_area hArch]

include hArch in
private lemma stripArea_le_latitude {h : ℝ} (hh : 0 < h) (P : Param 3)
    (hv : 0 < ‖P.1‖) :
    stripArea h P ≤ 2 * Real.pi * (4 * h / ‖P.1‖) := by
  let ν := ‖P.1‖⁻¹ • P.1
  have hν : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv), inv_mul_cancel₀ hv.ne']
  have hproj (ω : Space 3) : piProj ω P = P.2 + ‖P.1‖ * inner ℝ ν ω := by
    unfold piProj ν
    rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul]
  let g := fun u : ℝ => cutoff h (P.2 + ‖P.1‖ * u)
  have hg : Continuous g := (continuous_cutoff h).comp (by fun_prop)
  have hc : Continuous (fun ω : Directions => g (inner ℝ ν (ω : Space 3))) := by fun_prop
  calc
    _ ≤ ∫ ω : Directions, g (inner ℝ ν (ω : Space 3)) ∂σ := by
      refine integral_mono (hit_integrable h P)
        (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) (fun ω => ?_)
      change hit h P ω ≤ cutoff h (P.2 + ‖P.1‖ * inner ℝ ν (ω : Space 3))
      rw [← hproj]
      unfold hit cutoff
      split
      · rename_i hw
        have : |piProj (ω : Space 3) P| / h ≤ 1 := (div_le_one hh).mpr hw
        exact le_max_of_le_right (le_min le_rfl (by linarith))
      · exact le_max_left _ _
    _ = _ := latitude_integral hArch ν hν g hg
    _ ≤ _ := mul_le_mul_of_nonneg_left (cutoff_integral hh hv P.2) (by positivity)

/-- A nonempty strip at distance at least R ≥ 4h forces a large spatial component. -/
private lemma spatial_lower {P : Param 3} {h R : ℝ} (hR : R ≤ euclidParamNorm P)
    (hr : 4 * h ≤ R) (ω : Directions) (hw : |piProj (ω : Space 3) P| ≤ h) :
    R ≤ 4 * ‖P.1‖ := by
  have hn : ‖(ω : Space 3)‖ = 1 := by simp
  have hi := abs_real_inner_le_norm P.1 (ω : Space 3)
  rw [hn, mul_one] at hi
  have ht : |P.2| ≤ h + ‖P.1‖ := by
    calc
      _ = |piProj (ω : Space 3) P - inner ℝ P.1 (ω : Space 3)| := by simp [piProj]
      _ ≤ _ := (abs_sub _ _).trans (add_le_add hw hi)
  have hu : euclidParamNorm P ≤ ‖P.1‖ + |P.2| := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [sq_abs P.2, mul_nonneg (norm_nonneg P.1) (abs_nonneg P.2)]
  linarith [norm_nonneg P.1]

include hArch in
private lemma stripArea_le_inv {h R : ℝ} (hh : 0 < h) (hr : 0 < R)
    (P : Param 3) (hR : R ≤ euclidParamNorm P) :
    stripArea h P ≤ 32 * Real.pi * h / R := by
  by_cases hfar : 4 * h ≤ R
  · by_cases hex : ∃ ω : Directions, |piProj (ω : Space 3) P| ≤ h
    · obtain ⟨ω, hw⟩ := hex
      have hv := spatial_lower hR hfar ω hw
      have hvp : 0 < ‖P.1‖ := by linarith
      refine (stripArea_le_latitude hArch hh P hvp).trans ?_
      rw [← mul_div_assoc, div_le_div_iff₀ hvp hr]
      nlinarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ 8 * Real.pi * h by positivity)]
    · push Not at hex
      have hz : hit h P = fun _ => 0 := by
        funext ω
        simp [hit, not_le.mpr (hex ω)]
      rw [stripArea, hz, integral_zero]
      positivity
  · refine (stripArea_le hArch h P).trans ((le_div_iff₀ hr).mpr ?_)
    nlinarith [mul_le_mul_of_nonneg_left (show R ≤ 8 * h by linarith)
      (show 0 ≤ 4 * Real.pi by positivity)]

/-! ### Dyadic summation

At the last step only the cardinality of the whole set is needed. Thus one
can stop as soon as the radius exceeds T, even for an unbounded outer shell.
-/

include hArch in
private lemma dyadic_sum {h A : ℝ} (hh : 0 < h) (hA : 0 ≤ A) (Q : Param 3)
    (n : ℕ) (Y : Finset (Param 3)) (hsize : (Y.card : ℝ) ≤ A * (2 ^ n * h))
    (hsmall : ∀ m : ℕ, m < n →
      ((Y.filter fun P => euclidParamNorm (P - Q) < 2 ^ m * h).card : ℝ) ≤
        A * (2 ^ m * h)) :
    (∑ P ∈ Y, stripArea h (P - Q)) ≤ (n + 1 : ℝ) * (64 * Real.pi * A * h) := by
  induction n generalizing Y with
  | zero =>
    simp only [pow_zero, one_mul] at hsize
    calc
      _ ≤ ∑ _P ∈ Y, 4 * Real.pi := Finset.sum_le_sum fun P _ => stripArea_le hArch h (P - Q)
      _ = (Y.card : ℝ) * (4 * Real.pi) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ A * h * (4 * Real.pi) := mul_le_mul_of_nonneg_right hsize (by positivity)
      _ ≤ _ := by
        push_cast
        nlinarith [show 0 ≤ Real.pi * A * h by positivity]
  | succ n ih =>
    let r := (2 : ℝ) ^ n * h
    have hr : 0 < r := by unfold r; positivity
    let near := fun P : Param 3 => euclidParamNorm (P - Q) < r
    have hnear := ih (Y.filter near) (hsmall n (Nat.lt_succ_self n)) (by
      intro m hm
      refine le_trans ?_ (hsmall m (Nat.lt_succ_of_lt hm))
      exact_mod_cast Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.filter_subset near Y)))
    have hfar : (∑ P ∈ Y with ¬ near P, stripArea h (P - Q)) ≤
        64 * Real.pi * A * h := by
      have hn : ((Y.filter fun P => ¬ near P).card : ℝ) ≤ A * (2 * r) := by
        have hc : ((Y.filter fun P => ¬ near P).card : ℝ) ≤ Y.card := by
          exact_mod_cast Finset.card_filter_le _ _
        refine hc.trans (hsize.trans_eq ?_)
        unfold r
        rw [pow_succ]
        ring
      calc
        _ ≤ ∑ P ∈ Y with ¬ near P, 32 * Real.pi * h / r := by
          refine Finset.sum_le_sum fun P hP => stripArea_le_inv hArch hh hr (P - Q) ?_
          exact le_of_not_gt (Finset.mem_filter.mp hP).2
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ A * (2 * r) * (32 * Real.pi * h / r) :=
          mul_le_mul_of_nonneg_right hn (by positivity)
        _ = _ := by field_simp; ring
    rw [← Finset.sum_filter_add_sum_filter_not Y near]
    refine (add_le_add hnear hfar).trans_eq ?_
    push_cast
    ring

include hArch in
private lemma first_moment {C C' T D h : ℝ} {X : Finset (Param 3)}
    (hC : 1 ≤ C) (hC' : C ≤ C') (hD : 1 ≤ D) (hh : 1 ≤ h) (hhT : h ≤ T)
    (hX : ∀ Q ∈ X, Q ∈ paramBall 0 (C * T))
    (hF : FrostmanBallBound (C * D) (C' * T) X) (Q : Param 3) :
    (∑ P ∈ X, stripArea h (P - Q)) ≤
      (Real.log T / Real.log 2 + 2) * (64 * Real.pi * (C ^ 2 * D) * h) := by
  have hhp : 0 < h := by linarith
  have hT : 1 ≤ T := hh.trans hhT
  have hCT : 1 ≤ C * T := one_le_mul_of_one_le_of_one_le hC hT
  have hmax : C * T ≤ C' * T := mul_le_mul_of_nonneg_right hC' (by linarith)
  have hcard : (X.card : ℝ) ≤ C * D * (C * T) := by
    have hball := hF 0 (C * T) hCT hmax
    have heq : (X.filter fun P => euclidParamNorm (P - 0) < C * T) = X :=
      Finset.filter_true_of_mem fun P hP => hX P hP
    rwa [heq] at hball
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((one_le_div hhp).mpr hhT) (by norm_num : (1 : ℝ) < 2)
  rw [le_div_iff₀ hhp] at hn
  rw [div_lt_iff₀ hhp] at hn'
  have hnT : (2 : ℝ) ^ n ≤ T := (le_mul_of_one_le_right (by positivity) hh).trans hn
  have hlog : (n : ℝ) ≤ Real.log T / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)), ← Real.log_pow]
    exact Real.log_le_log (by positivity) hnT
  have hsize : (X.card : ℝ) ≤ C ^ 2 * D * (2 ^ (n + 1) * h) := by
    refine hcard.trans ?_
    rw [show C * D * (C * T) = C ^ 2 * D * T by ring]
    exact mul_le_mul_of_nonneg_left hn'.le (by positivity)
  have hsmall (m : ℕ) (hm : m < n + 1) :
      ((X.filter fun P => euclidParamNorm (P - Q) < 2 ^ m * h).card : ℝ) ≤
        C ^ 2 * D * (2 ^ m * h) := by
    have hmT : (2 : ℝ) ^ m * h ≤ T :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (Nat.le_of_lt_succ hm)) hhp.le).trans hn
    have hm1 : 1 ≤ (2 : ℝ) ^ m * h :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hh
    refine (hF Q _ hm1 (hmT.trans ((le_mul_of_one_le_left (by linarith) hC).trans hmax))).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by nlinarith : C ≤ C ^ 2) (by linarith)) (by positivity)
  refine (dyadic_sum hArch hhp (by positivity) Q (n + 1) X hsize hsmall).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  push_cast
  linarith

/-! ### Cauchy–Schwarz and summation over the base points -/

private lemma mult_eq_sum (X : Finset (Param 3)) (h : ℝ) (Q : Param 3) (ω : Directions) :
    (projMult X h Q (ω : Space 3) : ℝ) = ∑ P ∈ X, hit h (P - Q) ω := by
  unfold projMult hit
  rw [Finset.sum_boole]

private lemma mult_integrable (X : Finset (Param 3)) (h : ℝ) (Q : Param 3) :
    Integrable (fun ω : Directions => (projMult X h Q (ω : Space 3) : ℝ)) σ := by
  simp_rw [mult_eq_sum]
  exact integrable_finsetSum X fun P _ => hit_integrable h (P - Q)

private lemma root_memLp (X : Finset (Param 3)) (h : ℝ) (Q : Param 3) :
    MemLp (fun ω : Directions => Real.sqrt (projMult X h Q (ω : Space 3) : ℝ)) 2 σ := by
  have hm := mult_integrable X h Q
  refine (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hm.aestronglyMeasurable)).mpr ?_
  simpa only [Real.sq_sqrt (Nat.cast_nonneg _)] using hm

include hArch in
private lemma cauchy_schwarz (X : Finset (Param 3)) (h : ℝ) (Q : Param 3) :
    (∫ ω : Directions, Real.sqrt (projMult X h Q (ω : Space 3) : ℝ) ∂σ) ≤
      Real.sqrt (∑ P ∈ X, stripArea h (P - Q)) * Real.sqrt (4 * Real.pi) := by
  have htwo : MemLp (fun ω : Directions => Real.sqrt (projMult X h Q (ω : Space 3) : ℝ))
      (ENNReal.ofReal 2) σ := by simpa using root_memLp X h Q
  have hs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)
    (Filter.Eventually.of_forall fun _ => zero_le_one) htwo (memLp_const (1 : ℝ))
  simp only [mul_one, Real.rpow_two, Real.sq_sqrt (Nat.cast_nonneg _), one_pow,
    integral_const, smul_eq_mul, sphere_area hArch, ← Real.sqrt_eq_rpow] at hs
  simp_rw [mult_eq_sum] at hs ⊢
  rw [integral_finsetSum X (fun P _ => hit_integrable h (P - Q))] at hs
  exact hs

private lemma log_bound {ε T : ℝ} (hε : 0 < ε) (hT : 1 ≤ T) :
    Real.log T / Real.log 2 + 2 ≤ (1 / (2 * ε) / Real.log 2 + 2) * (T ^ ε) ^ 2 := by
  have hp : 0 < T := by linarith
  rw [pow_two, ← Real.rpow_add hp, ← two_mul]
  have hlog := Real.log_le_rpow_div hp.le (show 0 < 2 * ε by positivity)
  have hpow := Real.one_le_rpow hT (show 0 ≤ 2 * ε by positivity)
  calc
    _ ≤ T ^ (2 * ε) / (2 * ε) / Real.log 2 + 2 * T ^ (2 * ε) :=
      add_le_add (div_le_div_of_nonneg_right hlog (Real.log_nonneg (by norm_num))) (by linarith)
    _ = _ := by ring

include hArch in
/-- Average projection multiplicity from the continuous Archimedes formula on the
two-sphere (Lemma `lem:d3-mult`). The only loss before Cauchy–Schwarz is logarithmic. -/
theorem avgProjMult3D_of_archimedes : AvgProjMult3D := by
  intro C C' ε hC hC' hε
  let K := (1 / (2 * ε) / Real.log 2 + 2) * (64 * Real.pi * C ^ 2)
  have hK : 0 < K := by
    have hc : 0 < C := by linarith
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold K
    positivity
  refine ⟨Real.sqrt K * Real.sqrt (4 * Real.pi), by positivity, ?_⟩
  intro T D h X _hT hD hh hhT hX hF
  have hT1 : 1 ≤ T := hh.trans hhT
  have hpow : 0 < T ^ ε := Real.rpow_pos_of_pos (by linarith) ε
  have hpoint (Q : Param 3) :
      (∫ ω : Directions, Real.sqrt (projMult X h Q (ω : Space 3) : ℝ) ∂σ) ≤
        Real.sqrt K * Real.sqrt (4 * Real.pi) * T ^ ε * Real.sqrt (D * h) := by
    have hsum : (∑ P ∈ X, stripArea h (P - Q)) ≤ K * (T ^ ε) ^ 2 * (D * h) := by
      refine (first_moment hArch hC hC' hD hh hhT hX hF Q).trans ?_
      refine (mul_le_mul_of_nonneg_right (log_bound hε hT1)
        (show 0 ≤ 64 * Real.pi * (C ^ 2 * D) * h by positivity)).trans_eq ?_
      unfold K
      ring
    refine (cauchy_schwarz hArch X h Q).trans ?_
    refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsum)
      (Real.sqrt_nonneg (4 * Real.pi))).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hK.le, Real.sqrt_sq hpow.le]
    ring
  rw [integral_finsetSum X (fun Q _ => (root_memLp X h Q).integrable (by norm_num))]
  refine (Finset.sum_le_sum (fun Q _ => hpoint Q)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

end

end ZeroLossLocalSmoothing.Proofs
