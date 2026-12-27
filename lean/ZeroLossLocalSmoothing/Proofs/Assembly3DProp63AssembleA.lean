-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Proofs.Wave2Interfaces
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63L1
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63IP
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Op
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Main
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Step

/-!
# Proposition 6.3 Global `L^2` Assembly (`prop_6_3_global_L2_assembly_core`)

Wires Steps 1–4 of Proposition 6.3 (`prop:d3-assembly`) from the five verified helper
modules (`L1`, `IP`, `Op`, `Main`, `Step`) and the combinatorial/geometric lemmas proved
in `Assembly3D.lean`.
-/

@[expose] public section

open Finset MeasureTheory Set Classical
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform

namespace ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Assemble

noncomputable section

open Assembly3DProp63L1 Assembly3DProp63IP Assembly3DProp63Op Assembly3DProp63Main Assembly3DProp63Step

/-! ### Section A: Elementary Scale Algebra, Cube Geometry, and `S_norm_sq` Init -/

def J_step : ℕ := 1000000000
def M_step : ℕ := 500000000

lemma continuous_ePhaseA : Continuous ePhase := by
  unfold ePhase
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

lemma integrable_finset_sum {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simpa using (integrable_zero α E μ)
  | insert a s ha ih =>
    have hfn : (fun x => ∑ i ∈ insert a s, f i x) = f a + fun x => ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integral_finset_sum {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Cube index of a parameter `P` in the `v`-shifted `L`-grid. -/
def cubeIdxA (L : ℝ) (v : Param 3) (P : Param 3) : (Fin 3 → ℤ) × ℤ :=
  (fun i => Int.floor ((P.1 i - v.1 i) / L), Int.floor ((P.2 - v.2) / L))

/-- Active `L`-cube indices occupied by `S_fin`. -/
def activeIdxA (L : ℝ) (v : Param 3) (S_fin : Finset (Param 3)) :
    Finset ((Fin 3 → ℤ) × ℤ) :=
  S_fin.image (cubeIdxA L v)

/-- Center of the shifted `L`-cube `paramCube L v idx`. -/
def cubeCenterA (L : ℝ) (v : Param 3) (idx : (Fin 3 → ℤ) × ℤ) : Param 3 :=
  ((WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => v.1 i + ((idx.1 i : ℝ) + 1 / 2) * L),
    v.2 + ((idx.2 : ℝ) + 1 / 2) * L)

lemma mem_paramCube_iff_cubeIdxA {L : ℝ} (hL : 0 < L) (v P : Param 3)
    (idx : (Fin 3 → ℤ) × ℤ) :
    P ∈ paramCube L v idx ↔ cubeIdxA L v P = idx := by
  unfold paramCube cubeIdxA
  constructor
  · rintro ⟨hsp, hrad⟩
    ext i
    · have h1 := hsp i
      have hlo : (idx.1 i : ℝ) ≤ (P.1 i - v.1 i) / L := (le_div_iff₀ hL).2 (by linarith [h1.1])
      have hhi : (P.1 i - v.1 i) / L < (idx.1 i : ℝ) + 1 := (div_lt_iff₀ hL).2 (by linarith [h1.2])
      exact Int.floor_eq_iff.2 ⟨hlo, hhi⟩
    · have hlo : (idx.2 : ℝ) ≤ (P.2 - v.2) / L := (le_div_iff₀ hL).2 (by linarith [hrad.1])
      have hhi : (P.2 - v.2) / L < (idx.2 : ℝ) + 1 := (div_lt_iff₀ hL).2 (by linarith [hrad.2])
      exact Int.floor_eq_iff.2 ⟨hlo, hhi⟩
  · intro heq
    subst heq
    refine ⟨fun i => ?_, ?_⟩
    · have hlo := Int.floor_le ((P.1 i - v.1 i) / L)
      have hhi := Int.lt_floor_add_one ((P.1 i - v.1 i) / L)
      exact ⟨by have := (le_div_iff₀ hL).1 hlo; linarith, by have := (div_lt_iff₀ hL).1 hhi; linarith⟩
    · have hlo := Int.floor_le ((P.2 - v.2) / L)
      have hhi := Int.lt_floor_add_one ((P.2 - v.2) / L)
      exact ⟨by have := (le_div_iff₀ hL).1 hlo; linarith, by have := (div_lt_iff₀ hL).1 hhi; linarith⟩

lemma mem_paramCube_dist_center_lt {L : ℝ} (hL : 0 < L) (v : Param 3)
    (idx : (Fin 3 → ℤ) × ℤ) (P : Param 3) (hP : P ∈ paramCube L v idx) :
    euclidParamNorm (P - cubeCenterA L v idx) < 2 * L ∧
    ‖P.1 - (cubeCenterA L v idx).1‖ ≤ L ∧
    |P.2 - (cubeCenterA L v idx).2| ≤ L / 2 := by
  have hsp : ∀ i : Fin 3, |P.1 i - (cubeCenterA L v idx).1 i| ≤ L / 2 := fun i => by
    have hi := hP.1 i
    have hci : (cubeCenterA L v idx).1 i = v.1 i + ((idx.1 i : ℝ) + 1 / 2) * L := rfl
    rw [hci, abs_le]; constructor <;> linarith
  have hrad : |P.2 - (cubeCenterA L v idx).2| ≤ L / 2 := by
    have hr := hP.2
    have hcr : (cubeCenterA L v idx).2 = v.2 + ((idx.2 : ℝ) + 1 / 2) * L := rfl
    rw [hcr, abs_le]; constructor <;> linarith
  have hsp_sq : ‖P.1 - (cubeCenterA L v idx).1‖ ^ 2 ≤ 3 * (L / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
    have h0 : (P.1 0 - (cubeCenterA L v idx).1 0) ^ 2 ≤ (L / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hsp 0) 2
    have h1 : (P.1 1 - (cubeCenterA L v idx).1 1) ^ 2 ≤ (L / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hsp 1) 2
    have h2 : (P.1 2 - (cubeCenterA L v idx).1 2) ^ 2 ≤ (L / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hsp 2) 2
    linarith
  have hsp_le : ‖P.1 - (cubeCenterA L v idx).1‖ ≤ L := by
    refine le_of_sq_le_sq ?_ hL.le
    nlinarith [sq_pos_of_pos hL]
  have heuc_lt : euclidParamNorm (P - cubeCenterA L v idx) < 2 * L := by
    unfold euclidParamNorm
    have hrad_sq : (P.2 - (cubeCenterA L v idx).2) ^ 2 ≤ (L / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hrad 2
    have hsum : ‖P.1 - (cubeCenterA L v idx).1‖ ^ 2 + (P.2 - (cubeCenterA L v idx).2) ^ 2 < (2 * L) ^ 2 := by
      nlinarith [sq_pos_of_pos hL]
    have h1 := Real.sqrt_lt_sqrt (by positivity) hsum
    rwa [Real.sqrt_sq (by linarith)] at h1
  exact ⟨heuc_lt, hsp_le, hrad⟩

/-- `HasAmpBoundJ` is monotone in both `A` and `C` and anti-monotone in `J`. -/
lemma hasAmpBoundJ_mono {J₁ J₂ : ℕ} {A₁ A₂ C₁ C₂ : ℝ} {h : ℝ → Space 3 → ℂ}
    (hJ : J₁ ≤ J₂) (hA1 : 0 ≤ A₁) (hA : A₁ ≤ A₂) (hC1 : 0 ≤ C₁) (hC : C₁ ≤ C₂)
    (hh : Assembly3DProp63L1.HasAmpBoundJ J₂ A₁ C₁ h) :
    Assembly3DProp63L1.HasAmpBoundJ J₁ A₂ C₂ h :=
  ⟨fun a b hab ρ u hu => (hh.1 a b (hab.trans hJ) ρ u hu).trans
    (mul_le_mul hC (pow_le_pow_left₀ hA1 hA b) (pow_nonneg hA1 b) (hC1.trans hC)), hh.2⟩

/-- Elementary bound `x ^ α ≤ 1 + x` for `0 ≤ x` and `0 ≤ α ≤ 1`. -/
lemma rpow_le_one_add {x α : ℝ} (hx : 0 ≤ x) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    x ^ α ≤ 1 + x := by
  by_cases hx1 : x ≤ 1
  · rcases eq_or_lt_of_le hx with rfl | hx_pos
    · by_cases hα : α = 0
      · simp [hα]
      · rw [Real.zero_rpow hα]; linarith
    · have h1 : x ^ α ≤ 1 := Real.rpow_le_one hx hx1 hα0
      linarith
  · push Not at hx1
    have h1 : x ^ α ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le hα1
    rw [Real.rpow_one] at h1
    linarith

/-- Initial `S_norm_sq` bound from `HasAmpBoundJ J A 1 h` supported in `[c₀, C₀]`. -/
lemma S_norm_sq_le_of_hasAmpBoundJ
    (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀) (J : ℕ) :
    ∃ C_init : ℝ, 1 ≤ C_init ∧
      ∀ (A : ℝ) (h : ℝ → Space 3 → ℂ),
        1 ≤ A →
        (∀ ρ, ρ ∉ Icc c₀ C₀ → ∀ u, h ρ u = 0) →
        Assembly3DProp63L1.HasAmpBoundJ J A 1 h →
        S_norm_sq J A h ≤ C_init := by
  let S_vol : ℝ := ((volume : Measure (Space 3)).toSphere Set.univ).toReal
  have hS_nn : 0 ≤ S_vol := ENNReal.toReal_nonneg
  let C_init : ℝ := ((J + 1 : ℕ) : ℝ) ^ 2 * (C₀ - c₀) * (S_vol + 1) + 1
  refine ⟨C_init, by
    dsimp [C_init]
    have hpos : 0 < C₀ - c₀ := sub_pos.2 hc₀C₀
    have hnn : 0 ≤ ((J + 1 : ℕ) : ℝ) ^ 2 * (C₀ - c₀) * (S_vol + 1) := by positivity
    linarith, ?_⟩
  intro A h hA hh_supp hh
  have hA_pos : 0 < A := by linarith
  have hlen_nn : 0 ≤ C₀ - c₀ := sub_nonneg.2 hc₀C₀.le
  unfold S_norm_sq
  have hterm_le : ∀ a ∈ Finset.range (J + 1), ∀ b ∈ Finset.range (J + 1 - a),
      A ^ (-(2 * b : ℤ)) *
        ∫ ρ : ℝ, ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
          ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (ω_sph : Space 3)) ρ‖ ^ 2
            ∂(volume : Measure (Space 3)).toSphere ≤
        (C₀ - c₀) * (S_vol + 1) := by
    intro a ha b hb
    have hab : a + b ≤ J := by
      have ha' := Finset.mem_range.1 ha
      have hb' := Finset.mem_range.1 hb
      omega
    have hpt : ∀ (ρ : ℝ) (ω_sph : Metric.sphere (0 : Space 3) 1),
        ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (ω_sph : Space 3)) ρ‖ ^ 2 ≤
          if ρ ∈ Icc c₀ C₀ then A ^ (2 * b) else 0 := by
      intro ρ ω_sph
      by_cases hρ : ρ ∈ Icc c₀ C₀
      · rw [if_pos hρ]
        have h1 := hh.1 a b hab ρ (ω_sph : Space 3) ω_sph.2
        rw [one_mul] at h1
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rwa [← pow_mul, mul_comm b 2] at h2
      · rw [if_neg hρ]
        have hopen : IsOpen ((Icc c₀ C₀)ᶜ) := isClosed_Icc.isOpen_compl
        have hEv : (fun r => iteratedFDeriv ℝ b (h r) (ω_sph : Space 3)) =ᶠ[nhds ρ] fun _ => 0 := by
          filter_upwards [hopen.mem_nhds hρ] with r hr
          have hr0 : h r = fun _ => (0 : ℂ) := funext fun y => hh_supp r hr y
          rw [hr0]
          cases b with
          | zero => ext v; simp
          | succ b' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero b')]; rfl
        rw [(hEv.iteratedDeriv a).eq_of_nhds]
        cases a with
        | zero => simp
        | succ a' => simp
    have hint_all := integrable_mixed_deriv_sq_on_sphere c₀ C₀ hc₀ hc₀C₀ h hh.2
      (fun ρ hρ u => hh_supp ρ (fun h1 => hρ ⟨by linarith [h1.1], by linarith [h1.2]⟩) u) a b
    have hslice : ∀ ρ : ℝ,
        (∫ ω_sph : Metric.sphere (0 : Space 3) 1,
          ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (ω_sph : Space 3)) ρ‖ ^ 2
            ∂(volume : Measure (Space 3)).toSphere) ≤
          (Icc c₀ C₀).indicator (fun _ => A ^ (2 * b) * S_vol) ρ := by
      intro ρ
      by_cases hρ : ρ ∈ Icc c₀ C₀
      · rw [Set.indicator_of_mem hρ]
        have h1 : (∫ ω_sph : Metric.sphere (0 : Space 3) 1,
            ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (ω_sph : Space 3)) ρ‖ ^ 2
              ∂(volume : Measure (Space 3)).toSphere) ≤
            ∫ _ω_sph : Metric.sphere (0 : Space 3) 1, A ^ (2 * b)
              ∂(volume : Measure (Space 3)).toSphere :=
          integral_mono (hint_all.1 ρ) (integrable_const _) fun ω_sph => by
            simpa [hρ] using hpt ρ ω_sph
        rwa [integral_const, smul_eq_mul, Measure.real, mul_comm] at h1
      · rw [Set.indicator_of_notMem hρ]
        have h0 : ∀ ω_sph : Metric.sphere (0 : Space 3) 1,
            ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (ω_sph : Space 3)) ρ‖ ^ 2 = 0 := fun ω_sph =>
          le_antisymm (by simpa [hρ] using hpt ρ ω_sph) (sq_nonneg _)
        simp_rw [h0, integral_zero]; exact le_rfl
    have hdom_int : Integrable ((Icc c₀ C₀).indicator (fun _ : ℝ => A ^ (2 * b) * S_vol)) volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hint_rho := integral_mono hint_all.2 hdom_int hslice
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hlen_nn] at hint_rho
    have hcancel : A ^ (-(2 * b : ℤ)) * ((C₀ - c₀) * (A ^ (2 * b) * S_vol)) = (C₀ - c₀) * S_vol := by
      rw [zpow_neg, show (2 * b : ℤ) = ((2 * b : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
      field_simp [hA_pos.ne']
    calc A ^ (-(2 * b : ℤ)) *
            ∫ ρ : ℝ, ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
              ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (ω_sph : Space 3)) ρ‖ ^ 2
                ∂(volume : Measure (Space 3)).toSphere
        ≤ A ^ (-(2 * b : ℤ)) * ((C₀ - c₀) * (A ^ (2 * b) * S_vol)) :=
          mul_le_mul_of_nonneg_left hint_rho (zpow_nonneg hA_pos.le _)
      _ = (C₀ - c₀) * S_vol := hcancel
      _ ≤ (C₀ - c₀) * (S_vol + 1) := mul_le_mul_of_nonneg_left (by linarith) hlen_nn
  have hsum_le : ∑ a ∈ Finset.range (J + 1), ∑ b ∈ Finset.range (J + 1 - a),
      A ^ (-(2 * b : ℤ)) *
        ∫ ρ : ℝ, ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
          ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (ω_sph : Space 3)) ρ‖ ^ 2
            ∂(volume : Measure (Space 3)).toSphere ≤
      ∑ _a ∈ Finset.range (J + 1), ((J + 1 : ℕ) : ℝ) * ((C₀ - c₀) * (S_vol + 1)) := by
    refine Finset.sum_le_sum fun a ha => ?_
    refine (Finset.sum_le_sum fun b hb => hterm_le a ha b hb).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (J + 1) a) (by positivity)
  refine hsum_le.trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  dsimp [C_init]; nlinarith

/-- Smooth compactly-supported amplitude `h` (in `[c₀/2, 2 C₀]`) yields measurable, `L¹`/`L²`
`polarToFreq (polarDensity P h)` and `MemLp (polarDensity P h) 2 (volume.toSphere.prod volume)`. -/
lemma polarDensity_regularity
    (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀)
    (P : Param 3) (h : ℝ → Space 3 → ℂ)
    (hh_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h p.1 p.2))
    (hh_supp : ∀ ρ, ρ ∉ Icc (c₀ / 2) (2 * C₀) → ∀ u, h ρ u = 0) :
    (∀ ω_sph ρ, ρ ≤ 0 → Assembly3DProp63L1.polarDensity P h (ω_sph, ρ) = 0) ∧
    Measurable (Assembly3DProp63L1.polarDensity P h) ∧
    Integrable (Assembly3DProp63L1.polarToFreq (Assembly3DProp63L1.polarDensity P h)) volume ∧
    MemLp (Assembly3DProp63L1.polarToFreq (Assembly3DProp63L1.polarDensity P h)) 2 volume ∧
    MemLp (Assembly3DProp63L1.polarDensity P h) 2 ((volume : Measure (Space 3)).toSphere.prod volume) := by
  have hpol_cont : Continuous (Assembly3DProp63L1.polarDensity P h) := by
    unfold Assembly3DProp63L1.polarDensity piProj
    exact (continuous_const.mul (continuous_ePhaseA.comp
      (continuous_snd.mul (continuous_const.add (continuous_const.inner
        (continuous_subtypeVal.comp continuous_fst)))).neg)).mul
      (hh_cd.continuous.comp (continuous_snd.prodMk (continuous_subtypeVal.comp continuous_fst)))
  have hpol_cs : HasCompactSupport (Assembly3DProp63L1.polarDensity P h) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ.prod isCompact_Icc :
        IsCompact ((Set.univ : Set (Metric.sphere (0 : Space 3) 1)) ×ˢ Icc (c₀ / 2) (2 * C₀))) fun p hp => ?_
    simp only [Function.mem_support, ne_eq] at hp
    refine ⟨Set.mem_univ _, ?_⟩
    by_contra hnot
    exact hp (by unfold Assembly3DProp63L1.polarDensity; rw [hh_supp p.2 hnot]; simp)
  have hptf_cont : Continuous (Assembly3DProp63L1.polarToFreq (Assembly3DProp63L1.polarDensity P h)) := by
    rw [continuous_iff_continuousAt]
    intro ξ
    by_cases hξ : ‖ξ‖ < c₀ / 2
    · have hopen : IsOpen {x : Space 3 | ‖x‖ < c₀ / 2} := isOpen_lt continuous_norm continuous_const
      have hEv : Assembly3DProp63L1.polarToFreq (Assembly3DProp63L1.polarDensity P h) =ᶠ[nhds ξ] fun _ => (0 : ℂ) := by
        filter_upwards [hopen.mem_nhds hξ] with x hx
        unfold Assembly3DProp63L1.polarToFreq
        split_ifs
        · rfl
        · unfold Assembly3DProp63L1.polarDensity
          rw [hh_supp ‖x‖ (fun h1 => by linarith [h1.1, hx])]; simp
      exact continuousAt_const.congr hEv.symm
    · push Not at hξ
      have hpos : 0 < ‖ξ‖ := by linarith
      have hopen : IsOpen {x : Space 3 | 0 < ‖x‖} := isOpen_lt continuous_const continuous_norm
      have hEv : Assembly3DProp63L1.polarToFreq (Assembly3DProp63L1.polarDensity P h) =ᶠ[nhds ξ]
          fun x => ((‖x‖ : ℂ)⁻¹) * (((P.2 : ℝ) : ℂ) * ePhase (-(‖x‖ * piProj (‖x‖⁻¹ • x) P)) * h ‖x‖ (‖x‖⁻¹ • x)) := by
        filter_upwards [hopen.mem_nhds hpos] with x hx
        unfold Assembly3DProp63L1.polarToFreq Assembly3DProp63L1.polarDensity
        rw [dif_neg hx.ne']
      refine ContinuousAt.congr ?_ hEv.symm
      have hunit : ContinuousAt (fun x : Space 3 => ‖x‖⁻¹ • x) ξ :=
        (continuous_norm.continuousAt.inv₀ hpos.ne').smul continuousAt_id
      have hpi : ContinuousAt (fun x : Space 3 => piProj (‖x‖⁻¹ • x) P) ξ := by
        unfold piProj; exact continuousAt_const.add (continuousAt_const.inner hunit)
      exact ((Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt).inv₀
        (Complex.ofReal_ne_zero.2 hpos.ne')).mul
        ((continuousAt_const.mul (continuous_ePhaseA.continuousAt.comp
          (continuous_norm.continuousAt.mul hpi).neg)).mul
          (hh_cd.continuous.continuousAt.comp (continuous_norm.continuousAt.prodMk hunit)))
  have hptf_cs : HasCompactSupport (Assembly3DProp63L1.polarToFreq (Assembly3DProp63L1.polarDensity P h)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space 3) (2 * C₀)) fun ξ hξ => ?_
    simp only [Function.mem_support, ne_eq] at hξ
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    apply hξ
    unfold Assembly3DProp63L1.polarToFreq
    split_ifs
    · rfl
    · unfold Assembly3DProp63L1.polarDensity
      rw [hh_supp ‖ξ‖ (fun h1 => by linarith [h1.2])]; simp
  refine ⟨fun ω_sph ρ hρ => by unfold Assembly3DProp63L1.polarDensity; rw [hh_supp ρ (fun h1 => by linarith [h1.1])]; simp,
    hpol_cont.measurable,
    hptf_cont.integrable_of_hasCompactSupport (μ := volume) hptf_cs,
    hptf_cont.memLp_of_hasCompactSupport (μ := volume) hptf_cs,
    hpol_cont.memLp_of_hasCompactSupport (μ := (volume : Measure (Space 3)).toSphere.prod volume) hpol_cs⟩

/-- Convert `(eLpNorm f 2 μ)^2` to `ENNReal.ofReal (∫ p, ‖f p‖^2 ∂μ)` for `MemLp f 2 μ`. -/
lemma eLpNorm_two_sq_eq_ofReal_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ) ^ (2 : ℕ) = ENNReal.ofReal (∫ p, ‖f p‖ ^ 2 ∂μ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (1 / (2 : ℝ)) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one,
    ofReal_integral_eq_lintegral_ofReal hf.norm.integrable_sq (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  congr 1; ext p
  rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Elementary exponential product bound: for `0 ≤ a i`, `∏ i ∈ s, (1 + a i) ≤ Real.exp (∑ i ∈ s, a i)`. -/
lemma prod_one_add_le_exp_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∏ i ∈ s, (1 + a i) ≤ Real.exp (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hxt ih =>
    rw [Finset.prod_insert hxt, Finset.sum_insert hxt, Real.exp_add]
    have hx : 0 ≤ 1 + a x := by linarith [ha x (Finset.mem_insert_self x t)]
    have h1 : 1 + a x ≤ Real.exp (a x) := by linarith [Real.add_one_le_exp (a x)]
    have h2 : ∏ i ∈ t, (1 + a i) ≤ Real.exp (∑ i ∈ t, a i) :=
      ih fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have ht_nn : 0 ≤ ∏ i ∈ t, (1 + a i) :=
      Finset.prod_nonneg fun i hi => by linarith [ha i (Finset.mem_insert_of_mem hi)]
    exact mul_le_mul h1 h2 ht_nn (Real.exp_nonneg _)

/-- Elementary `Finset` `MemLp 2` sum helper. -/
lemma memLp_two_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun p => ∑ i ∈ s, f i p) 2 μ := by
  induction s using Finset.induction_on with
  | empty => simpa using (memLp_const (0 : ℂ))
  | insert a t ha ih =>
    have hfn : (fun p => ∑ i ∈ insert a t, f i p) = f a + fun p => ∑ i ∈ t, f i p := by
      ext p; exact Finset.sum_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Elementary `Finset` `L¹` triangle inequality for `eLpNorm`. -/
lemma eLpNorm_one_finset_sum_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    eLpNorm (fun p => ∑ i ∈ s, f i p) 1 μ ≤ ∑ i ∈ s, eLpNorm (f i) 1 μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hfn : (fun p => ∑ i ∈ insert a t, f i p) = f a + fun p => ∑ i ∈ t, f i p := by
      ext p; exact Finset.sum_insert ha
    have ha_m := hf a (Finset.mem_insert_self a t)
    have ht_m : AEStronglyMeasurable (fun p => ∑ i ∈ t, f i p) μ := by
      convert Finset.aestronglyMeasurable_sum t fun i hi => hf i (Finset.mem_insert_of_mem hi) using 1
      ext p; simp
    rw [hfn, Finset.sum_insert ha,
      eLpNorm_one_eq_lintegral_eNorm (ha_m.add ht_m),
      eLpNorm_one_eq_lintegral_eNorm ha_m]
    have hpt : (∫⁻ p, ‖(f a + fun q => ∑ i ∈ t, f i q) p‖ₑ ∂μ) ≤
        (∫⁻ p, ‖f a p‖ₑ ∂μ) + (∫⁻ p, ‖∑ i ∈ t, f i p‖ₑ ∂μ) := by
      rw [← lintegral_add_left' ha_m.eNorm]
      exact lintegral_mono fun p => eNorm_add_le _ _
    rw [← eLpNorm_one_eq_lintegral_eNorm ht_m] at hpt
    exact hpt.trans (add_le_add le_rfl (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-! ### Section B: Radius Group Partition and Valid Dyadic Chains -/

def grpExpA (e0 : ℕ) : ℕ → ℕ
  | 0 => e0
  | l + 1 => grpExpA e0 l + grpExpA e0 l / (2 * 10 ^ 16) + 1

lemma grpExpA_lt_succ (e0 l : ℕ) : grpExpA e0 l < grpExpA e0 (l + 1) := by
  dsimp [grpExpA]; omega

lemma grpExpA_strictMono (e0 : ℕ) : StrictMono (grpExpA e0) :=
  strictMono_nat_of_lt_succ (grpExpA_lt_succ e0)

lemma grpExpA_ge_self (e0 l : ℕ) : e0 ≤ grpExpA e0 l := by
  simpa [grpExpA] using (grpExpA_strictMono e0).monotone (Nat.zero_le l)

lemma grpExpA_ge_add (e0 l : ℕ) : e0 + l ≤ grpExpA e0 l := by
  induction l with
  | zero => simp [grpExpA]
  | succ n ih => have := grpExpA_lt_succ e0 n; omega

lemma grpExpA_step_tau {e0 : ℕ} (he0 : 2 * 10 ^ 16 ≤ e0) (l : ℕ) :
    grpExpA e0 (l + 1) * (10 ^ 16 - 1) ≤ grpExpA e0 l * 10 ^ 16 := by
  set n : ℕ := grpExpA e0 l
  set D : ℕ := 2 * 10 ^ 16
  have hn : D ≤ n := le_trans he0 (grpExpA_ge_self e0 l)
  have h1 : grpExpA e0 (l + 1) = n + n / D + 1 := rfl
  have hdiv : D * (n / D) ≤ n := Nat.mul_div_le n D
  rw [h1]
  have hD : D = 2 * 10 ^ 16 := rfl
  have h10 : 10 ^ 16 - 1 + 1 = 10 ^ 16 := by norm_num
  have h2D : 2 * (10 ^ 16 - 1) ≤ D := by dsimp [D]; norm_num
  have hstep1 : (n / D + 1) * (10 ^ 16 - 1) ≤ n := by
    have hmul : 2 * ((n / D) * (10 ^ 16 - 1)) ≤ n := by
      have : 2 * (10 ^ 16 - 1) ≤ D := h2D
      nlinarith
    have h1m : 2 * (10 ^ 16 - 1) ≤ n := le_trans h2D hn
    nlinarith
  have hstep2 : n * (10 ^ 16 - 1) + n = n * 10 ^ 16 := by
    have : n * (10 ^ 16 - 1) + n * 1 = n * ((10 ^ 16 - 1) + 1) := (Nat.mul_add n _ 1).symm
    rw [mul_one, h10] at this; exact this
  nlinarith

def bColorA : ℕ := 14 * 10 ^ 16 + 1

lemma grpExpA_color_sep (e0 l : ℕ) :
    8 * grpExpA e0 (l + 1) ≤ grpExpA e0 (l + bColorA) := by
  set a : ℕ := grpExpA e0 (l + 1)
  set D : ℕ := 2 * 10 ^ 16
  set d : ℕ := a / D + 1
  have hstep : ∀ m : ℕ, a + m * d ≤ grpExpA e0 (l + 1 + m) := by
    intro m
    induction m with
    | zero => simp [a]
    | succ n ih =>
      have hge : a ≤ grpExpA e0 (l + 1 + n) := (grpExpA_strictMono e0).monotone (by omega)
      have hdiv : a / D ≤ grpExpA e0 (l + 1 + n) / D := Nat.div_le_div_right hge
      have hrew : l + 1 + (n + 1) = (l + 1 + n) + 1 := by omega
      rw [hrew, grpExpA]
      dsimp [d, D] at *
      linarith
  have h14 := hstep (14 * 10 ^ 16)
  have hrew : l + 1 + 14 * 10 ^ 16 = l + bColorA := by unfold bColorA; ring
  rw [hrew] at h14
  have ha_le : a ≤ D * d := by
    dsimp [d]; exact le_of_lt (Nat.lt_mul_div_succ a (by positivity : 0 < D))
  have h7a : 7 * a ≤ (14 * 10 ^ 16) * d := by
    have hD7 : 7 * D = 14 * 10 ^ 16 := by show 7 * (2 * 10 ^ 16) = 14 * 10 ^ 16; ring
    nlinarith
  linarith

lemma exists_grp_idxA (e0 m : ℕ) (hm : e0 ≤ m) :
    ∃ l : ℕ, grpExpA e0 l ≤ m ∧ m < grpExpA e0 (l + 1) := by
  have hex : ∃ n : ℕ, m < grpExpA e0 n := ⟨m + 1, lt_of_lt_of_le (by omega) (grpExpA_ge_add e0 (m + 1))⟩
  let n := Nat.find hex
  have hn_lt : m < grpExpA e0 n := Nat.find_spec hex
  have hn_pos : 0 < n := by
    by_contra h0; have hn0 : n = 0 := by omega
    rw [hn0, grpExpA] at hn_lt; omega
  refine ⟨n - 1, ?_, ?_⟩
  · have hpred : ¬ (m < grpExpA e0 (n - 1)) := Nat.find_min hex (by omega); omega
  · rwa [Nat.sub_add_cancel hn_pos]

/-- Unique group index `l` such that `grpExpA e0 l ≤ m < grpExpA e0 (l + 1)` (when `e0 ≤ m`). -/
def grpIdxOf (e0 m : ℕ) : ℕ :=
  if h : e0 ≤ m then Classical.choose (exists_grp_idxA e0 m h) else 0

lemma grpIdxOf_spec {e0 m : ℕ} (hm : e0 ≤ m) :
    grpExpA e0 (grpIdxOf e0 m) ≤ m ∧ m < grpExpA e0 (grpIdxOf e0 m + 1) := by
  simp only [grpIdxOf, hm, ↓reduceDIte]
  exact Classical.choose_spec (exists_grp_idxA e0 m hm)

def buildChainA (e_top : ℕ) : ℕ → ℕ → List ℕ
  | 0, cur => [cur, e_top]
  | fuel + 1, cur =>
    if cur + cur / 1000000000 ≥ e_top - e_top / 1000000000 then [cur, e_top]
    else cur :: buildChainA e_top fuel (cur + cur / 1000000000)

lemma buildChainA_ne_nil (e_top fuel cur : ℕ) : buildChainA e_top fuel cur ≠ [] := by
  cases fuel with
  | zero => simp [buildChainA]
  | succ f => dsimp [buildChainA]; split_ifs <;> simp

lemma buildChainA_head (e_top fuel cur : ℕ) :
    (buildChainA e_top fuel cur).head (buildChainA_ne_nil e_top fuel cur) = cur := by
  cases fuel with
  | zero => simp [buildChainA]
  | succ f => dsimp [buildChainA]; split_ifs <;> rfl

lemma buildChainA_getLast (e_top fuel cur : ℕ) :
    (buildChainA e_top fuel cur).getLast (buildChainA_ne_nil e_top fuel cur) = e_top := by
  induction fuel generalizing cur with
  | zero => simp [buildChainA]
  | succ f ih =>
    dsimp [buildChainA]; split_ifs with h
    · simp
    · rw [List.getLast_cons (buildChainA_ne_nil e_top f _)]; exact ih _

lemma buildChainA_length_ge_two (e_top fuel cur : ℕ) :
    2 ≤ (buildChainA e_top fuel cur).length := by
  cases fuel with
  | zero => simp [buildChainA]
  | succ f =>
    dsimp [buildChainA]; split_ifs
    · simp
    · simp only [List.length_cons]
      have hne := buildChainA_ne_nil e_top f (cur + cur / 1000000000)
      have hpos : 0 < (buildChainA e_top f (cur + cur / 1000000000)).length := List.length_pos_of_ne_nil hne
      omega

lemma buildChainA_valid (e_top fuel cur : ℕ)
    (hcur : 2000000000000000000 ≤ cur)
    (hlt : cur < e_top - e_top / 1000000000)
    (hfuel : e_top - cur ≤ fuel) :
    IsValidChainM e_top (buildChainA e_top fuel cur) := by
  have hsym_step : ∀ (G Gm2 e c : ℕ), Gm2 + 2 = G →
      G * (c / G) ≤ c → G * (e / G) ≤ e → e - e / G ≤ c + c / G →
      e * Gm2 ≤ c * G := by
    intro G Gm2 e c hGm2 hcG heG hle
    have hG2 : 2 ≤ G := by omega
    have heq : e ≤ c + c / G + e / G := Nat.sub_le_iff_le_add.1 hle
    have h1 : G * e ≤ G * c + G * (c / G) + G * (e / G) := by
      calc G * e ≤ G * (c + c / G + e / G) := Nat.mul_le_mul_left G heq
        _ = G * c + G * (c / G) + G * (e / G) := by ring
    have h2 : G * e ≤ G * c + c + e := by omega
    have h3z : ((G : ℤ) - 1) * (e : ℤ) ≤ ((G : ℤ) + 1) * (c : ℤ) := by
      have h2z : (G : ℤ) * e ≤ G * c + c + e := by exact_mod_cast h2
      linarith
    have h4z : (e : ℤ) * (Gm2 : ℤ) * ((G : ℤ) + 1) ≤ (c : ℤ) * (G : ℤ) * ((G : ℤ) + 1) := by
      have hGm2z : (Gm2 : ℤ) + 2 = (G : ℤ) := by exact_mod_cast hGm2
      have hGz : (2 : ℤ) ≤ (G : ℤ) := by exact_mod_cast hG2
      have he0 : (0 : ℤ) ≤ (e : ℤ) := Nat.cast_nonneg e
      have hdiff : ((G : ℤ) - 1) * (e : ℤ) * (G : ℤ) - (e : ℤ) * (Gm2 : ℤ) * ((G : ℤ) + 1) =
          2 * (e : ℤ) := by
        have hsub : (Gm2 : ℤ) = (G : ℤ) - 2 := by linarith
        rw [hsub]; ring
      have hmid1 : (e : ℤ) * (Gm2 : ℤ) * ((G : ℤ) + 1) ≤ ((G : ℤ) - 1) * (e : ℤ) * (G : ℤ) := by linarith
      have hmid2 : ((G : ℤ) - 1) * (e : ℤ) * (G : ℤ) ≤ ((G : ℤ) + 1) * (c : ℤ) * (G : ℤ) :=
        mul_le_mul_of_nonneg_right h3z (by linarith)
      linarith
    have h5z : (e : ℤ) * (Gm2 : ℤ) ≤ (c : ℤ) * (G : ℤ) := by
      have hGp : (0 : ℤ) < (G : ℤ) + 1 := by omega
      nlinarith
    exact_mod_cast h5z
  have hsym_mid : ∀ (G Gm2 c : ℕ), Gm2 + 2 = G → G * (c / G) ≤ c →
      (c + c / G) * Gm2 ≤ c * G := by
    intro G Gm2 c hGm2 hcG
    have hGm2z : (Gm2 : ℤ) + 2 = (G : ℤ) := by exact_mod_cast hGm2
    have hcGz : (G : ℤ) * (c / G : ℕ) ≤ c := by exact_mod_cast hcG
    have hresz : ((c : ℤ) + (c / G : ℕ)) * (Gm2 : ℤ) ≤ (c : ℤ) * (G : ℤ) := by nlinarith
    exact_mod_cast hresz
  have hGm2_eq : 999999998 + 2 = 1000000000 := by norm_num
  induction fuel generalizing cur with
  | zero => have : cur < e_top := lt_of_lt_of_le hlt (Nat.sub_le _ _); omega
  | succ f ih =>
    dsimp [buildChainA]
    have hG : 0 < 1000000000 := by norm_num
    have hcurG : 1000000000 * (cur / 1000000000) ≤ cur := Nat.mul_div_le cur 1000000000
    have hcurG_ge : 1000000000 ≤ cur / 1000000000 := by
      rw [Nat.le_div_iff_mul_le hG]
      have hGsq : 1000000000 * 1000000000 ≤ 2000000000000000000 := by norm_num
      exact hGsq.trans hcur
    have hetG : 1000000000 * (e_top / 1000000000) ≤ e_top := Nat.mul_div_le e_top 1000000000
    split_ifs with h
    · have hcur_lt_et : cur < e_top := lt_of_lt_of_le hlt (Nat.sub_le _ _)
      have hdiv2 : cur / 2000000000 ≤ e_top / 1000000000 :=
        (Nat.div_le_div_left (by norm_num) hG).trans (Nat.div_le_div_right hcur_lt_et.le)
      refine ⟨hcur, ?_, ?_, ?_, le_rfl, rfl⟩
      · have hq : 1000000000 ≤ e_top / 1000000000 :=
          hcurG_ge.trans (Nat.div_le_div_right hcur_lt_et.le)
        omega
      · omega
      · exact hsym_step 1000000000 999999998 e_top cur hGm2_eq hcurG hetG h
    · push Not at h
      set nxt : ℕ := cur + cur / 1000000000
      have hnext_ge : 2000000000000000000 ≤ nxt := by dsimp [nxt]; omega
      have hnext_step : cur + 1000000000 ≤ nxt := by dsimp [nxt]; omega
      have hnext_fuel : e_top - nxt ≤ f := by
        have hle_et : nxt ≤ e_top := le_trans (le_of_lt h) (Nat.sub_le _ _)
        omega
      have ih_res := ih nxt hnext_ge h hnext_fuel
      have hcons_head : buildChainA e_top f nxt = nxt :: (buildChainA e_top f nxt).tail := by
        cases hbc : buildChainA e_top f nxt with
        | nil => exact (buildChainA_ne_nil e_top f nxt hbc).elim
        | cons x xs =>
          have hx := buildChainA_head e_top f nxt
          simp only [hbc, List.head_cons] at hx
          simp [hx]
      rw [hcons_head] at ih_res ⊢
      refine ⟨hcur, hnext_step, ?_, ?_, ?_, ih_res⟩
      · have h2 : cur / 2000000000 ≤ cur / 1000000000 := Nat.div_le_div_left (by norm_num) hG
        dsimp [nxt]; omega
      · exact hsym_mid 1000000000 999999998 cur hGm2_eq hcurG
      · exact le_trans (le_of_lt h) (Nat.sub_le _ _)

/-- Extract consecutive step inequalities at index `s` (`s + 1 < ch.length`) from `IsValidChainM`. -/
lemma validChainM_step {e_top : ℕ} :
    ∀ (ch : List ℕ), IsValidChainM e_top ch →
      ∀ (s : ℕ) (hs : s + 1 < ch.length),
        2000000000000000000 ≤ ch[s] ∧
        ch[s] + 1000000000 ≤ ch[s + 1] ∧
        ch[s] + ch[s] / 2000000000 ≤ ch[s + 1] ∧
        ch[s + 1] * 999999998 ≤ ch[s] * 1000000000 ∧
        ch[s + 1] ≤ e_top := by
  intro ch
  induction ch with
  | nil => intro h; exact h.elim
  | cons a rest ih =>
    cases rest with
    | nil => intro _ s hs; simp at hs
    | cons b tail =>
      intro hval s hs
      obtain ⟨h1, h2, h3, h4, h5, hrest⟩ := hval
      cases s with
      | zero => exact ⟨h1, h2, h3, h4, h5⟩
      | succ s' => exact ih hrest s' (by simpa using hs)

/-- `ch` is strictly increasing along indices. -/
lemma validChainM_strictMono {e_top : ℕ} {ch : List ℕ} (hval : IsValidChainM e_top ch)
    {s₁ s₂ : ℕ} (h12 : s₁ < s₂) (h2 : s₂ < ch.length) :
    ch[s₁] < ch[s₂] := by
  induction s₂ with
  | zero => omega
  | succ k ih =>
    have hstep := (validChainM_step ch hval k h2).2.1
    by_cases h1k : s₁ = k
    · subst h1k; omega
    · exact lt_trans (ih (by omega) (by omega)) (by omega)

/-- Any element `ch[s]` (`s < ch.length - 1`) satisfies `ch[s] ∈ ch.toFinset` and
`∑ a ∈ ch.toFinset, ((2 : ℝ) ^ a) ^ (-1 / 10^9) ≤ 2 * ((2 : ℝ) ^ ch.head) ^ (-1 / 10^9)`. -/
lemma validChainM_toFinset_sum_le (e_top : ℕ) (ch : List ℕ)
    (hval : IsValidChainM e_top ch) (hne : ch ≠ []) :
    ∑ a ∈ ch.toFinset, ((2 : ℝ) ^ a) ^ (-(1 : ℝ) / 1000000000) ≤
      2 * ((2 : ℝ) ^ (ch.head hne : ℕ)) ^ (-(1 : ℝ) / 1000000000) := by
  have h1 := validChain_neg_rpow_sum_le e_top ch hval hne ((1 : ℝ) / 1000000000) le_rfl
  have hneg : -(1 : ℝ) / 1000000000 = -((1 : ℝ) / 1000000000) := by ring
  rw [hneg]
  have hsub : ch.toFinset ⊆ (Finset.univ : Finset (Fin ch.length)).image (fun j => ch[j.1]) := by
    intro a ha
    rw [List.mem_toFinset] at ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ha
    exact Finset.mem_image.2 ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩
  have hle_img : ∑ a ∈ ch.toFinset, ((2 : ℝ) ^ a) ^ (-((1 : ℝ) / 1000000000)) ≤
      ∑ j : Fin ch.length, ((2 : ℝ) ^ (ch[j.1] : ℕ)) ^ (-((1 : ℝ) / 1000000000)) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.rpow_nonneg (by positivity) _).trans ?_
    have hrec : ∀ (s : Finset (Fin ch.length)),
        ∑ a ∈ s.image (fun j => ch[j.1]), ((2 : ℝ) ^ a) ^ (-((1 : ℝ) / 1000000000)) ≤
          ∑ j ∈ s, ((2 : ℝ) ^ (ch[j.1] : ℕ)) ^ (-((1 : ℝ) / 1000000000)) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert x t hxt ih =>
        rw [Finset.image_insert, Finset.sum_insert hxt]
        by_cases hm : ch[x.1] ∈ t.image (fun j => ch[j.1])
        · rw [Finset.insert_eq_of_mem hm]
          linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (ch[x.1] : ℕ)) (-((1 : ℝ) / 1000000000))]
        · rw [Finset.sum_insert hm]; linarith
    exact hrec Finset.univ
  exact hle_img.trans h1

/-! ### Section B-bis: 0-Homogeneous Smooth Radial Extension (`radExt`, `radExtSp`) -/

private lemma hasDerivAt_prod_left (r : ℝ) (x : Space 3) :
    HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : Space 3)) r := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have h1 := ((hasDerivAt_id r).hasFDerivAt).prodMk ((hasDerivAt_const r x).hasFDerivAt)
  have h2 : ContinuousLinearMap.toSpanSingleton ℝ ((1 : ℝ), (0 : Space 3)) =
      (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).prod (ContinuousLinearMap.toSpanSingleton ℝ (0 : Space 3)) := by
    ext t <;> simp
  rw [h2]; exact h1

/-- One-step Schwarz commutativity: `deriv` in `r` commutes with `fderiv` in `x` for smooth
`H : ℝ × Space 3 → E` into any real normed space `E`. -/
private lemma deriv_fderiv_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : ℝ → Space 3 → E) (hH : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => H p.1 p.2))
    (ρ : ℝ) (u : Space 3) :
    deriv (fun r => fderiv ℝ (H r) u) ρ = fderiv ℝ (fun x => deriv (fun r => H r x) ρ) u := by
  let F : ℝ × Space 3 → E := fun p => H p.1 p.2
  have hF_cd : ContDiff ℝ (∞ : WithTop ℕ∞) F := hH
  have hF_d1 : ∀ p, HasFDerivAt F (fderiv ℝ F p) p := fun p => (hF_cd.differentiable (by simp) p).hasFDerivAt
  have hfd_eq : ∀ r x, fderiv ℝ (H r) x = (fderiv ℝ F (r, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Space 3)) := by
    intro r x
    have h1 : HasFDerivAt (fun y => F (r, y)) ((fderiv ℝ F (r, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Space 3))) x :=
      (hF_d1 (r, x)).comp x ((hasFDerivAt_const r x).prodMk (hasFDerivAt_id x))
    exact h1.fderiv
  have hder_eq : ∀ r x, deriv (fun s => H s x) r = fderiv ℝ F (r, x) ((1 : ℝ), (0 : Space 3)) := by
    intro r x
    exact ((hF_d1 (r, x)).comp_hasDerivAt r (hasDerivAt_prod_left r x)).deriv
  have hF_d2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (ρ, u)) (ρ, u) :=
    ((hF_cd.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).differentiable (by simp) (ρ, u)).hasFDerivAt
  -- LHS: differentiate `r ↦ (fderiv ℝ F (r, u)).comp inr` at `ρ`
  have hL : HasDerivAt (fun r => fderiv ℝ (H r) u)
      ((fderiv ℝ (fderiv ℝ F) (ρ, u) ((1 : ℝ), (0 : Space 3))).comp (ContinuousLinearMap.inr ℝ ℝ (Space 3))) ρ := by
    simp_rw [hfd_eq]
    let compInr : (ℝ × Space 3 →L[ℝ] E) →L[ℝ] (Space 3 →L[ℝ] E) :=
      (ContinuousLinearMap.compL ℝ (Space 3) (ℝ × Space 3) E).flip (ContinuousLinearMap.inr ℝ ℝ (Space 3))
    exact compInr.hasFDerivAt.comp_hasDerivAt ρ (hF_d2.comp_hasDerivAt ρ (hasDerivAt_prod_left ρ u))
  -- RHS: differentiate `x ↦ fderiv ℝ F (ρ, x) (1, 0)` at `u`
  have hR : HasFDerivAt (fun x => deriv (fun s => H s x) ρ)
      ((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : Space 3))).comp
        ((fderiv ℝ (fderiv ℝ F) (ρ, u)).comp (ContinuousLinearMap.inr ℝ ℝ (Space 3)))) u := by
    simp_rw [hder_eq]
    exact (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : Space 3))).hasFDerivAt.comp u
      (hF_d2.comp u ((hasFDerivAt_const ρ u).prodMk (hasFDerivAt_id u)))
  rw [hL.deriv, hR.fderiv]
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.apply_apply]
  exact (hF_cd.contDiffAt.isSymmSndFDerivAt (by simp)).eq ((1 : ℝ), (0 : Space 3)) ((0 : ℝ), v)

/-- `deriv` in `r` commutes with `iteratedFDeriv ℝ b` in `x`. -/
private lemma deriv_iteratedFDeriv_comm
    (b : ℕ) (H : ℝ → Space 3 → ℂ)
    (hH : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => H p.1 p.2))
    (ρ : ℝ) (u : Space 3) :
    deriv (fun r => iteratedFDeriv ℝ b (H r) u) ρ =
      iteratedFDeriv ℝ b (fun x => deriv (fun r => H r x) ρ) u := by
  induction b generalizing H u with
  | zero =>
    let e0 : ℂ ≃L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Space 3) ℂ :=
      (continuousMultilinearCurryFin0 ℝ (Space 3) ℂ).symm
    have hL : (fun r => iteratedFDeriv ℝ 0 (H r) u) = fun r => e0 (H r u) := by
      ext r m; simp [e0]
    have hR : iteratedFDeriv ℝ 0 (fun x => deriv (fun r => H r x) ρ) u = e0 (deriv (fun r => H r u) ρ) := by
      ext m; simp [e0]
    rw [hL, hR]
    have hd : HasDerivAt (fun r => H r u) (deriv (fun r => H r u) ρ) ρ :=
      ((hH.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) ρ).hasDerivAt
    exact (e0.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt ρ hd).deriv
  | succ b ih =>
    let curry : (Space 3 →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin b => Space 3) ℂ) ≃L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin (b + 1) => Space 3) ℂ :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (b + 1) => Space 3) ℂ).symm
    have hstep : ∀ (g : Space 3 → ℂ) (x : Space 3),
        iteratedFDeriv ℝ (b + 1) g x = curry (fderiv ℝ (iteratedFDeriv ℝ b g) x) := fun g x => by
      rw [iteratedFDeriv_succ_eq_comp_left]; rfl
    have hH_b : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => iteratedFDeriv ℝ b (H p.1) p.2) := by
      have hmap : (fun p : ℝ × Space 3 => iteratedFDeriv ℝ b (H p.1) p.2) =
          fun p => (iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => H q.1 q.2) p).compContinuousLinearMap
            (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3)) := by
        ext p m
        have hcd_sh : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : ℝ × Space 3 => H (p.1 + z.1) z.2) :=
          hH.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)
        have h1 := (ContinuousLinearMap.inr ℝ ℝ (Space 3)).iteratedFDeriv_comp_right hcd_sh p.2 (i := b) (by simp)
        have h3 : iteratedFDeriv ℝ b (fun z : ℝ × Space 3 => H (p.1 + z.1) z.2) ((0 : ℝ), p.2) =
            iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => H q.1 q.2) p := by
          have hadd : (fun z : ℝ × Space 3 => H (p.1 + z.1) z.2) =
              fun z => (fun q : ℝ × Space 3 => H q.1 q.2) (z + (p.1, 0)) := by
            ext ⟨a', b'⟩; simp [add_comm]
          rw [hadd]
          simpa using iteratedFDeriv_comp_add_right b (p.1, (0 : Space 3))
            (f := fun q : ℝ × Space 3 => H q.1 q.2) (0, p.2)
        have hcomp_eq : ((fun z : ℝ × Space 3 => H (p.1 + z.1) z.2) ∘ ContinuousLinearMap.inr ℝ ℝ (Space 3)) = H p.1 := by
          ext y; simp
        have h4 := congr_arg (fun T => T m) h1
        rw [hcomp_eq] at h4
        simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply, h3] using h4
      rw [hmap]
      let compL : ContinuousMultilinearMap ℝ (fun _ : Fin b => ℝ × Space 3) ℂ →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin b => Space 3) ℂ :=
        LinearMap.mkContinuous
          { toFun := fun M => M.compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3))
            map_add' := fun M₁ M₂ => by ext m; simp
            map_smul' := fun c M => by ext m; simp }
          1
          (fun M => by
            rw [one_mul]
            refine (M.norm_compContinuousLinearMap_le (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3))).trans ?_
            have hinr : ‖ContinuousLinearMap.inr ℝ ℝ (Space 3)‖ ≤ 1 :=
              ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
            exact mul_le_of_le_one_right (norm_nonneg M)
              (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact pow_le_one₀ (norm_nonneg _) hinr))
      exact compL.contDiff.comp (hH.iteratedFDeriv_right (m := (∞ : WithTop ℕ∞)) (by simp))
    have hfd_b : ContDiff ℝ (∞ : WithTop ℕ∞) (fun r : ℝ => fderiv ℝ (iteratedFDeriv ℝ b (H r)) u) := by
      have h1 : ∀ r, fderiv ℝ (iteratedFDeriv ℝ b (H r)) u =
          (fderiv ℝ (fun p : ℝ × Space 3 => iteratedFDeriv ℝ b (H p.1) p.2) (r, u)).comp
            (ContinuousLinearMap.inr ℝ ℝ (Space 3)) := by
        intro r
        have hd := ((hH_b.differentiable (by simp) (r, u)).hasFDerivAt.comp u
          ((hasFDerivAt_const r u).prodMk (hasFDerivAt_id u)))
        exact hd.fderiv
      simp_rw [h1]
      exact ((hH_b.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).comp
        (contDiff_id.prodMk contDiff_const)).clm_comp contDiff_const
    have hL : deriv (fun r => iteratedFDeriv ℝ (b + 1) (H r) u) ρ =
        curry (deriv (fun r => fderiv ℝ (iteratedFDeriv ℝ b (H r)) u) ρ) := by
      simp_rw [hstep]
      exact (curry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt ρ
        (hfd_b.differentiable (by simp) ρ).hasDerivAt).deriv
    rw [hL, hstep, deriv_fderiv_comm (fun r x => iteratedFDeriv ℝ b (H r) x) hH_b ρ u]
    congr 1
    have heq_x : (fun x => deriv (fun r => iteratedFDeriv ℝ b (H r) x) ρ) =
        iteratedFDeriv ℝ b (fun x => deriv (fun r => H r x) ρ) :=
      funext fun x => ih H hH x
    rw [heq_x]

/-- `iteratedDeriv a` in `r` commutes with `iteratedFDeriv ℝ b` in `x`. -/
lemma iteratedDeriv_iteratedFDeriv_comm
    (a b : ℕ) (H : ℝ → Space 3 → ℂ)
    (hH : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => H p.1 p.2))
    (ρ : ℝ) (u : Space 3) :
    iteratedDeriv a (fun r => iteratedFDeriv ℝ b (H r) u) ρ =
      iteratedFDeriv ℝ b (fun x => iteratedDeriv a (fun r => H r x) ρ) u := by
  induction a generalizing H with
  | zero => simp [iteratedDeriv_zero]
  | succ a ih =>
    have hH_der : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => deriv (fun r => H r p.2) p.1) := by
      have hrew : (fun p : ℝ × Space 3 => deriv (fun r => H r p.2) p.1) =
          fun p => fderiv ℝ (fun q : ℝ × Space 3 => H q.1 q.2) p ((1 : ℝ), (0 : Space 3)) := by
        ext p
        exact ((hH.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_prod_left p.1 p.2)).deriv
      rw [hrew]
      exact (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : Space 3))).contDiff.comp
        (hH.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp))
    simp_rw [iteratedDeriv_succ']
    have h1 : deriv (fun s => iteratedFDeriv ℝ b (H s) u) =
        fun r => iteratedFDeriv ℝ b (fun x => deriv (fun s => H s x) r) u :=
      funext fun r => deriv_iteratedFDeriv_comm b H hH r u
    rw [h1]
    exact ih (fun r x => deriv (fun s => H s x) r) hH_der

/-- Smooth spherical normalization extension package:
produces `radExt` and `radExtSp` agreeing with the input on `𝕊²`, preserving global product/sum
identities everywhere on `ℝ × Space 3`, and obeying uniform `HasAmpBoundJ` / `S_norm_sq` bounds. -/
lemma exists_radExt_package :
    ∃ (radExt : (ℝ → Space 3 → ℂ) → ℝ → Space 3 → ℂ)
      (radExtSp : (Space 3 → ℂ) → Space 3 → ℂ),
      (∀ h ρ u, u ∈ unitSphere 3 → radExt h ρ u = h ρ u) ∧
      (∀ m u, u ∈ unitSphere 3 → radExtSp m u = m u) ∧
      (∀ h, ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h p.1 p.2) →
        ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => radExt h p.1 p.2)) ∧
      (∀ m, ContDiff ℝ (∞ : WithTop ℕ∞) m → ContDiff ℝ (∞ : WithTop ℕ∞) (radExtSp m)) ∧
      (∀ h ρ₀, (∀ u, h ρ₀ u = 0) → ∀ u, radExt h ρ₀ u = 0) ∧
      (∀ h_new m_new h e_new,
        (∀ ρ, ∀ w ∈ unitSphere 3, h_new ρ w = m_new w * h ρ w + e_new ρ w) →
        ∀ ρ u, radExt h_new ρ u = radExtSp m_new u * radExt h ρ u + radExt e_new ρ u) ∧
      (∀ J : ℕ, ∃ C_rad : ℝ, 1 ≤ C_rad ∧
        (∀ A C h, 1 ≤ A → 0 ≤ C → Assembly3DProp63L1.HasAmpBoundJ J A C h →
          Assembly3DProp63L1.HasAmpBoundJ J A (C_rad * C) (radExt h)) ∧
        (∀ A C_m m, 1 ≤ A → 0 ≤ C_m → ContDiff ℝ (∞ : WithTop ℕ∞) m →
          (∀ l ≤ J, ∀ u ∈ unitSphere 3, ‖iteratedFDeriv ℝ l m u‖ ≤ C_m * A ^ l) →
          ∀ l ≤ J, ∀ u ∈ unitSphere 3, ‖iteratedFDeriv ℝ l (radExtSp m) u‖ ≤ (C_rad * C_m) * A ^ l) ∧
        (∀ A h, 1 ≤ A → ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h p.1 p.2) →
          (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ ∀ ρ ∉ Icc c₁ c₂, ∀ u, h ρ u = 0) →
          S_norm_sq J A (radExt h) ≤ C_rad * S_norm_sq J A h)) := by
  let b1 : ContDiffBump (1 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  let b2 : ContDiffBump (1 : ℝ) := ⟨3 / 4, 7 / 8, by norm_num, by norm_num⟩
  -- `b1 t = 1` on `[1/2, 3/2]`, `b1 t = 0` outside `(1/4, 7/4)`; `b2 t = 1` on `[1/4, 7/4]`, `b2 t = 0` outside `(1/8, 15/8)`.
  let radExt : (ℝ → Space 3 → ℂ) → ℝ → Space 3 → ℂ := fun h ρ u =>
    if ‖u‖ = 0 then 0 else ((b1 ‖u‖ : ℝ) : ℂ) * h ρ (‖u‖⁻¹ • u)
  let radExtSp : (Space 3 → ℂ) → Space 3 → ℂ := fun m u =>
    if ‖u‖ = 0 then 0 else ((b2 ‖u‖ : ℝ) : ℂ) * m (‖u‖⁻¹ • u)
  have hb1_one : ∀ t : ℝ, |t - 1| ≤ 1 / 2 → b1 t = 1 := fun t ht =>
    b1.one_of_mem_closedBall (by simpa [b1, Metric.mem_closedBall, Real.dist_eq] using ht)
  have hb1_zero : ∀ t : ℝ, 3 / 4 ≤ |t - 1| → b1 t = 0 := fun t ht =>
    b1.zero_of_le_dist (by simpa [b1, Real.dist_eq] using ht)
  have hb2_one : ∀ t : ℝ, |t - 1| ≤ 3 / 4 → b2 t = 1 := fun t ht =>
    b2.one_of_mem_closedBall (by simpa [b2, Metric.mem_closedBall, Real.dist_eq] using ht)
  have hb2_zero : ∀ t : ℝ, 7 / 8 ≤ |t - 1| → b2 t = 0 := fun t ht =>
    b2.zero_of_le_dist (by simpa [b2, Real.dist_eq] using ht)
  have hnorm_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun u : Space 3 => ‖u‖) {u : Space 3 | 0 < ‖u‖} := by
    intro u hu
    have h1 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => ‖x‖) u :=
      contDiffAt_id.norm ℝ (norm_pos_iff.1 hu)
    exact h1.contDiffWithinAt
  have hN_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun u : Space 3 => ‖u‖⁻¹ • u) {u : Space 3 | 0 < ‖u‖} := by
    intro u hu
    have h1 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => ‖x‖) u :=
      contDiffAt_id.norm ℝ (norm_pos_iff.1 hu)
    exact ((h1.inv (ne_of_gt hu)).smul contDiffAt_id).contDiffWithinAt
  have hrad_cd : ∀ h, ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h p.1 p.2) →
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => radExt h p.1 p.2) := by
    intro h hh
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : ‖p.2‖ < 1 / 4
    · have hopen : IsOpen {q : ℝ × Space 3 | ‖q.2‖ < 1 / 4} :=
        isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
      have hEv : (fun q : ℝ × Space 3 => radExt h q.1 q.2) =ᶠ[nhds p] fun _ => (0 : ℂ) := by
        filter_upwards [hopen.mem_nhds hp] with q hq
        dsimp [radExt]; split_ifs
        · rfl
        · rw [hb1_zero ‖q.2‖ (by rw [abs_of_neg (by linarith)]; linarith)]; simp
      exact contDiffAt_const.congr_of_eventuallyEq hEv
    · push Not at hp
      have hpos : 0 < ‖p.2‖ := by linarith
      have hopen : IsOpen {q : ℝ × Space 3 | 0 < ‖q.2‖} :=
        isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
      have hEv : (fun q : ℝ × Space 3 => radExt h q.1 q.2) =ᶠ[nhds p]
          fun q => ((b1 ‖q.2‖ : ℝ) : ℂ) * h q.1 (‖q.2‖⁻¹ • q.2) := by
        filter_upwards [hopen.mem_nhds hpos] with q hq
        dsimp [radExt]; rw [if_neg hq.ne']
      have h1 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun q : ℝ × Space 3 => ‖q.2‖) p :=
        (hnorm_cd.contDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hpos)).comp p contDiffAt_snd
      have h2 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun q : ℝ × Space 3 => ‖q.2‖⁻¹ • q.2) p :=
        (hN_cd.contDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hpos)).comp p contDiffAt_snd
      exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ (b1.contDiff.contDiffAt.comp _ h1)).mul
        (hh.contDiffAt.comp p (contDiffAt_fst.prodMk h2))).congr_of_eventuallyEq hEv
  have hradSp_cd : ∀ m, ContDiff ℝ (∞ : WithTop ℕ∞) m → ContDiff ℝ (∞ : WithTop ℕ∞) (radExtSp m) := by
    intro m hm
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : ‖u‖ < 1 / 8
    · have hopen : IsOpen {x : Space 3 | ‖x‖ < 1 / 8} := isOpen_lt continuous_norm continuous_const
      have hEv : radExtSp m =ᶠ[nhds u] fun _ => (0 : ℂ) := by
        filter_upwards [hopen.mem_nhds hu] with x hx
        dsimp [radExtSp]; split_ifs
        · rfl
        · rw [hb2_zero ‖x‖ (by rw [abs_of_neg (by linarith)]; linarith)]; simp
      exact contDiffAt_const.congr_of_eventuallyEq hEv
    · push Not at hu
      have hpos : 0 < ‖u‖ := by linarith
      have hopen : IsOpen {x : Space 3 | 0 < ‖x‖} := isOpen_lt continuous_const continuous_norm
      have hEv : radExtSp m =ᶠ[nhds u] fun x => ((b2 ‖x‖ : ℝ) : ℂ) * m (‖x‖⁻¹ • x) := by
        filter_upwards [hopen.mem_nhds hpos] with x hx
        dsimp [radExtSp]; rw [if_neg hx.ne']
      have h1 := hnorm_cd.contDiffAt (hopen.mem_nhds hpos)
      have h2 := hN_cd.contDiffAt (hopen.mem_nhds hpos)
      exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ (b2.contDiff.contDiffAt.comp _ h1)).mul
        (hm.contDiffAt.comp u h2)).congr_of_eventuallyEq hEv
  -- Uniform derivative bound for `N x = ‖x‖⁻¹ • x` on the compact sphere `𝕊²`
  have hN_bd : ∀ J : ℕ, ∃ B_N : ℝ, 1 ≤ B_N ∧
      ∀ k ≤ J, ∀ u ∈ unitSphere 3, ‖iteratedFDeriv ℝ k (fun x : Space 3 => ‖x‖⁻¹ • x) u‖ ≤ B_N := by
    intro J
    have hcomp_k : ∀ k : ℕ, ∃ M_k : ℝ, 0 ≤ M_k ∧
        ∀ u ∈ unitSphere 3, ‖iteratedFDeriv ℝ k (fun x : Space 3 => ‖x‖⁻¹ • x) u‖ ≤ M_k := by
      intro k
      have hopen : IsOpen {x : Space 3 | 0 < ‖x‖} := isOpen_lt continuous_const continuous_norm
      have hcont : ContinuousOn (fun u : Space 3 => ‖iteratedFDeriv ℝ k (fun x : Space 3 => ‖x‖⁻¹ • x) u‖)
          (unitSphere 3) := by
        have h1 : ContinuousOn (fun u : Space 3 => ‖iteratedFDerivWithin ℝ k (fun x : Space 3 => ‖x‖⁻¹ • x)
            {x : Space 3 | 0 < ‖x‖} u‖) (unitSphere 3) :=
          ((hN_cd.continuousOn_iteratedFDerivWithin (by simp) hopen.uniqueDiffOn).norm).mono
            fun u hu => by rw [unitSphere, Metric.mem_sphere, dist_zero_right] at hu; change 0 < ‖u‖; linarith
        refine h1.congr fun u hu => ?_
        have hpos : 0 < ‖u‖ := by rw [unitSphere, Metric.mem_sphere, dist_zero_right] at hu; linarith
        dsimp only
        rw [iteratedFDerivWithin_of_isOpen k hopen hpos]
      obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Space 3) 1).exists_bound_of_continuousOn hcont
      exact ⟨max M 0, le_max_right _ _, fun u hu => le_trans (by simpa using hM u hu) (le_max_left _ _)⟩
    let M_of : ℕ → ℝ := fun k => Classical.choose (hcomp_k k)
    have hM_of : ∀ k, 0 ≤ M_of k ∧ ∀ u ∈ unitSphere 3, ‖iteratedFDeriv ℝ k (fun x : Space 3 => ‖x‖⁻¹ • x) u‖ ≤ M_of k :=
      fun k => Classical.choose_spec (hcomp_k k)
    let B_N : ℝ := (Finset.range (J + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos J)⟩ M_of + 1
    refine ⟨B_N, by
      have h0 : 0 ≤ M_of 0 := (hM_of 0).1
      have hle := Finset.le_sup' M_of (Finset.mem_range.2 (Nat.succ_pos J))
      dsimp [B_N]; linarith, fun k hk u hu => ?_⟩
    have hle := Finset.le_sup' M_of (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    exact (hM_of k).2 u hu |>.trans (by dsimp [B_N]; linarith)
  -- Pointwise Faà di Bruno for `g ∘ N` at any `u ∈ unitSphere 3`
  have hcomp_N : ∀ (J : ℕ) (B_N : ℝ), 1 ≤ B_N →
      (∀ k ≤ J, ∀ u ∈ unitSphere 3, ‖iteratedFDeriv ℝ k (fun x : Space 3 => ‖x‖⁻¹ • x) u‖ ≤ B_N) →
      ∀ (g : Space 3 → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) g →
      ∀ (b : ℕ), b ≤ J → ∀ u ∈ unitSphere 3,
        ‖iteratedFDeriv ℝ b (fun x => g (‖x‖⁻¹ • x)) u‖ ≤
          ((J.factorial : ℝ) * B_N ^ J) * ∑ j ∈ Finset.range (b + 1), ‖iteratedFDeriv ℝ j g u‖ := by
    intro J B_N hBN hBN_bd g hg b hb u hu
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
    have hNu : ‖u‖⁻¹ • u = u := by rw [hu1, inv_one, one_smul]
    let U : Set (Space 3) := {x : Space 3 | 0 < ‖x‖}
    have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
    have huU : u ∈ U := by change 0 < ‖u‖; linarith
    have hfg : iteratedFDeriv ℝ b (fun x => g (‖x‖⁻¹ • x)) u =
        iteratedFDerivWithin ℝ b (g ∘ fun x : Space 3 => ‖x‖⁻¹ • x) U u :=
      (iteratedFDerivWithin_of_isOpen b hU_open huU).symm
    rw [hfg]
    let S_g : ℝ := ∑ j ∈ Finset.range (b + 1), ‖iteratedFDeriv ℝ j g u‖
    have hSg_nn : 0 ≤ S_g := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hcomp := norm_iteratedFDerivWithin_comp_le (g := g) (f := fun x : Space 3 => ‖x‖⁻¹ • x)
      (n := b) (C := S_g) (D := B_N)
      hg.contDiffOn hN_cd (by simp) uniqueDiffOn_univ hU_open.uniqueDiffOn
      (Set.mapsTo_univ _ _) huU
      (fun i hi => by
        rw [iteratedFDerivWithin_univ, hNu]
        exact Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j g u‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
      (fun i hi1 hib => by
        rw [iteratedFDerivWithin_of_isOpen i hU_open huU]
        exact (hBN_bd i (hib.trans hb) u hu).trans (le_self_pow₀ hBN (by omega)))
    refine hcomp.trans ?_
    have hfac : (b.factorial : ℝ) ≤ (J.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hb
    have hpow : B_N ^ b ≤ B_N ^ J := pow_le_pow_right₀ hBN hb
    calc (b.factorial : ℝ) * S_g * B_N ^ b = ((b.factorial : ℝ) * B_N ^ b) * S_g := by ring
      _ ≤ ((J.factorial : ℝ) * B_N ^ J) * S_g :=
          mul_le_mul_of_nonneg_right (mul_le_mul hfac hpow (by positivity) (Nat.cast_nonneg _)) hSg_nn
  refine ⟨radExt, radExtSp, ?_, ?_, hrad_cd, hradSp_cd, ?_, ?_, ?_⟩
  · intro h ρ u hu
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
    dsimp [radExt]; rw [if_neg (by linarith), hu1, hb1_one 1 (by norm_num), inv_one, one_smul]; simp
  · intro m u hu
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
    dsimp [radExtSp]; rw [if_neg (by linarith), hu1, hb2_one 1 (by norm_num), inv_one, one_smul]; simp
  · intro h ρ₀ h0 u; dsimp [radExt]; split_ifs <;> simp [h0]
  · intro h_new m_new h e_new heq ρ u
    dsimp [radExt, radExtSp]
    by_cases hu0 : ‖u‖ = 0
    · simp [hu0]
    · simp only [hu0, ↓reduceIte]
      have hw : ‖u‖⁻¹ • u ∈ unitSphere 3 := by
        rw [unitSphere, Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu0]
      by_cases hb1 : |‖u‖ - 1| ≤ 3 / 4
      · rw [hb2_one ‖u‖ hb1, heq ρ (‖u‖⁻¹ • u) hw]; push_cast; ring
      · push Not at hb1
        rw [hb1_zero ‖u‖ hb1.le]; simp
  · intro J
    obtain ⟨B_N, hBN, hBN_bd⟩ := hN_bd J
    let K_J : ℝ := (J.factorial : ℝ) * B_N ^ J
    have hKJ_ge1 : 1 ≤ K_J := by
      have h1 : (1 : ℝ) ≤ (J.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos J
      have h2 : (1 : ℝ) ≤ B_N ^ J := one_le_pow₀ hBN
      dsimp [K_J]; nlinarith
    let C_rad : ℝ := (K_J * ((J + 1 : ℕ) : ℝ)) ^ 2 + 1
    have hCrad_ge1 : 1 ≤ C_rad := by dsimp [C_rad]; linarith [sq_nonneg (K_J * ((J + 1 : ℕ) : ℝ))]
    have hKJ_le : K_J * ((J + 1 : ℕ) : ℝ) ≤ C_rad := by
      have h1 : 1 ≤ K_J * ((J + 1 : ℕ) : ℝ) := by
        have hJ1 : (1 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos J
        nlinarith
      dsimp [C_rad]; nlinarith
    -- Local equality near `u ∈ unitSphere 3`
    have hloc_h : ∀ h ρ u, u ∈ unitSphere 3 →
        (fun x : Space 3 => radExt h ρ x) =ᶠ[nhds u] fun x => h ρ (‖x‖⁻¹ • x) := by
      intro h ρ u hu
      have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
      have hopen : IsOpen {x : Space 3 | |‖x‖ - 1| < 1 / 2} :=
        isOpen_lt ((continuous_norm.sub continuous_const).abs) continuous_const
      filter_upwards [hopen.mem_nhds (by simp [hu1] : |‖u‖ - 1| < 1 / 2)] with x hx
      have hx_pos : 0 < ‖x‖ := by linarith [(abs_lt.1 hx).1]
      dsimp [radExt]; rw [if_neg hx_pos.ne', hb1_one ‖x‖ hx.le]; simp
    have hloc_m : ∀ m u, u ∈ unitSphere 3 →
        radExtSp m =ᶠ[nhds u] fun x => m (‖x‖⁻¹ • x) := by
      intro m u hu
      have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
      have hopen : IsOpen {x : Space 3 | |‖x‖ - 1| < 1 / 2} :=
        isOpen_lt ((continuous_norm.sub continuous_const).abs) continuous_const
      filter_upwards [hopen.mem_nhds (by simp [hu1] : |‖u‖ - 1| < 1 / 2)] with x hx
      have hx_pos : 0 < ‖x‖ := by linarith [(abs_lt.1 hx).1]
      dsimp [radExtSp]; rw [if_neg hx_pos.ne', hb2_one ‖x‖ (by linarith)]; simp
    -- Pointwise mixed derivative bound for `radExt h`
    have hpt_mixed : ∀ h, ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h p.1 p.2) →
        ∀ a b, b ≤ J → ∀ ρ, ∀ u ∈ unitSphere 3,
          ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (radExt h r) u) ρ‖ ≤
            K_J * ∑ j ∈ Finset.range (b + 1), ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ j (h r) u) ρ‖ := by
      intro h hh a b hb ρ u hu
      rw [iteratedDeriv_iteratedFDeriv_comm a b (radExt h) (hrad_cd h hh) ρ u]
      have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
      have hopen : IsOpen {x : Space 3 | |‖x‖ - 1| < 1 / 2} :=
        isOpen_lt ((continuous_norm.sub continuous_const).abs) continuous_const
      have hEv : (fun x : Space 3 => iteratedDeriv a (fun r => radExt h r x) ρ) =ᶠ[nhds u]
          fun x => (fun y => iteratedDeriv a (fun r => h r y) ρ) (‖x‖⁻¹ • x) := by
        filter_upwards [hopen.mem_nhds (by simp [hu1] : |‖u‖ - 1| < 1 / 2)] with x hx
        have hx_pos : 0 < ‖x‖ := by linarith [(abs_lt.1 hx).1]
        have hfn : (fun r => radExt h r x) = fun r => h r (‖x‖⁻¹ • x) := by
          ext r; dsimp [radExt]; rw [if_neg hx_pos.ne', hb1_one ‖x‖ hx.le]; simp
        rw [hfn]
      rw [(hEv.iteratedFDeriv ℝ b).eq_of_nhds]
      have hg_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : Space 3 => iteratedDeriv a (fun r => h r y) ρ) := by
        have hcd_all : ∀ k : ℕ, ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => iteratedDeriv k (fun r => h r p.2) p.1) := by
          intro k; induction k with
          | zero => simpa [iteratedDeriv_zero] using hh
          | succ n ih =>
            have hrew : (fun p : ℝ × Space 3 => iteratedDeriv (n + 1) (fun r => h r p.2) p.1) =
                fun p => fderiv ℝ (fun q : ℝ × Space 3 => iteratedDeriv n (fun r => h r q.2) q.1) p ((1 : ℝ), (0 : Space 3)) := by
              ext p; rw [iteratedDeriv_succ]
              exact ((ih.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_prod_left p.1 p.2)).deriv
            rw [hrew]
            exact (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : Space 3))).contDiff.comp
              (ih.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp))
        exact (hcd_all a).comp (contDiff_const.prodMk contDiff_id)
      refine (hcomp_N J B_N hBN hBN_bd _ hg_cd b hb u hu).trans (le_of_eq ?_)
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← iteratedDeriv_iteratedFDeriv_comm a j h hh ρ u]
    refine ⟨C_rad, hCrad_ge1, ?_, ?_, ?_⟩
    · intro A C h hA hC hh
      refine ⟨fun a b hab ρ u hu => ?_, hrad_cd h hh.2⟩
      refine (hpt_mixed h hh.2 a b (by omega) ρ u hu).trans ?_
      have hsum : ∑ j ∈ Finset.range (b + 1), ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ j (h r) u) ρ‖ ≤
          ((J + 1 : ℕ) : ℝ) * (C * A ^ b) := by
        have h1 : ∑ j ∈ Finset.range (b + 1), ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ j (h r) u) ρ‖ ≤
            ∑ _j ∈ Finset.range (b + 1), (C * A ^ b) := Finset.sum_le_sum fun j hj => by
          have hjb : j ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          exact (hh.1 a j (by omega) ρ u hu).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA hjb) hC)
        refine h1.trans ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : b + 1 ≤ J + 1)) (by positivity)
      calc K_J * ∑ j ∈ Finset.range (b + 1), ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ j (h r) u) ρ‖
          ≤ K_J * (((J + 1 : ℕ) : ℝ) * (C * A ^ b)) := mul_le_mul_of_nonneg_left hsum (by linarith)
        _ = (K_J * ((J + 1 : ℕ) : ℝ)) * (C * A ^ b) := by ring
        _ ≤ C_rad * (C * A ^ b) := mul_le_mul_of_nonneg_right hKJ_le (by positivity)
        _ = (C_rad * C) * A ^ b := by ring
    · intro A C_m m hA hCm hm hbd l hl u hu
      rw [((hloc_m m u hu).iteratedFDeriv ℝ l).eq_of_nhds]
      refine (hcomp_N J B_N hBN hBN_bd m hm l hl u hu).trans ?_
      have hsum : ∑ j ∈ Finset.range (l + 1), ‖iteratedFDeriv ℝ j m u‖ ≤ ((J + 1 : ℕ) : ℝ) * (C_m * A ^ l) := by
        have h1 : ∑ j ∈ Finset.range (l + 1), ‖iteratedFDeriv ℝ j m u‖ ≤
            ∑ _j ∈ Finset.range (l + 1), (C_m * A ^ l) := Finset.sum_le_sum fun j hj => by
          have hjl : j ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          exact (hbd j (hjl.trans hl) u hu).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA hjl) hCm)
        refine h1.trans ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : l + 1 ≤ J + 1)) (by positivity)
      calc K_J * ∑ j ∈ Finset.range (l + 1), ‖iteratedFDeriv ℝ j m u‖
          ≤ K_J * (((J + 1 : ℕ) : ℝ) * (C_m * A ^ l)) := mul_le_mul_of_nonneg_left hsum (by linarith)
        _ = (K_J * ((J + 1 : ℕ) : ℝ)) * (C_m * A ^ l) := by ring
        _ ≤ C_rad * (C_m * A ^ l) := mul_le_mul_of_nonneg_right hKJ_le (by positivity)
        _ = (C_rad * C_m) * A ^ l := by ring
    · intro A h hA hh ⟨c₁, c₂, hc₁, hc₁c₂, hsupp⟩
      have hA_pos : 0 < A := by linarith
      unfold S_norm_sq
      have hrad_supp : ∀ ρ ∉ Icc (c₁ / 4) (2 * c₂ + 2), ∀ u, radExt h ρ u = 0 := fun ρ hρ u => by
        have h0 : ∀ w, h ρ w = 0 := hsupp ρ (fun h1 => hρ ⟨by linarith [h1.1], by linarith [h1.2]⟩)
        dsimp [radExt]; split_ifs <;> simp [h0]
      have hh_supp4 : ∀ ρ ∉ Icc (c₁ / 4) (2 * c₂ + 2), ∀ u, h ρ u = 0 := fun ρ hρ u =>
        hsupp ρ (fun h1 => hρ ⟨by linarith [h1.1], by linarith [h1.2]⟩) u
      let F_rad : ℕ → ℕ → ℝ → Metric.sphere (0 : Space 3) 1 → ℝ := fun a b ρ ω_sph =>
        ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (radExt h r) (ω_sph : Space 3)) ρ‖ ^ 2
      let F_h : ℕ → ℕ → ℝ → Metric.sphere (0 : Space 3) 1 → ℝ := fun a b ρ ω_sph =>
        ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (ω_sph : Space 3)) ρ‖ ^ 2
      have hterm_ab : ∀ a ∈ Finset.range (J + 1), ∀ b ∈ Finset.range (J + 1 - a),
          A ^ (-(2 * b : ℤ)) * (∫ ρ : ℝ, ∫ ω_sph : Metric.sphere (0 : Space 3) 1, F_rad a b ρ ω_sph
                ∂(volume : Measure (Space 3)).toSphere) ≤
            (K_J ^ 2 * ((J + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.range (J + 1 - a),
              A ^ (-(2 * j : ℤ)) * (∫ ρ : ℝ, ∫ ω_sph : Metric.sphere (0 : Space 3) 1, F_h a j ρ ω_sph
                    ∂(volume : Measure (Space 3)).toSphere) := by
        intro a ha b hb
        have hab : a + b ≤ J := by have := Finset.mem_range.1 ha; have := Finset.mem_range.1 hb; omega
        have hpt : ∀ (ρ : ℝ) (ω_sph : Metric.sphere (0 : Space 3) 1),
            A ^ (-(2 * b : ℤ)) * F_rad a b ρ ω_sph ≤
            (K_J ^ 2 * ((J + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.range (b + 1),
              A ^ (-(2 * j : ℤ)) * F_h a j ρ ω_sph := by
          intro ρ ω_sph
          dsimp only [F_rad, F_h]
          have h1 := hpt_mixed h hh a b (by omega) ρ (ω_sph : Space 3) ω_sph.2
          have hsq1 : ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (radExt h r) (ω_sph : Space 3)) ρ‖ ^ 2 ≤
              K_J ^ 2 * (∑ j ∈ Finset.range (b + 1),
                ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ j (h r) (ω_sph : Space 3)) ρ‖) ^ 2 := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) h1 2
          have hcs := sq_sum_le_card_mul_sum_sq (Finset.range (b + 1))
            (fun j => ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ j (h r) (ω_sph : Space 3)) ρ‖)
          rw [Finset.card_range] at hcs
          have hbJ : ((b + 1 : ℕ) : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ J + 1)
          have hsum_A : A ^ (-(2 * b : ℤ)) * ∑ j ∈ Finset.range (b + 1),
              ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ j (h r) (ω_sph : Space 3)) ρ‖ ^ 2 ≤
              ∑ j ∈ Finset.range (b + 1),
                A ^ (-(2 * j : ℤ)) *
                  ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ j (h r) (ω_sph : Space 3)) ρ‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun j hj => ?_
            have hjb : j ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact zpow_le_zpow_right₀ hA (by omega)
          calc A ^ (-(2 * b : ℤ)) *
                ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (radExt h r) (ω_sph : Space 3)) ρ‖ ^ 2
              ≤ A ^ (-(2 * b : ℤ)) * (K_J ^ 2 * (((b + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (b + 1),
                  ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ j (h r) (ω_sph : Space 3)) ρ‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left (hsq1.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)))
                  (zpow_nonneg hA_pos.le _)
            _ = (K_J ^ 2 * ((b + 1 : ℕ) : ℝ)) * (A ^ (-(2 * b : ℤ)) * ∑ j ∈ Finset.range (b + 1),
                  ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ j (h r) (ω_sph : Space 3)) ρ‖ ^ 2) := by ring
            _ ≤ (K_J ^ 2 * ((J + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.range (b + 1),
                  A ^ (-(2 * j : ℤ)) *
                    ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ j (h r) (ω_sph : Space 3)) ρ‖ ^ 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hbJ (sq_nonneg _)) hsum_A (by positivity) (by positivity)
        have hint_L : (∀ ρ : ℝ, Integrable (F_rad a b ρ) (volume : Measure (Space 3)).toSphere) ∧
            Integrable (fun ρ : ℝ => ∫ ω_sph, F_rad a b ρ ω_sph ∂(volume : Measure (Space 3)).toSphere) volume :=
          integrable_mixed_deriv_sq_on_sphere c₁ c₂ hc₁ hc₁c₂ (radExt h) (hrad_cd h hh) hrad_supp a b
        have hint_R : ∀ j : ℕ, (∀ ρ : ℝ, Integrable (F_h a j ρ) (volume : Measure (Space 3)).toSphere) ∧
            Integrable (fun ρ : ℝ => ∫ ω_sph, F_h a j ρ ω_sph ∂(volume : Measure (Space 3)).toSphere) volume :=
          fun j => integrable_mixed_deriv_sq_on_sphere c₁ c₂ hc₁ hc₁c₂ h hh hh_supp4 a j
        have hslice : ∀ ρ : ℝ,
            A ^ (-(2 * b : ℤ)) * (∫ ω_sph, F_rad a b ρ ω_sph ∂(volume : Measure (Space 3)).toSphere) ≤
            (K_J ^ 2 * ((J + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.range (b + 1),
              A ^ (-(2 * j : ℤ)) * (∫ ω_sph, F_h a j ρ ω_sph ∂(volume : Measure (Space 3)).toSphere) := by
          intro ρ
          rw [← integral_const_mul]
          have hR_eq : (K_J ^ 2 * ((J + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.range (b + 1),
              A ^ (-(2 * j : ℤ)) * (∫ ω_sph, F_h a j ρ ω_sph ∂(volume : Measure (Space 3)).toSphere) =
              ∫ ω_sph, (K_J ^ 2 * ((J + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.range (b + 1),
                A ^ (-(2 * j : ℤ)) * F_h a j ρ ω_sph ∂(volume : Measure (Space 3)).toSphere := by
            rw [integral_const_mul, integral_finset_sum _ fun j _ => ((hint_R j).1 ρ).const_mul _]
            congr 1; exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
          rw [hR_eq]
          exact integral_mono ((hint_L.1 ρ).const_mul _)
            ((integrable_finset_sum _ fun j _ => ((hint_R j).1 ρ).const_mul _).const_mul _) (hpt ρ)
        rw [← integral_const_mul]
        have hR2_eq : (K_J ^ 2 * ((J + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.range (b + 1),
            A ^ (-(2 * j : ℤ)) * (∫ ρ : ℝ, ∫ ω_sph, F_h a j ρ ω_sph ∂(volume : Measure (Space 3)).toSphere) =
            ∫ ρ : ℝ, (K_J ^ 2 * ((J + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.range (b + 1),
              A ^ (-(2 * j : ℤ)) * (∫ ω_sph, F_h a j ρ ω_sph ∂(volume : Measure (Space 3)).toSphere) := by
          rw [integral_const_mul, integral_finset_sum _ fun j _ => ((hint_R j).2).const_mul _]
          congr 1; exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
        refine (integral_mono (hint_L.2.const_mul _)
          ((integrable_finset_sum _ fun j _ => ((hint_R j).2).const_mul _).const_mul _) hslice).trans ?_
        rw [← hR2_eq]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : b + 1 ≤ J + 1 - a))
          fun j _ _ => mul_nonneg (zpow_nonneg hA_pos.le _)
            (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      refine (Finset.sum_le_sum fun b hb => hterm_ab a ha b hb).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_
        (Finset.sum_nonneg fun j _ => mul_nonneg (zpow_nonneg hA_pos.le _)
          (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _))
      have h1 : ((J + 1 - a : ℕ) : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le (J + 1) a
      calc ((J + 1 - a : ℕ) : ℝ) * (K_J ^ 2 * ((J + 1 : ℕ) : ℝ))
          ≤ ((J + 1 : ℕ) : ℝ) * (K_J ^ 2 * ((J + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (K_J * ((J + 1 : ℕ) : ℝ)) ^ 2 := by ring
        _ ≤ C_rad := by dsimp [C_rad]; linarith


lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
  rw [Real.exp_neg] at h1
  have h2 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹ := by linarith
  rw [← inv_inv (Real.exp (1 / 2))]
  exact (inv_anti₀ (by norm_num) h2).trans (by norm_num)

lemma sq_div_two_le_exp {z : ℝ} (hz : 0 ≤ z) : z ^ 2 / 2 ≤ Real.exp z := by
  have h2 := Real.sum_le_exp_of_nonneg hz 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h2
  simp only [Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at h2
  norm_num at h2
  linarith

end

end ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Assemble
