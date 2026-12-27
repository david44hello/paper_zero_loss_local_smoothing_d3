-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Proofs.Wave2Interfaces
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63L1
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63IP
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Op
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Main
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Step
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63AssembleA
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63AssembleB

@[expose] public section

open Finset MeasureTheory Set Classical
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform

namespace ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Assemble

noncomputable section

open Assembly3DProp63L1 Assembly3DProp63IP Assembly3DProp63Op Assembly3DProp63Main Assembly3DProp63Step

lemma cubeIdxA_dyadic_nested {a b : ℕ} (hab : a ≤ b) (v P : Param 3) :
    cubeIdxA ((2 : ℝ) ^ b) v P =
      (fun i => (cubeIdxA ((2 : ℝ) ^ a) v P).1 i / (2 ^ (b - a) : ℤ),
        (cubeIdxA ((2 : ℝ) ^ a) v P).2 / (2 ^ (b - a) : ℤ)) := by
  have hfl : ∀ (x : ℝ), Int.floor (x / (2 : ℝ) ^ b) = Int.floor (x / (2 : ℝ) ^ a) / (2 ^ (b - a) : ℤ) := by
    intro x
    set q : ℤ := (2 ^ (b - a) : ℤ)
    have hq_pos : (0 : ℤ) < q := by dsimp [q]; positivity
    have hq_r : (q : ℝ) = (2 : ℝ) ^ (b - a) := by dsimp [q]; push_cast; rfl
    have hpow : (2 : ℝ) ^ b = (2 : ℝ) ^ a * (q : ℝ) := by
      rw [hq_r, ← pow_add, Nat.add_sub_cancel' hab]
    have hq_r_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
    rw [Int.floor_eq_iff, hpow, ← div_div]
    set n : ℤ := Int.floor (x / (2 : ℝ) ^ a)
    have hn_lo : (n : ℝ) ≤ x / (2 : ℝ) ^ a := Int.floor_le _
    have hn_hi : x / (2 : ℝ) ^ a < (n : ℝ) + 1 := Int.lt_floor_add_one _
    have hdm : q * (n / q) + n % q = n := Int.mul_ediv_add_emod n q
    have hr0 : 0 ≤ n % q := Int.emod_nonneg n hq_pos.ne'
    have hr1 : n % q < q := Int.emod_lt_of_pos n hq_pos
    have hed : q * (n / q) ≤ n := by linarith
    have hed2 : n < q * (n / q + 1) := by linarith
    constructor
    · rw [le_div_iff₀ hq_r_pos]
      have h1 : ((n / q : ℤ) : ℝ) * (q : ℝ) ≤ (n : ℝ) := by
        rw [mul_comm]; exact_mod_cast hed
      linarith
    · rw [div_lt_iff₀ hq_r_pos]
      have h1 : (n : ℝ) + 1 ≤ (((n / q : ℤ) + 1 : ℤ) : ℝ) * (q : ℝ) := by
        have hz : n + 1 ≤ (n / q + 1) * q := by nlinarith
        exact_mod_cast hz
      push_cast at h1 ⊢
      linarith
  ext i
  · exact hfl (P.1 i - v.1 i)
  · exact hfl (P.2 - v.2)

/-- Summing a function over child cubes inside each parent cube equals summing over all
active child cubes when `a ≤ b`. -/
lemma sum_active_child_cubes_eq {a b : ℕ} (hab : a ≤ b) (v : Param 3)
    (P_grp : Finset (Param 3)) (F : Finset (Param 3) → ℝ) :
    ∑ idx ∈ activeIdxA ((2 : ℝ) ^ b) v P_grp,
      ∑ c ∈ (P_grp.filter (fun P => P ∈ paramCube ((2 : ℝ) ^ b) v idx)).image (cubeIdxA ((2 : ℝ) ^ a) v),
        F ((P_grp.filter (fun P => P ∈ paramCube ((2 : ℝ) ^ b) v idx)).filter (fun P => cubeIdxA ((2 : ℝ) ^ a) v P = c)) =
    ∑ c ∈ activeIdxA ((2 : ℝ) ^ a) v P_grp,
      F (P_grp.filter (fun P => P ∈ paramCube ((2 : ℝ) ^ a) v c)) := by
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  let parOf : ((Fin 3 → ℤ) × ℤ) → ((Fin 3 → ℤ) × ℤ) := fun c =>
    (fun i => c.1 i / (2 ^ (b - a) : ℤ), c.2 / (2 ^ (b - a) : ℤ))
  have hpar_eq : ∀ P : Param 3, cubeIdxA ((2 : ℝ) ^ b) v P = parOf (cubeIdxA ((2 : ℝ) ^ a) v P) :=
    fun P => cubeIdxA_dyadic_nested hab v P
  -- Rewrite inner filter to `P_grp.filter (· ∈ paramCube (2^a) v c)`
  have hfilt_eq : ∀ idx ∈ activeIdxA ((2 : ℝ) ^ b) v P_grp,
      ∀ c ∈ (P_grp.filter (fun P => P ∈ paramCube ((2 : ℝ) ^ b) v idx)).image (cubeIdxA ((2 : ℝ) ^ a) v),
        (P_grp.filter (fun P => P ∈ paramCube ((2 : ℝ) ^ b) v idx)).filter (fun P => cubeIdxA ((2 : ℝ) ^ a) v P = c) =
        P_grp.filter (fun P => P ∈ paramCube ((2 : ℝ) ^ a) v c) := by
    intro idx _ c hc
    obtain ⟨P₀, hP₀, rfl⟩ := Finset.mem_image.1 hc
    have hidx_eq : parOf (cubeIdxA ((2 : ℝ) ^ a) v P₀) = idx := by
      rw [← hpar_eq P₀]
      exact (mem_paramCube_iff_cubeIdxA h2b_pos v P₀ idx).1 (Finset.mem_filter.1 hP₀).2
    ext P
    simp only [Finset.mem_filter, mem_paramCube_iff_cubeIdxA h2a_pos, mem_paramCube_iff_cubeIdxA h2b_pos]
    constructor
    · rintro ⟨⟨hP, _⟩, hcP⟩; exact ⟨hP, hcP⟩
    · rintro ⟨hP, hcP⟩; exact ⟨⟨hP, by rw [hpar_eq P, hcP, hidx_eq]⟩, hcP⟩
  have hLHS : ∑ idx ∈ activeIdxA ((2 : ℝ) ^ b) v P_grp,
      ∑ c ∈ (P_grp.filter (fun P => P ∈ paramCube ((2 : ℝ) ^ b) v idx)).image (cubeIdxA ((2 : ℝ) ^ a) v),
        F ((P_grp.filter (fun P => P ∈ paramCube ((2 : ℝ) ^ b) v idx)).filter (fun P => cubeIdxA ((2 : ℝ) ^ a) v P = c)) =
      ∑ idx ∈ activeIdxA ((2 : ℝ) ^ b) v P_grp,
        ∑ c ∈ (P_grp.filter (fun P => P ∈ paramCube ((2 : ℝ) ^ b) v idx)).image (cubeIdxA ((2 : ℝ) ^ a) v),
          F (P_grp.filter (fun P => P ∈ paramCube ((2 : ℝ) ^ a) v c)) :=
    Finset.sum_congr rfl fun idx hidx => Finset.sum_congr rfl fun c hc => by rw [hfilt_eq idx hidx c hc]
  rw [hLHS]
  have hdisj : Set.PairwiseDisjoint (↑(activeIdxA ((2 : ℝ) ^ b) v P_grp))
      (fun idx => (P_grp.filter (fun P => P ∈ paramCube ((2 : ℝ) ^ b) v idx)).image (cubeIdxA ((2 : ℝ) ^ a) v)) := by
    intro idx₁ _ idx₂ _ hne
    refine Finset.disjoint_left.2 fun c h1 h2 => hne ?_
    obtain ⟨P₁, hP₁, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨P₂, hP₂, hEq⟩ := Finset.mem_image.1 h2
    have hi1 : cubeIdxA ((2 : ℝ) ^ b) v P₁ = idx₁ := (mem_paramCube_iff_cubeIdxA h2b_pos v P₁ idx₁).1 (Finset.mem_filter.1 hP₁).2
    have hi2 : cubeIdxA ((2 : ℝ) ^ b) v P₂ = idx₂ := (mem_paramCube_iff_cubeIdxA h2b_pos v P₂ idx₂).1 (Finset.mem_filter.1 hP₂).2
    rw [← hi1, ← hi2, hpar_eq P₁, hpar_eq P₂, hEq]
  have hunion : (activeIdxA ((2 : ℝ) ^ b) v P_grp).biUnion
      (fun idx => (P_grp.filter (fun P => P ∈ paramCube ((2 : ℝ) ^ b) v idx)).image (cubeIdxA ((2 : ℝ) ^ a) v)) =
      activeIdxA ((2 : ℝ) ^ a) v P_grp := by
    ext c
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, activeIdxA]
    constructor
    · rintro ⟨_, _, P, ⟨hP, _⟩, rfl⟩; exact ⟨P, hP, rfl⟩
    · rintro ⟨P, hP, rfl⟩
      exact ⟨cubeIdxA ((2 : ℝ) ^ b) v P, ⟨P, hP, rfl⟩, P,
        ⟨hP, (mem_paramCube_iff_cubeIdxA h2b_pos v P _).2 rfl⟩, rfl⟩
  rw [← Finset.sum_biUnion hdisj, hunion]

private lemma hasAmpBoundJ_const_smul_real {J : ℕ} {A M c : ℝ} {h : ℝ → Space 3 → ℂ}
    (hc : 0 < c) (hh : Assembly3DProp63L1.HasAmpBoundJ J A M h) :
    Assembly3DProp63L1.HasAmpBoundJ J A (c * M) (fun ρ u => ((c : ℝ) : ℂ) * h ρ u) := by
  refine ⟨fun a b hab ρ u hu => ?_, contDiff_const.mul hh.2⟩
  have hfn_r : (fun r => iteratedFDeriv ℝ b (fun x => ((c : ℝ) : ℂ) * h r x) u) =
      c • fun r => iteratedFDeriv ℝ b (h r) u := by
    funext r
    have hcd : ContDiffAt ℝ b (h r) u :=
      (hh.2.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (by simp)
    have hsm : (fun x => ((c : ℝ) : ℂ) * h r x) = c • h r := by
      ext x; simp [Complex.real_smul]
    rw [hsm, iteratedFDeriv_const_smul_apply hcd]
    rfl
  rw [hfn_r, iteratedDeriv_const_smul_field, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  calc c * ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) u) ρ‖
      ≤ c * (M * A ^ b) := mul_le_mul_of_nonneg_left (hh.1 a b hab ρ u hu) hc.le
    _ = (c * M) * A ^ b := by ring

set_option maxHeartbeats 1800000 in
private lemma step23_bounds_and_recurrence
    (ch : List ℕ)
    (m s e_top : ℕ)
    (v : Param 3)
    (P_grp P_later : Finset (Param 3))
    (h_prev : ℕ → Param 3 → ℝ → Space 3 → ℂ)
    (h_cube : ((Fin 3 → ℤ) × ℤ) → Param 3 → ℝ → Space 3 → ℂ)
    (e_bot : ℕ)
    (M_SJ : ℕ)
    (N_min : ℕ)
    (h_amp : Param 3 → ℝ → Space 3 → ℂ)
    (radExt : (ℝ → Space 3 → ℂ) → ℝ → Space 3 → ℂ)
    (rShift : ℕ → ℝ)
    (m_prev : ℕ → Param 3 → Space 3 → ℂ)
    (e_prev : ℕ → Param 3 → ℝ → Space 3 → ℂ)
    (m_cube : ((Fin 3 → ℤ) × ℤ) → Param 3 → Space 3 → ℂ)
    (e_cube : ((Fin 3 → ℤ) × ℤ) → Param 3 → ℝ → Space 3 → ℂ)
    (c₀ C₀ C_SJ C_rad2J C_m C_err C_init B_all : ℝ) :
    let eOf : ℕ → ℕ := fun s => if hs : s < ch.length then ch[s] else e_top
    let HOf : ℕ → ℝ := fun s => (2 : ℝ) ^ (eOf s)
    let AOf : ℕ → ℝ := fun s =>
      if s < m then (HOf s) ^ ((1 : ℝ) / 2)
      else (HOf m) ^ ((1 - (1 : ℝ) / 10 ^ 16) / 2)
    let KOf : ℕ → ℝ := fun s => (HOf s) ^ ((1 : ℝ) / 10 ^ 7)
    let epsOf : ℕ → ℝ := fun s => (HOf s) ^ (-(1 : ℝ) / 10 ^ 8)
    let H := HOf (s + 1)
    let A := AOf (s + 1)
    let K := KOf (s + 1)
    let lam_exp : ℝ := (82 + 4 : ℝ) / (2 * 1000000000 : ℝ)
    let P_later_s : Finset (Param 3) := if s + 1 = m then P_later else ∅
    let h_new : ℕ → Param 3 → ℝ → Space 3 → ℂ := fun j =>
      if j = s + 1 then fun P => h_cube (cubeIdxA H v P) P else h_prev j
    let m_new : ℕ → Param 3 → Space 3 → ℂ := fun j =>
      if j = s + 1 then fun P => m_cube (cubeIdxA H v P) P else m_prev j
    let e_new : ℕ → Param 3 → ℝ → Space 3 → ℂ := fun j =>
      if j = s + 1 then fun P => e_cube (cubeIdxA H v P) P else e_prev j
    ∀
    (hs1 : s + 1 ≤ m)
    (hs_lt_m : s < m)
    (hH_pos1 : 0 < H)
    (hH_ge1 : 1 ≤ H)
    (hA_pos1 : 0 < A)
    (hA_lo : H ^ ((1 - (1 : ℝ) / 10 ^ 16) / 2) ≤ A)
    (hA_hi : A ≤ H ^ ((1 : ℝ) / 2))
    (hK_pos1 : 0 < K)
    (hA_ge1 : ∀ j ≤ m, 1 ≤ AOf j)
    (hA_double : ∀ j, j < m → 2 * AOf j ≤ AOf (j + 1))
    (hNmin_MSJ : 10 ^ 20 * M_SJ ≤ N_min)
    (hBSJ_le : C_SJ * (2 : ℝ) ^ (8 * J_step) ≤ (2 : ℝ) ^ M_SJ)
    (hBall_absorb : (∀ e : ℕ, N_min ≤ e → B_all ≤ ((2 : ℝ) ^ e) ^ ((1 : ℝ) / 10 ^ 20)))
    (hB_err : C_err * (2 : ℝ) ^ 168 * 4 * (Real.sqrt (C_rad2J * C_init) + 1) ≤ B_all)
    (hebot : N_min ≤ e_bot)
    (heOf_growth : ∀ j ≤ m, e_bot + j * (e_bot / 2000000000) ≤ eOf j)
    (hH_ge_N : N_min ≤ eOf (s + 1))
    (hCrad2J : 1 ≤ C_rad2J)
    (hCinit : 1 ≤ C_init)
    (hCSJ : 1 ≤ C_SJ)
    (hCm : 1 ≤ C_m)
    (hCerr : 0 < C_err)
    (h0_eq : (∀ P ∈ P_grp, h_prev 0 P = radExt (h_amp P)))
    (hprops_prev : (∀ j ≤ s, ∀ P ∈ P_grp,
          ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h_prev j P p.1 p.2) ∧
          (∀ ρ ∉ Icc (c₀ - rShift j) (C₀ + rShift j), ∀ u, h_prev j P ρ u = 0) ∧
          (∀ ρ u, radExt (h_prev j P) ρ u = h_prev j P ρ u) ∧
          (∀ ρ, ∀ u ∈ unitSphere 3, ‖h_prev j P ρ u‖ ≤ 1 + 5 * ∑ t ∈ Finset.Icc 1 j, epsOf t)))
    (hS_prev : (∀ j ≤ s, j < m → ∀ P ∈ P_grp,
          S_norm_sq (2 * J_step) (AOf j) (h_prev j P) ≤
            (C_SJ * (2 : ℝ) ^ (8 * J_step)) ^ j * (C_rad2J * C_init)))
    (hrec_prev : (∀ j, 1 ≤ j → j ≤ s → ∀ P ∈ P_grp,
          ContDiff ℝ (∞ : WithTop ℕ∞) (m_prev j P) ∧
          (∀ u ∈ unitSphere 3, ‖m_prev j P u‖ ≤ 1) ∧
          (∀ l ≤ 82, ∀ u ∈ unitSphere 3, ‖iteratedFDeriv ℝ l (m_prev j P) u‖ ≤ C_m * (AOf j) ^ l) ∧
          (∀ ρ u, h_prev j P ρ u = m_prev j P u * h_prev (j - 1) P ρ u + e_prev j P ρ u) ∧
          Assembly3DProp63L1.HasAmpBoundJ 82 (AOf j) (epsOf j) (e_prev j P)))
    (hcube_spec : ∀ idx (hidx : idx ∈ activeIdxA H v P_grp),
          let S_par := P_grp.filter (fun P => P ∈ paramCube H v idx)
          (∀ P ∈ S_par,
            ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h_cube idx P p.1 p.2) ∧
            ContDiff ℝ (∞ : WithTop ℕ∞) (m_cube idx P) ∧
            ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => e_cube idx P p.1 p.2) ∧
            (∀ ρ ∉ Icc (c₀ - rShift (s + 1)) (C₀ + rShift (s + 1)), ∀ u, h_cube idx P ρ u = 0) ∧
            (∀ ρ u, radExt (h_cube idx P) ρ u = h_cube idx P ρ u)) ∧
          (∀ P ∈ S_par,
            (∀ ρ u, h_cube idx P ρ u = m_cube idx P u * h_prev s P ρ u + e_cube idx P ρ u) ∧
            (∀ u ∈ unitSphere 3, ‖m_cube idx P u‖ ≤ 1) ∧
            (∀ l ≤ 82, ∀ u ∈ unitSphere 3, ‖iteratedFDeriv ℝ l (m_cube idx P) u‖ ≤ C_m * A ^ l)) ∧
          (∀ P ∈ S_par,
            S_norm_sq (2 * J_step) A (h_cube idx P) ≤
              C_SJ * (1 + H / A ^ 2) ^ (8 * J_step) * S_norm_sq (2 * J_step) A (h_prev s P)) ∧
          (∀ P ∈ S_par,
            let err_P : ℝ := C_err * (1 + H / A ^ 2) ^ 82 * K⁻¹ * (4 : ℝ) ^ (1 - lam_exp) *
              (A * (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (S_norm_sq (2 * J_step) A (h_prev s P))) ^ lam_exp
            Assembly3DProp63L1.HasAmpBoundJ 82 A err_P (e_cube idx P))),
      (∀ P ∈ P_grp,
          S_norm_sq (2 * J_step) A (h_prev s P) ≤ (C_rad2J * C_init) * H ^ ((1 : ℝ) / 10 ^ 10)) ∧
      (1 + H / A ^ 2 ≤ 2 * H ^ ((1 : ℝ) / 10 ^ 16)) ∧
      (∀ P ∈ P_grp,
          C_err * (1 + H / A ^ 2) ^ 82 * K⁻¹ * (4 : ℝ) ^ (1 - lam_exp) *
            (A * (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (S_norm_sq (2 * J_step) A (h_prev s P))) ^ lam_exp ≤
          epsOf (s + 1)) ∧
      (∀ P ∈ P_grp, h_new 0 P = radExt (h_amp P)) ∧
      (∀ j ≤ (s + 1), ∀ P ∈ P_grp,
          ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h_new j P p.1 p.2) ∧
          (∀ ρ ∉ Icc (c₀ - rShift j) (C₀ + rShift j), ∀ u, h_new j P ρ u = 0) ∧
          (∀ ρ u, radExt (h_new j P) ρ u = h_new j P ρ u) ∧
          (∀ ρ, ∀ u ∈ unitSphere 3, ‖h_new j P ρ u‖ ≤ 1 + 5 * ∑ t ∈ Finset.Icc 1 j, epsOf t)) ∧
      (∀ j ≤ (s + 1), j < m → ∀ P ∈ P_grp,
          S_norm_sq (2 * J_step) (AOf j) (h_new j P) ≤
            (C_SJ * (2 : ℝ) ^ (8 * J_step)) ^ j * (C_rad2J * C_init)) ∧
      (∀ j, 1 ≤ j → j ≤ (s + 1) → ∀ P ∈ P_grp,
          ContDiff ℝ (∞ : WithTop ℕ∞) (m_new j P) ∧
          (∀ u ∈ unitSphere 3, ‖m_new j P u‖ ≤ 1) ∧
          (∀ l ≤ 82, ∀ u ∈ unitSphere 3, ‖iteratedFDeriv ℝ l (m_new j P) u‖ ≤ C_m * (AOf j) ^ l) ∧
          (∀ ρ u, h_new j P ρ u = m_new j P u * h_new (j - 1) P ρ u + e_new j P ρ u) ∧
          Assembly3DProp63L1.HasAmpBoundJ 82 (AOf j) (epsOf j) (e_new j P)) := by
  intro eOf HOf AOf KOf epsOf H A K lam_exp P_later_s h_new m_new e_new
  intro hs1 hs_lt_m hH_pos1 hH_ge1 hA_pos1 hA_lo hA_hi hK_pos1 hA_ge1 hA_double hNmin_MSJ hBSJ_le
    hBall_absorb hB_err hebot heOf_growth hH_ge_N hCrad2J hCinit hCSJ hCm hCerr h0_eq hprops_prev hS_prev
    hrec_prev hcube_spec
  -- Key quantitative bounds at step `s + 1`!
  have hS_prev_A : ∀ P ∈ P_grp,
      S_norm_sq (2 * J_step) A (h_prev s P) ≤ (C_rad2J * C_init) * H ^ ((1 : ℝ) / 10 ^ 10) := by
    intro P hP
    have hA_mono : AOf s ≤ A := by linarith [hA_double s hs_lt_m, hA_ge1 s (by omega)]
    have h1 := S_norm_sq_mono_A (2 * J_step) (by linarith [hA_ge1 s (by omega)]) hA_mono (h_prev s P)
    have h2 := hS_prev s le_rfl hs_lt_m P hP
    have hBSJ_pow : (C_SJ * (2 : ℝ) ^ (8 * J_step)) ^ s ≤ H ^ ((1 : ℝ) / 10 ^ 10) := by
      have hpow1 : (C_SJ * (2 : ℝ) ^ (8 * J_step)) ^ s ≤ ((2 : ℝ) ^ M_SJ) ^ s :=
        pow_le_pow_left₀ (by positivity) hBSJ_le s
      rw [← pow_mul] at hpow1
      refine hpow1.trans ?_
      dsimp [H, HOf]
      rw [← Real.rpow_natCast 2 (M_SJ * s), ← Real.rpow_natCast 2 (eOf (s + 1)), ← Real.rpow_mul (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hgr := heOf_growth (s + 1) hs1
      have hMe : 10 ^ 20 * M_SJ ≤ e_bot := le_trans hNmin_MSJ hebot
      have hdiv_ge : 5 * 10 ^ 10 * M_SJ ≤ e_bot / 2000000000 := by
        rw [Nat.le_div_iff_mul_le (by norm_num)]; omega
      have hmul_le : M_SJ * s * 10 ^ 10 ≤ eOf (s + 1) := by
        have h1 : M_SJ * s * 10 ^ 10 ≤ (s + 1) * (5 * 10 ^ 10 * M_SJ) := by
          calc M_SJ * s * 10 ^ 10 = s * (10 ^ 10 * M_SJ) := by ring
            _ ≤ (s + 1) * (5 * 10 ^ 10 * M_SJ) := Nat.mul_le_mul (Nat.le_succ s) (by omega)
        have h2 : (s + 1) * (5 * 10 ^ 10 * M_SJ) ≤ (s + 1) * (e_bot / 2000000000) := Nat.mul_le_mul_left _ hdiv_ge
        exact le_trans (le_trans h1 h2) (le_trans (Nat.le_add_left _ _) hgr)
      have hcast : ((M_SJ * s : ℕ) : ℝ) * 10 ^ 10 ≤ (eOf (s + 1) : ℝ) := by exact_mod_cast hmul_le
      linarith
    calc S_norm_sq (2 * J_step) A (h_prev s P)
        ≤ S_norm_sq (2 * J_step) (AOf s) (h_prev s P) := h1
      _ ≤ (C_SJ * (2 : ℝ) ^ (8 * J_step)) ^ s * (C_rad2J * C_init) := h2
      _ ≤ H ^ ((1 : ℝ) / 10 ^ 10) * (C_rad2J * C_init) :=
          mul_le_mul_of_nonneg_right hBSJ_pow (by positivity)
      _ = (C_rad2J * C_init) * H ^ ((1 : ℝ) / 10 ^ 10) := mul_comm _ _
  have h1HA2_le : 1 + H / A ^ 2 ≤ 2 * H ^ ((1 : ℝ) / 10 ^ 16) := by
    have hA2_ge : H ^ (1 - (1 : ℝ) / 10 ^ 16) ≤ A ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hH_pos1.le _) hA_lo 2
      rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul hH_pos1.le,
        show (1 - (1 : ℝ) / 10 ^ 16) / 2 * (2 : ℕ) = 1 - (1 : ℝ) / 10 ^ 16 by ring] at h1
    have hdiv : H / A ^ 2 ≤ H ^ ((1 : ℝ) / 10 ^ 16) := by
      rw [div_le_iff₀ (sq_pos_of_pos hA_pos1)]
      calc H = H ^ ((1 : ℝ) / 10 ^ 16) * H ^ (1 - (1 : ℝ) / 10 ^ 16) := by
            rw [← Real.rpow_add hH_pos1, add_sub_cancel, Real.rpow_one]
        _ ≤ H ^ ((1 : ℝ) / 10 ^ 16) * A ^ 2 :=
            mul_le_mul_of_nonneg_left hA2_ge (Real.rpow_nonneg hH_pos1.le _)
    have h1_le : 1 ≤ H ^ ((1 : ℝ) / 10 ^ 16) := Real.one_le_rpow hH_ge1 (by norm_num)
    linarith
  have herr_le_eps : ∀ P ∈ P_grp,
      C_err * (1 + H / A ^ 2) ^ 82 * K⁻¹ * (4 : ℝ) ^ (1 - lam_exp) *
        (A * (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (S_norm_sq (2 * J_step) A (h_prev s P))) ^ lam_exp ≤
      epsOf (s + 1) := by
    intro P hP
    have hlam0 : 0 ≤ lam_exp := by dsimp [lam_exp]; norm_num
    have hlam1 : lam_exp ≤ 1 := by dsimp [lam_exp]; norm_num
    have h4_le : (4 : ℝ) ^ (1 - lam_exp) ≤ 4 := by
      calc (4 : ℝ) ^ (1 - lam_exp) ≤ (4 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4 := Real.rpow_one 4
    have hS_sq : Real.sqrt (S_norm_sq (2 * J_step) A (h_prev s P)) ≤
        Real.sqrt (C_rad2J * C_init) * H ^ ((1 : ℝ) / (2 * 10 ^ 10)) := by
      refine (Real.sqrt_le_sqrt (hS_prev_A P hP)).trans ?_
      rw [Real.sqrt_mul (by positivity : 0 ≤ C_rad2J * C_init), Real.sqrt_eq_rpow (H ^ ((1 : ℝ) / 10 ^ 10)),
        ← Real.rpow_mul hH_pos1.le]
      exact le_of_eq (by congr 2; ring)
    have h1HA_nn : 0 ≤ 1 + H / A ^ 2 := by positivity
    have hinside : A * (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (S_norm_sq (2 * J_step) A (h_prev s P)) ≤
        (1 + H / A ^ 2) ^ (2 * J_step) * (Real.sqrt (C_rad2J * C_init) + 1) * H ^ ((1 : ℝ) / 2 + (1 : ℝ) / (2 * 10 ^ 10)) := by
      calc A * (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (S_norm_sq (2 * J_step) A (h_prev s P))
          ≤ H ^ ((1 : ℝ) / 2) * (1 + H / A ^ 2) ^ (2 * J_step) *
              (Real.sqrt (C_rad2J * C_init) * H ^ ((1 : ℝ) / (2 * 10 ^ 10))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hA_hi (pow_nonneg h1HA_nn _)) hS_sq (Real.sqrt_nonneg _) (by positivity)
        _ = (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (C_rad2J * C_init) *
              (H ^ ((1 : ℝ) / 2) * H ^ ((1 : ℝ) / (2 * 10 ^ 10))) := by ring
        _ = (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (C_rad2J * C_init) *
              H ^ ((1 : ℝ) / 2 + (1 : ℝ) / (2 * 10 ^ 10)) := by rw [← Real.rpow_add hH_pos1]
        _ ≤ (1 + H / A ^ 2) ^ (2 * J_step) * (Real.sqrt (C_rad2J * C_init) + 1) *
              H ^ ((1 : ℝ) / 2 + (1 : ℝ) / (2 * 10 ^ 10)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg h1HA_nn _)) (by positivity)
    have hrpow_in : (A * (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (S_norm_sq (2 * J_step) A (h_prev s P))) ^ lam_exp ≤
        (1 + H / A ^ 2) ^ 86 * (Real.sqrt (C_rad2J * C_init) + 1) *
          H ^ (((1 : ℝ) / 2 + (1 : ℝ) / (2 * 10 ^ 10)) * lam_exp) := by
      refine (Real.rpow_le_rpow (by positivity) hinside hlam0).trans ?_
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (pow_nonneg h1HA_nn _) (by positivity),
        ← Real.rpow_natCast (1 + H / A ^ 2) (2 * J_step), ← Real.rpow_mul h1HA_nn,
        ← Real.rpow_mul hH_pos1.le]
      have h86 : ((2 * J_step : ℕ) : ℝ) * lam_exp = (86 : ℕ) := by dsimp [lam_exp]; unfold J_step; push_cast; norm_num
      rw [h86, Real.rpow_natCast]
      have hsqrt_le : (Real.sqrt (C_rad2J * C_init) + 1) ^ lam_exp ≤ Real.sqrt (C_rad2J * C_init) + 1 := by
        calc _ ≤ (Real.sqrt (C_rad2J * C_init) + 1) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [Real.sqrt_nonneg (C_rad2J * C_init)]) hlam1
          _ = _ := Real.rpow_one _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le (pow_nonneg h1HA_nn _)) (by positivity)
    have hpow168 : (1 + H / A ^ 2) ^ 82 * (1 + H / A ^ 2) ^ 86 ≤ (2 : ℝ) ^ 168 * H ^ ((168 : ℝ) / 10 ^ 16) := by
      rw [← pow_add, show 82 + 86 = 168 by norm_num]
      refine (pow_le_pow_left₀ h1HA_nn h1HA2_le 168).trans ?_
      rw [mul_pow, ← Real.rpow_natCast (H ^ ((1 : ℝ) / 10 ^ 16)) 168, ← Real.rpow_mul hH_pos1.le]
      exact le_of_eq (by congr 2; ring)
    have hB_err : C_err * (2 : ℝ) ^ 168 * 4 * (Real.sqrt (C_rad2J * C_init) + 1) ≤ H ^ ((1 : ℝ) / 10 ^ 20) := by
      have h1 : C_err * (2 : ℝ) ^ 168 * 4 * (Real.sqrt (C_rad2J * C_init) + 1) ≤ B_all := hB_err
      exact h1.trans (hBall_absorb (eOf (s + 1)) hH_ge_N)
    have hK_inv_eq : K⁻¹ = H ^ (-(1 : ℝ) / 10 ^ 7) := by
      dsimp [K, KOf]; rw [← Real.rpow_neg hH_pos1.le]; congr 1; ring
    calc C_err * (1 + H / A ^ 2) ^ 82 * K⁻¹ * (4 : ℝ) ^ (1 - lam_exp) *
          (A * (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (S_norm_sq (2 * J_step) A (h_prev s P))) ^ lam_exp
        ≤ C_err * (1 + H / A ^ 2) ^ 82 * K⁻¹ * 4 *
            ((1 + H / A ^ 2) ^ 86 * (Real.sqrt (C_rad2J * C_init) + 1) *
              H ^ (((1 : ℝ) / 2 + (1 : ℝ) / (2 * 10 ^ 10)) * lam_exp)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h4_le (by positivity)) hrpow_in (by positivity) (by positivity)
      _ = (C_err * 4 * (Real.sqrt (C_rad2J * C_init) + 1)) * ((1 + H / A ^ 2) ^ 82 * (1 + H / A ^ 2) ^ 86) *
            (K⁻¹ * H ^ (((1 : ℝ) / 2 + (1 : ℝ) / (2 * 10 ^ 10)) * lam_exp)) := by ac_rfl
      _ ≤ (C_err * 4 * (Real.sqrt (C_rad2J * C_init) + 1)) * ((2 : ℝ) ^ 168 * H ^ ((168 : ℝ) / 10 ^ 16)) *
            (H ^ (-(1 : ℝ) / 10 ^ 7) * H ^ (((1 : ℝ) / 2 + (1 : ℝ) / (2 * 10 ^ 10)) * lam_exp)) := by
          rw [hK_inv_eq]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow168 (by positivity)) (by positivity)
      _ = (C_err * (2 : ℝ) ^ 168 * 4 * (Real.sqrt (C_rad2J * C_init) + 1)) *
            (H ^ ((168 : ℝ) / 10 ^ 16) * H ^ (-(1 : ℝ) / 10 ^ 7) * H ^ (((1 : ℝ) / 2 + (1 : ℝ) / (2 * 10 ^ 10)) * lam_exp)) := by ac_rfl
      _ ≤ H ^ ((1 : ℝ) / 10 ^ 20) *
            (H ^ ((168 : ℝ) / 10 ^ 16) * H ^ (-(1 : ℝ) / 10 ^ 7) * H ^ (((1 : ℝ) / 2 + (1 : ℝ) / (2 * 10 ^ 10)) * lam_exp)) :=
          mul_le_mul_of_nonneg_right hB_err (by positivity)
      _ = H ^ ((1 : ℝ) / 10 ^ 20 + (168 : ℝ) / 10 ^ 16 + -(1 : ℝ) / 10 ^ 7 +
            ((1 : ℝ) / 2 + (1 : ℝ) / (2 * 10 ^ 10)) * lam_exp) := by
          rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hH_pos1, ← Real.rpow_add hH_pos1, ← Real.rpow_add hH_pos1]
      _ ≤ epsOf (s + 1) := by
          dsimp [epsOf, lam_exp]
          exact Real.rpow_le_rpow_of_exponent_le hH_ge1 (by norm_num)
  refine ⟨hS_prev_A, h1HA2_le, herr_le_eps, ?_, ?_, ?_, ?_⟩
  · intro P hP; exact h0_eq P hP
  · intro j hj P hP
    by_cases hjs : j = s + 1
    · subst hjs
      have hidx : cubeIdxA H v P ∈ activeIdxA H v P_grp := Finset.mem_image_of_mem _ hP
      have hP_in : P ∈ P_grp.filter (fun Q => Q ∈ paramCube H v (cubeIdxA H v P)) :=
        Finset.mem_filter.2 ⟨hP, (mem_paramCube_iff_cubeIdxA hH_pos1 v P _).2 rfl⟩
      have hsp := hcube_spec (cubeIdxA H v P) hidx
      have h1 := hsp.1 P hP_in
      have h2 := hsp.2.1 P hP_in
      have h4 := hsp.2.2.2 P hP_in
      dsimp [h_new]; rw [if_pos rfl]
      refine ⟨h1.1, h1.2.2.2.1, h1.2.2.2.2, fun ρ u hu => ?_⟩
      rw [h2.1 ρ u]
      have hprev_u := (hprops_prev s le_rfl P hP).2.2.2 ρ u hu
      have he_u : ‖e_cube (cubeIdxA H v P) P ρ u‖ ≤ epsOf (s + 1) := by
        have h0 := h4.1 0 0 (Nat.zero_le _) ρ u hu
        simp only [iteratedDeriv_zero, norm_iteratedFDeriv_zero, pow_zero, mul_one] at h0
        exact h0.trans (herr_le_eps P hP)
      have hIcc : ∑ t ∈ Finset.Icc 1 (s + 1), epsOf t = (∑ t ∈ Finset.Icc 1 s, epsOf t) + epsOf (s + 1) :=
        Finset.sum_Icc_succ_top (Nat.succ_pos s) epsOf
      rw [hIcc]
      calc ‖m_cube (cubeIdxA H v P) P u * h_prev s P ρ u + e_cube (cubeIdxA H v P) P ρ u‖
          ≤ ‖m_cube (cubeIdxA H v P) P u * h_prev s P ρ u‖ + ‖e_cube (cubeIdxA H v P) P ρ u‖ := norm_add_le _ _
        _ ≤ 1 * ‖h_prev s P ρ u‖ + epsOf (s + 1) := by
            rw [norm_mul]
            exact add_le_add (mul_le_mul_of_nonneg_right (h2.2.1 u hu) (norm_nonneg _)) he_u
        _ ≤ 1 + 5 * ((∑ t ∈ Finset.Icc 1 s, epsOf t) + epsOf (s + 1)) := by
            have heps_nn : 0 ≤ epsOf (s + 1) := Real.rpow_nonneg hH_pos1.le _
            linarith
    · dsimp [h_new]; rw [if_neg hjs]; exact hprops_prev j (by omega) P hP
  · intro j hj hjm P hP
    by_cases hjs : j = s + 1
    · subst hjs
      have hidx : cubeIdxA H v P ∈ activeIdxA H v P_grp := Finset.mem_image_of_mem _ hP
      have hP_in : P ∈ P_grp.filter (fun Q => Q ∈ paramCube H v (cubeIdxA H v P)) :=
        Finset.mem_filter.2 ⟨hP, (mem_paramCube_iff_cubeIdxA hH_pos1 v P _).2 rfl⟩
      have h3 := (hcube_spec (cubeIdxA H v P) hidx).2.2.1 P hP_in
      have hA_eq : A = H ^ ((1 : ℝ) / 2) := by dsimp [A, AOf]; rw [if_pos hjm]
      have hHA2 : 1 + H / A ^ 2 = 2 := by
        rw [hA_eq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hH_pos1.le,
          show (1 : ℝ) / 2 * (2 : ℕ) = 1 by norm_num, Real.rpow_one, div_self hH_pos1.ne']; norm_num
      rw [hHA2] at h3
      have hA_mono : AOf s ≤ A := by linarith [hA_double s hs_lt_m, hA_ge1 s (by omega)]
      have hSm := S_norm_sq_mono_A (2 * J_step) (by linarith [hA_ge1 s (by omega)]) hA_mono (h_prev s P)
      dsimp [h_new]; rw [if_pos rfl, pow_succ']
      calc S_norm_sq (2 * J_step) A (h_cube (cubeIdxA H v P) P)
          ≤ C_SJ * (2 : ℝ) ^ (8 * J_step) * S_norm_sq (2 * J_step) A (h_prev s P) := h3
        _ ≤ C_SJ * (2 : ℝ) ^ (8 * J_step) * ((C_SJ * (2 : ℝ) ^ (8 * J_step)) ^ s * (C_rad2J * C_init)) :=
            mul_le_mul_of_nonneg_left (hSm.trans (hS_prev s le_rfl hs_lt_m P hP)) (by positivity)
        _ = C_SJ * (2 : ℝ) ^ (8 * J_step) * (C_SJ * (2 : ℝ) ^ (8 * J_step)) ^ s * (C_rad2J * C_init) := by ring
    · dsimp [h_new]; rw [if_neg hjs]; exact hS_prev j (by omega) hjm P hP
  · intro j hj1 hj P hP
    by_cases hjs : j = s + 1
    · subst hjs
      have hidx : cubeIdxA H v P ∈ activeIdxA H v P_grp := Finset.mem_image_of_mem _ hP
      have hP_in : P ∈ P_grp.filter (fun Q => Q ∈ paramCube H v (cubeIdxA H v P)) :=
        Finset.mem_filter.2 ⟨hP, (mem_paramCube_iff_cubeIdxA hH_pos1 v P _).2 rfl⟩
      have hsp := hcube_spec (cubeIdxA H v P) hidx
      simp only [h_new, m_new, e_new, if_pos rfl, Nat.add_sub_cancel, if_neg (Nat.ne_of_lt (Nat.lt_succ_self s))]
      refine ⟨(hsp.1 P hP_in).2.1, (hsp.2.1 P hP_in).2.1, (hsp.2.1 P hP_in).2.2,
        (hsp.2.1 P hP_in).1, ?_⟩
      exact hasAmpBoundJ_mono le_rfl hA_pos1.le le_rfl (by positivity) (herr_le_eps P hP) (hsp.2.2.2 P hP_in)
    · simp only [h_new, m_new, e_new, if_neg hjs, if_neg (by omega : j - 1 ≠ s + 1)]
      exact hrec_prev j hj1 (by omega) P hP

set_option maxHeartbeats 1800000 in
private lemma step23_sum_L1
    (ch : List ℕ)
    (m s e_top : ℕ)
    (v : Param 3)
    (P_grp P_later : Finset (Param 3))
    (h_prev : ℕ → Param 3 → ℝ → Space 3 → ℂ)
    (h_cube : ((Fin 3 → ℤ) × ℤ) → Param 3 → ℝ → Space 3 → ℂ)
    (e_lo : ℕ)
    (C_err C_L1 C_unif C_del C_wide C_sph : ℝ) :
    let eOf : ℕ → ℕ := fun s => if hs : s < ch.length then ch[s] else e_top
    let HOf : ℕ → ℝ := fun s => (2 : ℝ) ^ (eOf s)
    let AOf : ℕ → ℝ := fun s =>
      if s < m then (HOf s) ^ ((1 : ℝ) / 2)
      else (HOf m) ^ ((1 - (1 : ℝ) / 10 ^ 16) / 2)
    let KOf : ℕ → ℝ := fun s => (HOf s) ^ ((1 : ℝ) / 10 ^ 7)
    let epsOf : ℕ → ℝ := fun s => (HOf s) ^ (-(1 : ℝ) / 10 ^ 8)
    let H := HOf (s + 1)
    let A := AOf (s + 1)
    let K := KOf (s + 1)
    let lam_exp : ℝ := (82 + 4 : ℝ) / (2 * 1000000000 : ℝ)
    let P_later_s : Finset (Param 3) := if s + 1 = m then P_later else ∅
    let h_new : ℕ → Param 3 → ℝ → Space 3 → ℂ := fun j =>
      if j = s + 1 then fun P => h_cube (cubeIdxA H v P) P else h_prev j
    ∀
    (hch_len : ch.length = m + 1)
    (hs1 : s + 1 ≤ m)
    (hs1_lt : s + 1 < ch.length)
    (heOf_m : eOf m = e_top)
    (hH_pos1 : 0 < H)
    (hH_ge1 : 1 ≤ H)
    (hA_pos1 : 0 < A)
    (hK_pos1 : 0 < K)
    (hA_lo : H ^ ((1 - (1 : ℝ) / 10 ^ 16) / 2) ≤ A)
    (hval : IsValidChainM e_top ch)
    (htau : e_top * (10 ^ 16 - 1) ≤ e_lo * 10 ^ 16)
    (hPrad : (∀ P ∈ P_grp, (2 : ℝ) ^ e_lo ≤ P.2 ∧ P.2 < (2 : ℝ) ^ e_top))
    (hPlater : (∀ P' ∈ P_later, ((2 : ℝ) ^ e_top) ^ 8 ≤ P'.2))
    (hSph : ∀ (v_sp : Space 3) (T : ℝ) (Y : Space 3) (R : ℝ) (I : Finset (Fin 3 → ℤ)),
        0 < T → 22 * T ≤ R →
        (∀ idx ∈ I,
          let x₀ : Space 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
            (fun i => v_sp i + ((idx i : ℝ) + 1 / 2) * T)
          |‖x₀ - Y‖ - R| ≤ 20 * T) →
        (I.card : ℝ) ≤ C_sph * (R / T) ^ 2)
    (hCL1 : 0 < C_L1)
    (hCdel : 0 < C_del)
    (hCwide : 0 < C_wide)
    (hCsph : 0 < C_sph)
    (hCunif_ge1 : 1 ≤ C_unif)
    (hCerr : 0 < C_err)
    (hL1_prev : (∀ j, 1 ≤ j → j ≤ s →
          ∑ P ∈ P_grp,
            eLpNorm (fun x =>
              Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_prev (j - 1) P)) x -
              Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_prev j P)) x) 1 volume ≤
          ENNReal.ofReal (
            (C_L1 * (1 + C_unif) * (C_del + C_wide + 1) * 16) * (HOf j) ^ (-(1 : ℝ) / 10 ^ 9) * (∑ P ∈ P_grp, P.2 ^ 2) +
            if j = m then (C_L1 * C_unif * C_wide * (3 * C_sph + 1)) * (HOf m) ^ (-(1 : ℝ) / 30) * (∑ P' ∈ P_later, P'.2 ^ 2) else 0)))
    (herr_le_eps : ∀ P ∈ P_grp,
          C_err * (1 + H / A ^ 2) ^ 82 * K⁻¹ * (4 : ℝ) ^ (1 - lam_exp) *
            (A * (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (S_norm_sq (2 * J_step) A (h_prev s P))) ^ lam_exp ≤
          epsOf (s + 1))
    (hcube_spec : ∀ idx (hidx : idx ∈ activeIdxA H v P_grp),
          let S_par := P_grp.filter (fun P => P ∈ paramCube H v idx)
          let P_star := cubeCenterA H v idx
          let Later_Q := P_later_s.filter (fun P' => |‖P_star.1 - P'.1‖ - P'.2| ≤ 10 * H)
          (∀ (R_max : ℝ), 0 ≤ R_max → (∀ P ∈ S_par, P.2 ≤ R_max) →
            let err_of : Param 3 → ℝ := fun P =>
              C_err * (1 + H / A ^ 2) ^ 82 * K⁻¹ * (4 : ℝ) ^ (1 - lam_exp) *
                (A * (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (S_norm_sq (2 * J_step) A (h_prev s P))) ^ lam_exp
            ∑ P ∈ S_par,
              eLpNorm (fun x =>
                Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_prev s P)) x -
                Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_cube idx P)) x) 1 volume ≤
              ENNReal.ofReal (C_L1 * (∑ P ∈ S_par, P.2 ^ 2 * (err_of P + K ^ (-(M_step : ℤ)) * C_unif)) +
                C_L1 * C_unif * R_max ^ 2 *
                  (C_del * (S_par.card : ℝ) * H ^ ((9 : ℝ) / 10) / A ^ 2 +
                   if P_later_s.Nonempty then C_wide * H ^ (-(1 : ℝ) / 25) * ((S_par.card : ℝ) + (Later_Q.card : ℝ)) else 0)))),
      (∀ j, 1 ≤ j → j ≤ (s + 1) →
          ∑ P ∈ P_grp,
            eLpNorm (fun x =>
              Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_new (j - 1) P)) x -
              Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_new j P)) x) 1 volume ≤
          ENNReal.ofReal (
            (C_L1 * (1 + C_unif) * (C_del + C_wide + 1) * 16) * (HOf j) ^ (-(1 : ℝ) / 10 ^ 9) * (∑ P ∈ P_grp, P.2 ^ 2) +
            if j = m then (C_L1 * C_unif * C_wide * (3 * C_sph + 1)) * (HOf m) ^ (-(1 : ℝ) / 30) * (∑ P' ∈ P_later, P'.2 ^ 2) else 0)) := by
  intro eOf HOf AOf KOf epsOf H A K lam_exp P_later_s h_new
  intro hch_len hs1 hs1_lt heOf_m hH_pos1 hH_ge1 hA_pos1 hK_pos1 hA_lo hval htau hPrad hPlater hSph hCL1
    hCdel hCwide hCsph hCunif_ge1 hCerr hL1_prev herr_le_eps hcube_spec
  have hH_two : (2 : ℝ) ≤ H := by
    have hstep := validChainM_step ch hval s hs1_lt
    have hge : 1 ≤ ch[s + 1] := by omega
    dsimp [H, HOf, eOf]; rw [dif_pos hs1_lt]
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge
  intro j hj1 hj
  by_cases hjs : j = s + 1
  · subst hjs
    dsimp [h_new]
    simp only [if_pos rfl, Nat.add_sub_cancel, if_neg (Nat.ne_of_lt (Nat.lt_succ_self s))]
    -- Partition `P_grp` by `idx ∈ activeIdxA H v P_grp`
    have hpart : P_grp = (activeIdxA H v P_grp).biUnion (fun idx => P_grp.filter (fun P => P ∈ paramCube H v idx)) := by
      ext P; simp only [Finset.mem_biUnion, Finset.mem_filter, activeIdxA, Finset.mem_image]
      constructor
      · intro hP; exact ⟨cubeIdxA H v P, ⟨P, hP, rfl⟩, hP, (mem_paramCube_iff_cubeIdxA hH_pos1 v P _).2 rfl⟩
      · rintro ⟨_, _, hP, _⟩; exact hP
    have hdisj : Set.PairwiseDisjoint (↑(activeIdxA H v P_grp))
        (fun idx => P_grp.filter (fun P => P ∈ paramCube H v idx)) := by
      intro i₁ _ i₂ _ hne
      refine Finset.disjoint_left.2 fun P h1 h2 => hne ?_
      have e1 := (mem_paramCube_iff_cubeIdxA hH_pos1 v P i₁).1 (Finset.mem_filter.1 h1).2
      have e2 := (mem_paramCube_iff_cubeIdxA hH_pos1 v P i₂).1 (Finset.mem_filter.1 h2).2
      rw [← e1, e2]
    have hsum_part : ∑ P ∈ P_grp,
        eLpNorm (fun x =>
          Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_prev s P)) x -
          Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_cube (cubeIdxA H v P) P)) x) 1 volume =
        ∑ idx ∈ activeIdxA H v P_grp,
          ∑ P ∈ P_grp.filter (fun P => P ∈ paramCube H v idx),
            eLpNorm (fun x =>
              Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_prev s P)) x -
              Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_cube idx P)) x) 1 volume := by
      conv_lhs => rw [hpart]
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun P hP => ?_
      have heq := (mem_paramCube_iff_cubeIdxA hH_pos1 v P idx).1 (Finset.mem_filter.1 hP).2
      rw [heq]
    change ∑ P ∈ P_grp,
        eLpNorm (fun x =>
          Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_prev s P)) x -
          Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_cube (cubeIdxA H v P) P)) x) 1 volume ≤ _
    rw [hsum_part]
    -- Bound each cube `idx` using `R_max(idx)` (for `s + 1 < m`, `R_max(idx) ≤ 2 * P.2`; for `s + 1 = m`, `R_max = H = T`)
    have hcube_L1 : ∀ idx ∈ activeIdxA H v P_grp,
        let S_par := P_grp.filter (fun P => P ∈ paramCube H v idx)
        let P_star := cubeCenterA H v idx
        let Later_Q := P_later_s.filter (fun P' => |‖P_star.1 - P'.1‖ - P'.2| ≤ 10 * H)
        ∑ P ∈ S_par,
          eLpNorm (fun x =>
            Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_prev s P)) x -
            Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_cube idx P)) x) 1 volume ≤
        ENNReal.ofReal (
          (C_L1 * (1 + C_unif) * (C_del + C_wide + 1) * 16) * H ^ (-(1 : ℝ) / 10 ^ 9) * (∑ P ∈ S_par, P.2 ^ 2) +
          if s + 1 = m then C_L1 * C_unif * C_wide * H ^ 2 * H ^ (-(1 : ℝ) / 25) * (Later_Q.card : ℝ) else 0) := by
      intro idx hidx S_par P_star Later_Q
      have hne_S : S_par.Nonempty := by
        obtain ⟨P₀, hP₀, rfl⟩ := Finset.mem_image.1 hidx
        exact ⟨P₀, Finset.mem_filter.2 ⟨hP₀, (mem_paramCube_iff_cubeIdxA hH_pos1 v P₀ _).2 rfl⟩⟩
      let R_max : ℝ := S_par.sup' hne_S Prod.snd
      have hRmax_nn : 0 ≤ R_max := by
        obtain ⟨P₀, hP₀⟩ := hne_S
        have hP0_pos : 0 ≤ P₀.2 := le_trans (by positivity) (hPrad P₀ (Finset.mem_filter.1 hP₀).1).1
        exact hP0_pos.trans (Finset.le_sup' Prod.snd hP₀)
      have hRmax_le_T : R_max ≤ (2 : ℝ) ^ e_top :=
        Finset.sup'_le hne_S Prod.snd fun P hP => (hPrad P (Finset.mem_filter.1 hP).1).2.le
      have h6 := (hcube_spec idx hidx) R_max hRmax_nn (fun P hP => Finset.le_sup' Prod.snd hP)
      refine h6.trans (ENNReal.ofReal_le_ofReal ?_)
      -- Bound term 1: `err_of P + K^(-5e8) * C_unif ≤ (1 + C_unif) * H^(-1/10^9)`
      have ht1 : C_L1 * ∑ P ∈ S_par, P.2 ^ 2 *
          ((C_err * (1 + H / A ^ 2) ^ 82 * K⁻¹ * (4 : ℝ) ^ (1 - lam_exp) *
            (A * (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (S_norm_sq (2 * J_step) A (h_prev s P))) ^ lam_exp) +
           K ^ (-(M_step : ℤ)) * C_unif) ≤
          C_L1 * (1 + C_unif) * H ^ (-(1 : ℝ) / 10 ^ 9) * ∑ P ∈ S_par, P.2 ^ 2 := by
        have hK5 : K ^ (-(M_step : ℤ)) ≤ H ^ (-(1 : ℝ) / 10 ^ 9) := by
          dsimp [K, KOf]
          rw [← Real.rpow_intCast (H ^ ((1 : ℝ) / 10 ^ 7)) _, ← Real.rpow_mul hH_pos1.le]
          exact Real.rpow_le_rpow_of_exponent_le hH_ge1 (by unfold M_step; push_cast; norm_num)
        have heps_le : epsOf (s + 1) ≤ H ^ (-(1 : ℝ) / 10 ^ 9) :=
          Real.rpow_le_rpow_of_exponent_le hH_ge1 (by norm_num)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun P hP => ?_
        have hP_grp := (Finset.mem_filter.1 hP).1
        have h1 := herr_le_eps P hP_grp
        have h2 : epsOf (s + 1) + K ^ (-(M_step : ℤ)) * C_unif ≤ (1 + C_unif) * H ^ (-(1 : ℝ) / 10 ^ 9) := by
          have h2a := mul_le_mul_of_nonneg_right hK5 (by linarith only [hCunif_ge1] : 0 ≤ C_unif)
          linarith only [heps_le, h2a]
        calc C_L1 * (P.2 ^ 2 * (_ + K ^ (-(M_step : ℤ)) * C_unif))
            ≤ C_L1 * (P.2 ^ 2 * ((1 + C_unif) * H ^ (-(1 : ℝ) / 10 ^ 9))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((add_le_add h1 le_rfl).trans h2) (sq_nonneg _)) hCL1.le
          _ = C_L1 * (1 + C_unif) * H ^ (-(1 : ℝ) / 10 ^ 9) * P.2 ^ 2 := by ac_rfl
      -- Bound term 2: `R_max^2 * (S_par.card * H^(9/10) / A^2 + wide)`!
      have hA2_ge : H ^ (1 - (1 : ℝ) / 10 ^ 16) ≤ A ^ 2 := by
        have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hH_pos1.le _) hA_lo 2
        rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul hH_pos1.le,
          show (1 - (1 : ℝ) / 10 ^ 16) / 2 * (2 : ℕ) = 1 - (1 : ℝ) / 10 ^ 16 by ring] at h1
      have hHA910 : H ^ ((9 : ℝ) / 10) / A ^ 2 ≤ H ^ (-(1 : ℝ) / 10 + (1 : ℝ) / 10 ^ 16) := by
        rw [div_le_iff₀ (sq_pos_of_pos hA_pos1)]
        calc H ^ ((9 : ℝ) / 10) = H ^ (-(1 : ℝ) / 10 + (1 : ℝ) / 10 ^ 16) * H ^ (1 - (1 : ℝ) / 10 ^ 16) := by
              rw [← Real.rpow_add hH_pos1]; congr 1; ring
          _ ≤ H ^ (-(1 : ℝ) / 10 + (1 : ℝ) / 10 ^ 16) * A ^ 2 :=
              mul_le_mul_of_nonneg_left hA2_ge (Real.rpow_nonneg hH_pos1.le _)
      by_cases hsm : s + 1 = m
      · -- Top step: `H = 2^{e_top}`, `R_max ≤ H`, `P.2 ≥ H^{1 - 10^{-16}}`!
        have hHT : H = (2 : ℝ) ^ e_top := by dsimp [H, HOf]; rw [hsm, heOf_m]
        have hRmax_H : R_max ^ 2 ≤ H ^ 2 := by rw [hHT]; exact pow_le_pow_left₀ hRmax_nn hRmax_le_T 2
        have hsumP2_ge : (S_par.card : ℝ) * H ^ (2 - (2 : ℝ) / 10 ^ 16) ≤ ∑ P ∈ S_par, P.2 ^ 2 := by
          have hpt : ∀ P ∈ S_par, H ^ (2 - (2 : ℝ) / 10 ^ 16) ≤ P.2 ^ 2 := fun P hP => by
            have h1 : H ^ (1 - (1 : ℝ) / 10 ^ 16) ≤ (2 : ℝ) ^ e_lo := by
              rw [hHT, ← Real.rpow_natCast 2 e_top, ← Real.rpow_natCast 2 e_lo, ← Real.rpow_mul (by norm_num)]
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have htau_r : ((e_top * (10 ^ 16 - 1) : ℕ) : ℝ) ≤ ((e_lo * 10 ^ 16 : ℕ) : ℝ) := by exact_mod_cast htau
              push_cast at htau_r; norm_num at htau_r
              linarith only [htau_r]
            have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hH_pos1.le _) (h1.trans (hPrad P (Finset.mem_filter.1 hP).1).1) 2
            rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul hH_pos1.le,
              show (1 - (1 : ℝ) / 10 ^ 16) * (2 : ℕ) = 2 - (2 : ℝ) / 10 ^ 16 by ring] at h2
          simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hpt
        have hRcard : R_max ^ 2 * (S_par.card : ℝ) ≤ H ^ ((2 : ℝ) / 10 ^ 16) * ∑ P ∈ S_par, P.2 ^ 2 := by
          calc R_max ^ 2 * (S_par.card : ℝ) ≤ H ^ 2 * (S_par.card : ℝ) :=
                mul_le_mul_of_nonneg_right hRmax_H (Nat.cast_nonneg _)
            _ = H ^ ((2 : ℝ) / 10 ^ 16) * ((S_par.card : ℝ) * H ^ (2 - (2 : ℝ) / 10 ^ 16)) := by
                rw [show H ^ 2 = H ^ ((2 : ℝ) / 10 ^ 16) * H ^ (2 - (2 : ℝ) / 10 ^ 16) by
                  rw [← Real.rpow_add hH_pos1, add_sub_cancel, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
                ring
            _ ≤ H ^ ((2 : ℝ) / 10 ^ 16) * ∑ P ∈ S_par, P.2 ^ 2 :=
                mul_le_mul_of_nonneg_left hsumP2_ge (Real.rpow_nonneg hH_pos1.le _)
        have hdel_le : R_max ^ 2 * (C_del * (S_par.card : ℝ) * H ^ ((9 : ℝ) / 10) / A ^ 2) ≤
            C_del * H ^ (-(1 : ℝ) / 10 ^ 9) * ∑ P ∈ S_par, P.2 ^ 2 := by
          calc R_max ^ 2 * (C_del * (S_par.card : ℝ) * H ^ ((9 : ℝ) / 10) / A ^ 2)
              = C_del * (R_max ^ 2 * (S_par.card : ℝ)) * (H ^ ((9 : ℝ) / 10) / A ^ 2) := by ring
            _ ≤ C_del * (H ^ ((2 : ℝ) / 10 ^ 16) * ∑ P ∈ S_par, P.2 ^ 2) * H ^ (-(1 : ℝ) / 10 + (1 : ℝ) / 10 ^ 16) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hRcard hCdel.le) hHA910 (by positivity) (by positivity)
            _ = C_del * (H ^ ((2 : ℝ) / 10 ^ 16) * H ^ (-(1 : ℝ) / 10 + (1 : ℝ) / 10 ^ 16)) * ∑ P ∈ S_par, P.2 ^ 2 := by ring
            _ ≤ C_del * H ^ (-(1 : ℝ) / 10 ^ 9) * ∑ P ∈ S_par, P.2 ^ 2 := by
                rw [← Real.rpow_add hH_pos1]
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hH_ge1 (by norm_num)) hCdel.le)
                  (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hwide_le : R_max ^ 2 * (if P_later_s.Nonempty then
              C_wide * H ^ (-(1 : ℝ) / 25) * ((S_par.card : ℝ) + (Later_Q.card : ℝ)) else 0) ≤
            C_wide * H ^ (-(1 : ℝ) / 10 ^ 9) * (∑ P ∈ S_par, P.2 ^ 2) +
            C_wide * H ^ 2 * H ^ (-(1 : ℝ) / 25) * (Later_Q.card : ℝ) := by
          split_ifs
          · have h1 : R_max ^ 2 * (C_wide * H ^ (-(1 : ℝ) / 25) * (S_par.card : ℝ)) ≤
                C_wide * H ^ (-(1 : ℝ) / 10 ^ 9) * ∑ P ∈ S_par, P.2 ^ 2 := by
              calc R_max ^ 2 * (C_wide * H ^ (-(1 : ℝ) / 25) * (S_par.card : ℝ))
                  = C_wide * (R_max ^ 2 * (S_par.card : ℝ)) * H ^ (-(1 : ℝ) / 25) := by ring
                _ ≤ C_wide * (H ^ ((2 : ℝ) / 10 ^ 16) * ∑ P ∈ S_par, P.2 ^ 2) * H ^ (-(1 : ℝ) / 25) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRcard hCwide.le) (by positivity)
                _ = C_wide * (H ^ ((2 : ℝ) / 10 ^ 16) * H ^ (-(1 : ℝ) / 25)) * ∑ P ∈ S_par, P.2 ^ 2 := by ring
                _ ≤ C_wide * H ^ (-(1 : ℝ) / 10 ^ 9) * ∑ P ∈ S_par, P.2 ^ 2 := by
                    rw [← Real.rpow_add hH_pos1]
                    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow_of_exponent_le hH_ge1 (by norm_num)) hCwide.le)
                      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            have h2 : R_max ^ 2 * (C_wide * H ^ (-(1 : ℝ) / 25) * (Later_Q.card : ℝ)) ≤
                C_wide * H ^ 2 * H ^ (-(1 : ℝ) / 25) * (Later_Q.card : ℝ) := by
              calc _ = R_max ^ 2 * (C_wide * H ^ (-(1 : ℝ) / 25) * (Later_Q.card : ℝ)) := rfl
                _ ≤ H ^ 2 * (C_wide * H ^ (-(1 : ℝ) / 25) * (Later_Q.card : ℝ)) :=
                    mul_le_mul_of_nonneg_right hRmax_H (by positivity)
                _ = _ := by ring
            linarith only [h1, h2, show R_max ^ 2 * (C_wide * H ^ (-(1 : ℝ) / 25) * ((S_par.card : ℝ) + (Later_Q.card : ℝ))) =
              R_max ^ 2 * (C_wide * H ^ (-(1 : ℝ) / 25) * (S_par.card : ℝ)) +
              R_max ^ 2 * (C_wide * H ^ (-(1 : ℝ) / 25) * (Later_Q.card : ℝ)) by ring]
          · rw [mul_zero]; positivity
        rw [if_pos hsm]
        have hS_nn : 0 ≤ ∑ P ∈ S_par, P.2 ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hcomb : C_L1 * (1 + C_unif) * H ^ (-(1 : ℝ) / 10 ^ 9) * ∑ P ∈ S_par, P.2 ^ 2 +
            C_L1 * C_unif * (C_del * H ^ (-(1 : ℝ) / 10 ^ 9) * ∑ P ∈ S_par, P.2 ^ 2 +
              C_wide * H ^ (-(1 : ℝ) / 10 ^ 9) * ∑ P ∈ S_par, P.2 ^ 2 +
              C_wide * H ^ 2 * H ^ (-(1 : ℝ) / 25) * (Later_Q.card : ℝ)) ≤
            C_L1 * (1 + C_unif) * (C_del + C_wide + 1) * 16 * H ^ (-(1 : ℝ) / 10 ^ 9) * ∑ P ∈ S_par, P.2 ^ 2 +
            C_L1 * C_unif * C_wide * H ^ 2 * H ^ (-(1 : ℝ) / 25) * (Later_Q.card : ℝ) := by
          have hfac : C_L1 * (1 + C_unif) + C_L1 * C_unif * (C_del + C_wide) ≤
              C_L1 * (1 + C_unif) * (C_del + C_wide + 1) * 16 := by
            have hd : 0 ≤ C_L1 * (1 + C_unif) * (C_del + C_wide + 1) * 15 + C_L1 * (C_del + C_wide) := by positivity
            linarith only [hd, show C_L1 * (1 + C_unif) * (C_del + C_wide + 1) * 16 - (C_L1 * (1 + C_unif) + C_L1 * C_unif * (C_del + C_wide)) =
              C_L1 * (1 + C_unif) * (C_del + C_wide + 1) * 15 + C_L1 * (C_del + C_wide) by ring]
          have hnn : 0 ≤ H ^ (-(1 : ℝ) / 10 ^ 9) * ∑ P ∈ S_par, P.2 ^ 2 := by positivity
          have hmul := mul_le_mul_of_nonneg_right hfac hnn
          linarith only [hmul, show C_L1 * (1 + C_unif) * H ^ (-(1 : ℝ) / 10 ^ 9) * ∑ P ∈ S_par, P.2 ^ 2 +
              C_L1 * C_unif * (C_del * H ^ (-(1 : ℝ) / 10 ^ 9) * ∑ P ∈ S_par, P.2 ^ 2 +
                C_wide * H ^ (-(1 : ℝ) / 10 ^ 9) * ∑ P ∈ S_par, P.2 ^ 2 +
                C_wide * H ^ 2 * H ^ (-(1 : ℝ) / 25) * (Later_Q.card : ℝ)) =
              (C_L1 * (1 + C_unif) + C_L1 * C_unif * (C_del + C_wide)) * (H ^ (-(1 : ℝ) / 10 ^ 9) * ∑ P ∈ S_par, P.2 ^ 2) +
              C_L1 * C_unif * C_wide * H ^ 2 * H ^ (-(1 : ℝ) / 25) * (Later_Q.card : ℝ) by ring,
            show C_L1 * (1 + C_unif) * (C_del + C_wide + 1) * 16 * H ^ (-(1 : ℝ) / 10 ^ 9) * ∑ P ∈ S_par, P.2 ^ 2 =
              (C_L1 * (1 + C_unif) * (C_del + C_wide + 1) * 16) * (H ^ (-(1 : ℝ) / 10 ^ 9) * ∑ P ∈ S_par, P.2 ^ 2) by ring]
        calc _ ≤ C_L1 * (1 + C_unif) * H ^ (-(1 : ℝ) / 10 ^ 9) * ∑ P ∈ S_par, P.2 ^ 2 +
              C_L1 * C_unif * (R_max ^ 2 * (C_del * (S_par.card : ℝ) * H ^ ((9 : ℝ) / 10) / A ^ 2) +
                R_max ^ 2 * (if P_later_s.Nonempty then C_wide * H ^ (-(1 : ℝ) / 25) * ((S_par.card : ℝ) + (Later_Q.card : ℝ)) else 0)) := by
              refine add_le_add ht1 (le_of_eq (by ring))
          _ ≤ _ := (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [hdel_le, hwide_le]) (by positivity))).trans hcomb
      · -- Intermediate step `s + 1 < m`: `H ≤ 2^{e_lo}`, `P_later_s = ∅`, and `R_max ≤ 2 * P.2` for all `P ∈ S_par`!
        have hne_pl : ¬ P_later_s.Nonempty := by dsimp [P_later_s]; rw [if_neg hsm]; exact Finset.not_nonempty_empty
        rw [if_neg hne_pl, add_zero, if_neg hsm, add_zero]
        have hs2_lt : s + 2 < ch.length := by omega
        have hst2 := validChainM_step ch hval (s + 1) hs2_lt
        have hes1 : eOf (s + 1) = ch[s + 1] := by dsimp [eOf]; rw [dif_pos hs1_lt]
        have hH_le_elo : H ≤ (2 : ℝ) ^ e_lo := by
          dsimp [H, HOf]; rw [hes1]
          refine pow_le_pow_right₀ (by norm_num) ?_
          have hdiv : 2000000000 * (ch[s + 1] / 2000000000) ≤ ch[s + 1] := Nat.mul_div_le _ _
          have hdiv2 : ch[s + 1] < 2000000000 * (ch[s + 1] / 2000000000 + 1) :=
            Nat.lt_mul_div_succ _ (by norm_num)
          have hle_et : ch[s + 1] + ch[s + 1] / 2000000000 ≤ e_top := le_trans hst2.2.2.1 hst2.2.2.2.2
          have hge_big : 2000000000000000000 ≤ ch[s + 1] := hst2.1
          omega
        have hRmax_4 : R_max ^ 2 * (S_par.card : ℝ) ≤ 4 * ∑ P ∈ S_par, P.2 ^ 2 := by
          have hpt : ∀ P ∈ S_par, R_max ^ 2 ≤ 4 * P.2 ^ 2 := by
            intro P hP
            have hR_le_2P : R_max ≤ 2 * P.2 := by
              refine Finset.sup'_le hne_S Prod.snd fun Q hQ => ?_
              have hPc := (Finset.mem_filter.1 hP).2.2
              have hQc := (Finset.mem_filter.1 hQ).2.2
              have hPlo : (2 : ℝ) ^ e_lo ≤ P.2 := (hPrad P (Finset.mem_filter.1 hP).1).1
              linarith only [hPc.1, hQc.2, hPlo, hH_le_elo]
            have hsq := pow_le_pow_left₀ hRmax_nn hR_le_2P 2
            linarith only [hsq, show (2 * P.2) ^ 2 = 4 * P.2 ^ 2 by ring]
          have hsum := Finset.sum_le_sum hpt
          rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, mul_comm] at hsum
          exact hsum
        have hdel_le : R_max ^ 2 * (C_del * (S_par.card : ℝ) * H ^ ((9 : ℝ) / 10) / A ^ 2) ≤
            4 * C_del * H ^ (-(1 : ℝ) / 10 ^ 9) * ∑ P ∈ S_par, P.2 ^ 2 := by
          calc R_max ^ 2 * (C_del * (S_par.card : ℝ) * H ^ ((9 : ℝ) / 10) / A ^ 2)
              = C_del * (R_max ^ 2 * (S_par.card : ℝ)) * (H ^ ((9 : ℝ) / 10) / A ^ 2) := by ring
            _ ≤ C_del * (4 * ∑ P ∈ S_par, P.2 ^ 2) * H ^ (-(1 : ℝ) / 10 + (1 : ℝ) / 10 ^ 16) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hRmax_4 hCdel.le) hHA910 (by positivity) (by positivity)
            _ ≤ C_del * (4 * ∑ P ∈ S_par, P.2 ^ 2) * H ^ (-(1 : ℝ) / 10 ^ 9) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH_ge1 (by norm_num))
                  (mul_nonneg hCdel.le (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
            _ = 4 * C_del * H ^ (-(1 : ℝ) / 10 ^ 9) * ∑ P ∈ S_par, P.2 ^ 2 := by ring
        have hS_nn : 0 ≤ ∑ P ∈ S_par, P.2 ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hfac : C_L1 * (1 + C_unif) + C_L1 * C_unif * (4 * C_del) ≤
            C_L1 * (1 + C_unif) * (C_del + C_wide + 1) * 16 := by
          have hd : 0 ≤ C_L1 * (1 + C_unif) * (15 + 16 * C_wide + 12 * C_del) + 4 * C_L1 * C_del := by positivity
          linarith only [hd, show C_L1 * (1 + C_unif) * (C_del + C_wide + 1) * 16 - (C_L1 * (1 + C_unif) + C_L1 * C_unif * (4 * C_del)) =
            C_L1 * (1 + C_unif) * (15 + 16 * C_wide + 12 * C_del) + 4 * C_L1 * C_del by ring]
        have hnn : 0 ≤ H ^ (-(1 : ℝ) / 10 ^ 9) * ∑ P ∈ S_par, P.2 ^ 2 := by positivity
        calc _ ≤ C_L1 * (1 + C_unif) * H ^ (-(1 : ℝ) / 10 ^ 9) * ∑ P ∈ S_par, P.2 ^ 2 +
              C_L1 * C_unif * (4 * C_del * H ^ (-(1 : ℝ) / 10 ^ 9) * ∑ P ∈ S_par, P.2 ^ 2) := by
              refine add_le_add ht1 ?_
              rw [mul_assoc (C_L1 * C_unif)]
              exact mul_le_mul_of_nonneg_left hdel_le (by positivity)
          _ = (C_L1 * (1 + C_unif) + C_L1 * C_unif * (4 * C_del)) * (H ^ (-(1 : ℝ) / 10 ^ 9) * ∑ P ∈ S_par, P.2 ^ 2) := by ring
          _ ≤ (C_L1 * (1 + C_unif) * (C_del + C_wide + 1) * 16) * (H ^ (-(1 : ℝ) / 10 ^ 9) * ∑ P ∈ S_par, P.2 ^ 2) :=
              mul_le_mul_of_nonneg_right hfac hnn
          _ = C_L1 * (1 + C_unif) * (C_del + C_wide + 1) * 16 * H ^ (-(1 : ℝ) / 10 ^ 9) * ∑ P ∈ S_par, P.2 ^ 2 := by ring
    -- Sum `hcube_L1` over all `idx ∈ activeIdxA H v P_grp` and double-count `Later_Q`!
    refine (Finset.sum_le_sum hcube_L1).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun idx _ => by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_P2 : ∑ idx ∈ activeIdxA H v P_grp,
        ∑ P ∈ P_grp.filter (fun P => P ∈ paramCube H v idx), P.2 ^ 2 = ∑ P ∈ P_grp, P.2 ^ 2 := by
      rw [← Finset.sum_biUnion hdisj, ← hpart]
    rw [hsum_P2]
    refine add_le_add le_rfl ?_
    by_cases hsm : s + 1 = m
    · rw [if_pos hsm]
      simp only [if_pos hsm]
      have hHT : H = (2 : ℝ) ^ e_top := by dsimp [H, HOf]; rw [hsm, heOf_m]
      -- Double-count `∑ idx ∈ activeIdxA H v P_grp, (Later_Q idx).card ≤ 3 * C_sph * ∑ P' ∈ P_later, (P'.2 / H)^2`!
      have hdouble : ∑ idx ∈ activeIdxA H v P_grp,
          ((P_later_s.filter (fun P' => |‖(cubeCenterA H v idx).1 - P'.1‖ - P'.2| ≤ 10 * H)).card : ℝ) ≤
          ∑ P' ∈ P_later, 3 * C_sph * (P'.2 / H) ^ 2 := by
        have hPls_eq : P_later_s = P_later := by dsimp [P_later_s]; rw [if_pos hsm]
        rw [hPls_eq]
        have hswap : ∑ idx ∈ activeIdxA H v P_grp,
            ((P_later.filter (fun P' => |‖(cubeCenterA H v idx).1 - P'.1‖ - P'.2| ≤ 10 * H)).card : ℝ) =
            ∑ P' ∈ P_later,
              (((activeIdxA H v P_grp).filter (fun idx => |‖(cubeCenterA H v idx).1 - P'.1‖ - P'.2| ≤ 10 * H)).card : ℝ) := by
          have hnat : ∑ idx ∈ activeIdxA H v P_grp,
              (P_later.filter (fun P' => |‖(cubeCenterA H v idx).1 - P'.1‖ - P'.2| ≤ 10 * H)).card =
              ∑ P' ∈ P_later,
                ((activeIdxA H v P_grp).filter (fun idx => |‖(cubeCenterA H v idx).1 - P'.1‖ - P'.2| ≤ 10 * H)).card := by
            simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
          exact_mod_cast hnat
        rw [hswap]
        refine Finset.sum_le_sum fun P' hP' => ?_
        let actP' := (activeIdxA H v P_grp).filter (fun idx => |‖(cubeCenterA H v idx).1 - P'.1‖ - P'.2| ≤ 10 * H)
        let spP' : Finset (Fin 3 → ℤ) := actP'.image Prod.fst
        -- Radial indices of `activeIdxA H v P_grp` lie in `Icc z₀ (z₀ + 2)` (at most 3 integers!)
        let z₀ : ℤ := Int.floor ((-v.2) / H)
        have hsub_prod : actP' ⊆ spP' ×ˢ Finset.Icc z₀ (z₀ + 2) := by
          intro idx hidx
          have hidx_act := (Finset.mem_filter.1 hidx).1
          obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hidx_act
          refine Finset.mem_product.2 ⟨Finset.mem_image_of_mem Prod.fst hidx, Finset.mem_Icc.2 ?_⟩
          have hP_pos : 0 ≤ P.2 := le_trans (by positivity) (hPrad P hP).1
          have hP_lt : P.2 < H := by rw [hHT]; exact (hPrad P hP).2
          have h1 : (-v.2) / H ≤ (P.2 - v.2) / H := div_le_div_of_nonneg_right (by linarith only [hP_pos]) hH_pos1.le
          have h2 : (P.2 - v.2) / H < (-v.2) / H + 1 := by
            rw [div_lt_iff₀ hH_pos1]
            have : ((-v.2) / H + 1) * H = -v.2 + H := by field_simp [hH_pos1.ne']
            linarith only [this, hP_lt]
          have hfl1 : z₀ ≤ (cubeIdxA H v P).2 := Int.floor_mono h1
          have hfl2 : (cubeIdxA H v P).2 ≤ z₀ + 2 := by
            have hlt_r : ((cubeIdxA H v P).2 : ℝ) < (z₀ : ℝ) + 2 := by
              have hfl := Int.floor_le ((P.2 - v.2) / H)
              have hfr := Int.lt_floor_add_one ((-v.2) / H)
              dsimp [cubeIdxA, z₀]; linarith only [hfl, hfr, h2]
            have hlt_z : (cubeIdxA H v P).2 < z₀ + 2 := by exact_mod_cast hlt_r
            omega
          exact ⟨hfl1, hfl2⟩
        have hact_le : (actP'.card : ℝ) ≤ 3 * (spP'.card : ℝ) := by
          have hnat : actP'.card ≤ spP'.card * 3 := by
            calc actP'.card ≤ (spP' ×ˢ Finset.Icc z₀ (z₀ + 2)).card := Finset.card_le_card hsub_prod
              _ = spP'.card * (Finset.Icc z₀ (z₀ + 2)).card := Finset.card_product _ _
              _ = spP'.card * 3 := by rw [Int.card_Icc]; congr 1; omega
          have hreal : (actP'.card : ℝ) ≤ (spP'.card : ℝ) * 3 := by exact_mod_cast hnat
          linarith only [hreal]
        have h22 : 22 * H ≤ P'.2 := by
          have hP'R : H ^ 8 ≤ P'.2 := by rw [hHT]; exact hPlater P' hP'
          have h22_7 : (22 : ℝ) ≤ H ^ 7 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by exact hH_two : (2 : ℝ) ≤ H) 7)
          calc 22 * H ≤ H ^ 7 * H := mul_le_mul_of_nonneg_right h22_7 hH_pos1.le
            _ = H ^ 8 := by ring
            _ ≤ P'.2 := hP'R
        have hsp_le : (spP'.card : ℝ) ≤ C_sph * (P'.2 / H) ^ 2 := by
          refine hSph v.1 H P'.1 P'.2 spP' hH_pos1 h22 fun c hc => ?_
          obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.1 hc
          have h1 := (Finset.mem_filter.1 hidx).2
          exact h1.trans (by linarith only [hH_pos1])
        calc (actP'.card : ℝ) ≤ 3 * (spP'.card : ℝ) := hact_le
          _ ≤ 3 * (C_sph * (P'.2 / H) ^ 2) := mul_le_mul_of_nonneg_left hsp_le (by norm_num)
          _ = 3 * C_sph * (P'.2 / H) ^ 2 := by ring
      rw [← Finset.mul_sum]
      have hH_25_30 : H ^ (-(1 : ℝ) / 25) ≤ (HOf m) ^ (-(1 : ℝ) / 30) := by
        rw [show H = HOf m by dsimp [H]; rw [hsm]]
        exact Real.rpow_le_rpow_of_exponent_le (by dsimp [HOf]; exact one_le_pow₀ (by norm_num)) (by norm_num)
      calc C_L1 * C_unif * C_wide * H ^ 2 * H ^ (-(1 : ℝ) / 25) *
            ∑ idx ∈ activeIdxA H v P_grp, ((P_later_s.filter (fun P' => |‖(cubeCenterA H v idx).1 - P'.1‖ - P'.2| ≤ 10 * H)).card : ℝ)
          ≤ C_L1 * C_unif * C_wide * H ^ 2 * H ^ (-(1 : ℝ) / 25) * ∑ P' ∈ P_later, 3 * C_sph * (P'.2 / H) ^ 2 :=
            mul_le_mul_of_nonneg_left hdouble (by positivity)
        _ = C_L1 * C_unif * C_wide * (3 * C_sph) * H ^ (-(1 : ℝ) / 25) * ∑ P' ∈ P_later, P'.2 ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun P' _ => ?_
            rw [div_pow]; field_simp [hH_pos1.ne']
        _ ≤ C_L1 * C_unif * C_wide * (3 * C_sph + 1) * (HOf m) ^ (-(1 : ℝ) / 30) * ∑ P' ∈ P_later, P'.2 ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            have h1 : 3 * C_sph ≤ 3 * C_sph + 1 := by linarith only
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hH_25_30 (by positivity) (by positivity)
    · rw [if_neg hsm]; simp [hsm]
  · dsimp [h_new]
    rw [if_neg hjs, if_neg (by omega : j - 1 ≠ s + 1)]
    exact hL1_prev j hj1 (by omega)

set_option maxHeartbeats 1800000 in
private lemma step23_sum_L2_and_cap
    (ch : List ℕ)
    (m s e_top : ℕ)
    (v : Param 3)
    (P_grp P_later : Finset (Param 3))
    (h_prev : ℕ → Param 3 → ℝ → Space 3 → ℂ)
    (h_cube : ((Fin 3 → ℤ) × ℤ) → Param 3 → ℝ → Space 3 → ℂ)
    (N_min : ℕ)
    (C_rad2J C_init C_kill_M C_kill_tail C_L2 B_all : ℝ) :
    let eOf : ℕ → ℕ := fun s => if hs : s < ch.length then ch[s] else e_top
    let HOf : ℕ → ℝ := fun s => (2 : ℝ) ^ (eOf s)
    let AOf : ℕ → ℝ := fun s =>
      if s < m then (HOf s) ^ ((1 : ℝ) / 2)
      else (HOf m) ^ ((1 - (1 : ℝ) / 10 ^ 16) / 2)
    let KOf : ℕ → ℝ := fun s => (HOf s) ^ ((1 : ℝ) / 10 ^ 7)
    let epsOf : ℕ → ℝ := fun s => (HOf s) ^ (-(1 : ℝ) / 10 ^ 8)
    let H := HOf (s + 1)
    let A := AOf (s + 1)
    let K := KOf (s + 1)
    let lam_exp : ℝ := (82 + 4 : ℝ) / (2 * 1000000000 : ℝ)
    let P_later_s : Finset (Param 3) := if s + 1 = m then P_later else ∅
    let h_new : ℕ → Param 3 → ℝ → Space 3 → ℂ := fun j =>
      if j = s + 1 then fun P => h_cube (cubeIdxA H v P) P else h_prev j
    let C_kill_tot : ℝ := 2
    ∀
    (hch_len : ch.length = m + 1)
    (hs1 : s + 1 ≤ m)
    (hs1_lt : s + 1 < ch.length)
    (heOf_m : eOf m = e_top)
    (hH_pos1 : 0 < H)
    (hH_ge1 : 1 ≤ H)
    (hA_pos1 : 0 < A)
    (hK_pos1 : 0 < K)
    (hA_hi : A ≤ H ^ ((1 : ℝ) / 2))
    (hH_eq_ch : H = (2 : ℝ) ^ (ch[s + 1] : ℕ))
    (hval : IsValidChainM e_top ch)
    (hCubeFrost : (∀ (s : ℕ) (hs : s + 1 < ch.length) (idx : (Fin 3 → ℤ) × ℤ),
          let H : ℝ := (2 : ℝ) ^ (ch[s + 1] : ℕ)
          ((P_grp.filter (fun P => P ∈ paramCube H v idx)).card : ℝ) ≤ H ^ (1 + (1 : ℝ) / 100000) ∧
          FrostmanBallBound (H ^ ((1 : ℝ) / 100000)) H (P_grp.filter (fun P => P ∈ paramCube H v idx))))
    (hCrad2J : 1 ≤ C_rad2J)
    (hCinit : 1 ≤ C_init)
    (hCL2 : 0 < C_L2)
    (hCkm : 0 < C_kill_M)
    (hCkt : 0 < C_kill_tail)
    (hBall_absorb : (∀ e : ℕ, N_min ≤ e → B_all ≤ ((2 : ℝ) ^ e) ^ ((1 : ℝ) / 10 ^ 20)))
    (hB_1e6 : (1000000 : ℝ) ≤ B_all)
    (hB_L2 : C_L2 * (2 : ℝ) ^ (4 * J_step) * (C_rad2J * C_init + 16) ≤ B_all)
    (hB_km : C_kill_M ≤ B_all)
    (hB_kt : C_kill_tail * (2 : ℝ) ^ (2 * J_step) * (Real.sqrt (C_rad2J * C_init) + 1) ≤ B_all)
    (hH_ge_N : N_min ≤ eOf (s + 1))
    (hL2_prev : (∀ j, 1 ≤ j → j ≤ s →
          ∑ idx ∈ activeIdxA (HOf j) v P_grp,
            (∫ p : Metric.sphere (0 : Space 3) 1 × ℝ,
              ‖∑ P ∈ P_grp.filter (fun P => P ∈ paramCube (HOf j) v idx),
                Assembly3DProp63L1.polarDensity P (h_prev j P) p‖ ^ 2
                ∂((volume : Measure (Space 3)).toSphere.prod volume)) ≤
          (1 + (HOf j) ^ (-2 : ℤ)) *
            ∑ c ∈ activeIdxA (HOf (j - 1)) v P_grp,
              (∫ p : Metric.sphere (0 : Space 3) 1 × ℝ,
                ‖∑ P ∈ P_grp.filter (fun P => P ∈ paramCube (HOf (j - 1)) v c),
                  Assembly3DProp63L1.polarDensity P (h_prev (j - 1) P) p‖ ^ 2
                  ∂((volume : Measure (Space 3)).toSphere.prod volume)) +
          (HOf j) ^ (-(10 : ℤ)) * ∑ P ∈ P_grp, P.2 ^ 2))
    (hS_prev_A : ∀ P ∈ P_grp,
          S_norm_sq (2 * J_step) A (h_prev s P) ≤ (C_rad2J * C_init) * H ^ ((1 : ℝ) / 10 ^ 10))
    (h1HA2_le : 1 + H / A ^ 2 ≤ 2 * H ^ ((1 : ℝ) / 10 ^ 16))
    (hcube_spec : ∀ idx (hidx : idx ∈ activeIdxA H v P_grp),
          let S_par := P_grp.filter (fun P => P ∈ paramCube H v idx)
          (∀ P ∈ S_par, ∀ P' ∈ P_later_s,
            |‖P.1 - P'.1‖ - P'.2| ≤ 4 * H →
            |P'.2 - P.2 - ‖P'.1 - P.1‖| ≤ H ^ ((1 : ℝ) / 19) →
            ∀ ρ : ℝ, ∀ w ∈ unitSphere 3,
              ‖w - ‖P'.1 - P.1‖⁻¹ • (P.1 - P'.1)‖ ≤ 2 * H / Real.sqrt ‖P'.1 - P.1‖ →
              ‖h_cube idx P ρ w‖ ≤
                C_kill_M * K ^ ((3 : ℤ) - (M_step : ℤ)) * 4 +
                C_kill_tail * K ^ ((3 : ℤ) - 4 * (J_step : ℤ)) *
                  A * (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (S_norm_sq (2 * J_step) A (h_prev s P))) ∧
((∫ p : Metric.sphere (0 : Space 3) 1 × ℝ,
              ‖∑ P ∈ S_par, Assembly3DProp63L1.polarDensity P (h_cube idx P) p‖ ^ 2
                ∂((volume : Measure (Space 3)).toSphere.prod volume)) ≤
            (1 + H ^ (-2 : ℤ)) * ∑ c ∈ S_par.image (cubeIdxA (HOf s) v),
              (∫ p : Metric.sphere (0 : Space 3) 1 × ℝ,
                ‖∑ P ∈ S_par.filter (fun P => cubeIdxA (HOf s) v P = c),
                  Assembly3DProp63L1.polarDensity P (h_prev s P) p‖ ^ 2
                  ∂((volume : Measure (Space 3)).toSphere.prod volume)) +
            C_L2 * (1 + H ^ 2) * (S_par.card : ℝ) *
              ∑ P ∈ S_par, P.2 ^ 2 *
                (K ^ (-(2 * M_step : ℤ)) * 16 +
                 K ^ (-(8 * J_step : ℤ)) * (1 + H / A ^ 2) ^ (4 * J_step) *
                   S_norm_sq (2 * J_step) A (h_prev s P)))),
      (∀ j, 1 ≤ j → j ≤ (s + 1) →
          ∑ idx ∈ activeIdxA (HOf j) v P_grp,
            (∫ p : Metric.sphere (0 : Space 3) 1 × ℝ,
              ‖∑ P ∈ P_grp.filter (fun P => P ∈ paramCube (HOf j) v idx),
                Assembly3DProp63L1.polarDensity P (h_new j P) p‖ ^ 2
                ∂((volume : Measure (Space 3)).toSphere.prod volume)) ≤
          (1 + (HOf j) ^ (-2 : ℤ)) *
            ∑ c ∈ activeIdxA (HOf (j - 1)) v P_grp,
              (∫ p : Metric.sphere (0 : Space 3) 1 × ℝ,
                ‖∑ P ∈ P_grp.filter (fun P => P ∈ paramCube (HOf (j - 1)) v c),
                  Assembly3DProp63L1.polarDensity P (h_new (j - 1) P) p‖ ^ 2
                  ∂((volume : Measure (Space 3)).toSphere.prod volume)) +
          (HOf j) ^ (-(10 : ℤ)) * ∑ P ∈ P_grp, P.2 ^ 2) ∧
      (s + 1 = m → ∀ P ∈ P_grp, ∀ P' ∈ P_later,
          |‖P.1 - P'.1‖ - P'.2| ≤ 4 * (2 : ℝ) ^ e_top →
          |P'.2 - P.2 - ‖P'.1 - P.1‖| ≤ ((2 : ℝ) ^ e_top) ^ ((1 : ℝ) / 19) →
          ∀ ρ : ℝ, ∀ w ∈ unitSphere 3,
            ‖w - ‖P'.1 - P.1‖⁻¹ • (P.1 - P'.1)‖ ≤ 2 * (2 : ℝ) ^ e_top / Real.sqrt ‖P'.1 - P.1‖ →
            ‖h_new m P ρ w‖ ≤ C_kill_tot * ((2 : ℝ) ^ e_top) ^ (-(40 : ℤ))) := by
  intro eOf HOf AOf KOf epsOf H A K lam_exp P_later_s h_new C_kill_tot
  intro hch_len hs1 hs1_lt heOf_m hH_pos1 hH_ge1 hA_pos1 hK_pos1 hA_hi hH_eq_ch hval hCubeFrost hCrad2J
    hCinit hCL2 hCkm hCkt hBall_absorb hB_1e6 hB_L2 hB_km hB_kt hH_ge_N hL2_prev hS_prev_A h1HA2_le
    hcube_spec
  have hstep_ch := validChainM_step ch hval s hs1_lt
  constructor
  · -- Stepwise `L²` inequality for `j ≤ s + 1`
    intro j hj1 hj
    by_cases hjs : j = s + 1
    · subst hjs
      dsimp [h_new]
      simp only [if_pos rfl, Nat.add_sub_cancel, if_neg (Nat.ne_of_lt (Nat.lt_succ_self s))]
      -- Sum `(hcube_spec idx).2.2.2.2.2.2` over all `idx ∈ activeIdxA H v P_grp`!
      have hcube_L2 : ∀ idx ∈ activeIdxA H v P_grp,
          let S_par := P_grp.filter (fun P => P ∈ paramCube H v idx)
          (∫ p : Metric.sphere (0 : Space 3) 1 × ℝ,
            ‖∑ P ∈ S_par, Assembly3DProp63L1.polarDensity P (h_cube (cubeIdxA H v P) P) p‖ ^ 2
              ∂((volume : Measure (Space 3)).toSphere.prod volume)) ≤
          (1 + H ^ (-2 : ℤ)) * ∑ c ∈ S_par.image (cubeIdxA (HOf s) v),
            (∫ p : Metric.sphere (0 : Space 3) 1 × ℝ,
              ‖∑ P ∈ S_par.filter (fun P => cubeIdxA (HOf s) v P = c),
                Assembly3DProp63L1.polarDensity P (h_prev s P) p‖ ^ 2
                ∂((volume : Measure (Space 3)).toSphere.prod volume)) +
          H ^ (-(10 : ℤ)) * ∑ P ∈ S_par, P.2 ^ 2 := by
        intro idx hidx S_par
        have heq_f : (fun p => ‖∑ P ∈ S_par, Assembly3DProp63L1.polarDensity P (h_cube (cubeIdxA H v P) P) p‖ ^ 2) =
            fun p => ‖∑ P ∈ S_par, Assembly3DProp63L1.polarDensity P (h_cube idx P) p‖ ^ 2 := by
          ext p; congr 1; congr 1
          exact Finset.sum_congr rfl fun P hP => by
            rw [(mem_paramCube_iff_cubeIdxA hH_pos1 v P idx).1 (Finset.mem_filter.1 hP).2]
        rw [heq_f]
        refine ((hcube_spec idx hidx).2).trans (add_le_add le_rfl ?_)
        -- Bound the additive `L²` error by `H^(-10) * ∑ P ∈ S_par, P.2^2`!
        have hCF := (hCubeFrost s hs1_lt idx).1
        rw [← hH_eq_ch] at hCF
        have h1H2 : (1 + H ^ 2) * (S_par.card : ℝ) ≤ 2 * H ^ (3 + (1 : ℝ) / 100000) := by
          have h1 : 1 + H ^ 2 ≤ 2 * H ^ 2 := by have hsq1 : 1 ≤ H ^ 2 := one_le_pow₀ hH_ge1; linarith
          calc (1 + H ^ 2) * (S_par.card : ℝ) ≤ (2 * H ^ 2) * H ^ (1 + (1 : ℝ) / 100000) :=
                mul_le_mul h1 hCF (Nat.cast_nonneg _) (by positivity)
            _ = 2 * (H ^ (2 : ℝ) * H ^ (1 + (1 : ℝ) / 100000)) := by
                rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
            _ = 2 * H ^ (3 + (1 : ℝ) / 100000) := by rw [← Real.rpow_add hH_pos1]; congr 2; ring
        have hpt_err : ∀ P ∈ S_par,
            C_L2 * (1 + H ^ 2) * (S_par.card : ℝ) *
              (K ^ (-(2 * M_step : ℤ)) * 16 +
               K ^ (-(8 * J_step : ℤ)) * (1 + H / A ^ 2) ^ (4 * J_step) *
                 S_norm_sq (2 * J_step) A (h_prev s P)) ≤ H ^ (-(10 : ℤ)) := by
          intro P hP
          have hP_grp := (Finset.mem_filter.1 hP).1
          have h1HA_4J : (1 + H / A ^ 2) ^ (4 * J_step) ≤
              (2 : ℝ) ^ (4 * J_step) * H ^ ((4 * 1000000000 : ℝ) / 10 ^ 16) := by
            refine (pow_le_pow_left₀ (by positivity) h1HA2_le _).trans ?_
            rw [mul_pow, ← Real.rpow_natCast (H ^ ((1 : ℝ) / 10 ^ 16)) _, ← Real.rpow_mul hH_pos1.le]
            exact le_of_eq (by congr 2; unfold J_step; push_cast; ring)
          have hK1 : K ^ (-(2 * M_step : ℤ)) = H ^ (-(100 : ℝ)) := by
            dsimp [K, KOf]; rw [← Real.rpow_intCast (H ^ ((1 : ℝ) / 10 ^ 7)) _, ← Real.rpow_mul hH_pos1.le]
            congr 1; unfold M_step; push_cast; norm_num
          have hK2 : K ^ (-(8 * J_step : ℤ)) = H ^ (-(800 : ℝ)) := by
            dsimp [K, KOf]; rw [← Real.rpow_intCast (H ^ ((1 : ℝ) / 10 ^ 7)) _, ← Real.rpow_mul hH_pos1.le]
            congr 1; unfold J_step; push_cast; norm_num
          have hCL2_abs : C_L2 * (2 : ℝ) ^ (4 * J_step) * (C_rad2J * C_init + 16) ≤ H ^ ((1 : ℝ) / 10 ^ 20) :=
            hB_L2.trans (hBall_absorb (eOf (s + 1)) hH_ge_N)
          have hterm12 : K ^ (-(2 * M_step : ℤ)) * 16 +
              K ^ (-(8 * J_step : ℤ)) * (1 + H / A ^ 2) ^ (4 * J_step) * S_norm_sq (2 * J_step) A (h_prev s P) ≤
              (2 : ℝ) ^ (4 * J_step) * (C_rad2J * C_init + 16) * H ^ (-(50 : ℝ)) := by
            rw [hK1, hK2]
            have ha : H ^ (-(100 : ℝ)) * 16 ≤ 16 * H ^ (-(50 : ℝ)) := by
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH_ge1 (by norm_num)) (by norm_num)
            have hb : H ^ (-(800 : ℝ)) * (1 + H / A ^ 2) ^ (4 * J_step) * S_norm_sq (2 * J_step) A (h_prev s P) ≤
                (2 : ℝ) ^ (4 * J_step) * (C_rad2J * C_init) * H ^ (-(50 : ℝ)) := by
              calc _ ≤ H ^ (-(800 : ℝ)) * ((2 : ℝ) ^ (4 * J_step) * H ^ ((4 * 1000000000 : ℝ) / 10 ^ 16)) *
                    ((C_rad2J * C_init) * H ^ ((1 : ℝ) / 10 ^ 10)) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left h1HA_4J (by positivity)) (hS_prev_A P hP_grp)
                      (S_norm_sq_nonneg _ A hA_pos1.le _) (by positivity)
                _ = (2 : ℝ) ^ (4 * J_step) * (C_rad2J * C_init) *
                    (H ^ (-(800 : ℝ)) * H ^ ((4 * 1000000000 : ℝ) / 10 ^ 16) * H ^ ((1 : ℝ) / 10 ^ 10)) := by ring
                _ = (2 : ℝ) ^ (4 * J_step) * (C_rad2J * C_init) *
                    H ^ (-(800 : ℝ) + (4 * 1000000000 : ℝ) / 10 ^ 16 + (1 : ℝ) / 10 ^ 10) := by
                    rw [← Real.rpow_add hH_pos1, ← Real.rpow_add hH_pos1]
                _ ≤ (2 : ℝ) ^ (4 * J_step) * (C_rad2J * C_init) * H ^ (-(50 : ℝ)) :=
                    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH_ge1 (by norm_num))
                      (mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith : 0 ≤ C_init)))
            have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * J_step) := one_le_pow₀ (by norm_num)
            have ha2 : 16 * H ^ (-(50 : ℝ)) ≤ (2 : ℝ) ^ (4 * J_step) * 16 * H ^ (-(50 : ℝ)) := by
              calc 16 * H ^ (-(50 : ℝ)) = 1 * (16 * H ^ (-(50 : ℝ))) := (one_mul _).symm
                _ ≤ (2 : ℝ) ^ (4 * J_step) * (16 * H ^ (-(50 : ℝ))) :=
                    mul_le_mul_of_nonneg_right h2ge1 (by positivity)
                _ = (2 : ℝ) ^ (4 * J_step) * 16 * H ^ (-(50 : ℝ)) := by ring
            have hdist : (2 : ℝ) ^ (4 * J_step) * (C_rad2J * C_init + 16) * H ^ (-(50 : ℝ)) =
                (2 : ℝ) ^ (4 * J_step) * (C_rad2J * C_init) * H ^ (-(50 : ℝ)) +
                (2 : ℝ) ^ (4 * J_step) * 16 * H ^ (-(50 : ℝ)) := by ring
            linarith
          calc C_L2 * (1 + H ^ 2) * (S_par.card : ℝ) *
                (K ^ (-(2 * M_step : ℤ)) * 16 +
                 K ^ (-(8 * J_step : ℤ)) * (1 + H / A ^ 2) ^ (4 * J_step) * S_norm_sq (2 * J_step) A (h_prev s P))
              ≤ C_L2 * (2 * H ^ (3 + (1 : ℝ) / 100000)) *
                  ((2 : ℝ) ^ (4 * J_step) * (C_rad2J * C_init + 16) * H ^ (-(50 : ℝ))) := by
                rw [mul_assoc C_L2]
                exact mul_le_mul (mul_le_mul_of_nonneg_left h1H2 hCL2.le) hterm12 (by have hnn := S_norm_sq_nonneg (2 * J_step) A hA_pos1.le (h_prev s P); positivity) (by positivity)
            _ = (C_L2 * (2 : ℝ) ^ (4 * J_step) * (C_rad2J * C_init + 16)) * (2 * H ^ (3 + (1 : ℝ) / 100000) * H ^ (-(50 : ℝ))) := by ac_rfl
            _ ≤ H ^ ((1 : ℝ) / 10 ^ 20) * (H ^ ((1 : ℝ) / 10 ^ 20) * H ^ (3 + (1 : ℝ) / 100000) * H ^ (-(50 : ℝ))) := by
                have h2_le : (2 : ℝ) ≤ H ^ ((1 : ℝ) / 10 ^ 20) :=
                  (by linarith [hB_1e6] : (2 : ℝ) ≤ B_all).trans (hBall_absorb (eOf (s + 1)) hH_ge_N)
                exact mul_le_mul hCL2_abs
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_le (by positivity)) (by positivity))
                  (by positivity) (by positivity)
            _ = H ^ ((1 : ℝ) / 10 ^ 20 + (1 : ℝ) / 10 ^ 20 + (3 + (1 : ℝ) / 100000) + -(50 : ℝ)) := by
                rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hH_pos1, ← Real.rpow_add hH_pos1, ← Real.rpow_add hH_pos1]
            _ ≤ H ^ (-(10 : ℤ)) := by
                rw [← Real.rpow_intCast H (-10)]
                exact Real.rpow_le_rpow_of_exponent_le hH_ge1 (by norm_num)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun P hP => ?_
        calc C_L2 * (1 + H ^ 2) * (S_par.card : ℝ) * (P.2 ^ 2 * _)
            = (C_L2 * (1 + H ^ 2) * (S_par.card : ℝ) * _) * P.2 ^ 2 := by ring
          _ ≤ H ^ (-(10 : ℤ)) * P.2 ^ 2 := mul_le_mul_of_nonneg_right (hpt_err P hP) (sq_nonneg _)
      -- Sum `hcube_L2` over `idx ∈ activeIdxA H v P_grp` and apply `sum_active_child_cubes_eq`!
      refine (Finset.sum_le_sum hcube_L2).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hpart : P_grp = (activeIdxA H v P_grp).biUnion (fun idx => P_grp.filter (fun P => P ∈ paramCube H v idx)) := by
        ext P; simp only [Finset.mem_biUnion, Finset.mem_filter, activeIdxA, Finset.mem_image]
        constructor
        · intro hP; exact ⟨cubeIdxA H v P, ⟨P, hP, rfl⟩, hP, (mem_paramCube_iff_cubeIdxA hH_pos1 v P _).2 rfl⟩
        · rintro ⟨_, _, hP, _⟩; exact hP
      have hdisj : Set.PairwiseDisjoint (↑(activeIdxA H v P_grp))
          (fun idx => P_grp.filter (fun P => P ∈ paramCube H v idx)) := by
        intro i₁ _ i₂ _ hne
        refine Finset.disjoint_left.2 fun P h1 h2 => hne ?_
        have e1 := (mem_paramCube_iff_cubeIdxA hH_pos1 v P i₁).1 (Finset.mem_filter.1 h1).2
        have e2 := (mem_paramCube_iff_cubeIdxA hH_pos1 v P i₂).1 (Finset.mem_filter.1 h2).2
        rw [← e1, e2]
      have hsum_P2 : ∑ idx ∈ activeIdxA H v P_grp,
          ∑ P ∈ P_grp.filter (fun P => P ∈ paramCube H v idx), P.2 ^ 2 = ∑ P ∈ P_grp, P.2 ^ 2 := by
        rw [← Finset.sum_biUnion hdisj, ← hpart]
      have hab : eOf s ≤ eOf (s + 1) := by
        have he1 : eOf s = ch[s] := by dsimp [eOf]; rw [dif_pos (by omega)]
        have he2 : eOf (s + 1) = ch[s + 1] := by dsimp [eOf]; rw [dif_pos hs1_lt]
        rw [he1, he2]; omega
      have hchild_eq := sum_active_child_cubes_eq hab v P_grp (fun S =>
        ∫ p : Metric.sphere (0 : Space 3) 1 × ℝ,
          ‖∑ P ∈ S, Assembly3DProp63L1.polarDensity P (h_prev s P) p‖ ^ 2
            ∂((volume : Measure (Space 3)).toSphere.prod volume))
      rw [show (2 : ℝ) ^ eOf (s + 1) = H from rfl, show (2 : ℝ) ^ eOf s = HOf s from rfl] at hchild_eq
      rw [hsum_P2, hchild_eq]
    · dsimp [h_new]
      rw [if_neg hjs, if_neg (by omega : j - 1 ≠ s + 1)]
      exact hL2_prev j hj1 (by omega)
  · -- Top-step killed-cap bound when `s + 1 = m`
    intro hsm P hP P' hP' hD_sh hΔ_sm ρ w hw hw_cap
    have hHT : H = (2 : ℝ) ^ e_top := by dsimp [H, HOf]; rw [hsm, heOf_m]
    have hidx : cubeIdxA H v P ∈ activeIdxA H v P_grp := Finset.mem_image_of_mem _ hP
    have hP_in : P ∈ P_grp.filter (fun Q => Q ∈ paramCube H v (cubeIdxA H v P)) :=
      Finset.mem_filter.2 ⟨hP, (mem_paramCube_iff_cubeIdxA hH_pos1 v P _).2 rfl⟩
    have hP'_s : P' ∈ P_later_s := by dsimp [P_later_s]; rw [if_pos hsm]; exact hP'
    dsimp [h_new]; rw [if_pos hsm.symm]
    have h5 := (hcube_spec (cubeIdxA H v P) hidx).1 P hP_in P' hP'_s
      (by rwa [hHT]) (by rwa [hHT]) ρ w hw (by rwa [hHT])
    refine h5.trans ?_
    rw [← hHT]
    have hK_t1 : C_kill_M * K ^ ((3 : ℤ) - (M_step : ℤ)) * 4 ≤ H ^ (-(40 : ℤ)) := by
      have hCkm_le : C_kill_M ≤ H ^ ((1 : ℝ) / 10 ^ 20) :=
        hB_km.trans (hBall_absorb (eOf (s + 1)) hH_ge_N)
      have h4_le : (4 : ℝ) ≤ H ^ ((1 : ℝ) / 10 ^ 20) :=
        (by linarith [hB_1e6] : (4 : ℝ) ≤ B_all).trans (hBall_absorb (eOf (s + 1)) hH_ge_N)
      have hKp : K ^ ((3 : ℤ) - (M_step : ℤ)) = H ^ (((3 : ℝ) - 500000000) / 10 ^ 7) := by
        dsimp [K, KOf]; rw [← Real.rpow_intCast (H ^ ((1 : ℝ) / 10 ^ 7)) _, ← Real.rpow_mul hH_pos1.le]
        congr 1; unfold M_step; push_cast; ring
      rw [hKp, ← Real.rpow_intCast H (-40)]
      calc C_kill_M * H ^ (((3 : ℝ) - 500000000) / 10 ^ 7) * 4
          = (C_kill_M * 4) * H ^ (((3 : ℝ) - 500000000) / 10 ^ 7) := by ring
        _ ≤ (H ^ ((1 : ℝ) / 10 ^ 20) * H ^ ((1 : ℝ) / 10 ^ 20)) * H ^ (((3 : ℝ) - 500000000) / 10 ^ 7) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hCkm_le h4_le (by norm_num) (by positivity)) (by positivity)
        _ = H ^ ((1 : ℝ) / 10 ^ 20 + (1 : ℝ) / 10 ^ 20 + ((3 : ℝ) - 500000000) / 10 ^ 7) := by
            rw [← Real.rpow_add hH_pos1, ← Real.rpow_add hH_pos1]
        _ ≤ H ^ ((-40 : ℤ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hH_ge1 (by norm_num)
    have hK_t2 : C_kill_tail * K ^ ((3 : ℤ) - 4 * (J_step : ℤ)) *
        A * (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (S_norm_sq (2 * J_step) A (h_prev s P)) ≤
        H ^ (-(40 : ℤ)) := by
      have hCkt_le : C_kill_tail * (2 : ℝ) ^ (2 * J_step) * (Real.sqrt (C_rad2J * C_init) + 1) ≤
          H ^ ((1 : ℝ) / 10 ^ 20) :=
        hB_kt.trans (hBall_absorb (eOf (s + 1)) hH_ge_N)
      have h1HA_2J : (1 + H / A ^ 2) ^ (2 * J_step) ≤
          (2 : ℝ) ^ (2 * J_step) * H ^ ((2 * 1000000000 : ℝ) / 10 ^ 16) := by
        refine (pow_le_pow_left₀ (by positivity) h1HA2_le _).trans ?_
        rw [mul_pow, ← Real.rpow_natCast (H ^ ((1 : ℝ) / 10 ^ 16)) _, ← Real.rpow_mul hH_pos1.le]
        exact le_of_eq (by congr 2; unfold J_step; push_cast; ring)
      have hS_sq : Real.sqrt (S_norm_sq (2 * J_step) A (h_prev s P)) ≤
          (Real.sqrt (C_rad2J * C_init) + 1) * H ^ ((1 : ℝ) / (2 * 10 ^ 10)) := by
        refine (Real.sqrt_le_sqrt (hS_prev_A P hP)).trans ?_
        rw [Real.sqrt_mul (by positivity : 0 ≤ C_rad2J * C_init), Real.sqrt_eq_rpow (H ^ ((1 : ℝ) / 10 ^ 10)),
          ← Real.rpow_mul hH_pos1.le, show (1 : ℝ) / 10 ^ 10 * (1 / 2) = 1 / (2 * 10 ^ 10) by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hKp : K ^ ((3 : ℤ) - 4 * (J_step : ℤ)) = H ^ (((3 : ℝ) - 4 * 1000000000) / 10 ^ 7) := by
        dsimp [K, KOf]; rw [← Real.rpow_intCast (H ^ ((1 : ℝ) / 10 ^ 7)) _, ← Real.rpow_mul hH_pos1.le]
        congr 1; unfold J_step; push_cast; ring
      rw [hKp, ← Real.rpow_intCast H (-40)]
      calc C_kill_tail * H ^ (((3 : ℝ) - 4 * 1000000000) / 10 ^ 7) * A *
            (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (S_norm_sq (2 * J_step) A (h_prev s P))
          ≤ C_kill_tail * H ^ (((3 : ℝ) - 4 * 1000000000) / 10 ^ 7) * H ^ ((1 : ℝ) / 2) *
              ((2 : ℝ) ^ (2 * J_step) * H ^ ((2 * 1000000000 : ℝ) / 10 ^ 16)) *
              ((Real.sqrt (C_rad2J * C_init) + 1) * H ^ ((1 : ℝ) / (2 * 10 ^ 10))) := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hA_hi (by positivity)) h1HA_2J
              (by positivity) (by positivity)) hS_sq (Real.sqrt_nonneg _) (by positivity)
        _ = (C_kill_tail * (2 : ℝ) ^ (2 * J_step) * (Real.sqrt (C_rad2J * C_init) + 1)) *
            (H ^ (((3 : ℝ) - 4 * 1000000000) / 10 ^ 7) * H ^ ((1 : ℝ) / 2) *
              H ^ ((2 * 1000000000 : ℝ) / 10 ^ 16) * H ^ ((1 : ℝ) / (2 * 10 ^ 10))) := by ac_rfl
        _ ≤ H ^ ((1 : ℝ) / 10 ^ 20) *
            (H ^ (((3 : ℝ) - 4 * 1000000000) / 10 ^ 7) * H ^ ((1 : ℝ) / 2) *
              H ^ ((2 * 1000000000 : ℝ) / 10 ^ 16) * H ^ ((1 : ℝ) / (2 * 10 ^ 10))) :=
            mul_le_mul_of_nonneg_right hCkt_le (by positivity)
        _ = H ^ ((1 : ℝ) / 10 ^ 20 + ((3 : ℝ) - 4 * 1000000000) / 10 ^ 7 + (1 : ℝ) / 2 +
              (2 * 1000000000 : ℝ) / 10 ^ 16 + (1 : ℝ) / (2 * 10 ^ 10)) := by
            rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hH_pos1,
              ← Real.rpow_add hH_pos1, ← Real.rpow_add hH_pos1, ← Real.rpow_add hH_pos1]
        _ ≤ H ^ ((-40 : ℤ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hH_ge1 (by norm_num)
    dsimp [C_kill_tot]; linarith only [hK_t1, hK_t2]

set_option maxHeartbeats 4000000 in
/-- **Steps 2 & 3 Combined — Single-Group Chain Deletion & Top-Scale Wide-Contact Deletion**:
Runs the valid dyadic chain `ch` from `e_bot` up to `e_top` inside one radius group `P_grp`,
with wide-contact deletion against `P_later` at the top scale `T = 2^{e_top}`. -/
lemma prop_6_3_step2_3_single_group
    (hArch : ∀ (e₁ e₂ ν : Space 3),
      ‖e₁‖ = 1 → ‖e₂‖ = 1 → ‖ν‖ = 1 →
      inner ℝ e₁ e₂ = 0 → inner ℝ e₁ ν = 0 → inner ℝ e₂ ν = 0 →
      ∀ (f : Space 3 → ℂ), Continuous f →
        (∫ ω_sph : Metric.sphere (0 : Space 3) 1, f (ω_sph : Space 3) ∂(volume : Measure (Space 3)).toSphere) =
        ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          f (u • ν + Real.sqrt (1 - u ^ 2) • (Real.cos φ • e₁ + Real.sin φ • e₂)))
    (hChildDel : ∃ C_del : ℝ, 0 < C_del ∧
      ∀ {ι : Type} [DecidableEq ι]
        (H N A η₀ γ κ τ : ℝ) (P_star : Param 3)
        (Y : Finset (Param 3)) (Θ : Finset (Space 3))
        (childOf : Param 3 → ι)
        (e₁ e₂ : Space 3 → Space 3),
        2 ≤ H →
        0 < η₀ → η₀ ≤ 1 / 100000 →
        0 < γ → γ ≤ 1 / 100000 →
        0 < κ → κ ≤ 1 / 100000 →
        0 ≤ τ → τ ≤ 1 / 100000 →
        H ^ ((1 - τ) / 2) ≤ A → A ≤ H ^ ((1 : ℝ) / 2) →
        0 ≤ N → N ≤ H ^ (1 + η₀) →
        (∀ P ∈ Y, euclidParamNorm (P - P_star) < 4 * H) →
        (Y.card : ℝ) ≤ N →
        FrostmanBallBound (H ^ η₀) H Y →
        (∀ P ∈ Y, ∀ Q ∈ Y, childOf P ≠ childOf Q → H ^ (1 - 4 * γ) ≤ euclidParamNorm (P - Q)) →
        (∀ θ ∈ Θ, θ ∈ unitSphere 3) →
        IsSeparated (1 / A) Θ →
        (∀ θ ∈ Θ, ‖e₁ θ‖ = 1 ∧ ‖e₂ θ‖ = 1 ∧
          (∀ v : Space 3, v = (inner ℝ v (e₁ θ)) • e₁ θ + (inner ℝ v (e₂ θ)) • e₂ θ + (inner ℝ v θ) • θ)) →
        let K2 : ℝ := H ^ (2 * κ)
        let qIdx : Param 3 → Space 3 → Fin 3 → ℤ := fun P θ j =>
          match j with
          | 0 => Int.floor (piProj θ (P - P_star) / K2)
          | 1 => Int.floor (inner ℝ (P.1 - P_star.1) (e₁ θ) / (A * K2))
          | 2 => Int.floor (inner ℝ (P.1 - P_star.1) (e₂ θ) / (A * K2))
        let bigBox : Space 3 → (Fin 3 → ℤ) → Finset (Param 3) := fun θ q =>
          Y.filter (fun P => ∀ j : Fin 3, |qIdx P θ j - q j| ≤ 50)
        ∀ (c_star : Space 3 → (Fin 3 → ℤ) → ι),
          (∀ θ ∈ Θ, ∀ q : Fin 3 → ℤ, ∀ c : ι,
            ((bigBox θ q).filter (fun P => childOf P = c)).card ≤
            ((bigBox θ q).filter (fun P => childOf P = c_star θ q)).card) →
          (((Y ×ˢ Θ).filter (fun p =>
            ∃ q : Fin 3 → ℤ,
              (∀ j : Fin 3, |qIdx p.1 p.2 j - q j| ≤ 12) ∧
              childOf p.1 ≠ c_star p.2 q)).card : ℝ) ≤
            C_del * N * H ^ ((9 : ℝ) / 10))
    (hSphCount : ∃ C_sph : ℝ, 0 < C_sph ∧
      ∀ (v_sp : Space 3) (T : ℝ) (Y : Space 3) (R : ℝ) (I : Finset (Fin 3 → ℤ)),
        0 < T → 22 * T ≤ R →
        (∀ idx ∈ I,
          let x₀ : Space 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
            (fun i => v_sp i + ((idx i : ℝ) + 1 / 2) * T)
          |‖x₀ - Y‖ - R| ≤ 20 * T) →
        (I.card : ℝ) ≤ C_sph * (R / T) ^ 2)
    (hWideDel : ∃ C_wide : ℝ, 0 < C_wide ∧
      ∀ (T A : ℝ) (X : Finset (Param 3)) (Θ : Finset (Space 3))
        (B : ℕ) (ω_list : Fin B → Space 3) (s_list : Fin B → ℝ),
        2 ≤ T →
        T ^ ((49 : ℝ) / 100) ≤ A → A ≤ T ^ ((1 : ℝ) / 2) →
        (∀ Q ∈ X, Q ∈ paramBall 0 (4 * T)) →
        FrostmanBallBound (4 * T ^ ((1 : ℝ) / 100)) (20 * T) X →
        (∀ θ ∈ Θ, θ ∈ unitSphere 3) →
        IsSeparated (1 / A) Θ →
        (∀ j : Fin B, ω_list j ∈ unitSphere 3) →
        (((X ×ˢ Θ).filter (fun p =>
          ∃ j : Fin B, ‖ω_list j - p.2‖ ≤ 20 / A ∧
            |piProj (ω_list j) p.1 - s_list j| ≤ T ^ ((1 : ℝ) / 16))).card : ℝ) ≤
          C_wide * A ^ 2 * T ^ (-(1 : ℝ) / 25) * ((X.card : ℝ) + (B : ℝ)))
    (hMaxSep : ∀ (A : ℝ), 2 ≤ A → ∃ Θ : Finset (Space 3), IsMaximalSeparated (1 / A) Θ)
    (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀) :
    ∃ (N_min : ℕ) (C_unif C_kill_tot C_L1_grp C_L1_wide C_L2_err : ℝ),
      2000000000000000000 ≤ N_min ∧ 1 ≤ C_unif ∧
      0 < C_kill_tot ∧ 0 < C_L1_grp ∧ 0 < C_L1_wide ∧ 0 < C_L2_err ∧
      ∀ (e_bot e_lo e_top : ℕ) (ch : List ℕ) (hne : ch ≠ []) (v : Param 3)
        (P_grp P_later : Finset (Param 3))
        (h_amp : Param 3 → ℝ → Space 3 → ℂ),
        N_min ≤ e_bot → 20 * e_bot ≤ e_lo → e_lo < e_top →
        e_top * (10 ^ 16 - 1) ≤ e_lo * 10 ^ 16 →
        IsValidChainM e_top ch →
        ch.head hne = e_bot → ch.getLast hne = e_top → 2 ≤ ch.length →
        (∀ P ∈ P_grp, (2 : ℝ) ^ e_lo ≤ P.2 ∧ P.2 < (2 : ℝ) ^ e_top) →
        (∀ P' ∈ P_later, ((2 : ℝ) ^ e_top) ^ 8 ≤ P'.2) →
        (∀ (s : ℕ) (hs : s + 1 < ch.length) (idx : (Fin 3 → ℤ) × ℤ),
          let H : ℝ := (2 : ℝ) ^ (ch[s + 1] : ℕ)
          ((P_grp.filter (fun P => P ∈ paramCube H v idx)).card : ℝ) ≤ H ^ (1 + (1 : ℝ) / 100000) ∧
          FrostmanBallBound (H ^ ((1 : ℝ) / 100000)) H (P_grp.filter (fun P => P ∈ paramCube H v idx))) →
        (∀ (s : ℕ) (hs : s + 1 < ch.length),
          ∀ P ∈ P_grp, ∀ Q ∈ P_grp,
            cubeIdxA ((2 : ℝ) ^ (ch[s] : ℕ)) v P ≠ cubeIdxA ((2 : ℝ) ^ (ch[s] : ℕ)) v Q →
            ((2 : ℝ) ^ (ch[s] : ℕ)) ^ (1 - (1 : ℝ) / 10 ^ 9) ≤ euclidParamNorm (P - Q)) →
        (∀ idx : (Fin 3 → ℤ) × ℤ,
          FrostmanBallBound (4 * ((2 : ℝ) ^ e_top) ^ ((1 : ℝ) / 100)) (20 * (2 : ℝ) ^ e_top)
            (P_grp.filter (fun P => P ∈ paramCube ((2 : ℝ) ^ e_top) v idx))) →
        (∀ P ∈ P_grp, ∀ ρ ∉ Icc c₀ C₀, ∀ u, h_amp P ρ u = 0) →
        (∀ P ∈ P_grp, Assembly3DProp63L1.HasAmpBoundJ (2 * J_step) (((2 : ℝ) ^ e_bot) ^ ((1 : ℝ) / 2)) 1 (h_amp P)) →
        ∃ h_final : Param 3 → ℝ → Space 3 → ℂ,
          (∀ P ∈ P_grp, ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h_final P p.1 p.2) ∧
            (∀ ρ ∉ Icc (c₀ / 2) (2 * C₀), ∀ u, h_final P ρ u = 0)) ∧
          (∀ P ∈ P_grp, Assembly3DProp63L1.HasAmpBoundJ 82
            (((2 : ℝ) ^ e_top) ^ ((1 - (1 : ℝ) / 10 ^ 16) / 2)) C_unif (h_final P)) ∧
          (∀ P ∈ P_grp, ∀ P' ∈ P_later,
            |‖P.1 - P'.1‖ - P'.2| ≤ 4 * (2 : ℝ) ^ e_top →
            |P'.2 - P.2 - ‖P'.1 - P.1‖| ≤ ((2 : ℝ) ^ e_top) ^ ((1 : ℝ) / 19) →
            ∀ ρ : ℝ, ∀ w ∈ unitSphere 3,
              ‖w - ‖P'.1 - P.1‖⁻¹ • (P.1 - P'.1)‖ ≤ 2 * (2 : ℝ) ^ e_top / Real.sqrt ‖P'.1 - P.1‖ →
              ‖h_final P ρ w‖ ≤ C_kill_tot * ((2 : ℝ) ^ e_top) ^ (-(40 : ℤ))) ∧
          (∑ P ∈ P_grp,
              eLpNorm (fun x =>
                Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_amp P)) x -
                Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_final P)) x) 1 volume ≤
            ENNReal.ofReal (C_L1_grp * ((2 : ℝ) ^ e_bot) ^ (-(1 : ℝ) / 10 ^ 9) * (∑ P ∈ P_grp, P.2 ^ 2) +
              C_L1_wide * ((2 : ℝ) ^ e_top) ^ (-(1 : ℝ) / 30) * (∑ P' ∈ P_later, P'.2 ^ 2))) ∧
          (∑ idx ∈ activeIdxA ((2 : ℝ) ^ e_top) v P_grp,
              (eLpNorm (fun p =>
                ∑ P ∈ P_grp.filter (fun P => P ∈ paramCube ((2 : ℝ) ^ e_top) v idx),
                  Assembly3DProp63L1.polarDensity P (h_final P) p)
                2 ((volume : Measure (Space 3)).toSphere.prod volume)) ^ (2 : ℕ) ≤
            ENNReal.ofReal (C_L2_err * ∑ P ∈ P_grp, P.2 ^ 2) +
            ENNReal.ofReal 4 *
              ∑ idx ∈ activeIdxA ((2 : ℝ) ^ e_bot) v P_grp,
                (eLpNorm (fun p =>
                  ∑ P ∈ P_grp.filter (fun P => P ∈ paramCube ((2 : ℝ) ^ e_bot) v idx),
                    Assembly3DProp63L1.polarDensity P (h_amp P) p)
                  2 ((volume : Measure (Space 3)).toSphere.prod volume)) ^ (2 : ℕ)) := by
  obtain ⟨radExt, radExtSp, C_rad82, C_rad2J, C_SJ, C_m, C_err, C_kill_M, C_kill_tail,
    C_L1, C_L2, C_del, C_wide,
    hCrad82, hCrad2J, hCSJ, hCm, hCerr, hCkm, hCkt, hCL1, hCL2, hCdel, hCwide,
    hrad_sph, hrad_idemp, hrad_cd, hrad_zero, hrad82_amp, hrad2J_S, hSingle⟩ :=
    single_parent_cube_step hArch hChildDel hWideDel hMaxSep c₀ C₀ hc₀ hc₀C₀
  obtain ⟨C_init, hCinit, hInitS⟩ := S_norm_sq_le_of_hasAmpBoundJ c₀ C₀ hc₀ hc₀C₀ (2 * J_step)
  obtain ⟨C_sph, hCsph, hSph⟩ := hSphCount
  -- Universal constants
  let C_unif : ℝ := C_rad82 * ((2 : ℝ) ^ (2 * 82 + 3) * C_m ^ 82)
  have hCunif_ge1 : 1 ≤ C_unif := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * 82 + 3) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ C_m ^ 82 := one_le_pow₀ hCm
    dsimp [C_unif]; nlinarith
  let lam_exp : ℝ := (82 + 4 : ℝ) / (2 * 1000000000 : ℝ)
  let C_kill_tot : ℝ := 2
  let C_L1_grp : ℝ := 100 * C_L1 * (C_unif + 1) * (C_del + C_wide + 1) + 10
  let C_L1_wide : ℝ := 100 * C_L1 * C_unif * C_wide * (3 * C_sph + 1) + 10
  let C_L2_err : ℝ := 16
  obtain ⟨N_min, B_all, M_SJ, hNmin_2e20, hNmin_MSJ, hBSJ_le, hBall_absorb,
      hB_c0, hB_C0, hB_err, hB_km, hB_kt, hB_L2, hB_1e6⟩ :
      ∃ (N_min : ℕ) (B_all : ℝ) (M_SJ : ℕ),
        200000000000000000000 ≤ N_min ∧
        10 ^ 20 * M_SJ ≤ N_min ∧
        C_SJ * (2 : ℝ) ^ (8 * J_step) ≤ (2 : ℝ) ^ M_SJ ∧
        (∀ e : ℕ, N_min ≤ e → B_all ≤ ((2 : ℝ) ^ e) ^ ((1 : ℝ) / 10 ^ 20)) ∧
        12 / c₀ ≤ B_all ∧
        4 / C₀ ≤ B_all ∧
        C_err * (2 : ℝ) ^ 168 * 4 * (Real.sqrt (C_rad2J * C_init) + 1) ≤ B_all ∧
        C_kill_M ≤ B_all ∧
        C_kill_tail * (2 : ℝ) ^ (2 * J_step) * (Real.sqrt (C_rad2J * C_init) + 1) ≤ B_all ∧
        C_L2 * (2 : ℝ) ^ (4 * J_step) * (C_rad2J * C_init + 16) ≤ B_all ∧
        (1000000 : ℝ) ≤ B_all := by
    let B_SJ : ℝ := C_SJ * (2 : ℝ) ^ (8 * J_step) + 2
    let M_SJ : ℕ := Nat.ceil (Real.log B_SJ / Real.log 2) + 1
    have hBSJ_le : C_SJ * (2 : ℝ) ^ (8 * J_step) ≤ (2 : ℝ) ^ M_SJ := by
      have hpos : 0 < B_SJ := by dsimp [B_SJ]; positivity
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog : Real.log B_SJ / Real.log 2 ≤ (M_SJ : ℝ) := by
        dsimp [M_SJ]; push_cast; linarith [Nat.le_ceil (Real.log B_SJ / Real.log 2)]
      have h1 : B_SJ = (2 : ℝ) ^ (Real.log B_SJ / Real.log 2) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          mul_div_cancel₀ _ hlog2_pos.ne', Real.exp_log hpos]
      have h2 : (2 : ℝ) ^ (Real.log B_SJ / Real.log 2) ≤ (2 : ℝ) ^ (M_SJ : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
      rw [Real.rpow_natCast] at h2
      dsimp [B_SJ] at h1; linarith
    let t1 : ℝ := 12 / c₀
    let t2 : ℝ := 4 / C₀
    let t3 : ℝ := C_err * (2 : ℝ) ^ 168 * 4 * (Real.sqrt (C_rad2J * C_init) + 1) + 1
    let t4 : ℝ := C_kill_M
    let t5 : ℝ := C_kill_tail * (2 : ℝ) ^ (2 * J_step) * (Real.sqrt (C_rad2J * C_init) + 1)
    let t6 : ℝ := C_L2 * (2 : ℝ) ^ (4 * J_step) * (C_rad2J * C_init + 16)
    let t7 : ℝ := 1000000
    have hC0_pos : 0 < C₀ := lt_trans hc₀ hc₀C₀
    have ht1_nn : 0 ≤ t1 := by dsimp [t1]; positivity
    have ht2_nn : 0 ≤ t2 := by dsimp [t2]; positivity
    have ht3_nn : 0 ≤ t3 := by dsimp [t3]; positivity
    have ht4_nn : 0 ≤ t4 := by dsimp [t4]; positivity
    have ht5_nn : 0 ≤ t5 := by dsimp [t5]; positivity
    have ht6_nn : 0 ≤ t6 := by dsimp [t6]; exact mul_nonneg (mul_nonneg hCL2.le (by positivity)) (by linarith [mul_nonneg (by linarith : 0 ≤ C_rad2J) (by linarith : 0 ≤ C_init)])
    have ht7_nn : 0 ≤ t7 := by dsimp [t7]; norm_num
    let B_all : ℝ := t1 + t2 + t3 + t4 + t5 + t6 + t7 + 2
    have ht1 : t1 ≤ B_all := by dsimp [B_all]; linarith
    have ht2 : t2 ≤ B_all := by dsimp [B_all]; linarith
    have ht3 : t3 ≤ B_all := by dsimp [B_all]; linarith
    have ht4 : t4 ≤ B_all := by dsimp [B_all]; linarith
    have ht5 : t5 ≤ B_all := by dsimp [B_all]; linarith
    have ht6 : t6 ≤ B_all := by dsimp [B_all]; linarith
    have ht7 : t7 ≤ B_all := by dsimp [B_all]; linarith
    let K_all : ℕ := Nat.ceil (Real.log B_all / Real.log 2) + 1
    have hBall_le : B_all ≤ (2 : ℝ) ^ K_all := by
      have hpos : 0 < B_all := by dsimp [t7] at ht7; linarith
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog : Real.log B_all / Real.log 2 ≤ (K_all : ℝ) := by
        dsimp [K_all]; push_cast; linarith [Nat.le_ceil (Real.log B_all / Real.log 2)]
      have h1 : B_all = (2 : ℝ) ^ (Real.log B_all / Real.log 2) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          mul_div_cancel₀ _ hlog2_pos.ne', Real.exp_log hpos]
      have h2 : (2 : ℝ) ^ (Real.log B_all / Real.log 2) ≤ (2 : ℝ) ^ (K_all : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
      rw [Real.rpow_natCast] at h2; linarith
    let N_min : ℕ := 200000000000000000000 + 10 ^ 20 * M_SJ + 10 ^ 20 * K_all
    refine ⟨N_min, B_all, M_SJ,
      by dsimp [N_min]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _),
      by dsimp [N_min]; exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _),
      hBSJ_le,
      fun e he => ?_, ht1, ht2, by dsimp [t3] at ht3; linarith, ht4, ht5, ht6, ht7⟩
    have hKe : 10 ^ 20 * K_all ≤ e := Nat.le_trans (Nat.le_add_left _ _) he
    have h1 : (K_all : ℝ) ≤ (e : ℝ) * ((1 : ℝ) / 10 ^ 20) := by
      have hcast : (10 ^ 20 : ℝ) * (K_all : ℝ) ≤ (e : ℝ) := by exact_mod_cast hKe
      linarith
    calc B_all ≤ (2 : ℝ) ^ K_all := hBall_le
      _ = (2 : ℝ) ^ (K_all : ℝ) := (Real.rpow_natCast 2 K_all).symm
      _ ≤ (2 : ℝ) ^ ((e : ℝ) * ((1 : ℝ) / 10 ^ 20)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = ((2 : ℝ) ^ e) ^ ((1 : ℝ) / 10 ^ 20) := by rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  refine ⟨N_min, C_unif, C_kill_tot, C_L1_grp, C_L1_wide, C_L2_err,
    le_trans (by norm_num) hNmin_2e20, hCunif_ge1,
    by positivity, by dsimp [C_L1_grp]; positivity, by dsimp [C_L1_wide]; positivity, by positivity, ?_⟩
  intro e_bot e_lo e_top ch hne v P_grp P_later h_amp
    hebot h20elo helotop htau hval hhead hlast hlen2 hPrad hPlater
    hCubeFrost hChildSep hTopFrost hh_supp hh_amp
  set m : ℕ := ch.length - 1
  have hm_pos : 1 ≤ m := by omega
  have hch_len : ch.length = m + 1 := by omega
  -- Helper index function `eOf s := ch[s]` (capped at `e_top` for `s > m`)
  let eOf : ℕ → ℕ := fun s => if hs : s < ch.length then ch[s] else e_top
  have heOf_0 : eOf 0 = e_bot := by
    dsimp [eOf]; rw [dif_pos (by omega)]
    have h1 := List.head_eq_getElem hne
    rw [← h1]; exact hhead
  have heOf_m : eOf m = e_top := by
    dsimp [eOf]; rw [dif_pos (by omega)]
    have h1 := List.getLast_eq_getElem hne
    rw [← h1]; exact hlast
  have heOf_ge : ∀ s ≤ m, e_bot ≤ eOf s ∧ eOf s ≤ e_top := by
    intro s hs
    have hsl : s < ch.length := by omega
    dsimp [eOf]; rw [dif_pos hsl]
    have hgr := validChain_exp_growth e_top ch hval hne s hsl
    rw [hhead] at hgr
    exact ⟨by omega, hgr.2.2⟩
  have heOf_growth : ∀ s ≤ m, e_bot + s * (e_bot / 2000000000) ≤ eOf s := by
    intro s hs
    have hsl : s < ch.length := by omega
    dsimp [eOf]; rw [dif_pos hsl]
    have hgr := (validChain_exp_growth e_top ch hval hne s hsl).1
    rwa [hhead] at hgr
  let HOf : ℕ → ℝ := fun s => (2 : ℝ) ^ (eOf s)
  let AOf : ℕ → ℝ := fun s =>
    if s < m then (HOf s) ^ ((1 : ℝ) / 2)
    else (HOf m) ^ ((1 - (1 : ℝ) / 10 ^ 16) / 2)
  let KOf : ℕ → ℝ := fun s => (HOf s) ^ ((1 : ℝ) / 10 ^ 7)
  -- Scale monotonicity & doubling `2 * AOf s ≤ AOf (s + 1)` for `s < m`!
  have hH_pos : ∀ s, 0 < HOf s := fun s => by dsimp [HOf]; positivity
  have hH_ge_Nmin : ∀ s ≤ m, N_min ≤ eOf s := fun s hs => le_trans hebot (heOf_ge s hs).1
  have hA_ge1 : ∀ s ≤ m, 1 ≤ AOf s := by
    intro s hs; dsimp [AOf]; split_ifs <;>
      exact Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by norm_num)
  have hA_double : ∀ s, s < m → 2 * AOf s ≤ AOf (s + 1) := by
    intro s hs
    have hsl : s + 1 < ch.length := by omega
    have hst := validChainM_step ch hval s hsl
    have hes : eOf s = ch[s] := by dsimp [eOf]; rw [dif_pos (by omega)]
    have hes1 : eOf (s + 1) = ch[s + 1] := by dsimp [eOf]; rw [dif_pos hsl]
    dsimp [AOf]; rw [if_pos hs]
    have h1 : 2 * (HOf s) ^ ((1 : ℝ) / 2) = (2 : ℝ) ^ (1 + (eOf s : ℝ) / 2) := by
      dsimp [HOf]
      rw [← Real.rpow_natCast 2 (eOf s), ← Real.rpow_mul (by norm_num),
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      congr 2; ring
    rw [h1]
    split_ifs with hlt
    · dsimp [HOf]
      rw [← Real.rpow_natCast 2 (eOf (s + 1)), ← Real.rpow_mul (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [hes, hes1]
      have : (ch[s] : ℝ) + 1000000000 ≤ (ch[s + 1] : ℝ) := by exact_mod_cast hst.2.1
      linarith
    · have hsm : s + 1 = m := by omega
      dsimp [HOf]
      rw [← Real.rpow_natCast 2 (eOf m), ← Real.rpow_mul (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have he_m : eOf m = ch[s + 1] := by rw [← hsm]; exact hes1
      rw [hes, he_m]
      -- `ch[s] + ch[s] / 2*10^9 ≤ ch[s + 1]` and `ch[s + 1] * 999999998 ≤ ch[s] * 10^9`
      have hdiv : (ch[s] : ℝ) / 2000000000 - 1 ≤ ((ch[s] / 2000000000 : ℕ) : ℝ) := by
        have hnat := Nat.lt_mul_div_succ ch[s] (by norm_num : 0 < 2000000000)
        have hreal : (ch[s] : ℝ) < 2000000000 * (((ch[s] / 2000000000 : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
        linarith
      have hstep_r : (ch[s] : ℝ) + ((ch[s] / 2000000000 : ℕ) : ℝ) ≤ (ch[s + 1] : ℝ) := by exact_mod_cast hst.2.2.1
      have hbig_r : (2000000000000000000 : ℝ) ≤ (ch[s] : ℝ) := by exact_mod_cast hst.1
      have hup_r : (ch[s + 1] : ℝ) * 999999998 ≤ (ch[s] : ℝ) * 1000000000 := by exact_mod_cast hst.2.2.2.1
      linarith [hdiv, hstep_r, hbig_r, hup_r]
  -- Radial support tracking `r_lo_of s = c₀ - ∑_{j=1}^s K_j⁻¹`, `r_hi_of s = C₀ + ∑_{j=1}^s K_j⁻¹`
  let rShift : ℕ → ℝ := fun s => ∑ j ∈ Finset.Icc 1 s, (KOf j)⁻¹
  have hrShift_le : ∀ s ≤ m, rShift s ≤ min (c₀ / 4) (C₀ / 4) := by
    intro s hs
    have hsum_K : rShift s ≤ 2 * ((2 : ℝ) ^ e_bot) ^ (-(1 : ℝ) / 10 ^ 7) := by
      have h1 := validChain_neg_rpow_sum_le e_top ch hval hne ((1 : ℝ) / 10 ^ 7) (by norm_num)
      rw [hhead] at h1
      have hsub : rShift s ≤ ∑ j : Fin ch.length, ((2 : ℝ) ^ (ch[j.1] : ℕ)) ^ (-((1 : ℝ) / 10 ^ 7)) := by
        let emb : Finset.Icc 1 s → Fin ch.length := fun j => ⟨j.1, by have := (Finset.mem_Icc.1 j.2).2; omega⟩
        dsimp [rShift]
        calc ∑ j ∈ Finset.Icc 1 s, (KOf j)⁻¹
            = ∑ j ∈ (Finset.Icc 1 s).attach, ((2 : ℝ) ^ (ch[(emb j).1] : ℕ)) ^ (-((1 : ℝ) / 10 ^ 7)) := by
              rw [← Finset.sum_attach (Finset.Icc 1 s)]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hj_lt : j.1 < ch.length := by have := (Finset.mem_Icc.1 j.2).2; omega
              dsimp [KOf, HOf, eOf, emb]; rw [dif_pos hj_lt, Real.rpow_neg (by positivity)]
          _ ≤ ∑ j : Fin ch.length, ((2 : ℝ) ^ (ch[j.1] : ℕ)) ^ (-((1 : ℝ) / 10 ^ 7)) := by
              have hinj : Function.Injective emb := fun a b h => Subtype.ext (congr_arg Fin.val h)
              rw [← Finset.sum_image (f := fun j : Fin ch.length => ((2 : ℝ) ^ (ch[j.1] : ℕ)) ^ (-((1 : ℝ) / 10 ^ 7)))
                (fun a _ b _ h => hinj h)]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
                Real.rpow_nonneg (by positivity) _
      refine hsub.trans (h1.trans (le_of_eq ?_))
      congr 2; ring
    have hB := hBall_absorb e_bot hebot
    have h2bot_pos : (0 : ℝ) < (2 : ℝ) ^ e_bot := by positivity
    have h2bot_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ e_bot := one_le_pow₀ (by norm_num)
    have hprod_le : 2 * B_all * ((2 : ℝ) ^ e_bot) ^ (-(1 : ℝ) / 10 ^ 7) ≤ 1 := by
      have h1 : B_all ≤ ((2 : ℝ) ^ e_bot) ^ ((1 : ℝ) / 10 ^ 20) := hB
      have h2 : (2 : ℝ) ≤ ((2 : ℝ) ^ e_bot) ^ ((1 : ℝ) / 10 ^ 20) := by linarith [hB_1e6]
      calc 2 * B_all * ((2 : ℝ) ^ e_bot) ^ (-(1 : ℝ) / 10 ^ 7)
          ≤ ((2 : ℝ) ^ e_bot) ^ ((1 : ℝ) / 10 ^ 20) * ((2 : ℝ) ^ e_bot) ^ ((1 : ℝ) / 10 ^ 20) *
              ((2 : ℝ) ^ e_bot) ^ (-(1 : ℝ) / 10 ^ 7) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 (by linarith [hB_1e6]) (by positivity))
              (Real.rpow_nonneg h2bot_pos.le _)
        _ = ((2 : ℝ) ^ e_bot) ^ ((1 : ℝ) / 10 ^ 20 + (1 : ℝ) / 10 ^ 20 + -(1 : ℝ) / 10 ^ 7) := by
            rw [← Real.rpow_add h2bot_pos, ← Real.rpow_add h2bot_pos]
        _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h2bot_ge1 (by norm_num)
    have hc0_le : 12 / c₀ ≤ B_all := hB_c0
    have hC0_le : 4 / C₀ ≤ B_all := hB_C0
    have hC0_pos : 0 < C₀ := lt_trans hc₀ hc₀C₀
    refine le_min ?_ ?_
    · have h1 : 2 * (12 / c₀) * ((2 : ℝ) ^ e_bot) ^ (-(1 : ℝ) / 10 ^ 7) ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc0_le zero_le_two)
          (Real.rpow_nonneg h2bot_pos.le _)) hprod_le
      have h2 : 2 * ((2 : ℝ) ^ e_bot) ^ (-(1 : ℝ) / 10 ^ 7) ≤ c₀ / 12 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 12)]
        have h3 := mul_le_mul_of_nonneg_left h1 hc₀.le
        have heq : c₀ * (2 * (12 / c₀) * ((2 : ℝ) ^ e_bot) ^ (-(1 : ℝ) / 10 ^ 7)) =
            2 * ((2 : ℝ) ^ e_bot) ^ (-(1 : ℝ) / 10 ^ 7) * 12 := by field_simp [hc₀.ne']
        linarith
      linarith
    · have h1 : 2 * (4 / C₀) * ((2 : ℝ) ^ e_bot) ^ (-(1 : ℝ) / 10 ^ 7) ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC0_le zero_le_two)
          (Real.rpow_nonneg h2bot_pos.le _)) hprod_le
      have h2 : 2 * ((2 : ℝ) ^ e_bot) ^ (-(1 : ℝ) / 10 ^ 7) ≤ C₀ / 4 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
        have h3 := mul_le_mul_of_nonneg_left h1 hC0_pos.le
        have heq : C₀ * (2 * (4 / C₀) * ((2 : ℝ) ^ e_bot) ^ (-(1 : ℝ) / 10 ^ 7)) =
            2 * ((2 : ℝ) ^ e_bot) ^ (-(1 : ℝ) / 10 ^ 7) * 4 := by field_simp [hC0_pos.ne']
        linarith
      linarith
  -- Error budget `epsOf s := (HOf s)^(-1 / 10^8)` (satisfies `∑_{s=1}^m 5 * epsOf s ≤ 1 / 4`!)
  let epsOf : ℕ → ℝ := fun s => (HOf s) ^ (-(1 : ℝ) / 10 ^ 8)
  have heps_sum_le : ∑ s ∈ Finset.Icc 1 m, epsOf s ≤ 1 / 20 := by
    have h1 := validChain_neg_rpow_sum_le e_top ch hval hne ((1 : ℝ) / 10 ^ 8) (by norm_num)
    rw [hhead] at h1
    have hsub : ∑ s ∈ Finset.Icc 1 m, epsOf s ≤
        ∑ j : Fin ch.length, ((2 : ℝ) ^ (ch[j.1] : ℕ)) ^ (-((1 : ℝ) / 10 ^ 8)) := by
      let emb : Finset.Icc 1 m → Fin ch.length := fun j => ⟨j.1, by have := (Finset.mem_Icc.1 j.2).2; omega⟩
      have hinj : Function.Injective emb := fun a b h => Subtype.ext (congr_arg Fin.val h)
      calc ∑ s ∈ Finset.Icc 1 m, epsOf s
          = ∑ j ∈ (Finset.Icc 1 m).attach, ((2 : ℝ) ^ (ch[(emb j).1] : ℕ)) ^ (-((1 : ℝ) / 10 ^ 8)) := by
            rw [← Finset.sum_attach (Finset.Icc 1 m)]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hj_lt : j.1 < ch.length := by have := (Finset.mem_Icc.1 j.2).2; omega
            dsimp [epsOf, HOf, eOf, emb]; rw [dif_pos hj_lt, show -(1 : ℝ) / 10 ^ 8 = -((1 : ℝ) / 10 ^ 8) by ring]
        _ = ∑ j ∈ (Finset.Icc 1 m).attach.image emb, ((2 : ℝ) ^ (ch[j.1] : ℕ)) ^ (-((1 : ℝ) / 10 ^ 8)) :=
            (Finset.sum_image (f := fun j : Fin ch.length => ((2 : ℝ) ^ (ch[j.1] : ℕ)) ^ (-((1 : ℝ) / 10 ^ 8)))
              fun a _ b _ h => hinj h).symm
        _ ≤ ∑ j : Fin ch.length, ((2 : ℝ) ^ (ch[j.1] : ℕ)) ^ (-((1 : ℝ) / 10 ^ 8)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
              Real.rpow_nonneg (by positivity) _
    refine (hsub.trans h1).trans ?_
    have h2bot_ge : (2 : ℝ) ^ J_step ≤ (2 : ℝ) ^ e_bot :=
      pow_le_pow_right₀ (by norm_num) (le_trans (by unfold J_step; norm_num) (le_trans hNmin_2e20 hebot))
    have hle : ((2 : ℝ) ^ e_bot) ^ (-((1 : ℝ) / 10 ^ 8)) ≤ (2 : ℝ) ^ (-(10 : ℝ)) := by
      have h1 : ((2 : ℝ) ^ J_step) ^ (-((1 : ℝ) / 10 ^ 8)) = (2 : ℝ) ^ (-(10 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; unfold J_step; push_cast; norm_num
      rw [← h1]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) h2bot_ge (by norm_num)
    have h2m10 : 2 * (2 : ℝ) ^ (-(10 : ℝ)) ≤ 1 / 20 := by
      rw [Real.rpow_neg (by norm_num), show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    linarith
  -- Construct the step-by-step sequence `(h_seq, m_seq, e_seq)` by induction on `s ≤ m`!
  -- State structure for step `s ≤ m`
  have hbuild : ∀ s ≤ m,
      ∃ (h_seq : ℕ → Param 3 → ℝ → Space 3 → ℂ)
        (m_seq : ℕ → Param 3 → Space 3 → ℂ)
        (e_seq : ℕ → Param 3 → ℝ → Space 3 → ℂ),
        (∀ P ∈ P_grp, h_seq 0 P = radExt (h_amp P)) ∧
        (∀ j ≤ s, ∀ P ∈ P_grp,
          ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h_seq j P p.1 p.2) ∧
          (∀ ρ ∉ Icc (c₀ - rShift j) (C₀ + rShift j), ∀ u, h_seq j P ρ u = 0) ∧
          (∀ ρ u, radExt (h_seq j P) ρ u = h_seq j P ρ u) ∧
          (∀ ρ, ∀ u ∈ unitSphere 3, ‖h_seq j P ρ u‖ ≤ 1 + 5 * ∑ t ∈ Finset.Icc 1 j, epsOf t)) ∧
        (∀ j ≤ s, j < m → ∀ P ∈ P_grp,
          S_norm_sq (2 * J_step) (AOf j) (h_seq j P) ≤
            (C_SJ * (2 : ℝ) ^ (8 * J_step)) ^ j * (C_rad2J * C_init)) ∧
        (∀ j, 1 ≤ j → j ≤ s → ∀ P ∈ P_grp,
          ContDiff ℝ (∞ : WithTop ℕ∞) (m_seq j P) ∧
          (∀ u ∈ unitSphere 3, ‖m_seq j P u‖ ≤ 1) ∧
          (∀ l ≤ 82, ∀ u ∈ unitSphere 3, ‖iteratedFDeriv ℝ l (m_seq j P) u‖ ≤ C_m * (AOf j) ^ l) ∧
          (∀ ρ u, h_seq j P ρ u = m_seq j P u * h_seq (j - 1) P ρ u + e_seq j P ρ u) ∧
          Assembly3DProp63L1.HasAmpBoundJ 82 (AOf j) (epsOf j) (e_seq j P)) ∧
        -- Stepwise `L¹` cost
        (∀ j, 1 ≤ j → j ≤ s →
          ∑ P ∈ P_grp,
            eLpNorm (fun x =>
              Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_seq (j - 1) P)) x -
              Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_seq j P)) x) 1 volume ≤
          ENNReal.ofReal (
            (C_L1 * (1 + C_unif) * (C_del + C_wide + 1) * 16) * (HOf j) ^ (-(1 : ℝ) / 10 ^ 9) * (∑ P ∈ P_grp, P.2 ^ 2) +
            if j = m then (C_L1 * C_unif * C_wide * (3 * C_sph + 1)) * (HOf m) ^ (-(1 : ℝ) / 30) * (∑ P' ∈ P_later, P'.2 ^ 2) else 0)) ∧
        -- Stepwise `L²` inequality (real-valued integral form)
        (∀ j, 1 ≤ j → j ≤ s →
          ∑ idx ∈ activeIdxA (HOf j) v P_grp,
            (∫ p : Metric.sphere (0 : Space 3) 1 × ℝ,
              ‖∑ P ∈ P_grp.filter (fun P => P ∈ paramCube (HOf j) v idx),
                Assembly3DProp63L1.polarDensity P (h_seq j P) p‖ ^ 2
                ∂((volume : Measure (Space 3)).toSphere.prod volume)) ≤
          (1 + (HOf j) ^ (-2 : ℤ)) *
            ∑ c ∈ activeIdxA (HOf (j - 1)) v P_grp,
              (∫ p : Metric.sphere (0 : Space 3) 1 × ℝ,
                ‖∑ P ∈ P_grp.filter (fun P => P ∈ paramCube (HOf (j - 1)) v c),
                  Assembly3DProp63L1.polarDensity P (h_seq (j - 1) P) p‖ ^ 2
                  ∂((volume : Measure (Space 3)).toSphere.prod volume)) +
          (HOf j) ^ (-(10 : ℤ)) * ∑ P ∈ P_grp, P.2 ^ 2) ∧
        -- Top-step killed-cap bound (vacuous if `s < m`)
        (s = m → ∀ P ∈ P_grp, ∀ P' ∈ P_later,
          |‖P.1 - P'.1‖ - P'.2| ≤ 4 * (2 : ℝ) ^ e_top →
          |P'.2 - P.2 - ‖P'.1 - P.1‖| ≤ ((2 : ℝ) ^ e_top) ^ ((1 : ℝ) / 19) →
          ∀ ρ : ℝ, ∀ w ∈ unitSphere 3,
            ‖w - ‖P'.1 - P.1‖⁻¹ • (P.1 - P'.1)‖ ≤ 2 * (2 : ℝ) ^ e_top / Real.sqrt ‖P'.1 - P.1‖ →
            ‖h_seq m P ρ w‖ ≤ C_kill_tot * ((2 : ℝ) ^ e_top) ^ (-(40 : ℤ))) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨fun _ P => radExt (h_amp P), fun _ _ _ => 1, fun _ _ _ _ => 0,
        fun _ _ => rfl, ?_, ?_, fun _ h1 h0 => by omega, fun _ h1 h0 => by omega,
        fun _ h1 h0 => by omega, fun h0 => by omega⟩
      · intro j hj P hP
        have hj0 : j = 0 := Nat.le_zero.1 hj
        subst hj0
        have hr0 : rShift 0 = 0 := by simp [rShift]
        rw [hr0, sub_zero, add_zero]
        have hI0 : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hI0, Finset.sum_empty, mul_zero, add_zero]
        refine ⟨hrad_cd _ (hh_amp P hP).2,
          fun ρ hρ u => hrad_zero _ ρ (hh_supp P hP ρ hρ) u,
          fun ρ u => hrad_idemp (h_amp P) ρ u,
          fun ρ u hu => ?_⟩
        · dsimp only; rw [hrad_sph _ ρ u hu]
          have h0 := (hh_amp P hP).1 0 0 (Nat.zero_le _) ρ u hu
          simpa [iteratedDeriv_zero, norm_iteratedFDeriv_zero] using h0
      · intro j hj _ P hP
        have hj0 : j = 0 := Nat.le_zero.1 hj
        subst hj0; rw [pow_zero, one_mul]
        have hA0 : AOf 0 = ((2 : ℝ) ^ e_bot) ^ ((1 : ℝ) / 2) := by
          dsimp [AOf, HOf]; rw [if_pos (by omega), heOf_0]
        rw [hA0]
        have hS0 := hInitS (((2 : ℝ) ^ e_bot) ^ ((1 : ℝ) / 2)) (h_amp P)
          (Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by norm_num))
          (hh_supp P hP) (hh_amp P hP)
        have hSr := hrad2J_S (((2 : ℝ) ^ e_bot) ^ ((1 : ℝ) / 2)) (h_amp P)
          (Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by norm_num))
          (hh_amp P hP).2 ⟨c₀, C₀, hc₀, hc₀C₀, hh_supp P hP⟩
        exact hSr.trans (mul_le_mul_of_nonneg_left hS0 (by linarith))
    | succ s ih =>
      intro hs1
      obtain ⟨h_prev, m_prev, e_prev, h0_eq, hprops_prev, hS_prev, hrec_prev, hL1_prev, hL2_prev, _⟩ :=
        ih (by omega)
      -- Useful abbreviations for step `s + 1`
      set H := HOf (s + 1)
      set A := AOf (s + 1)
      set K := KOf (s + 1)
      have hs_lt_m : s < m := Nat.lt_of_succ_le hs1
      have hs1_lt : s + 1 < ch.length := by rw [hch_len]; exact Nat.succ_lt_succ hs_lt_m
      have hs_lt : s < ch.length := Nat.lt_trans (Nat.lt_succ_self s) hs1_lt
      have hH_ge_N : N_min ≤ eOf (s + 1) := hH_ge_Nmin (s + 1) hs1
      have hH_big : (2 : ℝ) ^ J_step ≤ H :=
        pow_le_pow_right₀ (by norm_num) (le_trans (by unfold J_step; norm_num) (le_trans hNmin_2e20 hH_ge_N))
      have hH_pos1 : 0 < H := hH_pos (s + 1)
      have hH_ge1 : 1 ≤ H := one_le_pow₀ (by norm_num)
      have hA_ge1' : 1 ≤ A := hA_ge1 (s + 1) hs1
      have hA_pos1 : 0 < A := by linarith
      have hK_pos1 : 0 < K := Real.rpow_pos_of_pos hH_pos1 _
      have hH_eq_ch : H = (2 : ℝ) ^ (ch[s + 1] : ℕ) := by dsimp [H, HOf, eOf]; rw [dif_pos hs1_lt]
      have hHs_eq_ch : HOf s = (2 : ℝ) ^ (ch[s] : ℕ) := by dsimp [HOf, eOf]; rw [dif_pos hs_lt]
      have hstep_ch := validChainM_step ch hval s hs1_lt
      have hA_lo : H ^ ((1 - (1 : ℝ) / 10 ^ 16) / 2) ≤ A := by
        dsimp [A, AOf]
        split_ifs with hlt
        · exact Real.rpow_le_rpow_of_exponent_le hH_ge1 (by norm_num)
        · have hsm : s + 1 = m := by omega
          dsimp [H]; rw [hsm]
      have hA_hi : A ≤ H ^ ((1 : ℝ) / 2) := by
        dsimp [A, AOf]
        split_ifs with hlt
        · exact le_rfl
        · have hsm : s + 1 = m := by omega
          dsimp [H]; rw [hsm]
          exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by norm_num)
      have hcK : 12 ≤ c₀ * K := by
        have hB := hBall_absorb (eOf (s + 1)) hH_ge_N
        have h12 : 12 / c₀ ≤ B_all := hB_c0
        have hK_ge : H ^ ((1 : ℝ) / 10 ^ 20) ≤ K :=
          Real.rpow_le_rpow_of_exponent_le hH_ge1 (by norm_num)
        have h1 : 12 / c₀ ≤ K := h12.trans (hB.trans hK_ge)
        exact (div_le_iff₀ hc₀).1 h1 |>.trans (le_of_eq (mul_comm K c₀))
      have hrShift_s := hrShift_le s (by omega)
      have hr_lo_ge : c₀ / 2 ≤ c₀ - rShift s := by linarith [le_trans hrShift_s (min_le_left _ _)]
      have hr_hi_le : C₀ + rShift s ≤ 2 * C₀ := by linarith [le_trans hrShift_s (min_le_right _ _)]
      have hr_lt : c₀ - rShift s < C₀ + rShift s := by
        have hr_nn : 0 ≤ rShift s := Finset.sum_nonneg fun j _ => inv_nonneg.2 (Real.rpow_nonneg (hH_pos j).le _)
        linarith
      -- Child separation `H^(1 - 4 / 10^9) ≤ euclidParamNorm (P - Q)` from `hChildSep` and `IsValidChainM`
      have hchild_sep_s : ∀ P ∈ P_grp, ∀ Q ∈ P_grp,
          cubeIdxA (HOf s) v P ≠ cubeIdxA (HOf s) v Q →
          H ^ (1 - 4 * ((1 : ℝ) / 10 ^ 9)) ≤ euclidParamNorm (P - Q) := by
        intro P hP Q hQ hne_c
        rw [hHs_eq_ch] at hne_c
        have h1 := hChildSep s hs1_lt P hP Q hQ hne_c
        refine le_trans ?_ h1
        rw [hH_eq_ch, ← Real.rpow_natCast 2 ch[s + 1], ← Real.rpow_natCast 2 ch[s],
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hup : (ch[s + 1] : ℝ) * 999999998 ≤ (ch[s] : ℝ) * 1000000000 := by exact_mod_cast hstep_ch.2.2.2.1
        linarith [hup, Nat.cast_nonneg (α := ℝ) ch[s + 1]]
      -- Derive uniform `HasAmpBoundJ 82 (AOf s) C_unif (h_prev s P)` via `chain_amp_recurrence` on prefix `0..s`!
      have hamp_prev_s : ∀ P ∈ P_grp, Assembly3DProp63L1.HasAmpBoundJ 82 (AOf s) C_unif (h_prev s P) := by
        intro P hP
        let A_ext : ℕ → ℝ := fun j => if j ≤ s then AOf j else (2 : ℝ) ^ (j - s) * AOf s
        let eps_ext : ℕ → ℝ := fun j => if j ≤ s then epsOf j else 0
        let h_sc : ℕ → ℝ → Space 3 → ℂ := fun j ρ u => ((C_rad82⁻¹ : ℝ) : ℂ) * h_prev j P ρ u
        let m_sc : ℕ → Space 3 → ℂ := fun j u => if 1 ≤ j ∧ j ≤ s then m_prev j P u else 1
        let e_sc : ℕ → ℝ → Space 3 → ℂ := fun j ρ u => ((C_rad82⁻¹ : ℝ) : ℂ) * e_prev j P ρ u
        have hA_ext0 : 1 ≤ A_ext 0 := by dsimp [A_ext]; exact hA_ge1 0 (Nat.zero_le _)
        have hA_ext_grow : ∀ j, 2 * A_ext j ≤ A_ext (j + 1) := by
          intro j
          dsimp [A_ext]
          by_cases hj : j + 1 ≤ s
          · rw [if_pos (by omega), if_pos hj]; exact hA_double j (by omega)
          · by_cases hjs : j ≤ s
            · have hjeq : j = s := by omega
              subst hjeq
              rw [if_pos le_rfl, if_neg (by omega)]; simp
            · rw [if_neg hjs, if_neg hj]
              have hsub : j + 1 - s = (j - s) + 1 := by omega
              rw [hsub, pow_succ']; ring_nf; exact le_rfl
        have heps_sum_s : ∑ j ∈ Finset.Icc 1 s, eps_ext j ≤ 1 / 4 := by
          have h1 : ∑ j ∈ Finset.Icc 1 s, eps_ext j = ∑ j ∈ Finset.Icc 1 s, epsOf j :=
            Finset.sum_congr rfl fun j hj => by dsimp [eps_ext]; rw [if_pos (Finset.mem_Icc.1 hj).2]
          rw [h1]
          have h2 : ∑ j ∈ Finset.Icc 1 s, epsOf j ≤ ∑ j ∈ Finset.Icc 1 m, epsOf j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
              fun j _ _ => Real.rpow_nonneg (hH_pos j).le _
          linarith [heps_sum_le]
        have hh0_sc : Assembly3DProp63Main.HasAmpBoundJ 82 (A_ext 0) 1 (h_sc 0) := by
          have h0_rad : Assembly3DProp63L1.HasAmpBoundJ 82 (AOf 0) C_rad82 (h_prev 0 P) := by
            rw [h0_eq P hP]
            have hA0 : AOf 0 = ((2 : ℝ) ^ e_bot) ^ ((1 : ℝ) / 2) := by
              dsimp [AOf, HOf]; rw [if_pos (by omega), heOf_0]
            rw [hA0]
            have h82 := hasAmpBoundJ_mono (by unfold J_step; norm_num : 82 ≤ 2 * J_step)
              (by positivity) le_rfl zero_le_one le_rfl (hh_amp P hP)
            simpa [mul_one] using hrad82_amp _ 1 (h_amp P) (Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by norm_num)) zero_le_one h82
          have hAeq : A_ext 0 = AOf 0 := by simp [A_ext]
          rw [hAeq]
          have hsc := hasAmpBoundJ_const_smul_real (inv_pos.2 (by linarith : 0 < C_rad82)) h0_rad
          rwa [inv_mul_cancel₀ (by linarith : (0 : ℝ) < C_rad82).ne'] at hsc
        have hrec_res := chain_amp_recurrence 82 s C_m hCm A_ext hA_ext0 hA_ext_grow
          eps_ext (fun j => by dsimp [eps_ext]; split_ifs; exact Real.rpow_nonneg (hH_pos j).le _; exact le_rfl)
          heps_sum_s h_sc m_sc e_sc hh0_sc
          (fun j => by dsimp [m_sc]; split_ifs with h; exact (hrec_prev j h.1 h.2 P hP).1; exact contDiff_const)
          (fun j u hu => by dsimp [m_sc]; split_ifs with h; exact (hrec_prev j h.1 h.2 P hP).2.1 u hu; simp)
          (fun j l hl hl1 u hu => by
            dsimp [m_sc, A_ext]
            split_ifs with h1 h2
            · exact (hrec_prev j h1.1 h1.2 P hP).2.2.1 l hl u hu
            · exfalso; exact h2 h1.2
            · rw [iteratedFDeriv_const_of_ne (by omega : l ≠ 0)]; simp only [Pi.zero_apply, norm_zero]; positivity
            · rw [iteratedFDeriv_const_of_ne (by omega : l ≠ 0)]; simp only [Pi.zero_apply, norm_zero]; positivity)
          (fun j hj ρ u => by
            dsimp [h_sc, m_sc, e_sc]
            rw [if_pos ⟨Nat.succ_pos j, by omega⟩, (hrec_prev (j + 1) (Nat.succ_pos j) (by omega) P hP).2.2.2.1 ρ u]
            simp only [Nat.add_sub_cancel]; ring)
          (fun j hj1 hjs M_prev hMp _ => by
            have hej := (hrec_prev j hj1 hjs P hP).2.2.2.2
            have hAeq : A_ext j = AOf j := by dsimp [A_ext]; rw [if_pos hjs]
            have hepseq : eps_ext j = epsOf j := by dsimp [eps_ext]; rw [if_pos hjs]
            rw [hAeq, hepseq]
            have hsc := hasAmpBoundJ_const_smul_real (inv_pos.2 (by linarith : 0 < C_rad82)) hej
            have hCinv : C_rad82⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hCrad82
            have hle_m : C_rad82⁻¹ * epsOf j ≤ epsOf j * (1 + M_prev) := by
              calc C_rad82⁻¹ * epsOf j ≤ 1 * epsOf j := mul_le_mul_of_nonneg_right hCinv (Real.rpow_nonneg (hH_pos j).le _)
                _ = epsOf j * 1 := by ring
                _ ≤ epsOf j * (1 + M_prev) := mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (hH_pos j).le _)
            exact hasAmpBoundJ_mono le_rfl (by linarith [hA_ge1 j (by omega)]) le_rfl (by positivity) hle_m hsc)
        have hres_s := (hrec_res s le_rfl).2
        have hAeq : A_ext s = AOf s := by dsimp [A_ext]; rw [if_pos le_rfl]
        rw [hAeq] at hres_s
        have hsc := hasAmpBoundJ_const_smul_real (by linarith : 0 < C_rad82) hres_s
        have hfn_eq : (fun ρ u => ((C_rad82 : ℝ) : ℂ) * h_sc s ρ u) = h_prev s P := by
          ext ρ u; dsimp [h_sc]
          rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith : (0 : ℝ) < C_rad82).ne',
            Complex.ofReal_one, one_mul]
        rw [hfn_eq] at hsc
        exact hsc
      -- Choose `P_later_s := if s + 1 = m then P_later else ∅`!
      let P_later_s : Finset (Param 3) := if s + 1 = m then P_later else ∅
      have hPlater_s : ∀ P' ∈ P_later_s, H ^ 8 ≤ P'.2 := by
        intro P' hP'
        dsimp [P_later_s] at hP'
        split_ifs at hP' with hsm
        · have hHT : H = (2 : ℝ) ^ e_top := by dsimp [H, HOf]; rw [hsm, heOf_m]
          rw [hHT]; exact hPlater P' hP'
        · exact (Finset.notMem_empty P' hP').elim
      -- For each `idx ∈ activeIdxA H v P_grp`, apply `hSingle`!
      have hex_cube : ∀ idx ∈ activeIdxA H v P_grp,
          let S_par := P_grp.filter (fun P => P ∈ paramCube H v idx)
          let P_star := cubeCenterA H v idx
          let Later_Q := P_later_s.filter (fun P' => |‖P_star.1 - P'.1‖ - P'.2| ≤ 10 * H)
          ∃ (h_next e_next : Param 3 → ℝ → Space 3 → ℂ) (m_next : Param 3 → Space 3 → ℂ),
            (∀ P ∈ S_par,
              ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h_next P p.1 p.2) ∧
              ContDiff ℝ (∞ : WithTop ℕ∞) (m_next P) ∧
              ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => e_next P p.1 p.2) ∧
              (∀ ρ ∉ Icc (c₀ - rShift (s + 1)) (C₀ + rShift (s + 1)), ∀ u, h_next P ρ u = 0) ∧
              (∀ ρ u, radExt (h_next P) ρ u = h_next P ρ u)) ∧
            (∀ P ∈ S_par,
              (∀ ρ u, h_next P ρ u = m_next P u * h_prev s P ρ u + e_next P ρ u) ∧
              (∀ u ∈ unitSphere 3, ‖m_next P u‖ ≤ 1) ∧
              (∀ l ≤ 82, ∀ u ∈ unitSphere 3, ‖iteratedFDeriv ℝ l (m_next P) u‖ ≤ C_m * A ^ l)) ∧
            (∀ P ∈ S_par,
              S_norm_sq (2 * J_step) A (h_next P) ≤
                C_SJ * (1 + H / A ^ 2) ^ (8 * J_step) * S_norm_sq (2 * J_step) A (h_prev s P)) ∧
            (∀ P ∈ S_par,
              let err_P : ℝ := C_err * (1 + H / A ^ 2) ^ 82 * K⁻¹ * (4 : ℝ) ^ (1 - lam_exp) *
                (A * (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (S_norm_sq (2 * J_step) A (h_prev s P))) ^ lam_exp
              Assembly3DProp63L1.HasAmpBoundJ 82 A err_P (e_next P)) ∧
            (∀ P ∈ S_par, ∀ P' ∈ P_later_s,
              |‖P.1 - P'.1‖ - P'.2| ≤ 4 * H →
              |P'.2 - P.2 - ‖P'.1 - P.1‖| ≤ H ^ ((1 : ℝ) / 19) →
              ∀ ρ : ℝ, ∀ w ∈ unitSphere 3,
                ‖w - ‖P'.1 - P.1‖⁻¹ • (P.1 - P'.1)‖ ≤ 2 * H / Real.sqrt ‖P'.1 - P.1‖ →
                ‖h_next P ρ w‖ ≤
                  C_kill_M * K ^ ((3 : ℤ) - (M_step : ℤ)) * 4 +
                  C_kill_tail * K ^ ((3 : ℤ) - 4 * (J_step : ℤ)) *
                    A * (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (S_norm_sq (2 * J_step) A (h_prev s P))) ∧
            (∀ (R_max : ℝ), 0 ≤ R_max → (∀ P ∈ S_par, P.2 ≤ R_max) →
              let err_of : Param 3 → ℝ := fun P =>
                C_err * (1 + H / A ^ 2) ^ 82 * K⁻¹ * (4 : ℝ) ^ (1 - lam_exp) *
                  (A * (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (S_norm_sq (2 * J_step) A (h_prev s P))) ^ lam_exp
              ∑ P ∈ S_par,
                eLpNorm (fun x =>
                  Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_prev s P)) x -
                  Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_next P)) x) 1 volume ≤
                ENNReal.ofReal (C_L1 * (∑ P ∈ S_par, P.2 ^ 2 * (err_of P + K ^ (-(M_step : ℤ)) * C_unif)) +
                  C_L1 * C_unif * R_max ^ 2 *
                    (C_del * (S_par.card : ℝ) * H ^ ((9 : ℝ) / 10) / A ^ 2 +
                     if P_later_s.Nonempty then C_wide * H ^ (-(1 : ℝ) / 25) * ((S_par.card : ℝ) + (Later_Q.card : ℝ)) else 0))) ∧
            ((∫ p : Metric.sphere (0 : Space 3) 1 × ℝ,
                ‖∑ P ∈ S_par, Assembly3DProp63L1.polarDensity P (h_next P) p‖ ^ 2
                  ∂((volume : Measure (Space 3)).toSphere.prod volume)) ≤
              (1 + H ^ (-2 : ℤ)) * ∑ c ∈ S_par.image (cubeIdxA (HOf s) v),
                (∫ p : Metric.sphere (0 : Space 3) 1 × ℝ,
                  ‖∑ P ∈ S_par.filter (fun P => cubeIdxA (HOf s) v P = c),
                    Assembly3DProp63L1.polarDensity P (h_prev s P) p‖ ^ 2
                    ∂((volume : Measure (Space 3)).toSphere.prod volume)) +
              C_L2 * (1 + H ^ 2) * (S_par.card : ℝ) *
                ∑ P ∈ S_par, P.2 ^ 2 *
                  (K ^ (-(2 * M_step : ℤ)) * 16 +
                   K ^ (-(8 * J_step : ℤ)) * (1 + H / A ^ 2) ^ (4 * J_step) *
                     S_norm_sq (2 * J_step) A (h_prev s P))) := by
        intro idx _ S_par P_star Later_Q
        have hCF := hCubeFrost s hs1_lt idx
        rw [← hH_eq_ch] at hCF
        have hFW : P_later_s.Nonempty → FrostmanBallBound (4 * H ^ ((1 : ℝ) / 100)) (20 * H) S_par := by
          intro hne_pl
          have hsm : s + 1 = m := by
            by_contra hne_m; dsimp [P_later_s] at hne_pl; rw [if_neg hne_m] at hne_pl; exact Finset.not_nonempty_empty hne_pl
          have hHT : H = (2 : ℝ) ^ e_top := by dsimp [H, HOf]; rw [hsm, heOf_m]
          dsimp [S_par]; rw [hHT]; exact hTopFrost idx
        have hLinf_s : ∀ P ∈ S_par, ∀ ρ, ∀ u ∈ unitSphere 3, ‖h_prev s P ρ u‖ ≤ 4 := by
          intro P hP ρ u hu
          have h1 := (hprops_prev s le_rfl P (Finset.mem_filter.1 hP).1).2.2.2 ρ u hu
          have h2 : ∑ t ∈ Finset.Icc 1 s, epsOf t ≤ 1 / 20 :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
              fun j _ _ => Real.rpow_nonneg (hH_pos j).le _).trans heps_sum_le
          linarith
        obtain ⟨hn, en, mn, h1, h2, h3, h4, h5, h6, h7⟩ :=
          hSingle H A (c₀ - rShift s) (C₀ + rShift s) v idx S_par P_later_s (cubeIdxA (HOf s) v) (h_prev s)
            hH_big hcK hA_lo hA_hi hr_lo_ge hr_lt hr_hi_le
            (fun P hP => (Finset.mem_filter.1 hP).2) hCF.1 hCF.2
            (fun P hP Q hQ => hchild_sep_s P (Finset.mem_filter.1 hP).1 Q (Finset.mem_filter.1 hQ).1)
            hFW hPlater_s
            (fun P hP => (hprops_prev s le_rfl P (Finset.mem_filter.1 hP).1).1)
            (fun P hP => (hprops_prev s le_rfl P (Finset.mem_filter.1 hP).1).2.1)
            (fun P hP => (hprops_prev s le_rfl P (Finset.mem_filter.1 hP).1).2.2.1) hLinf_s
        have hr_step : rShift (s + 1) = rShift s + K⁻¹ := by
          dsimp [rShift]; exact Finset.sum_Icc_succ_top (Nat.succ_pos s) (fun j => (KOf j)⁻¹)
        refine ⟨hn, en, mn, fun P hP => ?_, h2, h3, h4, h5, fun R_max hRm hPrm => ?_, h7⟩
        · refine ⟨(h1 P hP).1, (h1 P hP).2.1, (h1 P hP).2.2.1, ?_, (h1 P hP).2.2.2.2⟩
          rw [hr_step, show c₀ - (rShift s + K⁻¹) = c₀ - rShift s - K⁻¹ by ring,
            show C₀ + (rShift s + K⁻¹) = C₀ + rShift s + K⁻¹ by ring]
          exact (h1 P hP).2.2.2.1
        · refine h6 C_unif R_max (by linarith) hRm fun P hP => ?_
          have hP_grp : P ∈ P_grp := (Finset.mem_filter.1 hP).1
          have hP1 : 1 ≤ P.2 := le_trans (one_le_pow₀ (by norm_num)) (hPrad P hP_grp).1
          have hA_sqP : A ≤ Real.sqrt P.2 := by
            have hA2 : A ^ 2 ≤ (2 : ℝ) ^ e_lo := by
              dsimp [A, AOf]
              split_ifs with hlt
              · have h1 : ((HOf (s + 1)) ^ ((1 : ℝ) / 2)) ^ 2 = HOf (s + 1) := by
                  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hH_pos _).le]; norm_num
                rw [h1]
                -- For `s + 1 < m`, `ch[s + 1] + ch[s + 1]/2e9 ≤ ch[s + 2] ≤ e_top` while `e_top*(1 - 1e-16) ≤ e_lo`, so `eOf (s + 1) < e_lo`!
                have hs2_lt : s + 2 < ch.length := by omega
                have hst2 := validChainM_step ch hval (s + 1) hs2_lt
                have hes1 : eOf (s + 1) = ch[s + 1] := by dsimp [eOf]; rw [dif_pos hs1_lt]
                have hlt_elo : eOf (s + 1) ≤ e_lo := by
                  rw [hes1]
                  have hdiv : 2000000000 * (ch[s + 1] / 2000000000) ≤ ch[s + 1] := Nat.mul_div_le _ _
                  have hdiv2 : ch[s + 1] < 2000000000 * (ch[s + 1] / 2000000000 + 1) :=
                    Nat.lt_mul_div_succ _ (by norm_num)
                  have hle_et : ch[s + 1] + ch[s + 1] / 2000000000 ≤ e_top := le_trans hst2.2.2.1 hst2.2.2.2.2
                  have hge_big : 2000000000000000000 ≤ ch[s + 1] := hst2.1
                  omega
                dsimp [HOf]
                exact pow_le_pow_right₀ (by norm_num) hlt_elo
              · have h1 : ((HOf m) ^ ((1 - (1 : ℝ) / 10 ^ 16) / 2)) ^ 2 = (HOf m) ^ (1 - (1 : ℝ) / 10 ^ 16) := by
                  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hH_pos _).le]; congr 1; ring
                rw [h1]
                dsimp [HOf]; rw [heOf_m, ← Real.rpow_natCast 2 e_top, ← Real.rpow_natCast 2 e_lo,
                  ← Real.rpow_mul (by norm_num)]
                refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
                have htau_r : ((e_top * (10 ^ 16 - 1) : ℕ) : ℝ) ≤ ((e_lo * 10 ^ 16 : ℕ) : ℝ) := by exact_mod_cast htau
                push_cast at htau_r; norm_num at htau_r
                linarith
            refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg P.2)
            rw [Real.sq_sqrt (by linarith)]
            exact hA2.trans (hPrad P hP_grp).1
          have hA_mono : AOf s ≤ A := by linarith [hA_double s hs_lt_m, hA_ge1 s (by omega)]
          exact ⟨hP1, hPrm P hP, hA_sqP, hasAmpBoundJ_mono (by norm_num : 4 ≤ 82)
            (by linarith [hA_ge1 s (by omega)]) hA_mono (by linarith) le_rfl (hamp_prev_s P hP_grp)⟩
      -- Stitch the per-cube outputs together into global `h_cur, e_cur, m_cur`!
      let h_cube : ((Fin 3 → ℤ) × ℤ) → Param 3 → ℝ → Space 3 → ℂ := fun idx =>
        if hidx : idx ∈ activeIdxA H v P_grp then Classical.choose (hex_cube idx hidx) else fun _ _ _ => 0
      let e_cube : ((Fin 3 → ℤ) × ℤ) → Param 3 → ℝ → Space 3 → ℂ := fun idx =>
        if hidx : idx ∈ activeIdxA H v P_grp then Classical.choose (Classical.choose_spec (hex_cube idx hidx)) else fun _ _ _ => 0
      let m_cube : ((Fin 3 → ℤ) × ℤ) → Param 3 → Space 3 → ℂ := fun idx =>
        if hidx : idx ∈ activeIdxA H v P_grp then
          Classical.choose (Classical.choose_spec (Classical.choose_spec (hex_cube idx hidx))) else fun _ _ => 1
      have hcube_spec : ∀ idx (hidx : idx ∈ activeIdxA H v P_grp),
          let S_par := P_grp.filter (fun P => P ∈ paramCube H v idx)
          let P_star := cubeCenterA H v idx
          let Later_Q := P_later_s.filter (fun P' => |‖P_star.1 - P'.1‖ - P'.2| ≤ 10 * H)
          (∀ P ∈ S_par,
            ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h_cube idx P p.1 p.2) ∧
            ContDiff ℝ (∞ : WithTop ℕ∞) (m_cube idx P) ∧
            ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => e_cube idx P p.1 p.2) ∧
            (∀ ρ ∉ Icc (c₀ - rShift (s + 1)) (C₀ + rShift (s + 1)), ∀ u, h_cube idx P ρ u = 0) ∧
            (∀ ρ u, radExt (h_cube idx P) ρ u = h_cube idx P ρ u)) ∧
          (∀ P ∈ S_par,
            (∀ ρ u, h_cube idx P ρ u = m_cube idx P u * h_prev s P ρ u + e_cube idx P ρ u) ∧
            (∀ u ∈ unitSphere 3, ‖m_cube idx P u‖ ≤ 1) ∧
            (∀ l ≤ 82, ∀ u ∈ unitSphere 3, ‖iteratedFDeriv ℝ l (m_cube idx P) u‖ ≤ C_m * A ^ l)) ∧
          (∀ P ∈ S_par,
            S_norm_sq (2 * J_step) A (h_cube idx P) ≤
              C_SJ * (1 + H / A ^ 2) ^ (8 * J_step) * S_norm_sq (2 * J_step) A (h_prev s P)) ∧
          (∀ P ∈ S_par,
            let err_P : ℝ := C_err * (1 + H / A ^ 2) ^ 82 * K⁻¹ * (4 : ℝ) ^ (1 - lam_exp) *
              (A * (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (S_norm_sq (2 * J_step) A (h_prev s P))) ^ lam_exp
            Assembly3DProp63L1.HasAmpBoundJ 82 A err_P (e_cube idx P)) ∧
          (∀ P ∈ S_par, ∀ P' ∈ P_later_s,
            |‖P.1 - P'.1‖ - P'.2| ≤ 4 * H →
            |P'.2 - P.2 - ‖P'.1 - P.1‖| ≤ H ^ ((1 : ℝ) / 19) →
            ∀ ρ : ℝ, ∀ w ∈ unitSphere 3,
              ‖w - ‖P'.1 - P.1‖⁻¹ • (P.1 - P'.1)‖ ≤ 2 * H / Real.sqrt ‖P'.1 - P.1‖ →
              ‖h_cube idx P ρ w‖ ≤
                C_kill_M * K ^ ((3 : ℤ) - (M_step : ℤ)) * 4 +
                C_kill_tail * K ^ ((3 : ℤ) - 4 * (J_step : ℤ)) *
                  A * (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (S_norm_sq (2 * J_step) A (h_prev s P))) ∧
          (∀ (R_max : ℝ), 0 ≤ R_max → (∀ P ∈ S_par, P.2 ≤ R_max) →
            let err_of : Param 3 → ℝ := fun P =>
              C_err * (1 + H / A ^ 2) ^ 82 * K⁻¹ * (4 : ℝ) ^ (1 - lam_exp) *
                (A * (1 + H / A ^ 2) ^ (2 * J_step) * Real.sqrt (S_norm_sq (2 * J_step) A (h_prev s P))) ^ lam_exp
            ∑ P ∈ S_par,
              eLpNorm (fun x =>
                Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_prev s P)) x -
                Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_cube idx P)) x) 1 volume ≤
              ENNReal.ofReal (C_L1 * (∑ P ∈ S_par, P.2 ^ 2 * (err_of P + K ^ (-(M_step : ℤ)) * C_unif)) +
                C_L1 * C_unif * R_max ^ 2 *
                  (C_del * (S_par.card : ℝ) * H ^ ((9 : ℝ) / 10) / A ^ 2 +
                   if P_later_s.Nonempty then C_wide * H ^ (-(1 : ℝ) / 25) * ((S_par.card : ℝ) + (Later_Q.card : ℝ)) else 0))) ∧
          ((∫ p : Metric.sphere (0 : Space 3) 1 × ℝ,
              ‖∑ P ∈ S_par, Assembly3DProp63L1.polarDensity P (h_cube idx P) p‖ ^ 2
                ∂((volume : Measure (Space 3)).toSphere.prod volume)) ≤
            (1 + H ^ (-2 : ℤ)) * ∑ c ∈ S_par.image (cubeIdxA (HOf s) v),
              (∫ p : Metric.sphere (0 : Space 3) 1 × ℝ,
                ‖∑ P ∈ S_par.filter (fun P => cubeIdxA (HOf s) v P = c),
                  Assembly3DProp63L1.polarDensity P (h_prev s P) p‖ ^ 2
                  ∂((volume : Measure (Space 3)).toSphere.prod volume)) +
            C_L2 * (1 + H ^ 2) * (S_par.card : ℝ) *
              ∑ P ∈ S_par, P.2 ^ 2 *
                (K ^ (-(2 * M_step : ℤ)) * 16 +
                 K ^ (-(8 * J_step : ℤ)) * (1 + H / A ^ 2) ^ (4 * J_step) *
                   S_norm_sq (2 * J_step) A (h_prev s P))) := by
        intro idx hidx
        simp only [h_cube, e_cube, m_cube, hidx, ↓reduceDIte]
        exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex_cube idx hidx)))
      let h_new : ℕ → Param 3 → ℝ → Space 3 → ℂ := fun j =>
        if j = s + 1 then fun P => h_cube (cubeIdxA H v P) P else h_prev j
      let m_new : ℕ → Param 3 → Space 3 → ℂ := fun j =>
        if j = s + 1 then fun P => m_cube (cubeIdxA H v P) P else m_prev j
      let e_new : ℕ → Param 3 → ℝ → Space 3 → ℂ := fun j =>
        if j = s + 1 then fun P => e_cube (cubeIdxA H v P) P else e_prev j
      obtain ⟨hS_prev_A, h1HA2_le, herr_le_eps, hp1, hp2, hp3, hp4⟩ :=
        step23_bounds_and_recurrence ch m s e_top v P_grp P_later h_prev h_cube e_bot M_SJ N_min h_amp
          radExt rShift m_prev e_prev m_cube e_cube c₀ C₀ C_SJ C_rad2J C_m C_err C_init B_all hs1 hs_lt_m
          hH_pos1 hH_ge1 hA_pos1 hA_lo hA_hi hK_pos1 hA_ge1 hA_double hNmin_MSJ hBSJ_le hBall_absorb
          hB_err hebot heOf_growth hH_ge_N hCrad2J hCinit hCSJ hCm hCerr h0_eq hprops_prev hS_prev
          hrec_prev
          (fun idx hidx => by
            have hc := hcube_spec idx hidx
            exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩)
      have hp5 :=
        step23_sum_L1 ch m s e_top v P_grp P_later h_prev h_cube e_lo C_err C_L1 C_unif C_del C_wide
          C_sph hch_len hs1 hs1_lt heOf_m hH_pos1 hH_ge1 hA_pos1 hK_pos1 hA_lo hval htau hPrad hPlater
          hSph hCL1 hCdel hCwide hCsph hCunif_ge1 hCerr hL1_prev herr_le_eps
          (fun idx hidx => by
            have hc := hcube_spec idx hidx
            exact hc.2.2.2.2.2.1)
      obtain ⟨hp6, hp7⟩ :=
        step23_sum_L2_and_cap ch m s e_top v P_grp P_later h_prev h_cube N_min C_rad2J C_init C_kill_M
          C_kill_tail C_L2 B_all hch_len hs1 hs1_lt heOf_m hH_pos1 hH_ge1 hA_pos1 hK_pos1 hA_hi hH_eq_ch
          hval hCubeFrost hCrad2J hCinit hCL2 hCkm hCkt hBall_absorb hB_1e6 hB_L2 hB_km hB_kt hH_ge_N
          hL2_prev hS_prev_A h1HA2_le
          (fun idx hidx => by
            have hc := hcube_spec idx hidx
            exact ⟨hc.2.2.2.2.1, hc.2.2.2.2.2.2⟩)
      exact ⟨h_new, m_new, e_new, hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩
  -- Extract the full chain at `s = m` and deduce all 5 conclusions of `prop_6_3_step2_3_single_group`!
  obtain ⟨h_seq, m_seq, e_seq, h0_eq, hprops, _, hrec, hL1_step, hL2_step, hkill_m⟩ := hbuild m le_rfl
  refine ⟨h_seq m, ?_, ?_, hkill_m rfl, ?_, ?_⟩
  · -- (1) Smoothness & support in `[c₀/2, 2 C₀]`
    intro P hP
    have hp := hprops m le_rfl P hP
    have hrs := hrShift_le m le_rfl
    refine ⟨hp.1, fun ρ hρ u => hp.2.1 ρ (fun h1 => hρ ⟨?_, ?_⟩) u⟩
    · linarith [h1.1, le_trans hrs (min_le_left _ _)]
    · linarith [h1.2, le_trans hrs (min_le_right _ _)]
  · -- (2) Uniform `HasAmpBoundJ 82` via `chain_amp_recurrence` on `0..m`
    intro P hP
    let A_ext : ℕ → ℝ := fun j => if j ≤ m then AOf j else (2 : ℝ) ^ (j - m) * AOf m
    let eps_ext : ℕ → ℝ := fun j => if j ≤ m then epsOf j else 0
    let h_sc : ℕ → ℝ → Space 3 → ℂ := fun j ρ u => ((C_rad82⁻¹ : ℝ) : ℂ) * h_seq j P ρ u
    let m_sc : ℕ → Space 3 → ℂ := fun j u => if 1 ≤ j ∧ j ≤ m then m_seq j P u else 1
    let e_sc : ℕ → ℝ → Space 3 → ℂ := fun j ρ u => ((C_rad82⁻¹ : ℝ) : ℂ) * e_seq j P ρ u
    have hA_ext0 : 1 ≤ A_ext 0 := by dsimp [A_ext]; exact hA_ge1 0 (Nat.zero_le _)
    have hA_ext_grow : ∀ j, 2 * A_ext j ≤ A_ext (j + 1) := by
      intro j; dsimp [A_ext]
      by_cases hj : j + 1 ≤ m
      · rw [if_pos (by omega), if_pos hj]; exact hA_double j (by omega)
      · by_cases hjm : j ≤ m
        · have hjeq : j = m := by omega
          subst hjeq; rw [if_pos le_rfl, if_neg (by omega)]; simp
        · rw [if_neg hjm, if_neg hj]
          have hsub : j + 1 - m = (j - m) + 1 := by omega
          rw [hsub, pow_succ']; ring_nf; exact le_rfl
    have heps_sum_m : ∑ j ∈ Finset.Icc 1 m, eps_ext j ≤ 1 / 4 := by
      have h1 : ∑ j ∈ Finset.Icc 1 m, eps_ext j = ∑ j ∈ Finset.Icc 1 m, epsOf j :=
        Finset.sum_congr rfl fun j hj => by dsimp [eps_ext]; rw [if_pos (Finset.mem_Icc.1 hj).2]
      rw [h1]; linarith [heps_sum_le]
    have hh0_sc : Assembly3DProp63Main.HasAmpBoundJ 82 (A_ext 0) 1 (h_sc 0) := by
      have h0_rad : Assembly3DProp63L1.HasAmpBoundJ 82 (AOf 0) C_rad82 (h_seq 0 P) := by
        rw [h0_eq P hP]
        have hA0 : AOf 0 = ((2 : ℝ) ^ e_bot) ^ ((1 : ℝ) / 2) := by
          dsimp [AOf, HOf]; rw [if_pos (by omega), heOf_0]
        rw [hA0]
        have h82 := hasAmpBoundJ_mono (by unfold J_step; norm_num : 82 ≤ 2 * J_step)
          (by positivity) le_rfl zero_le_one le_rfl (hh_amp P hP)
        simpa [mul_one] using hrad82_amp _ 1 (h_amp P) (Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by norm_num)) zero_le_one h82
      have hAeq : A_ext 0 = AOf 0 := by simp [A_ext]
      rw [hAeq]
      have hsc := hasAmpBoundJ_const_smul_real (inv_pos.2 (by linarith : 0 < C_rad82)) h0_rad
      rwa [inv_mul_cancel₀ (by linarith : (0 : ℝ) < C_rad82).ne'] at hsc
    have hrec_res := chain_amp_recurrence 82 m C_m hCm A_ext hA_ext0 hA_ext_grow
      eps_ext (fun j => by dsimp [eps_ext]; split_ifs; exact Real.rpow_nonneg (hH_pos j).le _; exact le_rfl)
      heps_sum_m h_sc m_sc e_sc hh0_sc
      (fun j => by dsimp [m_sc]; split_ifs with h; exact (hrec j h.1 h.2 P hP).1; exact contDiff_const)
      (fun j u hu => by dsimp [m_sc]; split_ifs with h; exact (hrec j h.1 h.2 P hP).2.1 u hu; simp)
      (fun j l hl hl1 u hu => by
        dsimp [m_sc, A_ext]
        split_ifs with h1 h2
        · exact (hrec j h1.1 h1.2 P hP).2.2.1 l hl u hu
        · exfalso; exact h2 h1.2
        · rw [iteratedFDeriv_const_of_ne (by omega : l ≠ 0)]; simp only [Pi.zero_apply, norm_zero]; positivity
        · rw [iteratedFDeriv_const_of_ne (by omega : l ≠ 0)]; simp only [Pi.zero_apply, norm_zero]; positivity)
      (fun j hj ρ u => by
        dsimp [h_sc, m_sc, e_sc]
        rw [if_pos ⟨Nat.succ_pos j, by omega⟩, (hrec (j + 1) (Nat.succ_pos j) (by omega) P hP).2.2.2.1 ρ u]
        simp only [Nat.add_sub_cancel]; ring)
      (fun j hj1 hjm M_prev hMp _ => by
        have hej := (hrec j hj1 hjm P hP).2.2.2.2
        have hAeq : A_ext j = AOf j := by dsimp [A_ext]; rw [if_pos hjm]
        have hepseq : eps_ext j = epsOf j := by dsimp [eps_ext]; rw [if_pos hjm]
        rw [hAeq, hepseq]
        have hsc := hasAmpBoundJ_const_smul_real (inv_pos.2 (by linarith : 0 < C_rad82)) hej
        have hCinv : C_rad82⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hCrad82
        have hle_m : C_rad82⁻¹ * epsOf j ≤ epsOf j * (1 + M_prev) := by
          calc C_rad82⁻¹ * epsOf j ≤ 1 * epsOf j := mul_le_mul_of_nonneg_right hCinv (Real.rpow_nonneg (hH_pos j).le _)
            _ = epsOf j * 1 := by ring
            _ ≤ epsOf j * (1 + M_prev) := mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (hH_pos j).le _)
        exact hasAmpBoundJ_mono le_rfl (by linarith [hA_ge1 j hjm]) le_rfl (by positivity) hle_m hsc)
    have hres_m := (hrec_res m le_rfl).2
    have hAeq : A_ext m = ((2 : ℝ) ^ e_top) ^ ((1 - (1 : ℝ) / 10 ^ 16) / 2) := by
      dsimp [A_ext, AOf, HOf]; rw [if_pos le_rfl, if_neg (lt_irrefl m), heOf_m]
    rw [hAeq] at hres_m
    have hsc := hasAmpBoundJ_const_smul_real (by linarith : 0 < C_rad82) hres_m
    have hfn_eq : (fun ρ u => ((C_rad82 : ℝ) : ℂ) * h_sc m ρ u) = h_seq m P := by
      ext ρ u; dsimp [h_sc]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith : (0 : ℝ) < C_rad82).ne',
        Complex.ofReal_one, one_mul]
    rw [hfn_eq] at hsc
    exact hsc
  · -- (4) Cumulative `L¹` deletion cost via telescoping across `j = 1..m`
    have htele : ∀ P ∈ P_grp,
        eLpNorm (fun x =>
          Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_amp P)) x -
          Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_seq m P)) x) 1 volume ≤
        ∑ j ∈ Finset.Icc 1 m,
          eLpNorm (fun x =>
            Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_seq (j - 1) P)) x -
            Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_seq j P)) x) 1 volume := by
      intro P hP
      have hpol0 : Assembly3DProp63L1.polarDensity P (h_amp P) = Assembly3DProp63L1.polarDensity P (h_seq 0 P) := by
        ext ⟨ω_sph, ρ⟩; unfold Assembly3DProp63L1.polarDensity; rw [h0_eq P hP, hrad_sph _ ρ _ ω_sph.2]
      rw [hpol0]
      have hfn_eq : (fun x =>
            Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_seq 0 P)) x -
            Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_seq m P)) x) =
          fun x => ∑ j ∈ Finset.Icc 1 m,
            (Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_seq (j - 1) P)) x -
             Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_seq j P)) x) := by
        ext x
        have hrec_t : ∀ n : ℕ, ∀ f : ℕ → ℂ,
            f 0 - f n = ∑ j ∈ Finset.Icc 1 n, (f (j - 1) - f j) := by
          intro n f
          induction n with
          | zero => simp
          | succ k ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ← ih]; simp
        exact hrec_t m (fun j => Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_seq j P)) x)
      rw [hfn_eq]
      refine eLpNorm_one_finset_sum_le (Finset.Icc 1 m) _ fun j hj => ?_
      have hjm : j ≤ m := (Finset.mem_Icc.1 hj).2
      have hcont_j : ∀ k ≤ m, Continuous (Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_seq k P))) := by
        intro k hk
        have hrs := hrShift_le k hk
        have hreg := polarDensity_regularity c₀ C₀ hc₀ hc₀C₀ P (h_seq k P) (hprops k hk P hP).1
          (fun ρ hρ u => (hprops k hk P hP).2.1 ρ (fun h1 => hρ ⟨by linarith [h1.1, le_trans hrs (min_le_left _ _)],
            by linarith [h1.2, le_trans hrs (min_le_right _ _)]⟩) u)
        have hrew : Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_seq k P)) =
            𝓕⁻ (Assembly3DProp63L1.polarToFreq (Assembly3DProp63L1.polarDensity P (h_seq k P))) := by
          ext x; unfold Assembly3DProp63L1.polarInvFourier
          exact Assembly3DProp63Op.invFourierTransform_eq_fourierInv_3d _ x
        rw [hrew]; exact Assembly3DProp63Op.continuous_fourierInv_3d hreg.2.2.1
      exact ((hcont_j (j - 1) (by omega)).sub (hcont_j j hjm)).aestronglyMeasurable
    calc ∑ P ∈ P_grp, eLpNorm (fun x =>
            Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_amp P)) x -
            Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_seq m P)) x) 1 volume
        ≤ ∑ P ∈ P_grp, ∑ j ∈ Finset.Icc 1 m, eLpNorm (fun x =>
            Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_seq (j - 1) P)) x -
            Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_seq j P)) x) 1 volume :=
          Finset.sum_le_sum htele
      _ = ∑ j ∈ Finset.Icc 1 m, ∑ P ∈ P_grp, eLpNorm (fun x =>
            Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_seq (j - 1) P)) x -
            Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_seq j P)) x) 1 volume :=
          Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.Icc 1 m, ENNReal.ofReal (
            (C_L1 * (1 + C_unif) * (C_del + C_wide + 1) * 16) * (HOf j) ^ (-(1 : ℝ) / 10 ^ 9) * (∑ P ∈ P_grp, P.2 ^ 2) +
            if j = m then (C_L1 * C_unif * C_wide * (3 * C_sph + 1)) * (HOf m) ^ (-(1 : ℝ) / 30) * (∑ P' ∈ P_later, P'.2 ^ 2) else 0) :=
          Finset.sum_le_sum fun j hj => hL1_step j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
      _ = ENNReal.ofReal (∑ j ∈ Finset.Icc 1 m, (
            (C_L1 * (1 + C_unif) * (C_del + C_wide + 1) * 16) * (HOf j) ^ (-(1 : ℝ) / 10 ^ 9) * (∑ P ∈ P_grp, P.2 ^ 2) +
            if j = m then (C_L1 * C_unif * C_wide * (3 * C_sph + 1)) * (HOf m) ^ (-(1 : ℝ) / 30) * (∑ P' ∈ P_later, P'.2 ^ 2) else 0)) :=
          (ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity).symm
      _ ≤ ENNReal.ofReal (C_L1_grp * ((2 : ℝ) ^ e_bot) ^ (-(1 : ℝ) / 10 ^ 9) * (∑ P ∈ P_grp, P.2 ^ 2) +
            C_L1_wide * ((2 : ℝ) ^ e_top) ^ (-(1 : ℝ) / 30) * (∑ P' ∈ P_later, P'.2 ^ 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
          have hsum_H : ∑ j ∈ Finset.Icc 1 m, (HOf j) ^ (-(1 : ℝ) / 10 ^ 9) ≤
              2 * ((2 : ℝ) ^ e_bot) ^ (-(1 : ℝ) / 10 ^ 9) := by
            have h1 := validChain_neg_rpow_sum_le e_top ch hval hne ((1 : ℝ) / 10 ^ 9) (by norm_num)
            rw [hhead] at h1
            let emb : Finset.Icc 1 m → Fin ch.length := fun j => ⟨j.1, by have := (Finset.mem_Icc.1 j.2).2; omega⟩
            have hinj : Function.Injective emb := fun a b h => Subtype.ext (congr_arg Fin.val h)
            have hsub : ∑ j ∈ Finset.Icc 1 m, (HOf j) ^ (-(1 : ℝ) / 10 ^ 9) ≤
                ∑ j : Fin ch.length, ((2 : ℝ) ^ (ch[j.1] : ℕ)) ^ (-((1 : ℝ) / 10 ^ 9)) := by
              calc ∑ j ∈ Finset.Icc 1 m, (HOf j) ^ (-(1 : ℝ) / 10 ^ 9)
                  = ∑ j ∈ (Finset.Icc 1 m).attach, ((2 : ℝ) ^ (ch[(emb j).1] : ℕ)) ^ (-((1 : ℝ) / 10 ^ 9)) := by
                    rw [← Finset.sum_attach (Finset.Icc 1 m)]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    have hj_lt : j.1 < ch.length := by have := (Finset.mem_Icc.1 j.2).2; omega
                    dsimp [HOf, eOf, emb]; rw [dif_pos hj_lt]; congr 1; ring
                _ = ∑ j ∈ (Finset.Icc 1 m).attach.image emb, ((2 : ℝ) ^ (ch[j.1] : ℕ)) ^ (-((1 : ℝ) / 10 ^ 9)) :=
                    (Finset.sum_image (f := fun j : Fin ch.length => ((2 : ℝ) ^ (ch[j.1] : ℕ)) ^ (-((1 : ℝ) / 10 ^ 9)))
                      fun a _ b _ h => hinj h).symm
                _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
                    Real.rpow_nonneg (by positivity) _
            refine hsub.trans (h1.trans (le_of_eq ?_))
            congr 2; ring
          have hite_sum : ∑ j ∈ Finset.Icc 1 m,
              (if j = m then (C_L1 * C_unif * C_wide * (3 * C_sph + 1)) * (HOf m) ^ (-(1 : ℝ) / 30) * (∑ P' ∈ P_later, P'.2 ^ 2) else 0) =
              (C_L1 * C_unif * C_wide * (3 * C_sph + 1)) * ((2 : ℝ) ^ e_top) ^ (-(1 : ℝ) / 30) * (∑ P' ∈ P_later, P'.2 ^ 2) := by
            rw [Finset.sum_ite_eq' (Finset.Icc 1 m) m, if_pos (Finset.mem_Icc.2 ⟨hm_pos, le_rfl⟩)]
            dsimp [HOf]; rw [heOf_m]
          rw [hite_sum]
          refine add_le_add ?_ ?_
          · have h1 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsum_H (by positivity : 0 ≤ C_L1 * (1 + C_unif) * (C_del + C_wide + 1) * 16))
              (show 0 ≤ ∑ P ∈ P_grp, P.2 ^ 2 from Finset.sum_nonneg fun _ _ => sq_nonneg _)
            refine h1.trans ?_
            have hC : C_L1 * (1 + C_unif) * (C_del + C_wide + 1) * 16 * 2 ≤ C_L1_grp := by
              have hpos : 0 ≤ C_L1 * (1 + C_unif) * (C_del + C_wide + 1) := by positivity
              linarith only [hpos, show C_L1_grp - C_L1 * (1 + C_unif) * (C_del + C_wide + 1) * 16 * 2 =
                68 * (C_L1 * (1 + C_unif) * (C_del + C_wide + 1)) + 10 by dsimp [C_L1_grp]; ring]
            calc C_L1 * (1 + C_unif) * (C_del + C_wide + 1) * 16 * (2 * ((2 : ℝ) ^ e_bot) ^ (-(1 : ℝ) / 10 ^ 9)) * ∑ P ∈ P_grp, P.2 ^ 2
                = (C_L1 * (1 + C_unif) * (C_del + C_wide + 1) * 16 * 2) * (((2 : ℝ) ^ e_bot) ^ (-(1 : ℝ) / 10 ^ 9) * ∑ P ∈ P_grp, P.2 ^ 2) := by ring
              _ ≤ C_L1_grp * (((2 : ℝ) ^ e_bot) ^ (-(1 : ℝ) / 10 ^ 9) * ∑ P ∈ P_grp, P.2 ^ 2) :=
                  mul_le_mul_of_nonneg_right hC (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
              _ = _ := by ring
          · have hC : C_L1 * C_unif * C_wide * (3 * C_sph + 1) ≤ C_L1_wide := by
              have hpos : 0 ≤ C_L1 * C_unif * C_wide * (3 * C_sph + 1) := by positivity
              linarith only [hpos, show C_L1_wide - C_L1 * C_unif * C_wide * (3 * C_sph + 1) =
                99 * (C_L1 * C_unif * C_wide * (3 * C_sph + 1)) + 10 by dsimp [C_L1_wide]; ring]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity))
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · -- (5) Cumulative `L²` bound via telescoping `hL2_step` from `0` to `m`!
    let L2Of : ℕ → ℝ := fun s =>
      ∑ idx ∈ activeIdxA (HOf s) v P_grp,
        ∫ p : Metric.sphere (0 : Space 3) 1 × ℝ,
          ‖∑ P ∈ P_grp.filter (fun P => P ∈ paramCube (HOf s) v idx),
            Assembly3DProp63L1.polarDensity P (h_seq s P) p‖ ^ 2
            ∂((volume : Measure (Space 3)).toSphere.prod volume)
    have hL2_nn : ∀ s, 0 ≤ L2Of s := fun s =>
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    have hprod_le4 : ∀ s ≤ m, ∏ j ∈ Finset.Icc 1 s, (1 + (HOf j) ^ (-2 : ℤ)) ≤ 4 := by
      intro s hs
      refine (prod_one_add_le_exp_sum _ _ fun j _ => zpow_nonneg (hH_pos j).le _).trans ?_
      have hsum_le1 : ∑ j ∈ Finset.Icc 1 s, (HOf j) ^ (-2 : ℤ) ≤ 1 := by
        have h1 : ∑ j ∈ Finset.Icc 1 s, (HOf j) ^ (-2 : ℤ) ≤ ∑ j ∈ Finset.Icc 1 m, epsOf j := by
          refine (Finset.sum_le_sum fun j _ => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hs) fun _ _ _ => Real.rpow_nonneg (hH_pos _).le _)
          dsimp [epsOf]; rw [← Real.rpow_intCast (HOf j) (-2)]
          exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by norm_num)
        linarith [heps_sum_le]
      calc Real.exp (∑ j ∈ Finset.Icc 1 s, (HOf j) ^ (-2 : ℤ)) ≤ Real.exp 1 := Real.exp_le_exp.2 hsum_le1
        _ ≤ 4 := by
          have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
          rw [Real.exp_neg] at h1
          have h2 : Real.exp (1 / 2) ≤ 2 := by
            rw [← inv_inv (Real.exp (1 / 2))]
            exact (inv_anti₀ (by norm_num) (by linarith : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹)).trans (by norm_num)
          have h3 : Real.exp 1 = Real.exp (1 / 2) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
          rw [h3]; exact (pow_le_pow_left₀ (Real.exp_pos _).le h2 2).trans (by norm_num)
    have htele_L2 : ∀ s ≤ m,
        L2Of s ≤ (∏ j ∈ Finset.Icc 1 s, (1 + (HOf j) ^ (-2 : ℤ))) *
          (L2Of 0 + (∑ j ∈ Finset.Icc 1 s, (HOf j) ^ (-(10 : ℤ))) * ∑ P ∈ P_grp, P.2 ^ 2) := by
      intro s
      induction s with
      | zero => intro _; simp
      | succ k ih =>
        intro hk1
        have hstep := hL2_step (k + 1) (Nat.succ_pos k) hk1
        simp only [Nat.add_sub_cancel] at hstep
        have hih := ih (by omega)
        have h1_nn : 0 ≤ 1 + (HOf (k + 1)) ^ (-2 : ℤ) := by positivity
        have hprod_succ : ∏ j ∈ Finset.Icc 1 (k + 1), (1 + (HOf j) ^ (-2 : ℤ)) =
            (∏ j ∈ Finset.Icc 1 k, (1 + (HOf j) ^ (-2 : ℤ))) * (1 + (HOf (k + 1)) ^ (-2 : ℤ)) :=
          Finset.prod_Icc_succ_top (Nat.succ_pos k) _
        have hsum_succ : ∑ j ∈ Finset.Icc 1 (k + 1), (HOf j) ^ (-(10 : ℤ)) =
            (∑ j ∈ Finset.Icc 1 k, (HOf j) ^ (-(10 : ℤ))) + (HOf (k + 1)) ^ (-(10 : ℤ)) :=
          Finset.sum_Icc_succ_top (Nat.succ_pos k) _
        have hprod_ge1 : 1 ≤ ∏ j ∈ Finset.Icc 1 (k + 1), (1 + (HOf j) ^ (-2 : ℤ)) := by
          have hgen : ∀ s : Finset ℕ, 1 ≤ ∏ j ∈ s, (1 + (HOf j) ^ (-2 : ℤ)) := by
            intro t; induction t using Finset.induction_on with
            | empty => simp
            | insert a u ha ihu =>
              rw [Finset.prod_insert ha]
              have ha1 : 1 ≤ 1 + (HOf a) ^ (-2 : ℤ) := by linarith [zpow_nonneg (hH_pos a).le (-2 : ℤ)]
              calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
                _ ≤ (1 + (HOf a) ^ (-2 : ℤ)) * ∏ j ∈ u, (1 + (HOf j) ^ (-2 : ℤ)) :=
                    mul_le_mul ha1 ihu zero_le_one (by linarith)
          exact hgen _
        have hP2_nn : 0 ≤ ∑ P ∈ P_grp, P.2 ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have herr_le : (HOf (k + 1)) ^ (-(10 : ℤ)) * ∑ P ∈ P_grp, P.2 ^ 2 ≤
            (∏ j ∈ Finset.Icc 1 (k + 1), (1 + (HOf j) ^ (-2 : ℤ))) * ((HOf (k + 1)) ^ (-(10 : ℤ)) * ∑ P ∈ P_grp, P.2 ^ 2) := by
          calc _ = 1 * ((HOf (k + 1)) ^ (-(10 : ℤ)) * ∑ P ∈ P_grp, P.2 ^ 2) := (one_mul _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_right hprod_ge1 (mul_nonneg (zpow_nonneg (hH_pos _).le _) hP2_nn)
        calc L2Of (k + 1)
            ≤ (1 + (HOf (k + 1)) ^ (-2 : ℤ)) * L2Of k + (HOf (k + 1)) ^ (-(10 : ℤ)) * ∑ P ∈ P_grp, P.2 ^ 2 := hstep
          _ ≤ (1 + (HOf (k + 1)) ^ (-2 : ℤ)) * ((∏ j ∈ Finset.Icc 1 k, (1 + (HOf j) ^ (-2 : ℤ))) *
                (L2Of 0 + (∑ j ∈ Finset.Icc 1 k, (HOf j) ^ (-(10 : ℤ))) * ∑ P ∈ P_grp, P.2 ^ 2)) +
              (∏ j ∈ Finset.Icc 1 (k + 1), (1 + (HOf j) ^ (-2 : ℤ))) * ((HOf (k + 1)) ^ (-(10 : ℤ)) * ∑ P ∈ P_grp, P.2 ^ 2) :=
              add_le_add (mul_le_mul_of_nonneg_left hih h1_nn) herr_le
          _ = (∏ j ∈ Finset.Icc 1 (k + 1), (1 + (HOf j) ^ (-2 : ℤ))) *
                (L2Of 0 + ((∑ j ∈ Finset.Icc 1 k, (HOf j) ^ (-(10 : ℤ))) + (HOf (k + 1)) ^ (-(10 : ℤ))) * ∑ P ∈ P_grp, P.2 ^ 2) := by
              rw [hprod_succ]; ring
          _ = _ := by rw [hsum_succ]
    have hL2_m := htele_L2 m le_rfl
    have hsum10_le1 : ∑ j ∈ Finset.Icc 1 m, (HOf j) ^ (-(10 : ℤ)) ≤ 1 := by
      have h1 : ∑ j ∈ Finset.Icc 1 m, (HOf j) ^ (-(10 : ℤ)) ≤ ∑ j ∈ Finset.Icc 1 m, epsOf j :=
        Finset.sum_le_sum fun j _ => by
          dsimp [epsOf]; rw [← Real.rpow_intCast (HOf j) (-10)]
          exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by norm_num)
      linarith [heps_sum_le]
    have hL2_real : L2Of m ≤ C_L2_err * (∑ P ∈ P_grp, P.2 ^ 2) + 4 * L2Of 0 := by
      have hP2_nn : 0 ≤ ∑ P ∈ P_grp, P.2 ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hpr4 := hprod_le4 m le_rfl
      calc L2Of m ≤ (∏ j ∈ Finset.Icc 1 m, (1 + (HOf j) ^ (-2 : ℤ))) *
              (L2Of 0 + (∑ j ∈ Finset.Icc 1 m, (HOf j) ^ (-(10 : ℤ))) * ∑ P ∈ P_grp, P.2 ^ 2) := hL2_m
        _ ≤ 4 * (L2Of 0 + 1 * ∑ P ∈ P_grp, P.2 ^ 2) :=
            mul_le_mul hpr4 (add_le_add le_rfl (mul_le_mul_of_nonneg_right hsum10_le1 hP2_nn))
              (add_nonneg (hL2_nn 0) (mul_nonneg (Finset.sum_nonneg fun _ _ => zpow_nonneg (hH_pos _).le _) hP2_nn))
              (by norm_num)
        _ ≤ C_L2_err * (∑ P ∈ P_grp, P.2 ^ 2) + 4 * L2Of 0 := by dsimp [C_L2_err]; linarith [hP2_nn]
    -- Convert `L2Of m` and `L2Of 0` back to `ENNReal` `eLpNorm` squares!
    have hHm : HOf m = (2 : ℝ) ^ e_top := by dsimp [HOf]; rw [heOf_m]
    have hH0 : HOf 0 = (2 : ℝ) ^ e_bot := by dsimp [HOf]; rw [heOf_0]
    have hmem_m : ∀ idx ∈ activeIdxA ((2 : ℝ) ^ e_top) v P_grp,
        MemLp (fun p => ∑ P ∈ P_grp.filter (fun P => P ∈ paramCube ((2 : ℝ) ^ e_top) v idx),
          Assembly3DProp63L1.polarDensity P (h_seq m P) p) 2 ((volume : Measure (Space 3)).toSphere.prod volume) := by
      intro idx _
      refine memLp_two_finset_sum _ _ fun P hP => ?_
      have hP_grp := (Finset.mem_filter.1 hP).1
      have hrs := hrShift_le m le_rfl
      exact (polarDensity_regularity c₀ C₀ hc₀ hc₀C₀ P (h_seq m P) (hprops m le_rfl P hP_grp).1
        (fun ρ hρ u => (hprops m le_rfl P hP_grp).2.1 ρ
          (fun h1 => hρ ⟨by linarith [h1.1, le_trans hrs (min_le_left _ _)],
            by linarith [h1.2, le_trans hrs (min_le_right _ _)]⟩) u)).2.2.2.2
    have hmem_0 : ∀ idx ∈ activeIdxA ((2 : ℝ) ^ e_bot) v P_grp,
        MemLp (fun p => ∑ P ∈ P_grp.filter (fun P => P ∈ paramCube ((2 : ℝ) ^ e_bot) v idx),
          Assembly3DProp63L1.polarDensity P (h_amp P) p) 2 ((volume : Measure (Space 3)).toSphere.prod volume) := by
      intro idx _
      refine memLp_two_finset_sum _ _ fun P hP => ?_
      have hP_grp := (Finset.mem_filter.1 hP).1
      exact (polarDensity_regularity c₀ C₀ hc₀ hc₀C₀ P (h_amp P) (hh_amp P hP_grp).2
        (fun ρ hρ u => hh_supp P hP_grp ρ (fun h1 => hρ ⟨by linarith [h1.1], by linarith [h1.2]⟩) u)).2.2.2.2
    have hLHS_eq : ∑ idx ∈ activeIdxA ((2 : ℝ) ^ e_top) v P_grp,
        (eLpNorm (fun p => ∑ P ∈ P_grp.filter (fun P => P ∈ paramCube ((2 : ℝ) ^ e_top) v idx),
          Assembly3DProp63L1.polarDensity P (h_seq m P) p)
          2 ((volume : Measure (Space 3)).toSphere.prod volume)) ^ (2 : ℕ) = ENNReal.ofReal (L2Of m) := by
      dsimp [L2Of]; rw [hHm, ENNReal.ofReal_sum_of_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _]
      exact Finset.sum_congr rfl fun idx hidx => eLpNorm_two_sq_eq_ofReal_integral (hmem_m idx hidx)
    have hRHS_eq : ∑ idx ∈ activeIdxA ((2 : ℝ) ^ e_bot) v P_grp,
        (eLpNorm (fun p => ∑ P ∈ P_grp.filter (fun P => P ∈ paramCube ((2 : ℝ) ^ e_bot) v idx),
          Assembly3DProp63L1.polarDensity P (h_amp P) p)
          2 ((volume : Measure (Space 3)).toSphere.prod volume)) ^ (2 : ℕ) = ENNReal.ofReal (L2Of 0) := by
      dsimp [L2Of]; rw [hH0, ENNReal.ofReal_sum_of_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _]
      refine Finset.sum_congr rfl fun idx hidx => ?_
      rw [eLpNorm_two_sq_eq_ofReal_integral (hmem_0 idx hidx)]
      congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      congr 1; congr 1; refine Finset.sum_congr rfl fun P hP => ?_
      have hP_grp := (Finset.mem_filter.1 hP).1
      unfold Assembly3DProp63L1.polarDensity
      rw [h0_eq P hP_grp, hrad_sph _ p.2 (p.1 : Space 3) p.1.2]
    rw [hLHS_eq, hRHS_eq, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (mul_nonneg (by norm_num) (hL2_nn 0))]
    exact ENNReal.ofReal_le_ofReal hL2_real


end

end ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Assemble
