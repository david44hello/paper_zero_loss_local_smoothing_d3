-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Proofs.Wave2Interfaces
public import ZeroLossLocalSmoothing.Proofs.LocalIteration
public import ZeroLossLocalSmoothing.Proofs.Matching3D
public import ZeroLossLocalSmoothing.Proofs.WideContact3D
public import ZeroLossLocalSmoothing.Proofs.StationaryPhase
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

open Finset MeasureTheory Set Classical
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform

namespace ZeroLossLocalSmoothing.Proofs.Assembly3DProp63IP

noncomputable section

/-! ### Module B3: Step 4 Inner Product Bounds (`same_group_ip_bound` & `cross_group_ip_bound`) -/

private lemma ePhase_norm (t : ℝ) : ‖ePhase t‖ = 1 := by
  rw [ePhase]
  have hre : (2 * Real.pi * Complex.I * (t : ℂ)).re = 0 := by simp [Complex.mul_re]
  rw [Complex.norm_exp, hre, Real.exp_zero]

private lemma ePhase_add (a b : ℝ) : ePhase (a + b) = ePhase a * ePhase b := by
  simp only [ePhase, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma ePhase_conj (t : ℝ) : starRingEnd ℂ (ePhase t) = ePhase (-t) := by
  simp only [ePhase, ← Complex.exp_conj]
  congr 1
  simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]

private lemma continuous_ePhase : Continuous ePhase := by
  unfold ePhase; fun_prop

def polarDensity (P : Param 3) (h : ℝ → Space 3 → ℂ)
    (p : Metric.sphere (0 : Space 3) 1 × ℝ) : ℂ :=
  ((P.2 : ℝ) : ℂ) * ePhase (-(p.2 * piProj (p.1 : Space 3) P)) * h p.2 (p.1 : Space 3)

def HasAmpBoundJ (J : ℕ) (A C : ℝ) (h : ℝ → Space 3 → ℂ) : Prop :=
  (∀ a b : ℕ, a + b ≤ J → ∀ ρ : ℝ, ∀ u : Space 3, u ∈ unitSphere 3 →
    ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) u) ρ‖ ≤ C * A ^ b) ∧
  ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h p.1 p.2)

/-- Polar `L²` inner product on `𝕊² × ℝ`. -/
def ipPolar (g₁ g₂ : Metric.sphere (0 : Space 3) 1 × ℝ → ℂ) : ℂ :=
  ∫ p : Metric.sphere (0 : Space 3) 1 × ℝ,
    g₁ p * starRingEnd ℂ (g₂ p) ∂((volume : Measure (Space 3)).toSphere.prod volume)

/-! ### B3a: 1D Non-Stationary Phase IBP (`ibp_1d_nonstationary`) -/

/-- Derivative bound for the reciprocal `(φ')⁻¹`: if `D / 2 ≤ |φ'(x)|` and
`|φ^{(k)}(x)| ≤ C_φ k * D` on an open set `U` containing `[a, b]`, then
`‖iteratedDeriv k (fun t => (2πi φ'(t))⁻¹) x‖ ≤ C_inv k * D⁻¹` on `[a, b]`. -/
private lemma iteratedDeriv_inv_phase_le (C_φ : ℕ → ℝ) (hC_φ : ∀ k, 0 < C_φ k) :
    ∀ k : ℕ, ∃ C_w : ℝ, 0 < C_w ∧
      ∀ (U : Set ℝ) (hU : IsOpen U) (D : ℝ) (hD : 0 < D) (φ : ℝ → ℝ),
        ContDiffOn ℝ (∞ : WithTop ℕ∞) φ U →
        (∀ x ∈ U, D / 2 ≤ |deriv φ x|) →
        (∀ m ≤ k + 1, ∀ x ∈ U, |iteratedDeriv m φ x| ≤ C_φ m * D) →
        ∀ x ∈ U,
          ‖iteratedDeriv k (fun t => (2 * (Real.pi : ℂ) * Complex.I * ((deriv φ t : ℝ) : ℂ))⁻¹) x‖ ≤
            C_w * D⁻¹ := by
  intro k
  -- Prove stronger claim: for all `n ≤ k`, `‖iteratedDeriv n w x‖ ≤ C_w * D⁻¹`
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | m
    · refine ⟨1, zero_lt_one, fun U _ D hD φ _ hlb _ x hx => ?_⟩
      rw [iteratedDeriv_zero, norm_inv, norm_mul, norm_mul, norm_mul,
        Complex.norm_real, Complex.norm_real, Complex.norm_I, Complex.norm_ofNat,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
      have hlb' : D / 2 ≤ |deriv φ x| := hlb x hx
      have hden_ge : D ≤ 2 * Real.pi * |deriv φ x| := by
        have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
        nlinarith
      rw [one_mul]
      exact inv_anti₀ hD hden_ge
    · -- For `m + 1`: use `deriv w t = -w t ^ 2 * (2πi φ'' t)` and Leibniz on `iteratedDeriv m (deriv w)`!
      -- Wait: `deriv w t * (2πi φ'(t)) = -w t * (2πi φ''(t))` is even cleaner, or directly:
      -- Let `g(t) := 2πi φ'(t)`, so `w(t) * g(t) = 1` on `U`!
      -- Differentiating `m + 1` times on `U` gives:
      -- `0 = iteratedDeriv (m + 1) (w * g) x = (iteratedDeriv (m + 1) w x) * g x + ∑_{j=0}^m choose(m+1, j) * w^{(j)}(x) * g^{(m+1-j)}(x)`!
      -- Divide by `|g(x)| ≥ D`!
      have hprev : ∀ j : Fin (m + 1), ∃ C_j : ℝ, 0 < C_j ∧
          ∀ (U : Set ℝ) (hU : IsOpen U) (D : ℝ) (hD : 0 < D) (φ : ℝ → ℝ),
            ContDiffOn ℝ (∞ : WithTop ℕ∞) φ U →
            (∀ x ∈ U, D / 2 ≤ |deriv φ x|) →
            (∀ r ≤ j.1 + 1, ∀ x ∈ U, |iteratedDeriv r φ x| ≤ C_φ r * D) →
            ∀ x ∈ U,
              ‖iteratedDeriv j.1 (fun t => (2 * (Real.pi : ℂ) * Complex.I * ((deriv φ t : ℝ) : ℂ))⁻¹) x‖ ≤
                C_j * D⁻¹ :=
        fun j => ih j.1 (Nat.lt_succ_iff.2 (Nat.le_of_lt_succ j.2))
      choose Cj hCj_pos hCj using hprev
      let C_w : ℝ := ∑ j : Fin (m + 1),
        (((m + 1).choose j.1 : ℝ) * Cj j * (2 * Real.pi * C_φ (m + 2 - j.1)))
      have hCw_pos : 0 < C_w :=
        Finset.sum_pos (fun j _ => mul_pos (mul_pos (Nat.cast_pos.2 (Nat.choose_pos (Nat.le_of_lt j.2)))
          (hCj_pos j)) (mul_pos (mul_pos (by norm_num) Real.pi_pos) (hC_φ _))) Finset.univ_nonempty
      refine ⟨C_w, hCw_pos, fun U hU D hD φ hφ hlb hbd x hx => ?_⟩
      let g : ℝ → ℂ := fun t => 2 * (Real.pi : ℂ) * Complex.I * ((deriv φ t : ℝ) : ℂ)
      let w : ℝ → ℂ := fun t => (g t)⁻¹
      have hg_ne : ∀ t ∈ U, g t ≠ 0 := by
        intro t ht
        have hdt : deriv φ t ≠ 0 := by
          have h1 := hlb t ht
          intro h0; rw [h0, abs_zero] at h1; linarith
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
          (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero)
          (Complex.ofReal_ne_zero.2 hdt)
      have hg_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) g U := by
        have hderiv_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) (deriv φ) U := by
          have h1 := hφ.derivWithin hU.uniqueDiffOn (m := (∞ : WithTop ℕ∞)) (by simp)
          exact h1.congr fun t ht => (derivWithin_of_isOpen hU ht).symm
        exact contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hderiv_cd)
      have hw_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) w U := hg_cd.inv hg_ne
      have hwg_one : (fun t => w t * g t) =ᶠ[nhds x] (fun _ => (1 : ℂ)) :=
        Filter.eventually_of_mem (hU.mem_nhds hx) fun t ht => inv_mul_cancel₀ (hg_ne t ht)
      have hzero : iteratedDeriv (m + 1) (w * g) x = 0 := by
        change iteratedDeriv (m + 1) (fun t => w t * g t) x = 0
        simp [hwg_one.iteratedDeriv_eq, iteratedDeriv_const]
      have hleib := iteratedDeriv_mul (n := m + 1)
        ((hw_cd.contDiffAt (hU.mem_nhds hx)).of_le (by simp))
        ((hg_cd.contDiffAt (hU.mem_nhds hx)).of_le (by simp))
      rw [hzero] at hleib
      -- Split off the `j = m + 1` term from `Finset.range (m + 2)`
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
        iteratedDeriv_zero] at hleib
      have hsolve : iteratedDeriv (m + 1) w x * g x =
          -∑ j ∈ Finset.range (m + 1),
            (((m + 1).choose j : ℝ) : ℂ) * iteratedDeriv j w x * iteratedDeriv (m + 1 - j) g x := by
        linear_combination -hleib
      have hgx_ge : D ≤ ‖g x‖ := by
        dsimp [g]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
          Complex.norm_I, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
        have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
        nlinarith [hlb x hx]
      have hiter_g : ∀ r ≤ m + 1, ‖iteratedDeriv r g x‖ ≤ 2 * Real.pi * C_φ (r + 1) * D := by
        intro r hr
        let Lc : ℝ →L[ℝ] ℂ := (2 * (Real.pi : ℂ) * Complex.I) • Complex.ofRealCLM
        have hg_eq_L : g = fun t => Lc (deriv φ t) := by
          ext t; simp [g, Lc]
        have hcd_dφ : ContDiffOn ℝ (∞ : WithTop ℕ∞) (deriv φ) U :=
          (hφ.derivWithin hU.uniqueDiffOn (m := (∞ : WithTop ℕ∞)) (by simp)).congr
            fun t ht => (derivWithin_of_isOpen hU ht).symm
        have hcd_iter_dφ : ∀ s : ℕ, ContDiffOn ℝ (∞ : WithTop ℕ∞) (iteratedDeriv s (deriv φ)) U := by
          intro s
          induction s with
          | zero => simpa [iteratedDeriv_zero] using hcd_dφ
          | succ n ihn =>
            have h1 := ihn.derivWithin hU.uniqueDiffOn (m := (∞ : WithTop ℕ∞)) (by simp)
            exact h1.congr fun t ht => by
              rw [iteratedDeriv_succ]; exact (derivWithin_of_isOpen hU ht).symm
        have hL_comm : ∀ (s : ℕ) (y : ℝ), y ∈ U →
            iteratedDeriv s g y = Lc (iteratedDeriv s (deriv φ) y) := by
          intro s
          induction s with
          | zero => intro y _; simp [iteratedDeriv_zero, hg_eq_L]
          | succ n ihn =>
            intro y hy
            have hfun : iteratedDeriv n g =ᶠ[nhds y] fun t => Lc (iteratedDeriv n (deriv φ) t) :=
              Filter.eventually_of_mem (hU.mem_nhds hy) fun t ht => ihn t ht
            rw [iteratedDeriv_succ, iteratedDeriv_succ, hfun.deriv_eq]
            have hdiff : DifferentiableAt ℝ (iteratedDeriv n (deriv φ)) y :=
              ((hcd_iter_dφ n).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
            exact (Lc.hasFDerivAt.comp_hasDerivAt y hdiff.hasDerivAt).deriv
        have heq_g : iteratedDeriv r g x =
            (2 * (Real.pi : ℂ) * Complex.I) * ((iteratedDeriv (r + 1) φ x : ℝ) : ℂ) := by
          rw [hL_comm r x hx, ← iteratedDeriv_succ']
          simp [Lc]
        rw [heq_g, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos, mul_one]
        have hbd_r := hbd (r + 1) (by omega) x hx
        calc 2 * Real.pi * |iteratedDeriv (r + 1) φ x|
            ≤ 2 * Real.pi * (C_φ (r + 1) * D) :=
              mul_le_mul_of_nonneg_left hbd_r (by positivity)
          _ = 2 * Real.pi * C_φ (r + 1) * D := by ring
      have hmul_le : ‖iteratedDeriv (m + 1) w x‖ * ‖g x‖ ≤ C_w := by
        rw [← norm_mul, hsolve, norm_neg]
        refine (norm_sum_le _ _).trans ?_
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        have hj_bd := hCj j U hU D hD φ hφ hlb (fun r hr => hbd r (by omega)) x hx
        have hg_bd := hiter_g (m + 1 - j.1) (by omega)
        have hsub : m + 1 - j.1 + 1 = m + 2 - j.1 := by omega
        rw [hsub] at hg_bd
        calc ((m + 1).choose j.1 : ℝ) * ‖iteratedDeriv j.1 w x‖ * ‖iteratedDeriv (m + 1 - j.1) g x‖
            ≤ ((m + 1).choose j.1 : ℝ) * (Cj j * D⁻¹) * (2 * Real.pi * C_φ (m + 2 - j.1) * D) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hj_bd (Nat.cast_nonneg _)) hg_bd (norm_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hCj_pos j).le (inv_nonneg.2 hD.le)))
          _ = ((m + 1).choose j.1 : ℝ) * Cj j * (2 * Real.pi * C_φ (m + 2 - j.1)) * (D⁻¹ * D) := by ring
          _ = ((m + 1).choose j.1 : ℝ) * Cj j * (2 * Real.pi * C_φ (m + 2 - j.1)) := by
              rw [inv_mul_cancel₀ hD.ne', mul_one]
      have hD_mul : ‖iteratedDeriv (m + 1) w x‖ * D ≤ C_w :=
        (mul_le_mul_of_nonneg_left hgx_ge (norm_nonneg _)).trans hmul_le
      rwa [← le_div_iff₀ hD, div_eq_mul_inv] at hD_mul

/-- **1D Non-Stationary Phase IBP** of arbitrary order `l : ℕ`:
If `f : ℝ → ℂ` is `C^∞` and vanishes outside `[a, b]`, `φ : ℝ → ℝ` is `C^∞` on an open set
`U ⊇ [a, b]` with `D / 2 ≤ |φ'|` and `|φ^{(k)}| ≤ C_φ k * D` on `U`, and
`‖f^{(k)}‖ ≤ M * A^k` on `[a, b]` (`1 ≤ A`), then
`‖∫ x, ePhase (φ x) * f x‖ ≤ C_ns * (b - a) * M * (A / D)^l`. -/
private lemma ibp_1d_nonstationary (C_φ : ℕ → ℝ) (hC_φ : ∀ k, 0 < C_φ k) (l : ℕ) :
    ∃ C_ns : ℝ, 0 < C_ns ∧
      ∀ (a b D A M : ℝ) (U : Set ℝ) (φ : ℝ → ℝ) (f : ℝ → ℂ),
        a ≤ b → 0 < D → 1 ≤ A → 0 ≤ M →
        IsOpen U → Icc a b ⊆ U →
        ContDiffOn ℝ (∞ : WithTop ℕ∞) φ U →
        (∀ x ∈ U, D / 2 ≤ |deriv φ x|) →
        (∀ k ≤ l + 1, ∀ x ∈ U, |iteratedDeriv k φ x| ≤ C_φ k * D) →
        ContDiff ℝ (∞ : WithTop ℕ∞) f →
        (∀ x, x ∉ Icc a b → f x = 0) →
        (∀ k ≤ l, ∀ x ∈ Icc a b, ‖iteratedDeriv k f x‖ ≤ M * A ^ k) →
        ‖∫ x : ℝ, ePhase (φ x) * f x‖ ≤ C_ns * (b - a) * M * (A / D) ^ l := by
  choose C_w hCw_pos hCw using iteratedDeriv_inv_phase_le C_φ hC_φ
  -- Recursive constant `K(k, m)` for `‖iteratedDeriv m (T^[k] f) x‖ ≤ K(k, m) * M * A^(k+m) * D^(-k)`
  let K : ℕ → ℕ → ℝ := Nat.rec
    (fun _ => 1)
    (fun _ prev m => ∑ j ∈ Finset.range (m + 2), ((m + 1).choose j : ℝ) * prev j * C_w (m + 1 - j))
  have hK_pos : ∀ k m, 0 < K k m := by
    intro k
    induction k with
    | zero => intro _; exact zero_lt_one
    | succ k ih =>
      intro m
      exact Finset.sum_pos (fun j hj => by
        have hle : j ≤ m + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        exact mul_pos (mul_pos (Nat.cast_pos.2 (Nat.choose_pos hle)) (ih j)) (hCw_pos _))
        ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
  refine ⟨K l 0, hK_pos l 0, fun a b D A M U φ f hab hD hA hM hU hsubU hφ hlb hφ_bd hf hsupp hf_bd => ?_⟩
  let g : ℝ → ℂ := fun t => 2 * (Real.pi : ℂ) * Complex.I * ((deriv φ t : ℝ) : ℂ)
  let w : ℝ → ℂ := fun t => (g t)⁻¹
  have hg_ne : ∀ t ∈ U, g t ≠ 0 := by
    intro t ht
    have hdt : deriv φ t ≠ 0 := by
      have h1 := hlb t ht; intro h0; rw [h0, abs_zero] at h1; linarith
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.2 hdt)
  have hw_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) w U := by
    have hderiv_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) (deriv φ) U :=
      (hφ.derivWithin hU.uniqueDiffOn (m := (∞ : WithTop ℕ∞)) (by simp)).congr
        fun t ht => (derivWithin_of_isOpen hU ht).symm
    exact (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hderiv_cd)).inv hg_ne
  -- Define `T_op h x := if x ∈ U then -deriv (fun t => h t * w t) x else 0`
  let T_op : (ℝ → ℂ) → (ℝ → ℂ) := fun h x => if x ∈ U then -deriv (fun t => h t * w t) x else 0
  -- Single-step properties of `T_op` for any `h ∈ C^∞` supported in `Icc a b`
  have hT_step : ∀ (h : ℝ → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) h → (∀ x, x ∉ Icc a b → h x = 0) →
      ContDiff ℝ (∞ : WithTop ℕ∞) (T_op h) ∧
      (∀ x, x ∉ Icc a b → T_op h x = 0) ∧
      (∫ x : ℝ, ePhase (φ x) * h x) = ∫ x : ℝ, ePhase (φ x) * T_op h x := by
    intro h hh hh_supp
    have hT_supp : ∀ x, x ∉ Icc a b → T_op h x = 0 := by
      intro x hx
      dsimp [T_op]
      split_ifs with hxU
      · have hEq : (fun t => h t * w t) =ᶠ[nhds x] (fun _ => (0 : ℂ)) :=
          Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hx) fun t ht => by
            simp [hh_supp t ht]
        rw [hEq.deriv_eq, deriv_const, neg_zero]
      · rfl
    have hT_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (T_op h) := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hxU : x ∈ U
      · have hhw : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun t => h t * w t) U := hh.contDiffOn.mul hw_cd
        have hd_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun t => -deriv (fun s => h s * w s) t) U :=
          ((hhw.derivWithin hU.uniqueDiffOn (m := (∞ : WithTop ℕ∞)) (by simp)).congr
            fun t ht => (derivWithin_of_isOpen hU ht).symm).neg
        exact (hd_cd.contDiffAt (hU.mem_nhds hxU)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hU.mem_nhds hxU) fun t ht => by simp [T_op, ht])
      · have hxNot : x ∉ Icc a b := fun hxI => hxU (hsubU hxI)
        exact contDiffAt_const.congr_of_eventuallyEq
          (Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hxNot) fun t ht => hT_supp t ht)
    -- Integrate by parts on an open neighborhood `[a - δ, b + δ] ⊆ U`!
    have hcompact : IsCompact (Icc a b) := isCompact_Icc
    obtain ⟨δ, hδ_pos, hδ_sub⟩ : ∃ δ > 0, Icc (a - δ) (b + δ) ⊆ U := by
      -- Every `x ∈ Icc a b` has a ball in `U`; by compactness, take positive distance to `Uᶜ` (or finite cover)
      by_cases hUc : Uᶜ.Nonempty
      · have hpos : ∀ x ∈ Icc a b, 0 < Metric.infDist x Uᶜ := fun x hx =>
          (hU.isClosed_compl.notMem_iff_infDist_pos hUc).1 (fun h => h (hsubU hx))
        obtain ⟨x₀, hx₀, hmin⟩ := hcompact.exists_isMinOn ⟨a, left_mem_Icc.2 hab⟩
          (Metric.continuous_infDist_pt Uᶜ).continuousOn
        refine ⟨Metric.infDist x₀ Uᶜ / 2, half_pos (hpos x₀ hx₀), fun y hy => ?_⟩
        -- Closest point in `Icc a b` to `y` is `z = max a (min b y)`, with `|y - z| ≤ δ < infDist z Uᶜ`
        let z : ℝ := max a (min b y)
        have hzI : z ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
        have hyz : dist y z ≤ Metric.infDist x₀ Uᶜ / 2 := by
          rw [Real.dist_eq, abs_le]
          dsimp [z]
          rcases le_total y a with hya | hay
          · rw [min_eq_right (hya.trans hab), max_eq_left hya]; constructor <;> linarith [hy.1, hpos x₀ hx₀]
          · rcases le_total y b with hyb | hby
            · rw [min_eq_right hyb, max_eq_right hay]; constructor <;> linarith [hpos x₀ hx₀]
            · rw [min_eq_left hby, max_eq_right hab]; constructor <;> linarith [hy.2, hpos x₀ hx₀]
        by_contra hyNot
        have hlt : Metric.infDist z Uᶜ ≤ dist y z := by
          rw [dist_comm]; exact Metric.infDist_le_dist_of_mem hyNot
        have hge : Metric.infDist x₀ Uᶜ ≤ Metric.infDist z Uᶜ := hmin hzI
        linarith [hpos x₀ hx₀]
      · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUc
        exact ⟨1, zero_lt_one, by simp [hUc]⟩
    let a' : ℝ := a - δ
    let b' : ℝ := b + δ
    have hab' : a' ≤ b' := by dsimp [a', b']; linarith
    have hint_eq : ∀ (F : ℝ → ℂ), (∀ x, x ∉ Icc a b → F x = 0) →
        (∫ x : ℝ, F x) = ∫ x in a'..b', F x := by
      intro F hF0
      rw [intervalIntegral.integral_of_le hab']
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hF0 x fun hxI => hx ?_).symm
      exact ⟨by dsimp [a']; linarith [hxI.1], by dsimp [b']; linarith [hxI.2]⟩
    have hIBP : (∫ x : ℝ, ePhase (φ x) * h x) = ∫ x : ℝ, ePhase (φ x) * T_op h x := by
      rw [hint_eq (fun x => ePhase (φ x) * h x) (fun x hx => by simp [hh_supp x hx]),
        hint_eq (fun x => ePhase (φ x) * T_op h x) (fun x hx => by simp [hT_supp x hx])]
      -- Fundamental theorem of calculus on `[a', b']` for `F(t) := ePhase (φ t) * (h t * w t)`!
      let F : ℝ → ℂ := fun t => ePhase (φ t) * (h t * w t)
      have hF_deriv : ∀ t ∈ uIcc a' b',
          HasDerivAt F (ePhase (φ t) * h t - ePhase (φ t) * T_op h t) t := by
        intro t ht
        rw [uIcc_of_le hab'] at ht
        have htU : t ∈ U := hδ_sub ht
        have hφ_d : HasDerivAt φ (deriv φ t) t :=
          ((hφ.contDiffAt (hU.mem_nhds htU)).differentiableAt (by simp)).hasDerivAt
        have heph_d : HasDerivAt (fun s => ePhase (φ s)) (g t * ePhase (φ t)) t := by
          unfold ePhase
          have h1 : HasDerivAt (fun s => 2 * (Real.pi : ℂ) * Complex.I * ((φ s : ℝ) : ℂ)) (g t) t := by
            have hofR : HasDerivAt (fun s => ((φ s : ℝ) : ℂ)) ((deriv φ t : ℝ) : ℂ) t :=
              Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hφ_d
            simpa [g] using hofR.const_mul (2 * (Real.pi : ℂ) * Complex.I)
          simpa [mul_comm] using h1.cexp
        have hhw_d : HasDerivAt (fun s => h s * w s) (deriv (fun s => h s * w s) t) t :=
          (((hh.contDiffAt.mul (hw_cd.contDiffAt (hU.mem_nhds htU))).differentiableAt (by simp))).hasDerivAt
        have hprod := heph_d.mul hhw_d
        have hval : g t * ePhase (φ t) * (h t * w t) + ePhase (φ t) * deriv (fun s => h s * w s) t =
            ePhase (φ t) * h t - ePhase (φ t) * T_op h t := by
          simp only [T_op, htU, ↓reduceIte]
          have hgw : g t * w t = 1 := mul_inv_cancel₀ (hg_ne t htU)
          calc g t * ePhase (φ t) * (h t * w t) + ePhase (φ t) * deriv (fun s => h s * w s) t
              = ePhase (φ t) * h t * (g t * w t) + ePhase (φ t) * deriv (fun s => h s * w s) t := by ring
            _ = ePhase (φ t) * h t * 1 + ePhase (φ t) * deriv (fun s => h s * w s) t := by rw [hgw]
            _ = _ := by ring
        exact hprod.congr_deriv hval
      have hint_sub : IntervalIntegrable (fun t => ePhase (φ t) * h t - ePhase (φ t) * T_op h t) volume a' b' := by
        have hcont1 : ContinuousOn (fun t => ePhase (φ t) * h t) (uIcc a' b') :=
          (continuous_ePhase.comp_continuousOn (hφ.continuousOn.mono (by rw [uIcc_of_le hab']; exact hδ_sub))).mul
            hh.continuous.continuousOn
        have hcont2 : ContinuousOn (fun t => ePhase (φ t) * T_op h t) (uIcc a' b') :=
          (continuous_ePhase.comp_continuousOn (hφ.continuousOn.mono (by rw [uIcc_of_le hab']; exact hδ_sub))).mul
            hT_cd.continuous.continuousOn
        exact (hcont1.sub hcont2).intervalIntegrable
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_sub
      have hFa' : F a' = 0 := by simp [F, hh_supp a' (fun h => by dsimp [a'] at h; linarith [h.1])]
      have hFb' : F b' = 0 := by simp [F, hh_supp b' (fun h => by dsimp [b'] at h; linarith [h.2])]
      rw [hFa', hFb', sub_self] at hftc
      have hcont1 : ContinuousOn (fun t => ePhase (φ t) * h t) (uIcc a' b') :=
        (continuous_ePhase.comp_continuousOn (hφ.continuousOn.mono (by rw [uIcc_of_le hab']; exact hδ_sub))).mul
          hh.continuous.continuousOn
      have hcont2 : ContinuousOn (fun t => ePhase (φ t) * T_op h t) (uIcc a' b') :=
        (continuous_ePhase.comp_continuousOn (hφ.continuousOn.mono (by rw [uIcc_of_le hab']; exact hδ_sub))).mul
          hT_cd.continuous.continuousOn
      rw [intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable] at hftc
      exact sub_eq_zero.1 hftc
    exact ⟨hT_cd, hT_supp, hIBP⟩
  -- Induction on `k ≤ l` for `T_op^[k] f`
  have hiter : ∀ k ≤ l,
      ContDiff ℝ (∞ : WithTop ℕ∞) (T_op^[k] f) ∧
      (∀ x, x ∉ Icc a b → (T_op^[k] f) x = 0) ∧
      (∫ x : ℝ, ePhase (φ x) * f x) = ∫ x : ℝ, ePhase (φ x) * (T_op^[k] f) x ∧
      (∀ m, k + m ≤ l → ∀ x ∈ Icc a b,
        ‖iteratedDeriv m (T_op^[k] f) x‖ ≤ K k m * M * A ^ (k + m) * D⁻¹ ^ k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨hf, hsupp, rfl, fun m hm x hx => ?_⟩
      simpa [K] using hf_bd m (by omega) x hx
    | succ k ih =>
      intro hkl
      obtain ⟨hk_cd, hk_supp, hk_eq, hk_bd⟩ := ih (by omega)
      obtain ⟨hs_cd, hs_supp, hs_eq⟩ := hT_step (T_op^[k] f) hk_cd hk_supp
      rw [← Function.iterate_succ_apply' T_op k f] at hs_cd hs_supp hs_eq
      refine ⟨hs_cd, hs_supp, hk_eq.trans hs_eq, fun m hm x hx => ?_⟩
      have hxU : x ∈ U := hsubU hx
      have hEq_ev : (T_op^[k + 1] f) =ᶠ[nhds x] (-deriv (T_op^[k] f * w)) :=
        Filter.eventually_of_mem (hU.mem_nhds hxU) fun t ht => by
          rw [Function.iterate_succ_apply']; simp [T_op, ht]; rfl
      rw [hEq_ev.iteratedDeriv_eq, iteratedDeriv_neg, norm_neg, ← iteratedDeriv_succ']
      have hleib := iteratedDeriv_mul (n := m + 1)
        (hk_cd.contDiffAt.of_le (by simp))
        ((hw_cd.contDiffAt (hU.mem_nhds hxU)).of_le (by simp))
      rw [hleib]
      refine (norm_sum_le _ _).trans ?_
      have hK_step : K (k + 1) m = ∑ j ∈ Finset.range (m + 2),
          ((m + 1).choose j : ℝ) * K k j * C_w (m + 1 - j) := rfl
      rw [hK_step, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_le : j ≤ m + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have h1 := hk_bd j (by omega) x hx
      have h2 := hCw (m + 1 - j) U hU D hD φ hφ hlb (fun r hr => hφ_bd r (by omega)) x hxU
      have hA_pow : A ^ (k + j) ≤ A ^ (k + 1 + m) := pow_le_pow_right₀ hA (by omega)
      have hK_nn : 0 ≤ K k j := (hK_pos k j).le
      have hCw_nn : 0 ≤ C_w (m + 1 - j) := (hCw_pos (m + 1 - j)).le
      have hA_nn : 0 ≤ A := by linarith
      calc ((m + 1).choose j : ℝ) * ‖iteratedDeriv j (T_op^[k] f) x‖ * ‖iteratedDeriv (m + 1 - j) w x‖
          ≤ ((m + 1).choose j : ℝ) * (K k j * M * A ^ (k + j) * D⁻¹ ^ k) * (C_w (m + 1 - j) * D⁻¹) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg hK_nn hM) (pow_nonneg hA_nn _))
                (pow_nonneg (inv_nonneg.2 hD.le) _)))
        _ ≤ ((m + 1).choose j : ℝ) * (K k j * M * A ^ (k + 1 + m) * D⁻¹ ^ k) * (C_w (m + 1 - j) * D⁻¹) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
              (mul_nonneg hCw_nn (inv_nonneg.2 hD.le))
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_pow (mul_nonneg hK_nn hM))
              (pow_nonneg (inv_nonneg.2 hD.le) _)
        _ = ((m + 1).choose j : ℝ) * K k j * C_w (m + 1 - j) * M * A ^ (k + 1 + m) * D⁻¹ ^ (k + 1) := by
            rw [pow_succ]; ring
  obtain ⟨hl_cd, hl_supp, hl_eq, hl_bd⟩ := hiter l le_rfl
  rw [hl_eq]
  have hint_Icc : (∫ x : ℝ, ePhase (φ x) * (T_op^[l] f) x) =
      ∫ x in a..b, ePhase (φ x) * (T_op^[l] f) x := by
    rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hl_supp x hx]).symm
  rw [hint_Icc]
  have hbound_pt : ∀ x ∈ Icc a b, ‖ePhase (φ x) * (T_op^[l] f) x‖ ≤ K l 0 * M * (A / D) ^ l := by
    intro x hx
    rw [norm_mul, ePhase_norm, one_mul]
    have h1 := hl_bd 0 (by omega) x hx
    rw [iteratedDeriv_zero, add_zero] at h1
    simpa [div_eq_mul_inv, mul_pow, mul_assoc] using h1
  have hle_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := K l 0 * M * (A / D) ^ l) (fun x hx => hbound_pt x (by
      rw [uIoc_of_le hab] at hx; exact ⟨hx.1.le, hx.2⟩))
  rw [abs_of_nonneg (sub_nonneg.2 hab)] at hle_int
  calc ‖∫ x in a..b, ePhase (φ x) * (T_op^[l] f) x‖
      ≤ K l 0 * M * (A / D) ^ l * (b - a) := hle_int
    _ = K l 0 * (b - a) * M * (A / D) ^ l := by ring

/-! ### B3b: Shared Infrastructure (Copied from `Assembly3D.lean` & `Prop63_L1.lean` + Polar-to-Cartesian IP) -/

def polarToFreq (g : Metric.sphere (0 : Space 3) 1 × ℝ → ℂ) (ξ : Space 3) : ℂ :=
  if hξ : ‖ξ‖ = 0 then 0
  else ((‖ξ‖ : ℂ)⁻¹) *
    g (⟨‖ξ‖⁻¹ • ξ, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hξ]⟩, ‖ξ‖)

private lemma hasDerivAt_ePhase_mul (ξ₀ u : ℝ) :
    HasDerivAt (fun t : ℝ => ePhase (ξ₀ * t))
      ((2 * (Real.pi : ℂ) * Complex.I * (ξ₀ : ℂ)) * ePhase (ξ₀ * u)) u := by
  unfold ePhase
  have h1 : HasDerivAt (fun t : ℝ => 2 * (Real.pi : ℂ) * Complex.I * ((ξ₀ * t : ℝ) : ℂ))
      (2 * (Real.pi : ℂ) * Complex.I * (ξ₀ : ℂ)) u := by
    have hmul : (fun t : ℝ => 2 * (Real.pi : ℂ) * Complex.I * ((ξ₀ * t : ℝ) : ℂ)) =
        fun t : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (ξ₀ : ℂ)) * (t : ℂ) := by
      ext t; push_cast; ring
    rw [hmul]
    have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
    simpa using h0.const_mul (2 * (Real.pi : ℂ) * Complex.I * (ξ₀ : ℂ))
  simpa [mul_comm] using h1.cexp

private lemma ibp_ePhase_one {a b ξ₀ : ℝ} (hξ₀ : ξ₀ ≠ 0) (f : ℝ → ℂ)
    (hf : ∀ u ∈ uIcc a b, DifferentiableAt ℝ f u)
    (hf' : IntervalIntegrable (deriv f) volume a b) :
    (∫ u in a..b, ePhase (ξ₀ * u) * f u) =
      (2 * (Real.pi : ℂ) * Complex.I * (ξ₀ : ℂ))⁻¹ *
        (ePhase (ξ₀ * b) * f b - ePhase (ξ₀ * a) * f a -
          ∫ u in a..b, ePhase (ξ₀ * u) * deriv f u) := by
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (ξ₀ : ℂ)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.2 hξ₀)
  have hF : ∀ u ∈ uIcc a b,
      HasDerivAt (fun t => ePhase (ξ₀ * t) * f t)
        (c * (ePhase (ξ₀ * u) * f u) + ePhase (ξ₀ * u) * deriv f u) u := by
    intro u hu
    have h1 := (hasDerivAt_ePhase_mul ξ₀ u).mul (hf u hu).hasDerivAt
    convert h1 using 1
    dsimp [c]; ring
  have hf_cont : ContinuousOn f (uIcc a b) := fun u hu => (hf u hu).continuousAt.continuousWithinAt
  have h_int1 : IntervalIntegrable (fun u => ePhase (ξ₀ * u) * f u) volume a b :=
    ((continuous_ePhase.comp (continuous_const.mul continuous_id)).continuousOn.mul hf_cont).intervalIntegrable
  have h_int2 : IntervalIntegrable (fun u => ePhase (ξ₀ * u) * deriv f u) volume a b := by
    have hcont : ContinuousOn (fun u : ℝ => ePhase (ξ₀ * u)) (uIcc a b) :=
      (continuous_ePhase.comp (continuous_const.mul continuous_id)).continuousOn
    exact hf'.continuousOn_mul hcont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF ((h_int1.const_mul c).add h_int2)
  rw [intervalIntegral.integral_add (h_int1.const_mul c) h_int2,
    intervalIntegral.integral_const_mul] at hftc
  have hsol : c * (∫ u in a..b, ePhase (ξ₀ * u) * f u) =
      ePhase (ξ₀ * b) * f b - ePhase (ξ₀ * a) * f a - ∫ u in a..b, ePhase (ξ₀ * u) * deriv f u :=
    eq_sub_of_add_eq hftc
  rw [← hsol, inv_mul_cancel_left₀ hc]

private lemma ibp_ePhase_iter (M : ℕ) {a b ξ₀ : ℝ} (hξ₀ : ξ₀ ≠ 0) (f : ℝ → ℂ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) :
    let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (ξ₀ : ℂ)
    (∫ u in a..b, ePhase (ξ₀ * u) * f u) =
      (∑ j ∈ Finset.range M, (-1 : ℂ) ^ j * (c⁻¹) ^ (j + 1) *
        (ePhase (ξ₀ * b) * iteratedDeriv j f b - ePhase (ξ₀ * a) * iteratedDeriv j f a)) +
      (-1 : ℂ) ^ M * (c⁻¹) ^ M * ∫ u in a..b, ePhase (ξ₀ * u) * iteratedDeriv M f u := by
  intro c
  induction M with
  | zero => simp
  | succ m ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    have hfm_diff : ∀ u ∈ uIcc a b, DifferentiableAt ℝ (iteratedDeriv m f) u :=
      fun u _ => hf.differentiable_iteratedDeriv m (by simp) u
    have hfm_int : IntervalIntegrable (deriv (iteratedDeriv m f)) volume a b := by
      have hcont : Continuous (deriv (iteratedDeriv m f)) := by
        rw [← iteratedDeriv_succ]
        exact hf.continuous_iteratedDeriv (m + 1) (by simp)
      exact hcont.intervalIntegrable a b
    have h1 := ibp_ePhase_one hξ₀ (iteratedDeriv m f) hfm_diff hfm_int
    change (-1 : ℂ) ^ m * c⁻¹ ^ m * (∫ u in a..b, ePhase (ξ₀ * u) * iteratedDeriv m f u) = _
    rw [h1, iteratedDeriv_succ]
    ring

private lemma ibp_ePhase_compact (M : ℕ) {c₀ C₀ t : ℝ} (hc₀C₀ : c₀ ≤ C₀) (ht : t ≠ 0)
    (f : ℝ → ℂ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hsupp : ∀ ρ : ℝ, ρ ∉ Icc c₀ C₀ → f ρ = 0) :
    ‖∫ ρ : ℝ, ePhase (t * ρ) * f ρ‖ ≤
      (2 * Real.pi * |t|) ^ (-(M : ℤ)) *
        ∫ ρ in c₀..C₀, ‖iteratedDeriv M f ρ‖ := by
  let a : ℝ := c₀ - 1
  let b : ℝ := C₀ + 1
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hzero_out : ∀ k : ℕ, ∀ ρ : ℝ, ρ ∉ Icc c₀ C₀ → iteratedDeriv k f ρ = 0 := by
    intro k
    induction k with
    | zero => intro ρ hρ; simpa [iteratedDeriv_zero] using hsupp ρ hρ
    | succ n ih =>
      intro ρ hρ
      rw [iteratedDeriv_succ]
      have hopen : IsOpen ((Icc c₀ C₀)ᶜ : Set ℝ) := isClosed_Icc.isOpen_compl
      have hEq : iteratedDeriv n f =ᶠ[nhds ρ] (fun _ => (0 : ℂ)) := by
        filter_upwards [hopen.mem_nhds hρ] with x hx
        exact ih x hx
      rw [hEq.deriv_eq, deriv_const]
  have hint_eq : (∫ ρ : ℝ, ePhase (t * ρ) * f ρ) = ∫ ρ in a..b, ePhase (t * ρ) * f ρ := by
    rw [intervalIntegral.integral_of_le hab]
    have hsub : Function.support (fun ρ => ePhase (t * ρ) * f ρ) ⊆ Ioc a b := by
      intro ρ hρ
      simp only [Function.mem_support, ne_eq] at hρ
      have hmem : ρ ∈ Icc c₀ C₀ := by
        by_contra hnot
        exact hρ (by simp [hsupp ρ hnot])
      exact ⟨by dsimp [a]; linarith [hmem.1], by dsimp [b]; linarith [hmem.2]⟩
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => by
      by_contra hne
      exact hρ (hsub hne)).symm
  rw [hint_eq, ibp_ePhase_iter M ht f hf]
  have hsum0 : ∑ j ∈ Finset.range M,
      (-1 : ℂ) ^ j * (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))⁻¹ ^ (j + 1) *
        (ePhase (t * b) * iteratedDeriv j f b - ePhase (t * a) * iteratedDeriv j f a) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hb : b ∉ Icc c₀ C₀ := fun h => by dsimp [b] at h; linarith [h.2]
    have ha : a ∉ Icc c₀ C₀ := fun h => by dsimp [a] at h; linarith [h.1]
    rw [hzero_out j b hb, hzero_out j a ha]
    simp
  rw [hsum0, zero_add, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, norm_inv]
  have hcnorm : ‖(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))‖ = 2 * Real.pi * |t| := by
    simp [Complex.norm_real, abs_of_pos Real.pi_pos]
  rw [hcnorm, inv_pow, ← zpow_natCast, ← zpow_neg]
  have hM_int_eq : (∫ ρ in a..b, ePhase (t * ρ) * iteratedDeriv M f ρ) =
      ∫ ρ in c₀..C₀, ePhase (t * ρ) * iteratedDeriv M f ρ := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hc₀C₀,
      setIntegral_congr_set Ioc_ae_eq_Icc, setIntegral_congr_set Ioc_ae_eq_Icc]
    have h1 : (∫ ρ in Icc a b, ePhase (t * ρ) * iteratedDeriv M f ρ) =
        ∫ ρ : ℝ, ePhase (t * ρ) * iteratedDeriv M f ρ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => by
        have hnot : ρ ∉ Icc c₀ C₀ := fun h => hρ ⟨by dsimp [a]; linarith [h.1], by dsimp [b]; linarith [h.2]⟩
        simp [hzero_out M ρ hnot]
    have h2 : (∫ ρ in Icc c₀ C₀, ePhase (t * ρ) * iteratedDeriv M f ρ) =
        ∫ ρ : ℝ, ePhase (t * ρ) * iteratedDeriv M f ρ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => by
        simp [hzero_out M ρ hρ]
    rw [h1, h2]
  rw [hM_int_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    ‖∫ ρ in c₀..C₀, ePhase (t * ρ) * iteratedDeriv M f ρ‖
      ≤ ∫ ρ in c₀..C₀, ‖ePhase (t * ρ) * iteratedDeriv M f ρ‖ :=
        intervalIntegral.norm_integral_le_integral_norm hc₀C₀
    _ = ∫ ρ in c₀..C₀, ‖iteratedDeriv M f ρ‖ := by
        refine intervalIntegral.integral_congr fun ρ _ => ?_
        rw [norm_mul, ePhase_norm, one_mul]

lemma exists_orthonormal_frame_3d (ν : Space 3) (hν : ‖ν‖ = 1) :
    ∃ e₁ e₂ : Space 3,
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧
      inner ℝ e₁ e₂ = 0 ∧ inner ℝ e₁ ν = 0 ∧ inner ℝ e₂ ν = 0 ∧
      ∀ v : Space 3, v = (inner ℝ v e₁) • e₁ + (inner ℝ v e₂) • e₂ + (inner ℝ v ν) • ν := by
  have hν_sq : ν 0 ^ 2 + ν 1 ^ 2 + ν 2 ^ 2 = 1 := by
    have h := congr_arg (fun t : ℝ => t ^ 2) hν
    rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have he₁_ex : ∃ e₁ : Space 3, ‖e₁‖ = 1 ∧ inner ℝ e₁ ν = 0 := by
    by_cases h01 : (1 / 2 : ℝ) ≤ ν 0 ^ 2 + ν 1 ^ 2
    · let u : Space 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![ν 1, -ν 0, 0]
      have hu_sq : ‖u‖ ^ 2 = ν 0 ^ 2 + ν 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [u, Real.norm_eq_abs, sq_abs]; ring
      have hu_pos : 0 < ‖u‖ := by nlinarith [norm_nonneg u]
      refine ⟨‖u‖⁻¹ • u, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hu_pos), inv_mul_cancel₀ hu_pos.ne']
      · rw [real_inner_smul_left]
        have huν : inner ℝ u ν = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
          simp [u]; ring
        rw [huν, mul_zero]
    · push Not at h01
      have h12 : (1 / 2 : ℝ) ≤ ν 1 ^ 2 + ν 2 ^ 2 := by nlinarith [sq_nonneg (ν 1)]
      let u : Space 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, ν 2, -ν 1]
      have hu_sq : ‖u‖ ^ 2 = ν 1 ^ 2 + ν 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [u, Real.norm_eq_abs, sq_abs]; ring
      have hu_pos : 0 < ‖u‖ := by nlinarith [norm_nonneg u]
      refine ⟨‖u‖⁻¹ • u, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hu_pos), inv_mul_cancel₀ hu_pos.ne']
      · rw [real_inner_smul_left]
        have huν : inner ℝ u ν = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
          simp [u]; ring
        rw [huν, mul_zero]
  obtain ⟨e₁, he₁, h1ν⟩ := he₁_ex
  have he₁_sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2 = 1 := by
    have h := congr_arg (fun t : ℝ => t ^ 2) he₁
    rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have h1ν_coord : ν 0 * e₁ 0 + ν 1 * e₁ 1 + ν 2 * e₁ 2 = 0 := by
    have h := h1ν
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at h
    simpa [mul_comm] using h
  let e₂ : Space 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![ν 1 * e₁ 2 - ν 2 * e₁ 1, ν 2 * e₁ 0 - ν 0 * e₁ 2, ν 0 * e₁ 1 - ν 1 * e₁ 0]
  have he₂_sq : e₂ 0 ^ 2 + e₂ 1 ^ 2 + e₂ 2 ^ 2 = 1 := by
    have hlag : (ν 1 * e₁ 2 - ν 2 * e₁ 1) ^ 2 + (ν 2 * e₁ 0 - ν 0 * e₁ 2) ^ 2 +
        (ν 0 * e₁ 1 - ν 1 * e₁ 0) ^ 2 =
        (ν 0 ^ 2 + ν 1 ^ 2 + ν 2 ^ 2) * (e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2) -
        (ν 0 * e₁ 0 + ν 1 * e₁ 1 + ν 2 * e₁ 2) ^ 2 := by ring
    change (ν 1 * e₁ 2 - ν 2 * e₁ 1) ^ 2 + (ν 2 * e₁ 0 - ν 0 * e₁ 2) ^ 2 +
        (ν 0 * e₁ 1 - ν 1 * e₁ 0) ^ 2 = 1
    rw [hlag, hν_sq, he₁_sq, h1ν_coord]; ring
  have he₂ : ‖e₂‖ = 1 := by
    have hsq : ‖e₂‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simpa [Real.norm_eq_abs, sq_abs] using he₂_sq
    nlinarith [norm_nonneg e₂]
  have h12 : inner ℝ e₁ e₂ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [e₂]; ring
  have h2ν : inner ℝ e₂ ν = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [e₂]; ring
  refine ⟨e₁, e₂, he₁, he₂, h12, h1ν, h2ν, ?_⟩
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => match j with | 0 => e₁ i | 1 => e₂ i | 2 => ν i
  have hMtM : M.transpose * M = 1 := by
    ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    have hinner : ∀ u w : Space 3, u 0 * w 0 + u 1 * w 1 + u 2 * w 2 = inner ℝ u w := by
      intro u w
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp [mul_comm]
    fin_cases a <;> fin_cases b <;>
      simp only [M, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, ↓reduceIte,
        Fin.isValue]
    · simpa [sq] using he₁_sq
    · rw [hinner]; exact h12
    · rw [hinner]; exact h1ν
    · rw [hinner, real_inner_comm]; exact h12
    · simpa [sq] using he₂_sq
    · rw [hinner]; exact h2ν
    · rw [hinner, real_inner_comm]; exact h1ν
    · rw [hinner, real_inner_comm]; exact h2ν
    · simpa [sq] using hν_sq
  have hMMt : M * M.transpose = 1 := mul_eq_one_comm.1 hMtM
  intro v
  ext i
  have hrow := congr_arg (fun A : Matrix (Fin 3) (Fin 3) ℝ => (A.mulVec fun k => v k) i) hMMt
  rw [Matrix.one_mulVec] at hrow
  have hmul : (M * M.transpose).mulVec (fun k => v k) i =
      (inner ℝ v e₁) * e₁ i + (inner ℝ v e₂) * e₂ i + (inner ℝ v ν) * ν i := by
    rw [← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, M, Matrix.transpose_apply,
      Matrix.of_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    ring
  rw [hmul] at hrow
  simpa using hrow.symm

private lemma norm_iteratedFDeriv_prod_rescale_le
    (J : ℕ) (A M ε : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hε : 0 < ε) (hεA : ε * A ≤ 1)
    (θ : Space 3) (h : ℝ → Space 3 → ℂ) (hh : HasAmpBoundJ J A M h) :
    ∀ k ≤ J, ∀ (ρ₀ : ℝ) (z₀ : Space 3), θ + ε • z₀ ∈ unitSphere 3 →
      ‖iteratedFDeriv ℝ k (fun p : ℝ × Space 3 => h p.1 (θ + ε • p.2)) (ρ₀, z₀)‖ ≤
        (2 : ℝ) ^ k * M := by
  let H_sc : ℝ × Space 3 → ℂ := fun p => h p.1 (θ + ε • p.2)
  have hH_cd : ContDiff ℝ (∞ : WithTop ℕ∞) H_sc :=
    hh.2.comp (contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.const_smul ε)))
  let G : ∀ (a b : ℕ), (Fin b → Space 3) → ℝ × Space 3 → ℂ := fun a b v p =>
    iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (θ + ε • p.2) (fun i => ε • v i)) p.1
  have hG_cd : ∀ (a b : ℕ) (v : Fin b → Space 3), ContDiff ℝ (∞ : WithTop ℕ∞) (G a b v) := by
    intro a
    induction a with
    | zero =>
      intro b v
      have hG0 : G 0 b v = fun p =>
          iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => h q.1 q.2) (p.1, θ + ε • p.2)
            (fun i => ((0 : ℝ), ε • v i)) := by
        ext p
        dsimp [G]
        rw [iteratedDeriv_zero]
        have h1 := (ContinuousLinearMap.inr ℝ ℝ (Space 3)).iteratedFDeriv_comp_right
          (f := fun q : ℝ × Space 3 => h (p.1 + q.1) q.2)
          (hh.2.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)) (θ + ε • p.2)
          (by simp : (b : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
        have h2 : (fun q : ℝ × Space 3 => h (p.1 + q.1) q.2) ∘ ContinuousLinearMap.inr ℝ ℝ (Space 3) = h p.1 := by
          ext y; simp
        rw [h2] at h1
        have h3 : iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => h (p.1 + q.1) q.2) (0, θ + ε • p.2) =
            iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => h q.1 q.2) (p.1, θ + ε • p.2) := by
          have hadd : (fun q : ℝ × Space 3 => h (p.1 + q.1) q.2) =
              fun q => (fun z : ℝ × Space 3 => h z.1 z.2) (q + (p.1, 0)) := by
            ext ⟨a', b'⟩; simp [add_comm]
          rw [hadd]
          simpa using iteratedFDeriv_comp_add_right b (p.1, (0 : Space 3))
            (f := fun z : ℝ × Space 3 => h z.1 z.2) (0, θ + ε • p.2)
        have h4 := congr_arg (fun T => T (fun i => ε • v i)) h1
        simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply, h3] using h4
      rw [hG0]
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin b => ℝ × Space 3) ℂ
        (fun i => ((0 : ℝ), ε • v i))).contDiff.comp
        ((hh.2.iteratedFDeriv_right (m := (∞ : WithTop ℕ∞)) (by simp)).comp
          (contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.const_smul ε))))
    | succ n ih =>
      intro b v
      have hsucc : G (n + 1) b v = fun p => fderiv ℝ (G n b v) p ((1 : ℝ), (0 : Space 3)) := by
        ext p
        dsimp [G]
        rw [iteratedDeriv_succ]
        have hpath : HasDerivAt (fun r : ℝ => (r, p.2)) ((1 : ℝ), (0 : Space 3)) p.1 :=
          (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
        exact (((ih b v).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 hpath).deriv
      rw [hsucc]
      exact (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : Space 3))).contDiff.comp
        ((ih b v).fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp))
  have hG_dp2 : ∀ (a b : ℕ) (v : Fin b → Space 3) (p : ℝ × Space 3) (dp2 : Space 3),
      deriv (fun t : ℝ => G a b v (p.1, p.2 + t • dp2)) (0 : ℝ) = G a (b + 1) (Fin.cons dp2 v) p := by
    intro a
    induction a with
    | zero =>
      intro b v p dp2
      dsimp [G]
      simp_rw [iteratedDeriv_zero]
      have hh_r : ContDiff ℝ (∞ : WithTop ℕ∞) (h p.1) := hh.2.comp (contDiff_const.prodMk contDiff_id)
      have hcurve : HasDerivAt (fun t : ℝ => θ + ε • (p.2 + t • dp2)) (ε • dp2) 0 := by
        have h1 : (fun t : ℝ => θ + ε • (p.2 + t • dp2)) = fun t => (θ + ε • p.2) + t • (ε • dp2) := by
          ext t; rw [smul_add, smul_comm ε t, ← add_assoc]
        rw [h1]
        simpa using (hasDerivAt_const (0 : ℝ) (θ + ε • p.2)).fun_add
          ((hasDerivAt_id (0 : ℝ)).smul_const (ε • dp2))
      have hfd := (hh_r.differentiable_iteratedFDeriv (m := b)
        (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top b)) (θ + ε • p.2)).hasFDerivAt
      have hcomp := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin b => Space 3) ℂ
        (fun i => ε • v i)).hasFDerivAt.comp (θ + ε • p.2) hfd
      have hcomp' : HasFDerivAt
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin b => Space 3) ℂ
            (fun i => ε • v i)) ∘ iteratedFDeriv ℝ b (h p.1))
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin b => Space 3) ℂ
            (fun i => ε • v i)).comp (fderiv ℝ (iteratedFDeriv ℝ b (h p.1)) (θ + ε • p.2)))
          (θ + ε • (p.2 + (0 : ℝ) • dp2)) := by
        simpa [zero_smul, add_zero] using hcomp
      have hd := (hcomp'.comp_hasDerivAt (0 : ℝ) hcurve).deriv
      rw [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply] at hd
      have hleft := (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (n := b) (f := h p.1) (x := θ + ε • p.2)
        (m := fun i => ε • (Fin.cons dp2 v : Fin (b + 1) → Space 3) i)).symm
      have htail : Fin.tail (fun i => ε • (Fin.cons dp2 v : Fin (b + 1) → Space 3) i) = fun i => ε • v i := by
        ext i; simp [Fin.tail]
      simp only [Fin.cons_zero, htail] at hleft
      exact hd.trans hleft
    | succ n ih =>
      intro b v p dp2
      let Φ : ℝ × ℝ → ℂ := fun q => G n b v (q.1, p.2 + q.2 • dp2)
      have hΦ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) Φ :=
        (hG_cd n b v).comp (contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.smul contDiff_const)))
      have hsymm := (hΦ_cd.contDiffAt (x := (p.1, (0 : ℝ)))).isSymmSndFDerivAt (by simp)
      have hsymm_eq : fderiv ℝ (fderiv ℝ Φ) (p.1, (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) =
          fderiv ℝ (fderiv ℝ Φ) (p.1, (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) :=
        hsymm.eq ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
      have hL1 : ∀ r : ℝ, fderiv ℝ Φ (r, (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) = deriv (fun t : ℝ => Φ (r, t)) (0 : ℝ) := by
        intro r
        have hpt : HasDerivAt (fun t : ℝ => (r, t)) ((0 : ℝ), (1 : ℝ)) (0 : ℝ) :=
          (hasDerivAt_const (0 : ℝ) r).prodMk (hasDerivAt_id (0 : ℝ))
        exact ((hΦ_cd.differentiable (by simp) (r, (0 : ℝ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpt).deriv.symm
      have hLHS : fderiv ℝ (fderiv ℝ Φ) (p.1, (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) =
          G (n + 1) (b + 1) (Fin.cons dp2 v) p := by
        have hfd_f := ((hΦ_cd.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).differentiable (by simp)
          (p.1, (0 : ℝ))).hasFDerivAt
        have hcomp := (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp
          (p.1, (0 : ℝ)) hfd_f
        have hpt : HasDerivAt (fun r : ℝ => (r, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) p.1 :=
          (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 (0 : ℝ))
        have hd := (hcomp.comp_hasDerivAt p.1 hpt).deriv
        have hfun : (fun r : ℝ => fderiv ℝ Φ (r, (0 : ℝ)) ((0 : ℝ), (1 : ℝ))) =
            fun r => G n (b + 1) (Fin.cons dp2 v) (r, p.2) := by
          ext r; rw [hL1 r]; exact ih b v (r, p.2) dp2
        change deriv (fun r : ℝ => fderiv ℝ Φ (r, (0 : ℝ)) ((0 : ℝ), (1 : ℝ))) p.1 = _ at hd
        rw [hfun] at hd
        have hGsucc : deriv (fun r : ℝ => G n (b + 1) (Fin.cons dp2 v) (r, p.2)) p.1 =
            G (n + 1) (b + 1) (Fin.cons dp2 v) p := by
          dsimp [G]; rw [iteratedDeriv_succ]
        rw [hGsucc] at hd
        simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using hd.symm
      have hR1 : ∀ t : ℝ, fderiv ℝ Φ (p.1, t) ((1 : ℝ), (0 : ℝ)) = G (n + 1) b v (p.1, p.2 + t • dp2) := by
        intro t
        have hpt : HasDerivAt (fun r : ℝ => (r, t)) ((1 : ℝ), (0 : ℝ)) p.1 :=
          (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 t)
        have hd := ((hΦ_cd.differentiable (by simp) (p.1, t)).hasFDerivAt.comp_hasDerivAt p.1 hpt).deriv
        have hGsucc : deriv (fun r : ℝ => G n b v (r, p.2 + t • dp2)) p.1 =
            G (n + 1) b v (p.1, p.2 + t • dp2) := by
          dsimp [G]; rw [iteratedDeriv_succ]
        exact hd.symm.trans hGsucc
      have hRHS : fderiv ℝ (fderiv ℝ Φ) (p.1, (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) =
          deriv (fun t : ℝ => G (n + 1) b v (p.1, p.2 + t • dp2)) (0 : ℝ) := by
        have hfd_f := ((hΦ_cd.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).differentiable (by simp)
          (p.1, (0 : ℝ))).hasFDerivAt
        have hcomp := (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp
          (p.1, (0 : ℝ)) hfd_f
        have hpt : HasDerivAt (fun t : ℝ => (p.1, t)) ((0 : ℝ), (1 : ℝ)) (0 : ℝ) :=
          (hasDerivAt_const (0 : ℝ) p.1).prodMk (hasDerivAt_id (0 : ℝ))
        have hd := (hcomp.comp_hasDerivAt (0 : ℝ) hpt).deriv
        change deriv (fun t : ℝ => fderiv ℝ Φ (p.1, t) ((1 : ℝ), (0 : ℝ))) (0 : ℝ) = _ at hd
        simp_rw [hR1] at hd
        simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using hd.symm
      rw [← hRHS, ← hsymm_eq, hLHS]
  have hG_smooth_and_fd : ∀ (a b : ℕ) (v : Fin b → Space 3),
      ContDiff ℝ (∞ : WithTop ℕ∞) (G a b v) ∧
      ∀ (p : ℝ × Space 3) (dp : ℝ × Space 3),
        fderiv ℝ (G a b v) p dp =
          dp.1 • G (a + 1) b v p + G a (b + 1) (Fin.cons dp.2 v) p := by
    intro a b v
    have hcd := hG_cd a b v
    refine ⟨hcd, fun p dp => ?_⟩
    have hsplit : dp = dp.1 • ((1 : ℝ), (0 : Space 3)) + ((0 : ℝ), dp.2) := by ext <;> simp
    conv_lhs => rw [hsplit, map_add, map_smul]
    congr 1
    · congr 1
      have h1 : HasDerivAt (fun r : ℝ => (r, p.2)) ((1 : ℝ), (0 : Space 3)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      have hfd1 := ((hcd.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 h1).deriv
      have hG1 : deriv (fun r : ℝ => G a b v (r, p.2)) p.1 = G (a + 1) b v p := by
        dsimp [G]; rw [iteratedDeriv_succ]
      simpa [Function.comp_def, hG1] using hfd1.symm
    · have h2 : HasDerivAt (fun t : ℝ => (p.1, p.2 + t • dp.2)) ((0 : ℝ), dp.2) 0 := by
        have ht : HasDerivAt (fun t : ℝ => p.2 + t • dp.2) dp.2 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) p.2).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const dp.2)
        exact (hasDerivAt_const (0 : ℝ) p.1).prodMk ht
      have hfd2_at : HasFDerivAt (G a b v) (fderiv ℝ (G a b v) p) (p.1, p.2 + (0 : ℝ) • dp.2) := by
        simpa [zero_smul, add_zero] using (hcd.differentiable (by simp) p).hasFDerivAt
      have hfd2 := (hfd2_at.comp_hasDerivAt (0 : ℝ) h2).deriv
      exact hfd2.symm.trans (hG_dp2 a b v p dp.2)
  have hind : ∀ (k : ℕ) (a b : ℕ) (v : Fin b → Space 3) (p : ℝ × Space 3),
      a + b + k ≤ J → θ + ε • p.2 ∈ unitSphere 3 →
      ‖iteratedFDeriv ℝ k (G a b v) p‖ ≤ (2 : ℝ) ^ k * M * ∏ i : Fin b, ‖v i‖ := by
    intro k
    induction k with
    | zero =>
      intro a b v p hab hu
      rw [norm_iteratedFDeriv_zero, pow_zero, one_mul]
      dsimp [G]
      have hcomm : iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (θ + ε • p.2) (fun i => ε • v i)) p.1 =
          iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (θ + ε • p.2)) p.1 (fun i => ε • v i) := by
        let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin b => Space 3) ℂ (fun i => ε • v i)
        have hcd_r : ContDiff ℝ (∞ : WithTop ℕ∞) (fun r : ℝ => iteratedFDeriv ℝ b (h r) (θ + ε • p.2)) := by
          have hmap : (fun r : ℝ => iteratedFDeriv ℝ b (h r) (θ + ε • p.2)) =
              fun r => (iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => h q.1 q.2) (r, θ + ε • p.2)).compContinuousLinearMap
                (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3)) := by
            ext r m
            have h1 := (ContinuousLinearMap.inr ℝ ℝ (Space 3)).iteratedFDeriv_comp_right
              (f := fun q : ℝ × Space 3 => h (r + q.1) q.2)
              (hh.2.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)) (θ + ε • p.2)
              (by simp : (b : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
            have h2 : (fun q : ℝ × Space 3 => h (r + q.1) q.2) ∘ ContinuousLinearMap.inr ℝ ℝ (Space 3) = h r := by
              ext y; simp
            rw [h2] at h1
            rw [h1]
            have h3 : iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => h (r + q.1) q.2) (0, θ + ε • p.2) =
                iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => h q.1 q.2) (r, θ + ε • p.2) := by
              have hadd : (fun q : ℝ × Space 3 => h (r + q.1) q.2) =
                  fun q => (fun z : ℝ × Space 3 => h z.1 z.2) (q + (r, 0)) := by
                ext ⟨a', b'⟩; simp [add_comm]
              rw [hadd]
              simpa using iteratedFDeriv_comp_add_right b (r, (0 : Space 3))
                (f := fun z : ℝ × Space 3 => h z.1 z.2) (0, θ + ε • p.2)
            simp [ContinuousMultilinearMap.compContinuousLinearMap_apply, h3]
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
                have hinr_le : ‖ContinuousLinearMap.inr ℝ ℝ (Space 3)‖ ≤ 1 :=
                  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
                have hprod_le : (∏ _i : Fin b, ‖ContinuousLinearMap.inr ℝ ℝ (Space 3)‖) ≤ 1 := by
                  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                  exact pow_le_one₀ (norm_nonneg _) hinr_le
                exact mul_le_of_le_one_right (norm_nonneg M) hprod_le)
          exact compL.contDiff.comp ((hh.2.iteratedFDeriv_right (m := (∞ : WithTop ℕ∞)) (by simp)).comp
            (contDiff_id.prodMk contDiff_const))
        have hcomm_iter : ∀ (j : ℕ) (r : ℝ),
            iteratedDeriv j (fun s => L (iteratedFDeriv ℝ b (h s) (θ + ε • p.2))) r =
            L (iteratedDeriv j (fun s => iteratedFDeriv ℝ b (h s) (θ + ε • p.2)) r) := by
          intro j
          induction j with
          | zero => intro r; simp [iteratedDeriv_zero]
          | succ n ih =>
            intro r
            rw [iteratedDeriv_succ, iteratedDeriv_succ,
              show iteratedDeriv n (fun s => L (iteratedFDeriv ℝ b (h s) (θ + ε • p.2))) =
                fun s => L (iteratedDeriv n (fun t => iteratedFDeriv ℝ b (h t) (θ + ε • p.2)) s) from funext ih]
            have hd : DifferentiableAt ℝ (iteratedDeriv n (fun t => iteratedFDeriv ℝ b (h t) (θ + ε • p.2))) r :=
              (hcd_r.differentiable_iteratedDeriv n (by simp)) r
            exact (L.hasFDerivAt.comp_hasDerivAt r hd.hasDerivAt).deriv
        exact hcomm_iter a p.1
      rw [hcomm]
      have hop := ContinuousMultilinearMap.le_opNorm
        (iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (θ + ε • p.2)) p.1) (fun i => ε • v i)
      have hprod_v : (∏ i : Fin b, ‖ε • v i‖) = ε ^ b * ∏ i : Fin b, ‖v i‖ := by
        simp_rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod_v] at hop
      have hbd := hh.1 a b (by omega) p.1 (θ + ε • p.2) hu
      have hεA_b : (ε * A) ^ b ≤ 1 := pow_le_one₀ (mul_nonneg hε.le hA) hεA
      calc
        ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) (θ + ε • p.2)) p.1 (fun i => ε • v i)‖
          ≤ (M * A ^ b) * (ε ^ b * ∏ i : Fin b, ‖v i‖) :=
            hop.trans (mul_le_mul_of_nonneg_right hbd (by positivity))
        _ = M * (ε * A) ^ b * ∏ i : Fin b, ‖v i‖ := by rw [mul_pow]; ring
        _ ≤ M * 1 * ∏ i : Fin b, ‖v i‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεA_b hM) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        _ = M * ∏ i : Fin b, ‖v i‖ := by rw [mul_one]
    | succ m ihm =>
      intro a b v p hab hu
      rw [ContinuousMultilinearMap.opNorm_le_iff (by positivity)]
      intro w
      have hstep : iteratedFDeriv ℝ (m + 1) (G a b v) p w =
          (w (Fin.last m)).1 • iteratedFDeriv ℝ m (G (a + 1) b v) p (Fin.init w) +
          iteratedFDeriv ℝ m (G a (b + 1) (Fin.cons (w (Fin.last m)).2 v)) p (Fin.init w) := by
        have hdir : (fun q => fderiv ℝ (G a b v) q (w (Fin.last m))) =
            (fun q => (w (Fin.last m)).1 • G (a + 1) b v q) + G a (b + 1) (Fin.cons (w (Fin.last m)).2 v) :=
          funext fun q => (hG_smooth_and_fd a b v).2 q (w (Fin.last m))
        have hifd_dir : iteratedFDeriv ℝ (m + 1) (G a b v) p w =
            iteratedFDeriv ℝ m (fun q => fderiv ℝ (G a b v) q (w (Fin.last m))) p (Fin.init w) := by
          rw [iteratedFDeriv_succ_apply_right]
          have hL := (ContinuousLinearMap.apply ℝ ℂ (w (Fin.last m))).iteratedFDeriv_comp_left
            (((hG_smooth_and_fd a b v).1.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).contDiffAt (x := p))
            (i := m) (by simp)
          exact (congr_arg (fun M => M (Fin.init w)) hL).symm
        rw [hifd_dir, hdir]
        have hadd := iteratedFDeriv_add_apply
          (((hG_smooth_and_fd (a + 1) b v).1.const_smul (w (Fin.last m)).1).contDiffAt.of_le (by simp))
          ((hG_smooth_and_fd a (b + 1) (Fin.cons (w (Fin.last m)).2 v)).1.contDiffAt.of_le (by simp))
          (i := m) (x := p)
        have hsm := iteratedFDeriv_const_smul_apply
          ((hG_smooth_and_fd (a + 1) b v).1.contDiffAt.of_le (by simp)) (a := (w (Fin.last m)).1) (i := m) (x := p)
        rw [hadd, add_apply]
        change iteratedFDeriv ℝ m ((w (Fin.last m)).1 • G (a + 1) b v) p (Fin.init w) + _ = _
        rw [hsm, smul_apply]
      rw [hstep]
      have hbd1 := ihm (a + 1) b v p (by omega) hu
      have hbd2 := ihm a (b + 1) (Fin.cons (w (Fin.last m)).2 v) p (by omega) hu
      have hop1 := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ m (G (a + 1) b v) p) (Fin.init w)
      have hop2 := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ m (G a (b + 1) (Fin.cons (w (Fin.last m)).2 v)) p) (Fin.init w)
      have hwL_1 : ‖(w (Fin.last m)).1‖ ≤ ‖w (Fin.last m)‖ := le_max_left _ _
      have hwL_2 : ‖(w (Fin.last m)).2‖ ≤ ‖w (Fin.last m)‖ := le_max_right _ _
      have hprod_w : (∏ i : Fin m, ‖Fin.init w i‖) * ‖w (Fin.last m)‖ = ∏ i : Fin (m + 1), ‖w i‖ :=
        (Fin.prod_univ_castSucc (fun i => ‖w i‖)).symm
      have hprod_v2 : (∏ i : Fin (b + 1), ‖(Fin.cons (w (Fin.last m)).2 v : Fin (b + 1) → Space 3) i‖) =
          ‖(w (Fin.last m)).2‖ * ∏ i : Fin b, ‖v i‖ := by
        rw [Fin.prod_univ_succ]
        simp [Fin.cons_zero, Fin.cons_succ]
      rw [hprod_v2] at hbd2
      have ht1 : ‖(w (Fin.last m)).1 • iteratedFDeriv ℝ m (G (a + 1) b v) p (Fin.init w)‖ ≤
          (2 : ℝ) ^ m * M * (∏ i : Fin b, ‖v i‖) * ∏ i : Fin (m + 1), ‖w i‖ := by
        rw [norm_smul]
        calc
          ‖(w (Fin.last m)).1‖ * ‖iteratedFDeriv ℝ m (G (a + 1) b v) p (Fin.init w)‖
            ≤ ‖w (Fin.last m)‖ * (((2 : ℝ) ^ m * M * ∏ i : Fin b, ‖v i‖) * ∏ i : Fin m, ‖Fin.init w i‖) :=
              mul_le_mul hwL_1 (hop1.trans (mul_le_mul_of_nonneg_right hbd1 (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
                (norm_nonneg _) (norm_nonneg _)
          _ = (2 : ℝ) ^ m * M * (∏ i : Fin b, ‖v i‖) * ((∏ i : Fin m, ‖Fin.init w i‖) * ‖w (Fin.last m)‖) := by ring
          _ = _ := by rw [hprod_w]
      have ht2 : ‖iteratedFDeriv ℝ m (G a (b + 1) (Fin.cons (w (Fin.last m)).2 v)) p (Fin.init w)‖ ≤
          (2 : ℝ) ^ m * M * (∏ i : Fin b, ‖v i‖) * ∏ i : Fin (m + 1), ‖w i‖ := by
        calc
          _ ≤ ((2 : ℝ) ^ m * M * (‖(w (Fin.last m)).2‖ * ∏ i : Fin b, ‖v i‖)) * ∏ i : Fin m, ‖Fin.init w i‖ :=
              hop2.trans (mul_le_mul_of_nonneg_right hbd2 (Finset.prod_nonneg fun _ _ => norm_nonneg _))
          _ ≤ ((2 : ℝ) ^ m * M * (‖w (Fin.last m)‖ * ∏ i : Fin b, ‖v i‖)) * ∏ i : Fin m, ‖Fin.init w i‖ := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwL_2
                  (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (by positivity))
                (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          _ = (2 : ℝ) ^ m * M * (∏ i : Fin b, ‖v i‖) * ((∏ i : Fin m, ‖Fin.init w i‖) * ‖w (Fin.last m)‖) := by ring
          _ = _ := by rw [hprod_w]
      calc
        ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ (2 : ℝ) ^ m * M * (∏ i : Fin b, ‖v i‖) * ∏ i : Fin (m + 1), ‖w i‖ +
            (2 : ℝ) ^ m * M * (∏ i : Fin b, ‖v i‖) * ∏ i : Fin (m + 1), ‖w i‖ := add_le_add ht1 ht2
        _ = (2 : ℝ) ^ (m + 1) * M * (∏ i : Fin b, ‖v i‖) * ∏ i : Fin (m + 1), ‖w i‖ := by
            rw [pow_succ]; ring
  intro k hk ρ₀ z₀ hu
  have h := hind k 0 0 Fin.elim0 (ρ₀, z₀) (by omega) hu
  have hG0 : G 0 0 Fin.elim0 = H_sc := by
    ext p; simp [G, H_sc, iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  rw [hG0] at h
  simpa using h

/-- Complex conjugation commutes with `iteratedDeriv` on `ℝ → ℂ` and preserves norms. -/
private lemma norm_iteratedDeriv_conj (k : ℕ) (f : ℝ → ℂ) (U : Set ℝ) (hU : IsOpen U)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f U) (t : ℝ) (ht : t ∈ U) :
    ‖iteratedDeriv k (fun s => starRingEnd ℂ (f s)) t‖ = ‖iteratedDeriv k f t‖ := by
  have hcomm : ∀ (n : ℕ) (x : ℝ), x ∈ U →
      iteratedDeriv n (fun s => starRingEnd ℂ (f s)) x = starRingEnd ℂ (iteratedDeriv n f x) := by
    intro n
    induction n with
    | zero => intro x _; simp [iteratedDeriv_zero]
    | succ m ih =>
      intro x hx
      have hev : iteratedDeriv m (fun s => starRingEnd ℂ (f s)) =ᶠ[nhds x]
          fun s => Complex.conjCLE (iteratedDeriv m f s) :=
        Filter.eventually_of_mem (hU.mem_nhds hx) fun s hs => ih s hs
      rw [iteratedDeriv_succ, iteratedDeriv_succ, hev.deriv_eq]
      have hdiff : DifferentiableAt ℝ (iteratedDeriv m f) x := by
        have hcd_m : ContDiffOn ℝ (∞ : WithTop ℕ∞) (iteratedDeriv m f) U := by
          clear ih hev
          induction m with
          | zero => simpa [iteratedDeriv_zero] using hf
          | succ r ihr =>
            exact (ihr.derivWithin hU.uniqueDiffOn (m := (∞ : WithTop ℕ∞)) (by simp)).congr
              fun s hs => by rw [iteratedDeriv_succ]; exact (derivWithin_of_isOpen hU hs).symm
        exact (hcd_m.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
      exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hdiff.hasDerivAt).deriv
  rw [hcomm k t ht, Complex.norm_conj]

/-- Pure radial `ρ`-derivative bound from `HasAmpBoundJ`. -/
private lemma norm_iteratedDeriv_rho_of_HasAmpBoundJ {J : ℕ} {A M : ℝ} {h : ℝ → Space 3 → ℂ}
    (hh : HasAmpBoundJ J A M h) (k : ℕ) (hk : k ≤ J) (u : Space 3) (hu : u ∈ unitSphere 3) (ρ : ℝ) :
    ‖iteratedDeriv k (fun r => h r u) ρ‖ ≤ M := by
  let L0 := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Space 3) ℂ Fin.elim0
  have hcd0 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun r : ℝ => iteratedFDeriv ℝ 0 (h r) u) := by
    have hmap : (fun r : ℝ => iteratedFDeriv ℝ 0 (h r) u) =
        fun r => ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => Space 3) (h r u) := by
      ext r m; simp [iteratedFDeriv_zero_apply]
    rw [hmap]
    exact (continuousMultilinearCurryFin0 ℝ (Space 3) ℂ).symm.toContinuousLinearMap.contDiff.comp
      (hh.2.comp (contDiff_id.prodMk contDiff_const))
  have hcomm : ∀ (n : ℕ) (r : ℝ),
      iteratedDeriv n (fun s => h s u) r = L0 (iteratedDeriv n (fun s => iteratedFDeriv ℝ 0 (h s) u) r) := by
    intro n
    induction n with
    | zero => intro r; simp [iteratedDeriv_zero, L0, iteratedFDeriv_zero_apply]
    | succ m ih =>
      intro r
      rw [iteratedDeriv_succ, iteratedDeriv_succ,
        show iteratedDeriv m (fun s => h s u) = fun s => L0 (iteratedDeriv m (fun t => iteratedFDeriv ℝ 0 (h t) u) s)
          from funext ih]
      exact (L0.hasFDerivAt.comp_hasDerivAt r ((hcd0.differentiable_iteratedDeriv m (by simp)) r).hasDerivAt).deriv
  rw [hcomm k ρ]
  have hop := ContinuousMultilinearMap.le_opNorm
    (iteratedDeriv k (fun s => iteratedFDeriv ℝ 0 (h s) u) ρ) Fin.elim0
  have hbd := hh.1 k 0 (by omega) ρ u hu
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hop
  rw [pow_zero, mul_one] at hbd
  exact hop.trans hbd

/-- On `ℝ`, `‖iteratedFDeriv ℝ k f t‖ = ‖iteratedDeriv k f t‖`. -/
private lemma norm_iteratedFDeriv_real_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : ℝ → E) (t : ℝ) :
    ‖iteratedFDeriv ℝ k f t‖ = ‖iteratedDeriv k f t‖ := by
  refine le_antisymm ?_ ?_
  · rw [ContinuousMultilinearMap.opNorm_le_iff (norm_nonneg _)]
    intro m
    have hm : m = fun i => m i • (1 : ℝ) := funext fun i => by simp
    conv_lhs => rw [hm, ContinuousMultilinearMap.map_smul_univ]
    rw [← iteratedDeriv_eq_iteratedFDeriv, norm_smul, Real.norm_eq_abs, Finset.abs_prod]
    simp only [Real.norm_eq_abs, mul_comm]
    exact le_rfl
  · rw [iteratedDeriv_eq_iteratedFDeriv]
    have hop := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ k f t) (fun _ : Fin k => (1 : ℝ))
    simpa using hop

/-- 1D composition bound for `s ↦ h (ρ s) (u s)` along a smooth curve `(ρ, u) : ℝ → ℝ × Space 3`
using `norm_iteratedFDeriv_prod_rescale_le` and `norm_iteratedFDerivWithin_comp_le`. -/
private lemma norm_iteratedDeriv_comp_amp_le
    {J : ℕ} {A M : ℝ} {h : ℝ → Space 3 → ℂ}
    (hA : 0 < A) (hM : 0 ≤ M) (hh : HasAmpBoundJ J A M h)
    {U : Set ℝ} (hU : IsOpen U) {ρ : ℝ → ℝ} {u : ℝ → Space 3}
    (hρ_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) ρ U)
    (hu_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) u U)
    {k : ℕ} (hk : k ≤ J) {t D_val : ℝ} (ht : t ∈ U) (hD_nn : 0 ≤ D_val)
    (hu_sph : u t ∈ unitSphere 3)
    (hρ_bd : ∀ m, 1 ≤ m → m ≤ k → ‖iteratedDeriv m ρ t‖ ≤ D_val ^ m)
    (hu_bd : ∀ m, 1 ≤ m → m ≤ k → A * ‖iteratedDeriv m u t‖ ≤ D_val ^ m) :
    ‖iteratedDeriv k (fun s => h (ρ s) (u s)) t‖ ≤
      (k.factorial : ℝ) * (2 : ℝ) ^ k * M * D_val ^ k := by
  let ε : ℝ := A⁻¹
  have hε : 0 < ε := inv_pos.2 hA
  have hεA : ε * A ≤ 1 := by dsimp [ε]; rw [inv_mul_cancel₀ hA.ne']
  let H_sc : ℝ × Space 3 → ℂ := fun p => h p.1 ((0 : Space 3) + ε • p.2)
  let γ : ℝ → ℝ × Space 3 := fun s => (ρ s, A • u s)
  have hEq : (fun s => h (ρ s) (u s)) = H_sc ∘ γ := by
    ext s
    simp only [Function.comp_apply, H_sc, γ, zero_add, ε, smul_smul, inv_mul_cancel₀ hA.ne', one_smul]
  have hH_cd : ContDiff ℝ (∞ : WithTop ℕ∞) H_sc :=
    hh.2.comp (contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.const_smul ε)))
  have hγ_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) γ U :=
    hρ_cd.prodMk (hu_cd.const_smul A)
  have hC_H : ∀ m ≤ k, ‖iteratedFDerivWithin ℝ m H_sc Set.univ (γ t)‖ ≤ (2 : ℝ) ^ k * M := by
    intro m hm
    rw [iteratedFDerivWithin_univ]
    have hu0 : (0 : Space 3) + ε • (A • u t) ∈ unitSphere 3 := by
      simpa [ε, smul_smul, inv_mul_cancel₀ hA.ne'] using hu_sph
    have h1 := norm_iteratedFDeriv_prod_rescale_le J A M ε hA.le hM hε hεA 0 h hh m (hm.trans hk)
      (ρ t) (A • u t) hu0
    have h2m : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hm
    exact h1.trans (mul_le_mul_of_nonneg_right h2m hM)
  have hD_γ : ∀ m, 1 ≤ m → m ≤ k → ‖iteratedFDerivWithin ℝ m γ U t‖ ≤ D_val ^ m := by
    intro m hm1 hmk
    rw [iteratedFDerivWithin_of_isOpen m hU ht, norm_iteratedFDeriv_real_eq]
    have hγ_eval : iteratedDeriv m γ t = (iteratedDeriv m ρ t, A • iteratedDeriv m u t) := by
      have hfst := (ContinuousLinearMap.fst ℝ ℝ (Space 3)).iteratedFDeriv_comp_left
        (hγ_cd.contDiffAt (hU.mem_nhds ht)) (i := m) (by simp)
      have hsnd := (ContinuousLinearMap.snd ℝ ℝ (Space 3)).iteratedFDeriv_comp_left
        (hγ_cd.contDiffAt (hU.mem_nhds ht)) (i := m) (by simp)
      have hsmul : iteratedDeriv m (fun s => A • u s) t = A • iteratedDeriv m u t := by
        have hL := (A • ContinuousLinearMap.id ℝ (Space 3)).iteratedFDeriv_comp_left
          (hu_cd.contDiffAt (hU.mem_nhds ht)) (i := m) (by simp)
        rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
        exact congr_arg (fun T => T (fun _ => (1 : ℝ))) hL
      rw [iteratedDeriv_eq_iteratedFDeriv]
      refine Prod.ext ?_ ?_
      · have h1 := congr_arg (fun T => T (fun _ => (1 : ℝ))) hfst
        change ((iteratedFDeriv ℝ m γ t) fun _ => 1).1 = (iteratedFDeriv ℝ m ρ t) fun _ => 1
        simpa [Function.comp_def, γ] using h1.symm
      · have h2 := congr_arg (fun T => T (fun _ => (1 : ℝ))) hsnd
        rw [← hsmul]
        change ((iteratedFDeriv ℝ m γ t) fun _ => 1).2 = (iteratedFDeriv ℝ m (fun s => A • u s) t) fun _ => 1
        simpa [Function.comp_def, γ] using h2.symm
    rw [hγ_eval, Prod.norm_def]
    refine max_le (hρ_bd m hm1 hmk) ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hA]
    exact hu_bd m hm1 hmk
  rw [hEq, ← norm_iteratedFDeriv_real_eq,
    ← iteratedFDerivWithin_of_isOpen k hU ht]
  have hcomp := norm_iteratedFDerivWithin_comp_le hH_cd.contDiffOn hγ_cd
    (by simp) uniqueDiffOn_univ hU.uniqueDiffOn (Set.mapsTo_univ _ _) ht hC_H hD_γ
  linarith [hcomp]

/-- Polar-to-Cartesian inner product identity for compactly supported smooth amplitudes
supported in `[c₀, C₀]` (`0 < c₀ < C₀`). -/
lemma ipPolar_eq_cartesian {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀)
    (P P' : Param 3) (h h' : ℝ → Space 3 → ℂ)
    (hh_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h p.1 p.2))
    (hh'_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h' p.1 p.2))
    (hh_supp : ∀ ρ, ρ ∉ Icc c₀ C₀ → ∀ u, h ρ u = 0)
    (hh'_supp : ∀ ρ, ρ ∉ Icc c₀ C₀ → ∀ u, h' ρ u = 0) :
    ipPolar (polarDensity P h) (polarDensity P' h') =
      ∫ ξ : Space 3,
        polarToFreq (polarDensity P h) ξ * starRingEnd ℂ (polarToFreq (polarDensity P' h') ξ) := by
  let g₁ := polarDensity P h
  let g₂ := polarDensity P' h'
  let F : Space 3 → ℂ := fun ξ => polarToFreq g₁ ξ * starRingEnd ℂ (polarToFreq g₂ ξ)
  -- Show `F` is continuous and compactly supported on `Space 3`, hence integrable
  have hptf_cont : ∀ (Q : Param 3) (k : ℝ → Space 3 → ℂ),
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => k p.1 p.2) →
      (∀ ρ, ρ ∉ Icc c₀ C₀ → ∀ u, k ρ u = 0) →
      Continuous (polarToFreq (polarDensity Q k)) := by
    intro Q k hk_cd hk_supp
    rw [continuous_iff_continuousAt]
    intro ξ
    by_cases hξ : ‖ξ‖ = 0
    · have hξ0 : ξ = 0 := norm_eq_zero.1 hξ
      subst hξ0
      have hzero : polarToFreq (polarDensity Q k) =ᶠ[nhds (0 : Space 3)] (fun _ => (0 : ℂ)) := by
        refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : Space 3) hc₀) fun η hη => ?_
        have hlt : ‖η‖ < c₀ := by simpa [Metric.mem_ball, dist_zero_right] using hη
        by_cases h0 : ‖η‖ = 0
        · simp [polarToFreq, h0]
        · have hnot : ‖η‖ ∉ Icc c₀ C₀ := fun hm => not_lt.2 hm.1 hlt
          simp [polarToFreq, h0, polarDensity, hk_supp ‖η‖ hnot]
      exact continuousAt_const.congr hzero.symm
    · have hopen : IsOpen ({η : Space 3 | ‖η‖ ≠ 0}) := isOpen_ne.preimage continuous_norm
      have hEv : polarToFreq (polarDensity Q k) =ᶠ[nhds ξ]
          fun η : Space 3 => ((‖η‖ : ℂ)⁻¹) *
            (((Q.2 : ℝ) : ℂ) * ePhase (-(‖η‖ * (Q.2 + inner ℝ Q.1 (‖η‖⁻¹ • η)))) *
              k ‖η‖ (‖η‖⁻¹ • η)) := by
        refine Filter.eventually_of_mem (hopen.mem_nhds hξ) fun η hη => ?_
        have hη' : ‖η‖ ≠ 0 := hη
        simp only [polarToFreq, hη', ↓reduceDIte, polarDensity, piProj]
      refine ContinuousAt.congr ?_ hEv.symm
      have hunit : ContinuousAt (fun η : Space 3 => ‖η‖⁻¹ • η) ξ :=
        (continuous_norm.continuousAt.inv₀ hξ).smul continuousAt_id
      have h1 : ContinuousAt (fun η : Space 3 => ((‖η‖ : ℂ)⁻¹)) ξ :=
        (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt).inv₀
          (Complex.ofReal_ne_zero.2 hξ)
      have h2 : ContinuousAt (fun η : Space 3 => ePhase (-(‖η‖ * (Q.2 + inner ℝ Q.1 (‖η‖⁻¹ • η))))) ξ :=
        continuous_ePhase.continuousAt.comp
          ((continuous_norm.continuousAt.mul
            (continuousAt_const.add (continuousAt_const.inner hunit))).neg)
      have h3 : ContinuousAt (fun η : Space 3 => k ‖η‖ (‖η‖⁻¹ • η)) ξ :=
        hk_cd.continuous.continuousAt.comp (continuous_norm.continuousAt.prodMk hunit)
      exact h1.mul ((continuousAt_const.mul h2).mul h3)
  have hF_cont : Continuous F :=
    (hptf_cont P h hh_cd hh_supp).mul (Complex.continuous_conj.comp (hptf_cont P' h' hh'_cd hh'_supp))
  have hF_supp : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space 3) C₀) fun ξ hξ => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have hnot : ‖ξ‖ ∉ Icc c₀ C₀ := fun hm => not_lt.2 hm.2 hgt
    exact hξ (by simp [F, polarToFreq, polarDensity, g₁, hh_supp ‖ξ‖ hnot])
  have hF_int : Integrable F volume := hF_cont.integrable_of_hasCompactSupport hF_supp
  -- Polar-side integrability of `g₁ * conj g₂` on `𝕊² × ℝ`
  have hg_cont : Continuous (fun p : Metric.sphere (0 : Space 3) 1 × ℝ => g₁ p * starRingEnd ℂ (g₂ p)) := by
    have hg1 : Continuous g₁ := by
      dsimp [g₁, polarDensity]
      have hpi : Continuous (fun p : Metric.sphere (0 : Space 3) 1 × ℝ => piProj (p.1 : Space 3) P) :=
        continuous_const.add (continuous_const.inner (continuous_subtypeVal.comp continuous_fst))
      exact (continuous_const.mul (continuous_ePhase.comp (continuous_snd.mul hpi).neg)).mul
        (hh_cd.continuous.comp (continuous_snd.prodMk (continuous_subtypeVal.comp continuous_fst)))
    have hg2 : Continuous g₂ := by
      dsimp [g₂, polarDensity]
      have hpi : Continuous (fun p : Metric.sphere (0 : Space 3) 1 × ℝ => piProj (p.1 : Space 3) P') :=
        continuous_const.add (continuous_const.inner (continuous_subtypeVal.comp continuous_fst))
      exact (continuous_const.mul (continuous_ePhase.comp (continuous_snd.mul hpi).neg)).mul
        (hh'_cd.continuous.comp (continuous_snd.prodMk (continuous_subtypeVal.comp continuous_fst)))
    exact hg1.mul (Complex.continuous_conj.comp hg2)
  have hg_supp : HasCompactSupport (fun p : Metric.sphere (0 : Space 3) 1 × ℝ => g₁ p * starRingEnd ℂ (g₂ p)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_iff_isCompact_univ.mp (isCompact_sphere (0 : Space 3) 1)).prod
        (isCompact_Icc : IsCompact (Icc c₀ C₀))) fun p hp => ?_
    refine ⟨Set.mem_univ _, ?_⟩
    by_contra hnot
    exact hp (by simp [g₁, polarDensity, hh_supp p.2 hnot])
  have hg_int : Integrable (fun p : Metric.sphere (0 : Space 3) 1 × ℝ => g₁ p * starRingEnd ℂ (g₂ p))
      ((volume : Measure (Space 3)).toSphere.prod volume) :=
    hg_cont.integrable_of_hasCompactSupport hg_supp
  -- Convert Cartesian integral to polar integral via `homeomorphUnitSphereProd`
  have hcompl : ({(0 : Space 3)}ᶜ : Set (Space 3)) =ᵐ[volume] Set.univ := by
    rw [ae_eq_univ]; simp [measure_singleton]
  have hstep1 : (∫ ξ : Space 3, F ξ) = ∫ ξ in ({(0 : Space 3)}ᶜ : Set (Space 3)), F ξ := by
    rw [← setIntegral_univ, setIntegral_congr_set hcompl.symm]
  have hstep2 : (∫ ξ in ({(0 : Space 3)}ᶜ : Set (Space 3)), F ξ) =
      ∫ ξ : ({(0 : Space 3)}ᶜ : Set (Space 3)), F ξ.1
        ∂((volume : Measure (Space 3)).comap Subtype.val) :=
    (integral_subtype_comap (measurableSet_singleton (0 : Space 3)).compl F).symm
  let e := homeomorphUnitSphereProd (Space 3)
  have hmp : MeasurePreserving e
      ((volume : Measure (Space 3)).comap Subtype.val)
      ((volume : Measure (Space 3)).toSphere.prod (Measure.volumeIoiPow 2)) := by
    simpa [finrank_euclideanSpace_fin] using
      Measure.measurePreserving_homeomorphUnitSphereProd
        (E := Space 3) (μ := (volume : Measure (Space 3)))
  have hcomp := hmp.integral_comp e.measurableEmbedding (fun p => F (e.symm p).1)
  have hid : (∫ a : ({(0 : Space 3)}ᶜ : Set (Space 3)), F (e.symm (e a)).1
      ∂((volume : Measure (Space 3)).comap Subtype.val)) =
      ∫ a : ({(0 : Space 3)}ᶜ : Set (Space 3)), F a.1
        ∂((volume : Measure (Space 3)).comap Subtype.val) := by
    congr 1; ext a; rw [e.symm_apply_apply]
  have hF_int_p : Integrable (fun p : Metric.sphere (0 : Space 3) 1 × Ioi (0 : ℝ) => F (e.symm p).1)
      ((volume : Measure (Space 3)).toSphere.prod (Measure.volumeIoiPow 2)) := by
    have hF_sub : Integrable (fun a : ({(0 : Space 3)}ᶜ : Set (Space 3)) => F a.1)
        ((volume : Measure (Space 3)).comap Subtype.val) := by
      have hmp_sub := measurePreserving_subtypeVal (μa := (volume : Measure (Space 3)))
        (measurableSet_singleton (0 : Space 3)).compl
      exact (hmp_sub.integrable_comp_emb
        (MeasurableEmbedding.subtypeVal (measurableSet_singleton (0 : Space 3)).compl)).2
        hF_int.integrableOn
    rw [← hmp.integrable_comp_emb e.measurableEmbedding]
    convert hF_sub using 1
    ext a; simp [e.symm_apply_apply]
  unfold ipPolar
  change (∫ p, g₁ p * starRingEnd ℂ (g₂ p) ∂_) = ∫ ξ : Space 3, F ξ
  rw [hstep1, hstep2, ← hid, hcomp, integral_prod _ hF_int_p, integral_prod _ hg_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω_sph => ?_)
  dsimp only
  rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop : Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ 2)))
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hpt : (fun r : Ioi (0 : ℝ) => (ENNReal.ofReal (r.1 ^ 2)).toReal • F (e.symm (ω_sph, r)).1) =
      fun r : Ioi (0 : ℝ) => g₁ (ω_sph, r.1) * starRingEnd ℂ (g₂ (ω_sph, r.1)) := by
    ext ⟨ρ, hρ⟩
    have hρ_pos : 0 < ρ := hρ
    have hsymm : (e.symm (ω_sph, ⟨ρ, hρ⟩)).1 = ρ • (ω_sph : Space 3) := by
      simp [e, homeomorphUnitSphereProd_symm_apply_coe]
    have hnorm : ‖ρ • (ω_sph : Space 3)‖ = ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos,
        mem_sphere_zero_iff_norm.mp ω_sph.2, mul_one]
    have hpt_sph : (⟨ρ⁻¹ • (ρ • (ω_sph : Space 3)), by
        rw [smul_smul, inv_mul_cancel₀ hρ_pos.ne', one_smul]; exact ω_sph.2⟩ :
        Metric.sphere (0 : Space 3) 1) = ω_sph := by
      apply Subtype.ext
      change ρ⁻¹ • (ρ • (ω_sph : Space 3)) = (ω_sph : Space 3)
      rw [smul_smul, inv_mul_cancel₀ hρ_pos.ne', one_smul]
    rw [ENNReal.toReal_ofReal (sq_nonneg ρ), Complex.real_smul]
    simp only [F, hsymm, polarToFreq, hnorm, hρ_pos.ne', ↓reduceDIte, hpt_sph,
      map_mul, map_inv₀, Complex.conj_ofReal]
    have hne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ_pos.ne'
    have hcan : ((ρ ^ 2 : ℝ) : ℂ) * ((ρ : ℂ)⁻¹ * (ρ : ℂ)⁻¹) = 1 := by
      push_cast; field_simp [hne]
    calc ((ρ ^ 2 : ℝ) : ℂ) * ((ρ : ℂ)⁻¹ * g₁ (ω_sph, ρ) * ((ρ : ℂ)⁻¹ * starRingEnd ℂ (g₂ (ω_sph, ρ))))
        = (((ρ ^ 2 : ℝ) : ℂ) * ((ρ : ℂ)⁻¹ * (ρ : ℂ)⁻¹)) * (g₁ (ω_sph, ρ) * starRingEnd ℂ (g₂ (ω_sph, ρ))) := by ring
      _ = g₁ (ω_sph, ρ) * starRingEnd ℂ (g₂ (ω_sph, ρ)) := by rw [hcan, one_mul]
  rw [hpt, integral_subtype_comap measurableSet_Ioi
    (fun ρ => g₁ (ω_sph, ρ) * starRingEnd ℂ (g₂ (ω_sph, ρ)))]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => ?_
  have hle : ρ ≤ 0 := not_lt.1 hρ
  have hnot : ρ ∉ Icc c₀ C₀ := fun hm => by linarith [hm.1]
  simp [g₁, polarDensity, hh_supp ρ hnot]

/-! ### B3c: Lemma 2 — `nonstat_ip_bound_rho_large` -/

/-- Non-stationary inner product bound when `P'.2 - P.2` dominates `2 ‖P'.1 - P.1‖`:
integrate by parts `l` times in `ρ` for each fixed `w ∈ 𝕊²`. -/
lemma nonstat_ip_bound_rho_large (l : ℕ) (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀) :
    ∃ C_ip : ℝ, 0 < C_ip ∧
      ∀ (P P' : Param 3) (A M M' : ℝ) (h h' : ℝ → Space 3 → ℂ),
        0 < P.2 → 0 < P'.2 → 1 ≤ A → 0 ≤ M → 0 ≤ M' →
        0 < P'.2 - P.2 → (3 / 2 : ℝ) * ‖P'.1 - P.1‖ ≤ P'.2 - P.2 →
        (∀ ρ, ρ ∉ Icc c₀ C₀ → ∀ u, h ρ u = 0) →
        (∀ ρ, ρ ∉ Icc c₀ C₀ → ∀ u, h' ρ u = 0) →
        HasAmpBoundJ l A M h → HasAmpBoundJ l A M' h' →
        ‖ipPolar (polarDensity P h) (polarDensity P' h')‖ ≤
          C_ip * P.2 * P'.2 * M * M' * (P'.2 - P.2) ^ (-(l : ℤ)) := by
  let S_vol : ℝ := (volume : Measure (Space 3)).toSphere.real Set.univ
  let C_ip : ℝ := (S_vol + 1) * (C₀ - c₀) * (2 : ℝ) ^ l
  have hCip_pos : 0 < C_ip := by
    have hS : 0 ≤ S_vol := measureReal_nonneg
    have hlen : 0 < C₀ - c₀ := sub_pos.2 hc₀C₀
    positivity
  refine ⟨C_ip, hCip_pos, fun P P' A M M' h h' hP2 hP'2 _ hM hM' hΔpos hdom hh_supp hh'_supp hh hh' => ?_⟩
  let g₁ := polarDensity P h
  let g₂ := polarDensity P' h'
  have hg_cont : Continuous (fun p : Metric.sphere (0 : Space 3) 1 × ℝ => g₁ p * starRingEnd ℂ (g₂ p)) := by
    have hg1 : Continuous g₁ := by
      dsimp [g₁, polarDensity]
      have hpi : Continuous (fun p : Metric.sphere (0 : Space 3) 1 × ℝ => piProj (p.1 : Space 3) P) :=
        continuous_const.add (continuous_const.inner (continuous_subtypeVal.comp continuous_fst))
      exact (continuous_const.mul (continuous_ePhase.comp (continuous_snd.mul hpi).neg)).mul
        (hh.2.continuous.comp (continuous_snd.prodMk (continuous_subtypeVal.comp continuous_fst)))
    have hg2 : Continuous g₂ := by
      dsimp [g₂, polarDensity]
      have hpi : Continuous (fun p : Metric.sphere (0 : Space 3) 1 × ℝ => piProj (p.1 : Space 3) P') :=
        continuous_const.add (continuous_const.inner (continuous_subtypeVal.comp continuous_fst))
      exact (continuous_const.mul (continuous_ePhase.comp (continuous_snd.mul hpi).neg)).mul
        (hh'.2.continuous.comp (continuous_snd.prodMk (continuous_subtypeVal.comp continuous_fst)))
    exact hg1.mul (Complex.continuous_conj.comp hg2)
  have hg_supp : HasCompactSupport (fun p : Metric.sphere (0 : Space 3) 1 × ℝ => g₁ p * starRingEnd ℂ (g₂ p)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_iff_isCompact_univ.mp (isCompact_sphere (0 : Space 3) 1)).prod
        (isCompact_Icc : IsCompact (Icc c₀ C₀))) fun p hp => ?_
    refine ⟨Set.mem_univ _, ?_⟩
    by_contra hnot
    exact hp (by simp [g₁, polarDensity, hh_supp p.2 hnot])
  have hg_int : Integrable (fun p : Metric.sphere (0 : Space 3) 1 × ℝ => g₁ p * starRingEnd ℂ (g₂ p))
      ((volume : Measure (Space 3)).toSphere.prod volume) :=
    hg_cont.integrable_of_hasCompactSupport hg_supp
  unfold ipPolar
  change ‖∫ p, g₁ p * starRingEnd ℂ (g₂ p) ∂_‖ ≤ _
  rw [integral_prod _ hg_int]
  -- Pointwise bound on the inner `ρ`-integral for each `w ∈ 𝕊²`
  have hinner_bd : ∀ w : Metric.sphere (0 : Space 3) 1,
      ‖∫ ρ : ℝ, g₁ (w, ρ) * starRingEnd ℂ (g₂ (w, ρ))‖ ≤
        P.2 * P'.2 * (C₀ - c₀) * (2 : ℝ) ^ l * M * M' * (P'.2 - P.2) ^ (-(l : ℤ)) := by
    intro w
    have hw_sph : (w : Space 3) ∈ unitSphere 3 := w.2
    have hw_norm : ‖(w : Space 3)‖ = 1 := mem_sphere_zero_iff_norm.1 w.2
    let t : ℝ := piProj (w : Space 3) P' - piProj (w : Space 3) P
    have ht_ge : (P'.2 - P.2) / 3 ≤ t := by
      have hteq : t = (P'.2 - P.2) + inner ℝ (P'.1 - P.1) (w : Space 3) := by
        dsimp [t]; unfold piProj; rw [inner_sub_left]; ring
      have hcs : |inner ℝ (P'.1 - P.1) (w : Space 3)| ≤ ‖P'.1 - P.1‖ := by
        simpa [hw_norm] using abs_real_inner_le_norm (P'.1 - P.1) (w : Space 3)
      have hlb : -‖P'.1 - P.1‖ ≤ inner ℝ (P'.1 - P.1) (w : Space 3) := (abs_le.1 hcs).1
      linarith
    have ht_pos : 0 < t := by linarith
    let f : ℝ → ℂ := fun ρ => h ρ (w : Space 3) * starRingEnd ℂ (h' ρ (w : Space 3))
    have hrew : (fun ρ : ℝ => g₁ (w, ρ) * starRingEnd ℂ (g₂ (w, ρ))) =
        fun ρ => ((P.2 * P'.2 : ℝ) : ℂ) * (ePhase (t * ρ) * f ρ) := by
      ext ρ
      dsimp [g₁, g₂, polarDensity, f, t]
      rw [map_mul, map_mul, Complex.conj_ofReal, ePhase_conj]
      have hph : ePhase (-(ρ * piProj (w : Space 3) P)) * ePhase (- -(ρ * piProj (w : Space 3) P')) =
          ePhase ((piProj (w : Space 3) P' - piProj (w : Space 3) P) * ρ) := by
        rw [← ePhase_add]; congr 1; ring
      calc ((P.2 : ℝ) : ℂ) * ePhase (-(ρ * piProj (w : Space 3) P)) * h ρ (w : Space 3) *
            (((P'.2 : ℝ) : ℂ) * ePhase (- -(ρ * piProj (w : Space 3) P')) * starRingEnd ℂ (h' ρ (w : Space 3)))
          = ((P.2 : ℝ) : ℂ) * ((P'.2 : ℝ) : ℂ) *
              ((ePhase (-(ρ * piProj (w : Space 3) P)) * ePhase (- -(ρ * piProj (w : Space 3) P'))) *
                (h ρ (w : Space 3) * starRingEnd ℂ (h' ρ (w : Space 3)))) := by ring
        _ = ((P.2 * P'.2 : ℝ) : ℂ) * (ePhase ((piProj (w : Space 3) P' - piProj (w : Space 3) P) * ρ) *
              (h ρ (w : Space 3) * starRingEnd ℂ (h' ρ (w : Space 3)))) := by
            rw [hph, Complex.ofReal_mul]
    rw [hrew, integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hP2 hP'2)]
    have hf1_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ρ => h ρ (w : Space 3)) :=
      hh.2.comp (contDiff_id.prodMk contDiff_const)
    have hf2_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ρ => h' ρ (w : Space 3)) :=
      hh'.2.comp (contDiff_id.prodMk contDiff_const)
    have hf_cd : ContDiff ℝ (∞ : WithTop ℕ∞) f :=
      hf1_cd.mul (Complex.conjCLE.contDiff.comp hf2_cd)
    have hf_supp : ∀ ρ, ρ ∉ Icc c₀ C₀ → f ρ = 0 := fun ρ hρ => by
      simp [f, hh_supp ρ hρ]
    have hibp := ibp_ePhase_compact l hc₀C₀.le ht_pos.ne' f hf_cd hf_supp
    have hderiv_bd : ∀ ρ ∈ uIoc c₀ C₀, ‖iteratedDeriv l f ρ‖ ≤ (2 : ℝ) ^ l * M * M' := by
      intro ρ _
      have hleib := iteratedDeriv_mul (n := l) (x := ρ)
        (hf1_cd.contDiffAt.of_le (by simp))
        ((Complex.conjCLE.contDiff.comp hf2_cd).contDiffAt.of_le (by simp))
      change ‖iteratedDeriv l ((fun ρ => h ρ (w : Space 3)) * (Complex.conjCLE ∘ fun ρ => h' ρ (w : Space 3))) ρ‖ ≤ _
      rw [hleib]
      refine (norm_sum_le _ _).trans ?_
      have hsum_le : ∑ i ∈ Finset.range (l + 1),
          ‖((l.choose i : ℕ) : ℂ) * iteratedDeriv i (fun r => h r (w : Space 3)) ρ *
            iteratedDeriv (l - i) (Complex.conjCLE ∘ fun r => h' r (w : Space 3)) ρ‖ ≤
          ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * (M * M') := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_le : i ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        change (l.choose i : ℝ) * ‖iteratedDeriv i (fun r => h r (w : Space 3)) ρ‖ *
            ‖iteratedDeriv (l - i) (fun r => starRingEnd ℂ (h' r (w : Space 3))) ρ‖ ≤ _
        rw [norm_iteratedDeriv_conj (l - i) (fun r => h' r (w : Space 3)) Set.univ isOpen_univ hf2_cd.contDiffOn ρ (Set.mem_univ _)]
        have h1 := norm_iteratedDeriv_rho_of_HasAmpBoundJ hh i hi_le (w : Space 3) hw_sph ρ
        have h2 := norm_iteratedDeriv_rho_of_HasAmpBoundJ hh' (l - i) (by omega) (w : Space 3) hw_sph ρ
        calc (l.choose i : ℝ) * ‖iteratedDeriv i (fun r => h r (w : Space 3)) ρ‖ *
              ‖iteratedDeriv (l - i) (fun r => h' r (w : Space 3)) ρ‖
            ≤ (l.choose i : ℝ) * M * M' :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) hM)
          _ = (l.choose i : ℝ) * (M * M') := by ring
      refine hsum_le.trans ?_
      rw [← Finset.sum_mul]
      have hbin : ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) = (2 : ℝ) ^ l := by
        exact_mod_cast Nat.sum_range_choose l
      rw [hbin]; ring_nf; exact le_rfl
    have hint_bd : ∫ ρ in c₀..C₀, ‖iteratedDeriv l f ρ‖ ≤ (2 : ℝ) ^ l * M * M' * (C₀ - c₀) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := c₀) (b := C₀)
        (C := (2 : ℝ) ^ l * M * M') (f := fun ρ => ‖iteratedDeriv l f ρ‖)
        (fun ρ hρ => by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hderiv_bd ρ hρ)
      rw [Real.norm_eq_abs, abs_of_nonneg (intervalIntegral.integral_nonneg hc₀C₀.le fun _ _ => norm_nonneg _),
        abs_of_nonneg (sub_nonneg.2 hc₀C₀.le)] at h1
      exact h1
    have h2pi_ge : P'.2 - P.2 ≤ 2 * Real.pi * |t| := by
      rw [abs_of_pos ht_pos]
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith
    have hpow_le : (2 * Real.pi * |t|) ^ (-(l : ℤ)) ≤ (P'.2 - P.2) ^ (-(l : ℤ)) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos hΔpos l) (pow_le_pow_left₀ hΔpos.le h2pi_ge l)
    calc P.2 * P'.2 * ‖∫ ρ : ℝ, ePhase (t * ρ) * f ρ‖
        ≤ P.2 * P'.2 * ((2 * Real.pi * |t|) ^ (-(l : ℤ)) * ∫ ρ in c₀..C₀, ‖iteratedDeriv l f ρ‖) :=
          mul_le_mul_of_nonneg_left hibp (mul_nonneg hP2.le hP'2.le)
      _ ≤ P.2 * P'.2 * ((P'.2 - P.2) ^ (-(l : ℤ)) * ((2 : ℝ) ^ l * M * M' * (C₀ - c₀))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hpow_le hint_bd
            (intervalIntegral.integral_nonneg hc₀C₀.le fun _ _ => norm_nonneg _)
            (zpow_nonneg hΔpos.le _)) (mul_nonneg hP2.le hP'2.le)
      _ = P.2 * P'.2 * (C₀ - c₀) * (2 : ℝ) ^ l * M * M' * (P'.2 - P.2) ^ (-(l : ℤ)) := by ring
  -- Integrate over `𝕊²`
  let B : ℝ := P.2 * P'.2 * (C₀ - c₀) * (2 : ℝ) ^ l * M * M' * (P'.2 - P.2) ^ (-(l : ℤ))
  have hB_nn : 0 ≤ B := by
    have hlen : 0 < C₀ - c₀ := sub_pos.2 hc₀C₀
    positivity
  have hnorm_le : ‖∫ w : Metric.sphere (0 : Space 3) 1,
      (∫ ρ : ℝ, g₁ (w, ρ) * starRingEnd ℂ (g₂ (w, ρ))) ∂(volume : Measure (Space 3)).toSphere‖ ≤
      S_vol * B := by
    have h1 := norm_integral_le_of_norm_le_const (μ := (volume : Measure (Space 3)).toSphere)
      (C := B) (Filter.Eventually.of_forall hinner_bd)
    rw [mul_comm]
    exact h1
  calc _ ≤ S_vol * B := hnorm_le
    _ ≤ (S_vol + 1) * B := mul_le_mul_of_nonneg_right (by linarith) hB_nn
    _ = C_ip * P.2 * P'.2 * M * M' * (P'.2 - P.2) ^ (-(l : ℤ)) := by dsimp [C_ip, B]; ring

/-! ### B3d: Lemma 1 — `nonstat_ip_bound_D_large` -/

/-- `k`-th partial derivative in the first coordinate of `f : ℝ × ℝ → ℝ` on an open set `W`. -/
private lemma iteratedDeriv_fst_eq_iteratedFDeriv (k : ℕ) {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f W) :
    ∀ (t r2 : ℝ), (t, r2) ∈ W →
      iteratedDeriv k (fun s => f (s, r2)) t =
        iteratedFDeriv ℝ k f (t, r2) (fun _ => ((1 : ℝ), (0 : ℝ))) := by
  induction k with
  | zero =>
    intro t r2 _
    simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ n ih =>
    intro t r2 hp
    have hopen_t : IsOpen {s : ℝ | (s, r2) ∈ W} :=
      hW.preimage (continuous_id.prodMk continuous_const)
    have hev : iteratedDeriv n (fun s => f (s, r2)) =ᶠ[nhds t]
        fun s => iteratedFDeriv ℝ n f (s, r2) (fun _ => ((1 : ℝ), (0 : ℝ))) :=
      Filter.eventually_of_mem (hopen_t.mem_nhds hp) fun s hs => ih s r2 hs
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hcd_n : ContDiffAt ℝ (∞ : WithTop ℕ∞) (iteratedFDeriv ℝ n f) (t, r2) :=
      (hf.contDiffAt (hW.mem_nhds hp)).iteratedFDeriv_right (by simp)
    have hfd := (hcd_n.differentiableAt (by simp)).hasFDerivAt
    have hcomp := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℝ × ℝ) ℝ
      (fun _ => ((1 : ℝ), (0 : ℝ)))).hasFDerivAt.comp (t, r2) hfd
    have hpath : HasDerivAt (fun s : ℝ => (s, r2)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t r2)
    have hd := (hcomp.comp_hasDerivAt t hpath).deriv
    have heq : (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℝ × ℝ) ℝ
        (fun _ => ((1 : ℝ), (0 : ℝ))))
        (fderiv ℝ (iteratedFDeriv ℝ n f) (t, r2) ((1 : ℝ), (0 : ℝ))) =
        iteratedFDeriv ℝ (n + 1) f (t, r2) (fun _ => ((1 : ℝ), (0 : ℝ))) := by
      have hcons : Fin.cons ((1 : ℝ), (0 : ℝ)) (fun _ : Fin n => ((1 : ℝ), (0 : ℝ))) =
          (fun _ : Fin (n + 1) => ((1 : ℝ), (0 : ℝ))) := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      have hleft := iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (n := n) (f := f) (x := (t, r2))
        (m := fun _ : Fin (n + 1) => ((1 : ℝ), (0 : ℝ)))
      have htail : Fin.tail (fun _ : Fin (n + 1) => ((1 : ℝ), (0 : ℝ))) =
          (fun _ : Fin n => ((1 : ℝ), (0 : ℝ))) := rfl
      rw [htail] at hleft
      simpa [ContinuousMultilinearMap.apply_apply, fderiv_iteratedFDeriv] using hleft.symm
    simpa [Function.comp_def, heq] using hd

/-- Uniform bound on `|iteratedDeriv k (fun s => f (s, r2)) t|` over a compact subset `K ⊆ W`. -/
private lemma exists_uniform_iteratedDeriv_fst_bound (k : ℕ)
    {W K : Set (ℝ × ℝ)} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f W) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, |iteratedDeriv k (fun s => f (s, p.2)) p.1| ≤ C := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ => ‖iteratedFDeriv ℝ k f p‖) K := by
    have h1 := (hf.continuousOn_iteratedFDerivWithin (m := k) (by simp) hW.uniqueDiffOn).norm
    refine (h1.mono hKW).congr fun p hp => ?_
    dsimp only
    rw [iteratedFDerivWithin_of_isOpen k hW (hKW hp)]
  rcases K.eq_empty_or_nonempty with hEmp | hNe
  · exact ⟨1, zero_lt_one, fun p hp => by rw [hEmp] at hp; exact False.elim hp⟩
  · obtain ⟨p₀, hp₀, hmax⟩ := hK.exists_isMaxOn hNe hcont
    refine ⟨‖iteratedFDeriv ℝ k f p₀‖ + 1, by positivity, fun p hp => ?_⟩
    rw [iteratedDeriv_fst_eq_iteratedFDeriv k hW hf p.1 p.2 (hKW hp)]
    have hop := ContinuousMultilinearMap.le_opNorm
      (iteratedFDeriv ℝ k f p) (fun _ : Fin k => ((1 : ℝ), (0 : ℝ)))
    have hnorm1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    simp only [hnorm1, Finset.prod_const_one, mul_one, Real.norm_eq_abs] at hop
    have hle : ‖iteratedFDeriv ℝ k f p‖ ≤ ‖iteratedFDeriv ℝ k f p₀‖ := hmax hp
    linarith

/-- 1D line integral bound along `t ↦ t • e₀ + z` used in `nonstat_ip_bound_D_large`. -/
private lemma nonstat_line_bound_D_large
    (l : ℕ) (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀)
    (C_s C_inv2 C_ts C_invs : ℕ → ℝ) (hCs_pos : ∀ k, 0 < C_s k)
    (hCs : ∀ k, ∀ p : ℝ × ℝ, (c₀ / 4) ^ 2 ≤ p.1 ^ 2 + p.2 ∧ p.1 ^ 2 + p.2 ≤ (3 * C₀) ^ 2 ∧ 0 ≤ p.2 →
      |iteratedDeriv k (fun s => Real.sqrt (s ^ 2 + p.2)) p.1| ≤ C_s k)
    (hCinv2 : ∀ k, ∀ p : ℝ × ℝ, (c₀ / 4) ^ 2 ≤ p.1 ^ 2 + p.2 ∧ p.1 ^ 2 + p.2 ≤ (3 * C₀) ^ 2 ∧ 0 ≤ p.2 →
      |iteratedDeriv k (fun s => (s ^ 2 + p.2)⁻¹) p.1| ≤ C_inv2 k)
    (hCts : ∀ k, ∀ p : ℝ × ℝ, (c₀ / 4) ^ 2 ≤ p.1 ^ 2 + p.2 ∧ p.1 ^ 2 + p.2 ≤ (3 * C₀) ^ 2 ∧ 0 ≤ p.2 →
      |iteratedDeriv k (fun s => s / Real.sqrt (s ^ 2 + p.2)) p.1| ≤ C_ts k)
    (hCinvs : ∀ k, ∀ p : ℝ × ℝ, (c₀ / 4) ^ 2 ≤ p.1 ^ 2 + p.2 ∧ p.1 ^ 2 + p.2 ≤ (3 * C₀) ^ 2 ∧ 0 ≤ p.2 →
      |iteratedDeriv k (fun s => (Real.sqrt (s ^ 2 + p.2))⁻¹) p.1| ≤ C_invs k)
    (B_geom : ℝ) (hBgeom_ge1 : 1 ≤ B_geom)
    (hBgeom_ge : ∀ k ≤ l, C_s k ≤ B_geom ∧ C_inv2 k ≤ B_geom ∧ C_ts k ≤ B_geom ∧ C_invs k ≤ B_geom)
    (C_ns : ℝ) (hCns_pos : 0 < C_ns)
    (hIBP_ns : ∀ (a b D A M : ℝ) (U : Set ℝ) (φ : ℝ → ℝ) (f : ℝ → ℂ),
      a ≤ b → 0 < D → 1 ≤ A → 0 ≤ M → IsOpen U → Icc a b ⊆ U →
      ContDiffOn ℝ (∞ : WithTop ℕ∞) φ U →
      (∀ x ∈ U, D / 2 ≤ |deriv φ x|) →
      (∀ k ≤ l + 1, ∀ x ∈ U, |iteratedDeriv k φ x| ≤ (3 * C₀ + 1 + C_s k) * D) →
      ContDiff ℝ (∞ : WithTop ℕ∞) f →
      (∀ x, x ∉ Icc a b → f x = 0) →
      (∀ k ≤ l, ∀ x ∈ Icc a b, ‖iteratedDeriv k f x‖ ≤ M * A ^ k) →
      ‖∫ x : ℝ, ePhase (φ x) * f x‖ ≤ C_ns * (b - a) * M * (A / D) ^ l)
    (P P' : Param 3) (A M M' : ℝ) (h h' : ℝ → Space 3 → ℂ)
    (hP2 : 0 < P.2) (hP'2 : 0 < P'.2) (hA : 1 ≤ A) (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (hD_pos : 0 < ‖P'.1 - P.1‖) (hΔ_dom : 2 * |P'.2 - P.2| ≤ ‖P'.1 - P.1‖)
    (hh_supp : ∀ ρ, ρ ∉ Icc c₀ C₀ → ∀ u, h ρ u = 0)
    (hh : HasAmpBoundJ l A M h) (hh' : HasAmpBoundJ l A M' h')
    (e₀ z : Space 3) (he₀ : ‖e₀‖ = 1) (he0_eq : P'.1 - P.1 = ‖P'.1 - P.1‖ • e₀)
    (he0z : inner ℝ e₀ z = 0) (hz_le : ‖z‖ ≤ C₀) :
    let B₁ : ℝ := B_geom * (1 + C₀) + 1
    let C_h : ℝ := (l.factorial : ℝ) * (2 : ℝ) ^ l * B₁ ^ l
    let C_amp : ℝ := (4 : ℝ) ^ l * B_geom * C_h ^ 2
    ‖∫ t : ℝ, polarToFreq (polarDensity P h) (t • e₀ + z) *
        starRingEnd ℂ (polarToFreq (polarDensity P' h') (t • e₀ + z))‖ ≤
      P.2 * P'.2 * (2 * C_ns * (2 * C₀) * C_amp) * M * M' * (A / ‖P'.1 - P.1‖) ^ l := by
  intro B₁ C_h C_amp
  have hC0_pos : 0 < C₀ := hc₀.trans hc₀C₀
  have hA_pos : 0 < A := by linarith
  have hB1_ge1 : 1 ≤ B₁ := by
    dsimp [B₁]
    have hnn : 0 ≤ B_geom * (1 + C₀) := by positivity
    linarith
  have hCh_pos : 0 < C_h := by dsimp [C_h]; positivity
  have hCamp_pos : 0 < C_amp := by dsimp [C_amp]; positivity
  let D : ℝ := ‖P'.1 - P.1‖
  let Δr : ℝ := P'.2 - P.2
  let r2 : ℝ := ‖z‖ ^ 2
  have hr2_nn : 0 ≤ r2 := sq_nonneg _
  have hr2_le : r2 ≤ C₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz_le 2
  let ρ_fn : ℝ → ℝ := fun t => Real.sqrt (t ^ 2 + r2)
  have hξ_norm : ∀ t : ℝ, ‖t • e₀ + z‖ = ρ_fn t := by
    intro t
    have hsq : ‖t • e₀ + z‖ ^ 2 = t ^ 2 + r2 := by
      have hze0 : inner ℝ z e₀ = 0 := by rw [real_inner_comm]; exact he0z
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₀, he0z, hze0]
      dsimp [r2]; ring
    dsimp [ρ_fn]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  let u_fn : ℝ → Space 3 := fun t => (t / ρ_fn t) • e₀ + (ρ_fn t)⁻¹ • z
  let φ : ℝ → ℝ := fun t => D * t + Δr * ρ_fn t
  let amp : ℝ → ℂ := fun t =>
    if ρ_fn t = 0 then 0
    else (((t ^ 2 + r2)⁻¹ : ℝ) : ℂ) * h (ρ_fn t) (u_fn t) * starRingEnd ℂ (h' (ρ_fn t) (u_fn t))
  have hrew_line : ∀ t : ℝ,
      polarToFreq (polarDensity P h) (t • e₀ + z) *
        starRingEnd ℂ (polarToFreq (polarDensity P' h') (t • e₀ + z)) =
      ((P.2 * P'.2 : ℝ) : ℂ) * (ePhase (φ t) * amp t) := by
    intro t
    by_cases h0 : ρ_fn t = 0
    · simp [polarToFreq, hξ_norm t, h0, amp]
    · have hu_eq : (ρ_fn t)⁻¹ • (t • e₀ + z) = u_fn t := by
        dsimp [u_fn]; rw [smul_add, smul_smul, div_eq_inv_mul]
      have hinner_diff : inner ℝ (P'.1 - P.1) (t • e₀ + z) = D * t := by
        rw [he0_eq, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, he₀, one_pow, mul_one, real_inner_smul_left, he0z, mul_zero, add_zero]
      have hphase_eq :
          ePhase (-(ρ_fn t * piProj (u_fn t) P)) * ePhase (- -(ρ_fn t * piProj (u_fn t) P')) =
            ePhase (φ t) := by
        rw [← ePhase_add]; congr 1; unfold piProj
        have hin : ρ_fn t * (inner ℝ P'.1 (u_fn t) - inner ℝ P.1 (u_fn t)) = D * t := by
          rw [← inner_sub_left, ← hu_eq, real_inner_smul_right, ← mul_assoc,
            mul_inv_cancel₀ h0, one_mul, hinner_diff]
        dsimp [φ, Δr]; linarith
      have hinv2 : ((ρ_fn t : ℂ)⁻¹) * ((ρ_fn t : ℂ)⁻¹) = (((t ^ 2 + r2)⁻¹ : ℝ) : ℂ) := by
        have hsq : (ρ_fn t) ^ 2 = t ^ 2 + r2 := Real.sq_sqrt (by positivity)
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, ← sq, hsq]
      simp only [polarToFreq, hξ_norm t, h0, ↓reduceDIte, ↓reduceIte, polarDensity, amp, hu_eq,
        map_mul, map_inv₀, Complex.conj_ofReal, ePhase_conj]
      calc ((ρ_fn t : ℂ)⁻¹ * (((P.2 : ℝ) : ℂ) * ePhase (-(ρ_fn t * piProj (u_fn t) P)) * h (ρ_fn t) (u_fn t)) *
            ((ρ_fn t : ℂ)⁻¹ * (((P'.2 : ℝ) : ℂ) * ePhase (- -(ρ_fn t * piProj (u_fn t) P')) *
              starRingEnd ℂ (h' (ρ_fn t) (u_fn t)))))
          = ((P.2 : ℝ) : ℂ) * ((P'.2 : ℝ) : ℂ) *
              ((ePhase (-(ρ_fn t * piProj (u_fn t) P)) * ePhase (- -(ρ_fn t * piProj (u_fn t) P'))) *
                ((((ρ_fn t : ℂ)⁻¹) * ((ρ_fn t : ℂ)⁻¹)) * h (ρ_fn t) (u_fn t) * starRingEnd ℂ (h' (ρ_fn t) (u_fn t)))) := by
            ring
        _ = ((P.2 * P'.2 : ℝ) : ℂ) * (ePhase (φ t) *
              ((((t ^ 2 + r2)⁻¹ : ℝ) : ℂ) * h (ρ_fn t) (u_fn t) * starRingEnd ℂ (h' (ρ_fn t) (u_fn t)))) := by
            rw [hphase_eq, hinv2, Complex.ofReal_mul]
  simp_rw [hrew_line]
  rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos hP2 hP'2)]
  have hamp_cd : ContDiff ℝ (∞ : WithTop ℕ∞) amp := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht_lt : ρ_fn t < c₀
    · have hopen : IsOpen {s : ℝ | ρ_fn s < c₀} :=
        isOpen_lt (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)) continuous_const
      have hzero : amp =ᶠ[nhds t] (fun _ => (0 : ℂ)) :=
        Filter.eventually_of_mem (hopen.mem_nhds ht_lt) fun s hs => by
          dsimp [amp]; split_ifs with h0
          · rfl
          · have hnot : ρ_fn s ∉ Icc c₀ C₀ := fun hm => not_lt.2 hm.1 hs
            simp [hh_supp (ρ_fn s) hnot]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
    · push Not at ht_lt
      have hopen : IsOpen {s : ℝ | (0 : ℝ) < s ^ 2 + r2} :=
        isOpen_lt continuous_const ((continuous_id.pow 2).add continuous_const)
      have ht_pos : 0 < t ^ 2 + r2 := by
        have h1 : 0 < ρ_fn t := lt_of_lt_of_le hc₀ ht_lt
        have h2 : (ρ_fn t) ^ 2 = t ^ 2 + r2 := Real.sq_sqrt (by positivity)
        rw [← h2]; exact sq_pos_of_pos h1
      have hsum_s : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun s : ℝ => s ^ 2 + r2) {s | 0 < s ^ 2 + r2} :=
        ((contDiff_id.pow 2).add contDiff_const).contDiffOn
      have hρ_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) ρ_fn {s | 0 < s ^ 2 + r2} :=
        hsum_s.sqrt (fun s hs => ne_of_gt hs)
      have hρ_ne : ∀ s ∈ {s : ℝ | 0 < s ^ 2 + r2}, ρ_fn s ≠ 0 := fun s hs => (Real.sqrt_pos.2 hs).ne'
      have hu_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) u_fn {s | 0 < s ^ 2 + r2} :=
        ((contDiff_id.contDiffOn.div hρ_cd hρ_ne).smul contDiffOn_const).add
          ((hρ_cd.inv hρ_ne).smul contDiffOn_const)
      have hprod_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞)
          (fun s => (((s ^ 2 + r2)⁻¹ : ℝ) : ℂ) * h (ρ_fn s) (u_fn s) * starRingEnd ℂ (h' (ρ_fn s) (u_fn s)))
          {s | 0 < s ^ 2 + r2} :=
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn (hsum_s.inv (fun s hs => ne_of_gt hs))).mul
          (hh.2.comp_contDiffOn (hρ_cd.prodMk hu_cd))).mul
          (Complex.conjCLE.contDiff.comp_contDiffOn (hh'.2.comp_contDiffOn (hρ_cd.prodMk hu_cd)))
      exact (hprod_cd.contDiffAt (hopen.mem_nhds ht_pos)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds ht_pos) fun s hs => by
          dsimp [amp]; rw [if_neg (hρ_ne s hs)])
  have hphase_and_amp : ∀ (U : Set ℝ) (hU : IsOpen U),
      (∀ t ∈ U, (c₀ / 4) ^ 2 ≤ t ^ 2 + r2 ∧ t ^ 2 + r2 ≤ (3 * C₀) ^ 2 ∧ 0 ≤ r2) →
      ContDiffOn ℝ (∞ : WithTop ℕ∞) φ U ∧
      (∀ t ∈ U, D / 2 ≤ |deriv φ t|) ∧
      (∀ k ≤ l + 1, ∀ t ∈ U, |iteratedDeriv k φ t| ≤ (3 * C₀ + 1 + C_s k) * D) ∧
      (∀ k ≤ l, ∀ t ∈ U, ‖iteratedDeriv k amp t‖ ≤ (C_amp * M * M') * A ^ k) := by
    intro U hU hUK
    have hposU : ∀ t ∈ U, 0 < t ^ 2 + r2 := fun t ht =>
      lt_of_lt_of_le (sq_pos_of_pos (by linarith)) (hUK t ht).1
    have hsumU : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun s : ℝ => s ^ 2 + r2) U :=
      ((contDiff_id.pow 2).add contDiff_const).contDiffOn
    have hρU : ContDiffOn ℝ (∞ : WithTop ℕ∞) ρ_fn U := hsumU.sqrt (fun t ht => ne_of_gt (hposU t ht))
    have hρU_ne : ∀ t ∈ U, ρ_fn t ≠ 0 := fun t ht => (Real.sqrt_pos.2 (hposU t ht)).ne'
    have hφU : ContDiffOn ℝ (∞ : WithTop ℕ∞) φ U :=
      (contDiffOn_const.mul contDiffOn_id).add (contDiffOn_const.mul hρU)
    have hdφ : ∀ t ∈ U, deriv φ t = D + Δr * (t / ρ_fn t) := by
      intro t ht
      have hpos_t : 0 < t ^ 2 + r2 := hposU t ht
      have hsq_d : HasDerivAt (fun s : ℝ => s ^ 2 + r2) (2 * t) t := by
        simpa using ((hasDerivAt_pow 2 t).fun_add (hasDerivAt_const t r2))
      have hρ_d : HasDerivAt ρ_fn (t / ρ_fn t) t := by
        have h1 := hsq_d.sqrt (ne_of_gt hpos_t)
        convert h1 using 1
        dsimp [ρ_fn]; field_simp [hρU_ne t ht]
      have hφ_d : HasDerivAt φ (D + Δr * (t / ρ_fn t)) t := by
        simpa using ((hasDerivAt_id t).const_mul D).fun_add (hρ_d.const_mul Δr)
      exact hφ_d.deriv
    have hlbU : ∀ t ∈ U, D / 2 ≤ |deriv φ t| := by
      intro t ht
      rw [hdφ t ht]
      have hratio : |t / ρ_fn t| ≤ 1 := by
        rw [abs_div, abs_of_pos (Real.sqrt_pos.2 (hposU t ht)), div_le_one (Real.sqrt_pos.2 (hposU t ht)),
          ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith)
      have hΔr : |Δr| ≤ D / 2 := by dsimp [Δr, D]; linarith
      have hprod : |Δr * (t / ρ_fn t)| ≤ D / 2 := by
        rw [abs_mul]
        exact (mul_le_mul hΔr hratio (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      exact (by linarith [(abs_le.1 hprod).1] : D / 2 ≤ D + Δr * (t / ρ_fn t)).trans (le_abs_self _)
    have hφ_bdU : ∀ k ≤ l + 1, ∀ t ∈ U, |iteratedDeriv k φ t| ≤ (3 * C₀ + 1 + C_s k) * D := by
      intro k _ t ht
      have hiter_lin : iteratedDeriv k φ t =
          iteratedDeriv k (fun s => D * s) t + Δr * iteratedDeriv k ρ_fn t := by
        have h1 := iteratedDeriv_add (n := k) (x := t)
          ((contDiff_const.mul contDiff_id : ContDiff ℝ (∞ : WithTop ℕ∞) (fun s : ℝ => D * s)).contDiffAt.of_le (by simp))
          ((((contDiffOn_const (c := Δr)).mul hρU).contDiffAt (hU.mem_nhds ht)).of_le (by simp))
        have h2 := iteratedDeriv_const_mul (n := k) (c := Δr)
          ((hρU.contDiffAt (hU.mem_nhds ht)).of_le (by simp))
        change iteratedDeriv k ((fun s => D * s) + (fun s => Δr * ρ_fn s)) t = _
        rw [h1, h2]
      rw [hiter_lin]
      have hlin_bd : |iteratedDeriv k (fun s : ℝ => D * s) t| ≤ (3 * C₀ + 1) * D := by
        match k with
        | 0 =>
          rw [iteratedDeriv_zero, abs_mul, abs_of_pos hD_pos]
          have ht_le : |t| ≤ 3 * C₀ := by
            have hsq : t ^ 2 ≤ (3 * C₀) ^ 2 := by linarith [(hUK t ht).2.1, (hUK t ht).2.2]
            rw [← abs_of_nonneg (by linarith : (0 : ℝ) ≤ 3 * C₀)]
            exact sq_le_sq.1 hsq
          calc D * |t| ≤ D * (3 * C₀ + 1) := mul_le_mul_of_nonneg_left (by linarith) hD_pos.le
            _ = (3 * C₀ + 1) * D := mul_comm _ _
        | 1 =>
          rw [iteratedDeriv_one]
          have hd : deriv (fun s : ℝ => D * s) t = D := by
            simpa using ((hasDerivAt_id t).const_mul D).deriv
          rw [hd, abs_of_pos hD_pos]
          exact le_mul_of_one_le_left hD_pos.le (by linarith)
        | k' + 2 =>
          have hd0 : iteratedDeriv (k' + 2) (fun s : ℝ => D * s) t = 0 := by
            rw [iteratedDeriv_succ', iteratedDeriv_succ']
            have h1 : deriv (fun s : ℝ => D * s) = fun _ => D := funext fun s => by
              simp
            rw [h1, deriv_const']; simp [iteratedDeriv_const]
          rw [hd0, abs_zero]; positivity
      have hρ_bd : |Δr * iteratedDeriv k ρ_fn t| ≤ C_s k * D := by
        rw [abs_mul]
        have hΔr : |Δr| ≤ D := by dsimp [Δr, D]; linarith
        have hs_bd : |iteratedDeriv k ρ_fn t| ≤ C_s k := hCs k (t, r2) (hUK t ht)
        exact (mul_le_mul hΔr hs_bd (abs_nonneg _) hD_pos.le).trans_eq (mul_comm _ _)
      calc |iteratedDeriv k (fun s => D * s) t + Δr * iteratedDeriv k ρ_fn t|
          ≤ |iteratedDeriv k (fun s => D * s) t| + |Δr * iteratedDeriv k ρ_fn t| := abs_add_le _ _
        _ ≤ (3 * C₀ + 1) * D + C_s k * D := add_le_add hlin_bd hρ_bd
        _ = (3 * C₀ + 1 + C_s k) * D := by ring
    have hamp_bdU : ∀ k ≤ l, ∀ t ∈ U, ‖iteratedDeriv k amp t‖ ≤ (C_amp * M * M') * A ^ k := by
      intro k hk t ht
      have huU : ContDiffOn ℝ (∞ : WithTop ℕ∞) u_fn U :=
        ((contDiff_id.contDiffOn.div hρU hρU_ne).smul contDiffOn_const).add
          ((hρU.inv hρU_ne).smul contDiffOn_const)
      have hinv2U : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun s : ℝ => (((s ^ 2 + r2)⁻¹ : ℝ) : ℂ)) U :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn (hsumU.inv (fun s hs => ne_of_gt (hposU s hs)))
      have hhU : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun s => h (ρ_fn s) (u_fn s)) U :=
        hh.2.comp_contDiffOn (hρU.prodMk huU)
      have hh'U : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun s => h' (ρ_fn s) (u_fn s)) U :=
        hh'.2.comp_contDiffOn (hρU.prodMk huU)
      have hamp_eqU : amp =ᶠ[nhds t]
          fun s => (((s ^ 2 + r2)⁻¹ : ℝ) : ℂ) * (h (ρ_fn s) (u_fn s) * starRingEnd ℂ (h' (ρ_fn s) (u_fn s))) :=
        Filter.eventually_of_mem (hU.mem_nhds ht) fun s hs => by
          dsimp [amp]; rw [if_neg (hρU_ne s hs)]; ring
      rw [hamp_eqU.iteratedDeriv_eq]
      have hu_sph : u_fn t ∈ unitSphere 3 := by
        have hu_eq : (ρ_fn t)⁻¹ • (t • e₀ + z) = u_fn t := by
          dsimp [u_fn]; rw [smul_add, smul_smul, div_eq_inv_mul]
        rw [← hu_eq, unitSphere, Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_eq_abs, abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 (hposU t ht))), hξ_norm t,
          inv_mul_cancel₀ (hρU_ne t ht)]
      have hAB1 : 1 ≤ A * B₁ := one_le_mul_of_one_le_of_one_le hA hB1_ge1
      have hρ_m : ∀ m, 1 ≤ m → m ≤ l → ‖iteratedDeriv m ρ_fn t‖ ≤ (A * B₁) ^ m := by
        intro m hm1 hml
        rw [Real.norm_eq_abs]
        have h1 : |iteratedDeriv m ρ_fn t| ≤ B_geom :=
          (hCs m (t, r2) (hUK t ht)).trans (hBgeom_ge m hml).1
        have hB_le : B_geom ≤ B₁ := by
          dsimp [B₁]
          have : B_geom ≤ B_geom * (1 + C₀) := le_mul_of_one_le_right (by linarith) (by linarith)
          linarith
        have hB1 : B_geom ≤ A * B₁ := hB_le.trans (le_mul_of_one_le_left (by linarith) hA)
        exact h1.trans (hB1.trans (by simpa using pow_le_pow_right₀ hAB1 hm1))
      have hu_m : ∀ m, 1 ≤ m → m ≤ l → A * ‖iteratedDeriv m u_fn t‖ ≤ (A * B₁) ^ m := by
        intro m hm1 hml
        have hts_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun s => s / ρ_fn s) U :=
          contDiff_id.contDiffOn.div hρU hρU_ne
        have hinvs_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun s => (ρ_fn s)⁻¹) U :=
          hρU.inv hρU_ne
        have hsmul_iter : ∀ (g : ℝ → ℝ) (v : Space 3),
            ContDiffOn ℝ (∞ : WithTop ℕ∞) g U →
            iteratedDeriv m (fun s => g s • v) t = iteratedDeriv m g t • v := by
          intro g v hg
          let Lv : ℝ →L[ℝ] Space 3 := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
          have hL := Lv.iteratedFDeriv_comp_left (hg.contDiffAt (hU.mem_nhds ht)) (i := m) (by simp)
          rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
          exact congr_arg (fun T => T (fun _ => (1 : ℝ))) hL
        have hadd_u := iteratedDeriv_add (n := m) (x := t)
          ((hts_cd.smul (contDiffOn_const (c := e₀))).contDiffAt (hU.mem_nhds ht) |>.of_le (by simp))
          ((hinvs_cd.smul (contDiffOn_const (c := z))).contDiffAt (hU.mem_nhds ht) |>.of_le (by simp))
        have hu_norm_le : ‖iteratedDeriv m u_fn t‖ ≤ B₁ := by
          change ‖iteratedDeriv m (((fun s : ℝ => s / ρ_fn s) • fun _ : ℝ => e₀) +
            ((fun s : ℝ => (ρ_fn s)⁻¹) • fun _ : ℝ => z)) t‖ ≤ B₁
          rw [hadd_u]
          change ‖iteratedDeriv m (fun s => (s / ρ_fn s) • e₀) t +
            iteratedDeriv m (fun s => (ρ_fn s)⁻¹ • z) t‖ ≤ B₁
          rw [hsmul_iter _ e₀ hts_cd, hsmul_iter _ z hinvs_cd]
          have h1 : |iteratedDeriv m (fun s => s / ρ_fn s) t| ≤ B_geom :=
            (hCts m (t, r2) (hUK t ht)).trans (hBgeom_ge m hml).2.2.1
          have h2 : |iteratedDeriv m (fun s => (ρ_fn s)⁻¹) t| ≤ B_geom :=
            (hCinvs m (t, r2) (hUK t ht)).trans (hBgeom_ge m hml).2.2.2
          calc ‖iteratedDeriv m (fun s => s / ρ_fn s) t • e₀ + iteratedDeriv m (fun s => (ρ_fn s)⁻¹) t • z‖
              ≤ ‖iteratedDeriv m (fun s => s / ρ_fn s) t • e₀‖ + ‖iteratedDeriv m (fun s => (ρ_fn s)⁻¹) t • z‖ :=
                norm_add_le _ _
            _ = |iteratedDeriv m (fun s => s / ρ_fn s) t| * ‖e₀‖ + |iteratedDeriv m (fun s => (ρ_fn s)⁻¹) t| * ‖z‖ := by
                simp [norm_smul, Real.norm_eq_abs]
            _ ≤ B_geom * 1 + B_geom * C₀ := by
                rw [he₀]
                exact add_le_add (by linarith) (mul_le_mul h2 hz_le (norm_nonneg _) (by linarith))
            _ ≤ B₁ := by dsimp [B₁]; linarith
        calc A * ‖iteratedDeriv m u_fn t‖ ≤ A * B₁ := mul_le_mul_of_nonneg_left hu_norm_le hA_pos.le
          _ ≤ (A * B₁) ^ m := by simpa using pow_le_pow_right₀ hAB1 hm1
      have hh_j : ∀ j ≤ k, ‖iteratedDeriv j (fun s => h (ρ_fn s) (u_fn s)) t‖ ≤ C_h * M * A ^ j := by
        intro j hj
        have h1 := norm_iteratedDeriv_comp_amp_le hA_pos hM hh hU hρU huU (hj.trans hk) ht
          (by positivity : 0 ≤ A * B₁) hu_sph
          (fun m hm1 hmj => hρ_m m hm1 (hmj.trans (hj.trans hk)))
          (fun m hm1 hmj => hu_m m hm1 (hmj.trans (hj.trans hk)))
        have hfac : (j.factorial : ℝ) ≤ (l.factorial : ℝ) := by exact_mod_cast Nat.factorial_le (hj.trans hk)
        have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ l := pow_le_pow_right₀ (by norm_num) (hj.trans hk)
        have hB1j : B₁ ^ j ≤ B₁ ^ l := pow_le_pow_right₀ hB1_ge1 (hj.trans hk)
        rw [mul_pow] at h1
        calc ‖iteratedDeriv j (fun s => h (ρ_fn s) (u_fn s)) t‖
            ≤ (j.factorial : ℝ) * (2 : ℝ) ^ j * M * (A ^ j * B₁ ^ j) := h1
          _ = ((j.factorial : ℝ) * (2 : ℝ) ^ j * B₁ ^ j) * M * A ^ j := by ring
          _ ≤ ((l.factorial : ℝ) * (2 : ℝ) ^ l * B₁ ^ l) * M * A ^ j :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul hfac h2j (by positivity) (by positivity)) hB1j
                  (by positivity) (by positivity)) hM) (pow_nonneg hA_pos.le _)
          _ = C_h * M * A ^ j := rfl
      have hh'_j : ∀ j ≤ k, ‖iteratedDeriv j (fun s => starRingEnd ℂ (h' (ρ_fn s) (u_fn s))) t‖ ≤
          C_h * M' * A ^ j := by
        intro j hj
        rw [norm_iteratedDeriv_conj j (fun s => h' (ρ_fn s) (u_fn s)) U hU hh'U t ht]
        have h1 := norm_iteratedDeriv_comp_amp_le hA_pos hM' hh' hU hρU huU (hj.trans hk) ht
          (by positivity : 0 ≤ A * B₁) hu_sph
          (fun m hm1 hmj => hρ_m m hm1 (hmj.trans (hj.trans hk)))
          (fun m hm1 hmj => hu_m m hm1 (hmj.trans (hj.trans hk)))
        have hfac : (j.factorial : ℝ) ≤ (l.factorial : ℝ) := by exact_mod_cast Nat.factorial_le (hj.trans hk)
        have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ l := pow_le_pow_right₀ (by norm_num) (hj.trans hk)
        have hB1j : B₁ ^ j ≤ B₁ ^ l := pow_le_pow_right₀ hB1_ge1 (hj.trans hk)
        rw [mul_pow] at h1
        calc ‖iteratedDeriv j (fun s => h' (ρ_fn s) (u_fn s)) t‖
            ≤ (j.factorial : ℝ) * (2 : ℝ) ^ j * M' * (A ^ j * B₁ ^ j) := h1
          _ = ((j.factorial : ℝ) * (2 : ℝ) ^ j * B₁ ^ j) * M' * A ^ j := by ring
          _ ≤ ((l.factorial : ℝ) * (2 : ℝ) ^ l * B₁ ^ l) * M' * A ^ j :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul hfac h2j (by positivity) (by positivity)) hB1j
                  (by positivity) (by positivity)) hM') (pow_nonneg hA_pos.le _)
          _ = C_h * M' * A ^ j := rfl
      have hhh'_j : ∀ j ≤ k, ‖iteratedDeriv j (fun s => h (ρ_fn s) (u_fn s) *
          starRingEnd ℂ (h' (ρ_fn s) (u_fn s))) t‖ ≤ (2 : ℝ) ^ j * C_h ^ 2 * M * M' * A ^ j := by
        intro j hj
        have hleib := iteratedDeriv_mul (n := j) (x := t)
          ((hhU.contDiffAt (hU.mem_nhds ht)).of_le (by simp))
          (((Complex.conjCLE.contDiff.comp_contDiffOn hh'U).contDiffAt (hU.mem_nhds ht)).of_le (by simp))
        change ‖iteratedDeriv j ((fun s => h (ρ_fn s) (u_fn s)) *
          (Complex.conjCLE ∘ fun s => h' (ρ_fn s) (u_fn s))) t‖ ≤ _
        rw [hleib]
        refine (norm_sum_le _ _).trans ?_
        have hsum_le : ∑ i ∈ Finset.range (j + 1),
            ‖((j.choose i : ℕ) : ℂ) * iteratedDeriv i (fun s => h (ρ_fn s) (u_fn s)) t *
              iteratedDeriv (j - i) (Complex.conjCLE ∘ fun s => h' (ρ_fn s) (u_fn s)) t‖ ≤
            ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (C_h ^ 2 * M * M' * A ^ j) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi_le : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          have h1 := hh_j i (hi_le.trans hj)
          have h2 := hh'_j (j - i) ((Nat.sub_le j i).trans hj)
          have hAp : A ^ i * A ^ (j - i) = A ^ j := by rw [← pow_add, Nat.add_sub_cancel' hi_le]
          change (j.choose i : ℝ) * ‖iteratedDeriv i (fun s => h (ρ_fn s) (u_fn s)) t‖ *
              ‖iteratedDeriv (j - i) (fun s => starRingEnd ℂ (h' (ρ_fn s) (u_fn s))) t‖ ≤ _
          calc (j.choose i : ℝ) * ‖iteratedDeriv i (fun s => h (ρ_fn s) (u_fn s)) t‖ *
                ‖iteratedDeriv (j - i) (fun s => starRingEnd ℂ (h' (ρ_fn s) (u_fn s))) t‖
              ≤ (j.choose i : ℝ) * (C_h * M * A ^ i) * (C_h * M' * A ^ (j - i)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
                  (by positivity)
            _ = (j.choose i : ℝ) * (C_h ^ 2 * M * M' * (A ^ i * A ^ (j - i))) := by ring
            _ = (j.choose i : ℝ) * (C_h ^ 2 * M * M' * A ^ j) := by rw [hAp]
        refine hsum_le.trans ?_
        rw [← Finset.sum_mul]
        have hbin : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = (2 : ℝ) ^ j := by
          exact_mod_cast Nat.sum_range_choose j
        rw [hbin]; ring_nf; exact le_rfl
      have hinv2_j : ∀ j ≤ k, ‖iteratedDeriv j (fun s : ℝ => (((s ^ 2 + r2)⁻¹ : ℝ) : ℂ)) t‖ ≤ B_geom := by
        intro j hj
        have hclm := Complex.ofRealCLM.iteratedFDeriv_comp_left
          ((hsumU.inv (fun s hs => ne_of_gt (hposU s hs))).contDiffAt (hU.mem_nhds ht)) (i := j) (by simp)
        have heq : iteratedDeriv j (fun s : ℝ => (((s ^ 2 + r2)⁻¹ : ℝ) : ℂ)) t =
            ((iteratedDeriv j (fun s : ℝ => (s ^ 2 + r2)⁻¹) t : ℝ) : ℂ) := by
          rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
          exact congr_arg (fun T => T (fun _ => (1 : ℝ))) hclm
        rw [heq, Complex.norm_real, Real.norm_eq_abs]
        exact (hCinv2 j (t, r2) (hUK t ht)).trans (hBgeom_ge j (hj.trans hk)).2.1
      have hleib_all := iteratedDeriv_mul (n := k) (x := t)
        ((hinv2U.contDiffAt (hU.mem_nhds ht)).of_le (by simp))
        (((hhU.mul (Complex.conjCLE.contDiff.comp_contDiffOn hh'U)).contDiffAt (hU.mem_nhds ht)).of_le (by simp))
      change ‖iteratedDeriv k ((fun s : ℝ => (((s ^ 2 + r2)⁻¹ : ℝ) : ℂ)) *
        (fun s => h (ρ_fn s) (u_fn s) * (Complex.conjCLE ∘ fun s => h' (ρ_fn s) (u_fn s)) s)) t‖ ≤ _
      rw [hleib_all]
      refine (norm_sum_le _ _).trans ?_
      have hsum_le : ∑ i ∈ Finset.range (k + 1),
          ‖((k.choose i : ℕ) : ℂ) * iteratedDeriv i (fun s : ℝ => (((s ^ 2 + r2)⁻¹ : ℝ) : ℂ)) t *
            iteratedDeriv (k - i) (fun s => h (ρ_fn s) (u_fn s) * (Complex.conjCLE ∘ fun s => h' (ρ_fn s) (u_fn s)) s) t‖ ≤
          ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (B_geom * (2 : ℝ) ^ l * C_h ^ 2 * M * M' * A ^ k) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_le : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        have h1 := hinv2_j i hi_le
        have h2 := hhh'_j (k - i) (Nat.sub_le k i)
        have h2l : (2 : ℝ) ^ (k - i) ≤ (2 : ℝ) ^ l := pow_le_pow_right₀ (by norm_num) (by omega)
        have hAk : A ^ (k - i) ≤ A ^ k := pow_le_pow_right₀ hA (Nat.sub_le k i)
        change (k.choose i : ℝ) * ‖iteratedDeriv i (fun s : ℝ => (((s ^ 2 + r2)⁻¹ : ℝ) : ℂ)) t‖ *
            ‖iteratedDeriv (k - i) (fun s => h (ρ_fn s) (u_fn s) * starRingEnd ℂ (h' (ρ_fn s) (u_fn s))) t‖ ≤ _
        calc (k.choose i : ℝ) * ‖iteratedDeriv i (fun s : ℝ => (((s ^ 2 + r2)⁻¹ : ℝ) : ℂ)) t‖ *
              ‖iteratedDeriv (k - i) (fun s => h (ρ_fn s) (u_fn s) * starRingEnd ℂ (h' (ρ_fn s) (u_fn s))) t‖
            ≤ (k.choose i : ℝ) * B_geom * ((2 : ℝ) ^ (k - i) * C_h ^ 2 * M * M' * A ^ (k - i)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
                (by positivity)
          _ ≤ (k.choose i : ℝ) * B_geom * ((2 : ℝ) ^ l * C_h ^ 2 * M * M' * A ^ k) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hleft : (2 : ℝ) ^ (k - i) * C_h ^ 2 * M * M' ≤ (2 : ℝ) ^ l * C_h ^ 2 * M * M' := by
                have h1' : (2 : ℝ) ^ (k - i) * (C_h ^ 2 * M * M') ≤ (2 : ℝ) ^ l * (C_h ^ 2 * M * M') :=
                  mul_le_mul_of_nonneg_right h2l (by positivity)
                linarith
              exact mul_le_mul hleft hAk (by positivity) (by positivity)
          _ = (k.choose i : ℝ) * (B_geom * (2 : ℝ) ^ l * C_h ^ 2 * M * M' * A ^ k) := by ring
      refine hsum_le.trans ?_
      rw [← Finset.sum_mul]
      have hbin : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = (2 : ℝ) ^ k := by
        exact_mod_cast Nat.sum_range_choose k
      rw [hbin]
      have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ l := pow_le_pow_right₀ (by norm_num) hk
      have h4l : (2 : ℝ) ^ l * (2 : ℝ) ^ l = (4 : ℝ) ^ l := by rw [← mul_pow]; norm_num
      calc (2 : ℝ) ^ k * (B_geom * (2 : ℝ) ^ l * C_h ^ 2 * M * M' * A ^ k)
          ≤ (2 : ℝ) ^ l * (B_geom * (2 : ℝ) ^ l * C_h ^ 2 * M * M' * A ^ k) :=
            mul_le_mul_of_nonneg_right h2k (by positivity)
        _ = ((2 : ℝ) ^ l * (2 : ℝ) ^ l) * B_geom * C_h ^ 2 * M * M' * A ^ k := by ring
        _ = (C_amp * M * M') * A ^ k := by rw [h4l]
    exact ⟨hφU, hlbU, hφ_bdU, hamp_bdU⟩
  have hamp_out : ∀ t, t ∉ Icc (-C₀) C₀ → amp t = 0 := by
    intro t ht
    have habs : C₀ < |t| := by by_contra hle; push Not at hle; exact ht (abs_le.1 hle)
    have hgt : C₀ < ρ_fn t := by
      dsimp [ρ_fn]
      have hsq : C₀ ^ 2 < t ^ 2 := sq_lt_sq.2 (by rwa [abs_of_pos hC0_pos])
      have h2 := Real.sqrt_lt_sqrt (sq_nonneg C₀) (by linarith : C₀ ^ 2 < t ^ 2 + r2)
      rwa [Real.sqrt_sq hC0_pos.le] at h2
    dsimp [amp]; split_ifs with h0
    · rfl
    · have hnot : ρ_fn t ∉ Icc c₀ C₀ := fun hm => not_lt.2 hm.2 hgt
      simp [hh_supp (ρ_fn t) hnot]
  have hmain_int : ‖∫ t : ℝ, ePhase (φ t) * amp t‖ ≤
      (2 * C_ns * (2 * C₀) * C_amp) * M * M' * (A / D) ^ l := by
    by_cases hr2_mid : (c₀ / 2) ^ 2 ≤ r2
    · let U : Set ℝ := Ioo (-(2 * C₀)) (2 * C₀)
      have hsubU : Icc (-C₀) C₀ ⊆ U := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hUK : ∀ t ∈ U, (c₀ / 4) ^ 2 ≤ t ^ 2 + r2 ∧ t ^ 2 + r2 ≤ (3 * C₀) ^ 2 ∧ 0 ≤ r2 := fun t ht => by
        have ht2 : t ^ 2 ≤ (2 * C₀) ^ 2 :=
          sq_le_sq.2 (by rw [abs_of_pos (by linarith : (0 : ℝ) < 2 * C₀)]; exact abs_le.2 ⟨ht.1.le, ht.2.le⟩)
        have hc42 : (c₀ / 4) ^ 2 ≤ (c₀ / 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        have hC59 : (2 * C₀) ^ 2 + C₀ ^ 2 ≤ (3 * C₀) ^ 2 := by have := sq_nonneg C₀; linarith
        exact ⟨by linarith [sq_nonneg t], by linarith, hr2_nn⟩
      obtain ⟨hφU, hlbU, hφ_bdU, hamp_bdU⟩ := hphase_and_amp U isOpen_Ioo hUK
      have hibp := hIBP_ns (-C₀) C₀ D A (C_amp * M * M') U φ amp
        (by linarith) hD_pos hA (by positivity) isOpen_Ioo hsubU hφU hlbU hφ_bdU
        hamp_cd hamp_out (fun k hk t ht => hamp_bdU k hk t (hsubU ht))
      calc ‖∫ t : ℝ, ePhase (φ t) * amp t‖
          ≤ C_ns * (C₀ - -C₀) * (C_amp * M * M') * (A / D) ^ l := hibp
        _ = C_ns * (2 * C₀) * C_amp * M * M' * (A / D) ^ l := by ring
        _ ≤ (2 * C_ns * (2 * C₀) * C_amp) * M * M' * (A / D) ^ l := by
            have hnn : 0 ≤ C_ns * (2 * C₀) * C_amp * M * M' * (A / D) ^ l := by positivity
            linarith
    · push Not at hr2_mid
      have hamp_zero_mid : ∀ t, |t| ≤ c₀ / 2 → amp t = 0 := by
        intro t ht
        have ht2 : t ^ 2 ≤ (c₀ / 2) ^ 2 :=
          sq_le_sq.2 (by rwa [abs_of_pos (by linarith : (0 : ℝ) < c₀ / 2)])
        have hlt : ρ_fn t < c₀ := by
          dsimp [ρ_fn]
          have hhalf : (c₀ / 2) ^ 2 + (c₀ / 2) ^ 2 < c₀ ^ 2 := by have := sq_pos_of_pos hc₀; linarith
          have h2 := Real.sqrt_lt_sqrt (by positivity) (by linarith : t ^ 2 + r2 < c₀ ^ 2)
          rwa [Real.sqrt_sq hc₀.le] at h2
        dsimp [amp]; split_ifs with h0
        · rfl
        · have hnot : ρ_fn t ∉ Icc c₀ C₀ := fun hm => not_lt.2 hm.1 hlt
          simp [hh_supp (ρ_fn t) hnot]
      let amp_p : ℝ → ℂ := fun t => if 0 < t then amp t else 0
      let amp_m : ℝ → ℂ := fun t => if t < 0 then amp t else 0
      have hsplit : ∀ t : ℝ, amp t = amp_p t + amp_m t := by
        intro t; dsimp [amp_p, amp_m]
        rcases lt_trichotomy t 0 with hlt | rfl | hgt
        · rw [if_neg (not_lt.2 hlt.le), if_pos hlt, zero_add]
        · simp [hamp_zero_mid 0 (by simp; linarith)]
        · rw [if_pos hgt, if_neg (not_lt.2 hgt.le), add_zero]
      have hampp_cd : ContDiff ℝ (∞ : WithTop ℕ∞) amp_p := by
        rw [contDiff_iff_contDiffAt]; intro t
        by_cases ht : 0 < t
        · exact hamp_cd.contDiffAt.congr_of_eventuallyEq
            (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs => by
              have hs' : 0 < s := hs; simp [amp_p, hs'])
        · push Not at ht
          exact contDiffAt_const.congr_of_eventuallyEq
            (Filter.eventually_of_mem (isOpen_Iio.mem_nhds (by linarith : t < c₀ / 2)) fun s hs => by
              have hs' : s < c₀ / 2 := hs
              dsimp [amp_p]; split_ifs with hs0
              · exact hamp_zero_mid s (abs_le.2 ⟨by linarith, hs'.le⟩)
              · rfl)
      have hampm_cd : ContDiff ℝ (∞ : WithTop ℕ∞) amp_m := by
        rw [contDiff_iff_contDiffAt]; intro t
        by_cases ht : t < 0
        · exact hamp_cd.contDiffAt.congr_of_eventuallyEq
            (Filter.eventually_of_mem (isOpen_Iio.mem_nhds ht) fun s hs => by
              have hs' : s < 0 := hs; simp [amp_m, hs'])
        · push Not at ht
          exact contDiffAt_const.congr_of_eventuallyEq
            (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (by linarith : -(c₀ / 2) < t)) fun s hs => by
              have hs' : -(c₀ / 2) < s := hs
              dsimp [amp_m]; split_ifs with hs0
              · exact hamp_zero_mid s (abs_le.2 ⟨hs'.le, by linarith⟩)
              · rfl)
      let Up : Set ℝ := Ioo (c₀ / 4) (2 * C₀)
      let Um : Set ℝ := Ioo (-(2 * C₀)) (-(c₀ / 4))
      have hUp_K : ∀ t ∈ Up, (c₀ / 4) ^ 2 ≤ t ^ 2 + r2 ∧ t ^ 2 + r2 ≤ (3 * C₀) ^ 2 ∧ 0 ≤ r2 := fun t ht => by
        have ht1 : (c₀ / 4) ^ 2 ≤ t ^ 2 :=
          sq_le_sq.2 (by rw [abs_of_pos (by linarith : 0 < c₀ / 4), abs_of_pos (by linarith [ht.1])]; exact ht.1.le)
        have ht2 : t ^ 2 ≤ (2 * C₀) ^ 2 :=
          sq_le_sq.2 (by rw [abs_of_pos (by linarith : 0 < 2 * C₀), abs_of_pos (by linarith [ht.1])]; exact ht.2.le)
        have hC59 : (2 * C₀) ^ 2 + C₀ ^ 2 ≤ (3 * C₀) ^ 2 := by have := sq_nonneg C₀; linarith
        exact ⟨by linarith, by linarith, hr2_nn⟩
      have hUm_K : ∀ t ∈ Um, (c₀ / 4) ^ 2 ≤ t ^ 2 + r2 ∧ t ^ 2 + r2 ≤ (3 * C₀) ^ 2 ∧ 0 ≤ r2 := fun t ht => by
        have ht1 : (c₀ / 4) ^ 2 ≤ t ^ 2 :=
          sq_le_sq.2 (by rw [abs_of_pos (by linarith : 0 < c₀ / 4), abs_of_neg (by linarith [ht.2])]; linarith [ht.2])
        have ht2 : t ^ 2 ≤ (2 * C₀) ^ 2 :=
          sq_le_sq.2 (by rw [abs_of_pos (by linarith : 0 < 2 * C₀)]; exact abs_le.2 ⟨ht.1.le, by linarith [ht.2]⟩)
        have hC59 : (2 * C₀) ^ 2 + C₀ ^ 2 ≤ (3 * C₀) ^ 2 := by have := sq_nonneg C₀; linarith
        exact ⟨by linarith, by linarith, hr2_nn⟩
      obtain ⟨hφUp, hlbUp, hφbdUp, hampbdUp⟩ := hphase_and_amp Up isOpen_Ioo hUp_K
      obtain ⟨hφUm, hlbUm, hφbdUm, hampbdUm⟩ := hphase_and_amp Um isOpen_Ioo hUm_K
      have hsubUp : Icc (c₀ / 2) C₀ ⊆ Up := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hsubUm : Icc (-C₀) (-(c₀ / 2)) ⊆ Um := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hampp_supp : ∀ t, t ∉ Icc (c₀ / 2) C₀ → amp_p t = 0 := fun t ht => by
        dsimp [amp_p]; split_ifs with h0
        · by_cases hle : t ≤ c₀ / 2
          · exact hamp_zero_mid t (abs_le.2 ⟨by linarith, hle⟩)
          · push Not at hle; exact hamp_out t (fun hm => ht ⟨hle.le, hm.2⟩)
        · rfl
      have hampm_supp : ∀ t, t ∉ Icc (-C₀) (-(c₀ / 2)) → amp_m t = 0 := fun t ht => by
        dsimp [amp_m]; split_ifs with h0
        · by_cases hge : -(c₀ / 2) ≤ t
          · exact hamp_zero_mid t (abs_le.2 ⟨hge, by linarith⟩)
          · push Not at hge; exact hamp_out t (fun hm => ht ⟨hm.1, hge.le⟩)
        · rfl
      have hibp_p := hIBP_ns (c₀ / 2) C₀ D A (C_amp * M * M') Up φ amp_p
        (by linarith) hD_pos hA (by positivity) isOpen_Ioo hsubUp hφUp hlbUp hφbdUp
        hampp_cd hampp_supp (fun k hk t ht => by
          have hev : amp_p =ᶠ[nhds t] amp :=
            Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (by linarith [ht.1] : (0 : ℝ) < t)) fun s hs => by
              have hs' : 0 < s := hs; simp [amp_p, hs']
          rw [hev.iteratedDeriv_eq]; exact hampbdUp k hk t (hsubUp ht))
      have hibp_m := hIBP_ns (-C₀) (-(c₀ / 2)) D A (C_amp * M * M') Um φ amp_m
        (by linarith) hD_pos hA (by positivity) isOpen_Ioo hsubUm hφUm hlbUm hφbdUm
        hampm_cd hampm_supp (fun k hk t ht => by
          have hev : amp_m =ᶠ[nhds t] amp :=
            Filter.eventually_of_mem (isOpen_Iio.mem_nhds (by linarith [ht.2] : t < 0)) fun s hs => by
              have hs' : s < 0 := hs; simp [amp_m, hs']
          rw [hev.iteratedDeriv_eq]; exact hampbdUm k hk t (hsubUm ht))
      have hint_p : Integrable (fun t => ePhase (φ t) * amp_p t) volume := by
        have hcont : Continuous (fun t => ePhase (φ t) * amp_p t) :=
          (continuous_ePhase.comp ((continuous_const.mul continuous_id).add
            (continuous_const.mul (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const))))).mul
            hampp_cd.continuous
        exact hcont.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc : IsCompact (Icc (c₀ / 2) C₀))
            fun t ht => by by_contra hnot; exact ht (by simp [hampp_supp t hnot]))
      have hint_m : Integrable (fun t => ePhase (φ t) * amp_m t) volume := by
        have hcont : Continuous (fun t => ePhase (φ t) * amp_m t) :=
          (continuous_ePhase.comp ((continuous_const.mul continuous_id).add
            (continuous_const.mul (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const))))).mul
            hampm_cd.continuous
        exact hcont.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc : IsCompact (Icc (-C₀) (-(c₀ / 2))))
            fun t ht => by by_contra hnot; exact ht (by simp [hampm_supp t hnot]))
      have hsum_int : (∫ t : ℝ, ePhase (φ t) * amp t) =
          (∫ t : ℝ, ePhase (φ t) * amp_p t) + ∫ t : ℝ, ePhase (φ t) * amp_m t := by
        rw [← integral_add hint_p hint_m]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only; rw [hsplit t, mul_add]
      rw [hsum_int]
      have hlen1 : C₀ - c₀ / 2 ≤ 2 * C₀ := by linarith
      have hlen2 : -(c₀ / 2) - -C₀ ≤ 2 * C₀ := by linarith
      calc ‖(∫ t : ℝ, ePhase (φ t) * amp_p t) + ∫ t : ℝ, ePhase (φ t) * amp_m t‖
          ≤ ‖∫ t : ℝ, ePhase (φ t) * amp_p t‖ + ‖∫ t : ℝ, ePhase (φ t) * amp_m t‖ := norm_add_le _ _
        _ ≤ C_ns * (C₀ - c₀ / 2) * (C_amp * M * M') * (A / D) ^ l +
            C_ns * (-(c₀ / 2) - -C₀) * (C_amp * M * M') * (A / D) ^ l := add_le_add hibp_p hibp_m
        _ ≤ C_ns * (2 * C₀) * (C_amp * M * M') * (A / D) ^ l +
            C_ns * (2 * C₀) * (C_amp * M * M') * (A / D) ^ l :=
            add_le_add
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlen1 hCns_pos.le) (by positivity)) (by positivity))
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlen2 hCns_pos.le) (by positivity)) (by positivity))
        _ = (2 * C_ns * (2 * C₀) * C_amp) * M * M' * (A / D) ^ l := by ring
  calc P.2 * P'.2 * ‖∫ t : ℝ, ePhase (φ t) * amp t‖
      ≤ P.2 * P'.2 * ((2 * C_ns * (2 * C₀) * C_amp) * M * M' * (A / D) ^ l) :=
        mul_le_mul_of_nonneg_left hmain_int (mul_nonneg hP2.le hP'2.le)
    _ = P.2 * P'.2 * (2 * C_ns * (2 * C₀) * C_amp) * M * M' * (A / D) ^ l := by ring

/-- Non-stationary inner product bound when `D = ‖P'.1 - P.1‖` dominates `2 |P'.2 - P.2|`:
pass to Cartesian coordinates via `ipPolar_eq_cartesian`, align `e₀ = (P'.1 - P.1) / D`,
and apply `nonstat_line_bound_D_large` in `ξ₀` for each fixed `(ξ₁, ξ₂)`. -/
lemma nonstat_ip_bound_D_large (l : ℕ) (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀) :
    ∃ C_ip : ℝ, 0 < C_ip ∧
      ∀ (P P' : Param 3) (A M M' : ℝ) (h h' : ℝ → Space 3 → ℂ),
        0 < P.2 → 0 < P'.2 → 1 ≤ A → 0 ≤ M → 0 ≤ M' →
        0 < ‖P'.1 - P.1‖ → 2 * |P'.2 - P.2| ≤ ‖P'.1 - P.1‖ →
        (∀ ρ, ρ ∉ Icc c₀ C₀ → ∀ u, h ρ u = 0) →
        (∀ ρ, ρ ∉ Icc c₀ C₀ → ∀ u, h' ρ u = 0) →
        HasAmpBoundJ l A M h → HasAmpBoundJ l A M' h' →
        ‖ipPolar (polarDensity P h) (polarDensity P' h')‖ ≤
          C_ip * P.2 * P'.2 * M * M' * (A / ‖P'.1 - P.1‖) ^ l := by
  -- Step 1: Compact shell `K_shell ⊆ W_pos` in `(t, r2) ∈ ℝ × ℝ` and uniform derivative bounds
  let W_pos : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ^ 2 + p.2}
  have hW_open : IsOpen W_pos :=
    isOpen_lt continuous_const ((continuous_fst.pow 2).add continuous_snd)
  let K_shell : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | (c₀ / 4) ^ 2 ≤ p.1 ^ 2 + p.2 ∧ p.1 ^ 2 + p.2 ≤ (3 * C₀) ^ 2 ∧ 0 ≤ p.2}
  have hK_sub : K_shell ⊆ W_pos := fun p hp => by
    have hpos : 0 < (c₀ / 4) ^ 2 := sq_pos_of_pos (by linarith)
    exact lt_of_lt_of_le hpos hp.1
  have hK_compact : IsCompact K_shell := by
    have hbox : IsCompact (Icc (-(3 * C₀)) (3 * C₀) ×ˢ Icc (0 : ℝ) ((3 * C₀) ^ 2)) :=
      isCompact_Icc.prod isCompact_Icc
    have hclosed : IsClosed K_shell :=
      (isClosed_le continuous_const ((continuous_fst.pow 2).add continuous_snd)).inter
        ((isClosed_le ((continuous_fst.pow 2).add continuous_snd) continuous_const).inter
          (isClosed_le continuous_const continuous_snd))
    refine hbox.of_isClosed_subset hclosed fun p hp => ?_
    refine ⟨⟨?_, ?_⟩, hp.2.2, by linarith [sq_nonneg p.1, hp.2.1]⟩
    · have hsq : p.1 ^ 2 ≤ (3 * C₀) ^ 2 := by linarith [hp.2.1, hp.2.2]
      have habs : |p.1| ≤ 3 * C₀ := by
        rw [← abs_of_nonneg (by linarith : (0 : ℝ) ≤ 3 * C₀)]
        exact sq_le_sq.1 hsq
      exact (abs_le.1 habs).1
    · have hsq : p.1 ^ 2 ≤ (3 * C₀) ^ 2 := by linarith [hp.2.1, hp.2.2]
      have habs : |p.1| ≤ 3 * C₀ := by
        rw [← abs_of_nonneg (by linarith : (0 : ℝ) ≤ 3 * C₀)]
        exact sq_le_sq.1 hsq
      exact (abs_le.1 habs).2
  let g_s : ℝ × ℝ → ℝ := fun p => Real.sqrt (p.1 ^ 2 + p.2)
  let g_inv2 : ℝ × ℝ → ℝ := fun p => (p.1 ^ 2 + p.2)⁻¹
  let g_ts : ℝ × ℝ → ℝ := fun p => p.1 / Real.sqrt (p.1 ^ 2 + p.2)
  let g_invs : ℝ × ℝ → ℝ := fun p => (Real.sqrt (p.1 ^ 2 + p.2))⁻¹
  have hsum_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × ℝ => p.1 ^ 2 + p.2) W_pos :=
    ((contDiff_fst.pow 2).add contDiff_snd).contDiffOn
  have hsum_ne : ∀ p ∈ W_pos, p.1 ^ 2 + p.2 ≠ 0 := fun p hp => ne_of_gt hp
  have hgs_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) g_s W_pos :=
    hsum_cd.sqrt hsum_ne
  have hgs_ne : ∀ p ∈ W_pos, g_s p ≠ 0 := fun p hp => (Real.sqrt_pos.2 hp).ne'
  have hginv2_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) g_inv2 W_pos := hsum_cd.inv hsum_ne
  have hgts_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) g_ts W_pos := contDiff_fst.contDiffOn.div hgs_cd hgs_ne
  have hginvs_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) g_invs W_pos := hgs_cd.inv hgs_ne
  choose C_s hCs_pos hCs using fun k =>
    exists_uniform_iteratedDeriv_fst_bound k hW_open hK_compact hK_sub hgs_cd
  choose C_inv2 hCinv2_pos hCinv2 using fun k =>
    exists_uniform_iteratedDeriv_fst_bound k hW_open hK_compact hK_sub hginv2_cd
  choose C_ts hCts_pos hCts using fun k =>
    exists_uniform_iteratedDeriv_fst_bound k hW_open hK_compact hK_sub hgts_cd
  choose C_invs hCinvs_pos hCinvs using fun k =>
    exists_uniform_iteratedDeriv_fst_bound k hW_open hK_compact hK_sub hginvs_cd
  let C_φ : ℕ → ℝ := fun k => 3 * C₀ + 1 + C_s k
  have hCφ_pos : ∀ k, 0 < C_φ k := fun k => by dsimp [C_φ]; linarith [hCs_pos k]
  obtain ⟨C_ns, hCns_pos, hIBP_ns⟩ := ibp_1d_nonstationary C_φ hCφ_pos l
  -- Uniform geometric constant `B_geom ≥ 1` covering orders `0..l`
  let B_geom : ℝ := 1 + ∑ k ∈ Finset.range (l + 1), (C_s k + C_inv2 k + C_ts k + C_invs k)
  have hBgeom_ge1 : 1 ≤ B_geom := by
    dsimp [B_geom]
    have hnn : 0 ≤ ∑ k ∈ Finset.range (l + 1), (C_s k + C_inv2 k + C_ts k + C_invs k) :=
      Finset.sum_nonneg fun k _ => by linarith [hCs_pos k, hCinv2_pos k, hCts_pos k, hCinvs_pos k]
    linarith
  have hBgeom_ge : ∀ k ≤ l, C_s k ≤ B_geom ∧ C_inv2 k ≤ B_geom ∧ C_ts k ≤ B_geom ∧ C_invs k ≤ B_geom := by
    intro k hk
    have hmem : k ∈ Finset.range (l + 1) := Finset.mem_range.2 (by omega)
    have hterm := Finset.single_le_sum (f := fun j => C_s j + C_inv2 j + C_ts j + C_invs j)
      (fun j _ => by linarith [hCs_pos j, hCinv2_pos j, hCts_pos j, hCinvs_pos j]) hmem
    dsimp [B_geom]
    refine ⟨by linarith [hCinv2_pos k, hCts_pos k, hCinvs_pos k],
      by linarith [hCs_pos k, hCts_pos k, hCinvs_pos k],
      by linarith [hCs_pos k, hCinv2_pos k, hCinvs_pos k],
      by linarith [hCs_pos k, hCinv2_pos k, hCts_pos k]⟩
  have hC0_pos : 0 < C₀ := hc₀.trans hc₀C₀
  let B₁ : ℝ := B_geom * (1 + C₀) + 1
  have hB1_ge1 : 1 ≤ B₁ := by
    dsimp [B₁]
    have hnn : 0 ≤ B_geom * (1 + C₀) := by positivity
    linarith
  -- Amplitude derivative constant `C_amp` for `f = g_inv2 * h * conj h'` up to order `l`
  let C_h : ℝ := (l.factorial : ℝ) * (2 : ℝ) ^ l * B₁ ^ l
  have hCh_pos : 0 < C_h := by dsimp [C_h]; positivity
  let C_amp : ℝ := (4 : ℝ) ^ l * B_geom * C_h ^ 2
  have hCamp_pos : 0 < C_amp := by dsimp [C_amp]; positivity
  -- Final constant `C_ip`
  let C_ip : ℝ := (4 * C₀ ^ 2) * (2 * C_ns * (2 * C₀) * C_amp)
  have hCip_pos : 0 < C_ip := by dsimp [C_ip]; positivity
  refine ⟨C_ip, hCip_pos, fun P P' A M M' h h' hP2 hP'2 hA hM hM' hD_pos hΔ_dom hh_supp hh'_supp hh hh' => ?_⟩
  let D : ℝ := ‖P'.1 - P.1‖
  let Δr : ℝ := P'.2 - P.2
  have hA_pos : 0 < A := by linarith
  -- Step 2: Convert `ipPolar` to Cartesian integral via `ipPolar_eq_cartesian`
  rw [ipPolar_eq_cartesian hc₀ hc₀C₀ P P' h h' hh.2 hh'.2 hh_supp hh'_supp]
  -- Step 3: Orthonormal frame `(e₁, e₂, e₀)` with `e₀ = D⁻¹ • (P'.1 - P.1)`
  let e₀ : Space 3 := D⁻¹ • (P'.1 - P.1)
  have he₀ : ‖e₀‖ = 1 := by
    dsimp [e₀, D]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hD_pos), inv_mul_cancel₀ hD_pos.ne']
  obtain ⟨e₁, e₂, he₁, he₂, h12, h10, h20, _⟩ := exists_orthonormal_frame_3d e₀ he₀
  have h01 : inner ℝ e₀ e₁ = 0 := by rw [real_inner_comm]; exact h10
  have h02 : inner ℝ e₀ e₂ = 0 := by rw [real_inner_comm]; exact h20
  have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact h12
  let L_rot : Space 3 →ₗ[ℝ] Space 3 :=
    { toFun := fun y => y 0 • e₀ + y 1 • e₁ + y 2 • e₂
      map_add' := fun x y => by simp [add_smul]; abel
      map_smul' := fun c x => by simp [mul_smul, smul_add] }
  have hL_norm : ∀ y : Space 3, ‖L_rot y‖ = ‖y‖ := by
    intro y
    have hsq : ‖L_rot y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
      dsimp [L_rot]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, h12, h10, h20, h01, h02, h21,
        norm_smul, Real.norm_eq_abs, he₀, he₁, he₂, mul_one,
        Fin.sum_univ_three, sq_abs]
      ring
    rw [← Real.sqrt_sq (norm_nonneg (L_rot y)), hsq, Real.sqrt_sq (norm_nonneg y)]
  let U_li : Space 3 →ₗᵢ[ℝ] Space 3 := ⟨L_rot, hL_norm⟩
  let U_rot : Space 3 ≃ₗᵢ[ℝ] Space 3 := U_li.toLinearIsometryEquiv (by simp)
  have hU_apply : ∀ y : Space 3, U_rot y = y 0 • e₀ + y 1 • e₁ + y 2 • e₂ := fun _ => rfl
  let F_cart : Space 3 → ℂ := fun ξ =>
    polarToFreq (polarDensity P h) ξ * starRingEnd ℂ (polarToFreq (polarDensity P' h') ξ)
  -- Rotate the 3D integral and factor `(Fin 3 → ℝ) ≃ ℝ × (ℝ × ℝ)` by Fubini
  have hrot_eq : (∫ ξ : Space 3, F_cart ξ) = ∫ y : Space 3, F_cart (U_rot y) :=
    (U_rot.measurePreserving.integral_comp U_rot.toHomeomorph.measurableEmbedding F_cart).symm
  let toL := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
  have hmp_toL : MeasurePreserving toL volume volume := PiLp.volume_preserving_toLp (Fin 3)
  let e3 : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
          ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ))))
  have hmp_e3 : MeasurePreserving e3 volume (volume.prod (volume.prod volume)) := by
    dsimp [e3]
    refine ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans ?_)
    refine MeasurePreserving.prod (MeasurePreserving.id _) ?_
    refine ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans ?_)
    exact MeasurePreserving.prod (MeasurePreserving.id _) (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)
  have he3_apply : ∀ p : Fin 3 → ℝ, e3 p = (p 0, (p 1, p 2)) := fun _ => rfl
  let Φ_coord : ℝ × (ℝ × ℝ) → Space 3 := fun q => q.1 • e₀ + q.2.1 • e₁ + q.2.2 • e₂
  have hΦ_eq : ∀ p : Fin 3 → ℝ, U_rot (toL p) = Φ_coord (e3 p) := fun p => by
    rw [hU_apply, he3_apply]; rfl
  have hemb_to : MeasurableEmbedding toL :=
    (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.measurableEmbedding
  have hF_coord_eq : (∫ ξ : Space 3, F_cart ξ) =
      ∫ q : ℝ × (ℝ × ℝ), F_cart (Φ_coord q) ∂(volume.prod (volume.prod volume)) := by
    rw [hrot_eq, ← hmp_toL.integral_comp hemb_to (fun y => F_cart (U_rot y))]
    have h1 : (fun p : Fin 3 → ℝ => F_cart (U_rot (toL p))) = fun p => F_cart (Φ_coord (e3 p)) :=
      funext fun p => by rw [hΦ_eq]
    rw [h1]
    exact hmp_e3.integral_comp e3.measurableEmbedding (fun q => F_cart (Φ_coord q))
  -- Show `F_cart ∘ Φ_coord` is continuous and compactly supported on `ℝ × (ℝ × ℝ)`
  have hΦ_norm_sq : ∀ q : ℝ × (ℝ × ℝ), ‖Φ_coord q‖ ^ 2 = q.1 ^ 2 + (q.2.1 ^ 2 + q.2.2 ^ 2) := by
    intro q
    rw [← real_inner_self_eq_norm_sq]
    dsimp [Φ_coord]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, h12, h10, h20, h01, h02, h21,
      norm_smul, Real.norm_eq_abs, he₀, he₁, he₂, mul_one, sq_abs]
    ring
  have hΦ_norm : ∀ q : ℝ × (ℝ × ℝ), ‖Φ_coord q‖ = Real.sqrt (q.1 ^ 2 + (q.2.1 ^ 2 + q.2.2 ^ 2)) := by
    intro q
    rw [← hΦ_norm_sq q, Real.sqrt_sq (norm_nonneg _)]
  have hF_cart_cont : Continuous F_cart := by
    have hptf_cont : ∀ (Q : Param 3) (k : ℝ → Space 3 → ℂ),
        ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => k p.1 p.2) →
        (∀ ρ, ρ ∉ Icc c₀ C₀ → ∀ u, k ρ u = 0) →
        Continuous (polarToFreq (polarDensity Q k)) := by
      intro Q k hk_cd hk_supp
      rw [continuous_iff_continuousAt]
      intro ξ
      by_cases hξ : ‖ξ‖ = 0
      · have hξ0 : ξ = 0 := norm_eq_zero.1 hξ
        subst hξ0
        have hzero : polarToFreq (polarDensity Q k) =ᶠ[nhds (0 : Space 3)] (fun _ => (0 : ℂ)) := by
          refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : Space 3) hc₀) fun η hη => ?_
          have hlt : ‖η‖ < c₀ := by simpa [Metric.mem_ball, dist_zero_right] using hη
          by_cases h0 : ‖η‖ = 0
          · simp [polarToFreq, h0]
          · have hnot : ‖η‖ ∉ Icc c₀ C₀ := fun hm => not_lt.2 hm.1 hlt
            simp [polarToFreq, h0, polarDensity, hk_supp ‖η‖ hnot]
        exact continuousAt_const.congr hzero.symm
      · have hopen : IsOpen ({η : Space 3 | ‖η‖ ≠ 0}) := isOpen_ne.preimage continuous_norm
        have hEv : polarToFreq (polarDensity Q k) =ᶠ[nhds ξ]
            fun η : Space 3 => ((‖η‖ : ℂ)⁻¹) *
              (((Q.2 : ℝ) : ℂ) * ePhase (-(‖η‖ * (Q.2 + inner ℝ Q.1 (‖η‖⁻¹ • η)))) *
                k ‖η‖ (‖η‖⁻¹ • η)) := by
          refine Filter.eventually_of_mem (hopen.mem_nhds hξ) fun η hη => ?_
          have hη' : ‖η‖ ≠ 0 := hη
          simp only [polarToFreq, hη', ↓reduceDIte, polarDensity, piProj]
        refine ContinuousAt.congr ?_ hEv.symm
        have hunit : ContinuousAt (fun η : Space 3 => ‖η‖⁻¹ • η) ξ :=
          (continuous_norm.continuousAt.inv₀ hξ).smul continuousAt_id
        have h1 : ContinuousAt (fun η : Space 3 => ((‖η‖ : ℂ)⁻¹)) ξ :=
          (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt).inv₀
            (Complex.ofReal_ne_zero.2 hξ)
        have h2 : ContinuousAt (fun η : Space 3 => ePhase (-(‖η‖ * (Q.2 + inner ℝ Q.1 (‖η‖⁻¹ • η))))) ξ :=
          continuous_ePhase.continuousAt.comp
            ((continuous_norm.continuousAt.mul
              (continuousAt_const.add (continuousAt_const.inner hunit))).neg)
        have h3 : ContinuousAt (fun η : Space 3 => k ‖η‖ (‖η‖⁻¹ • η)) ξ :=
          hk_cd.continuous.continuousAt.comp (continuous_norm.continuousAt.prodMk hunit)
        exact h1.mul ((continuousAt_const.mul h2).mul h3)
    exact (hptf_cont P h hh.2 hh_supp).mul (Complex.continuous_conj.comp (hptf_cont P' h' hh'.2 hh'_supp))
  have hΦ_cont : Continuous Φ_coord :=
    ((continuous_fst.smul continuous_const).add
      ((continuous_fst.comp continuous_snd).smul continuous_const)).add
      ((continuous_snd.comp continuous_snd).smul continuous_const)
  have hF_coord_supp : HasCompactSupport (fun q : ℝ × (ℝ × ℝ) => F_cart (Φ_coord q)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
        IsCompact (Icc (-C₀) C₀ ×ˢ (Icc (-C₀) C₀ ×ˢ Icc (-C₀) C₀))) fun q hq => ?_
    have hnorm_le : ‖Φ_coord q‖ ≤ C₀ := by
      by_contra hgt
      push Not at hgt
      have hnot : ‖Φ_coord q‖ ∉ Icc c₀ C₀ := fun hm => not_lt.2 hm.2 hgt
      exact hq (by simp [F_cart, polarToFreq, polarDensity, hh_supp ‖Φ_coord q‖ hnot])
    have hsq_le : q.1 ^ 2 + (q.2.1 ^ 2 + q.2.2 ^ 2) ≤ C₀ ^ 2 := by
      rw [← hΦ_norm_sq q]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have hle_abs : ∀ x : ℝ, x ^ 2 ≤ C₀ ^ 2 → x ∈ Icc (-C₀) C₀ := fun x hx => by
      have habs : |x| ≤ C₀ := by
        rw [← abs_of_nonneg (by linarith : (0 : ℝ) ≤ C₀)]; exact sq_le_sq.1 hx
      exact abs_le.1 habs
    exact ⟨hle_abs q.1 (by linarith [sq_nonneg q.2.1, sq_nonneg q.2.2]),
      hle_abs q.2.1 (by linarith [sq_nonneg q.1, sq_nonneg q.2.2]),
      hle_abs q.2.2 (by linarith [sq_nonneg q.1, sq_nonneg q.2.1])⟩
  have hF_coord_int : Integrable (fun q : ℝ × (ℝ × ℝ) => F_cart (Φ_coord q))
      (volume.prod (volume.prod volume)) :=
    (hF_cart_cont.comp hΦ_cont).integrable_of_hasCompactSupport hF_coord_supp
  rw [hF_coord_eq, integral_prod_symm _ hF_coord_int]
  -- Step 4: Bound the inner 1D integral in `t = q.1` for each fixed `y = (y₁, y₂) : ℝ × ℝ`
  have hline_bd : ∀ y : ℝ × ℝ,
      ‖∫ t : ℝ, F_cart (Φ_coord (t, y))‖ ≤
        if y ∈ Icc (-C₀) C₀ ×ˢ Icc (-C₀) C₀ then
          P.2 * P'.2 * (2 * C_ns * (2 * C₀) * C_amp) * M * M' * (A / D) ^ l
        else 0 := by
    intro y
    let r2 : ℝ := y.1 ^ 2 + y.2 ^ 2
    have hr2_nn : 0 ≤ r2 := by dsimp [r2]; positivity
    let z : Space 3 := y.1 • e₁ + y.2 • e₂
    have hz_norm : ‖z‖ = Real.sqrt r2 := by
      have hsq : ‖z‖ ^ 2 = r2 := by
        rw [← real_inner_self_eq_norm_sq]
        dsimp [z, r2]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, h12, h21, norm_smul, Real.norm_eq_abs, he₁, he₂, mul_one, sq_abs]
        ring
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    -- If `r2 > C₀^2` (in particular if `y ∉ [-C₀, C₀]^2`), the integrand is identically 0
    by_cases hr2_gt : C₀ ^ 2 < r2
    · have hzero : ∀ t : ℝ, F_cart (Φ_coord (t, y)) = 0 := by
        intro t
        have hgt : C₀ < ‖Φ_coord (t, y)‖ := by
          rw [hΦ_norm (t, y)]
          have h1 : C₀ ^ 2 < t ^ 2 + r2 := by linarith [sq_nonneg t]
          have h2 : Real.sqrt (C₀ ^ 2) < Real.sqrt (t ^ 2 + r2) := Real.sqrt_lt_sqrt (sq_nonneg _) h1
          rwa [Real.sqrt_sq (by linarith : (0 : ℝ) ≤ C₀)] at h2
        have hnot : ‖Φ_coord (t, y)‖ ∉ Icc c₀ C₀ := fun hm => not_lt.2 hm.2 hgt
        simp [F_cart, polarToFreq, polarDensity, hh_supp ‖Φ_coord (t, y)‖ hnot]
      simp_rw [hzero]
      rw [integral_zero, norm_zero]
      split_ifs
      · positivity
      · exact le_rfl
    push Not at hr2_gt
    have hy_in : y ∈ Icc (-C₀) C₀ ×ˢ Icc (-C₀) C₀ := by
      have hle_abs : ∀ x : ℝ, x ^ 2 ≤ C₀ ^ 2 → x ∈ Icc (-C₀) C₀ := fun x hx => by
        have habs : |x| ≤ C₀ := by
          rw [← abs_of_nonneg (by linarith : (0 : ℝ) ≤ C₀)]; exact sq_le_sq.1 hx
        exact abs_le.1 habs
      exact ⟨hle_abs y.1 (by dsimp [r2] at hr2_gt; linarith [sq_nonneg y.2]),
        hle_abs y.2 (by dsimp [r2] at hr2_gt; linarith [sq_nonneg y.1])⟩
    rw [if_pos hy_in]
    have hz_le : ‖z‖ ≤ C₀ := by
      rw [hz_norm]
      exact (Real.sqrt_le_sqrt hr2_gt).trans (by rw [Real.sqrt_sq (by linarith : (0 : ℝ) ≤ C₀)])
    have hPdiff : P'.1 - P.1 = D • e₀ := by
      dsimp [e₀, D]; rw [smul_smul, mul_inv_cancel₀ hD_pos.ne', one_smul]
    have he0z : inner ℝ e₀ z = 0 := by
      dsimp [z]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h01, h02]; ring
    have hline_eq : (fun t : ℝ => F_cart (Φ_coord (t, y))) =
        fun t => polarToFreq (polarDensity P h) (t • e₀ + z) *
          starRingEnd ℂ (polarToFreq (polarDensity P' h') (t • e₀ + z)) := by
      ext t; dsimp [F_cart, Φ_coord, z]; rw [add_assoc]
    rw [hline_eq]
    exact nonstat_line_bound_D_large l c₀ C₀ hc₀ hc₀C₀ C_s C_inv2 C_ts C_invs hCs_pos
      hCs hCinv2 hCts hCinvs B_geom hBgeom_ge1 hBgeom_ge C_ns hCns_pos hIBP_ns
      P P' A M M' h h' hP2 hP'2 hA hM hM' hD_pos hΔ_dom hh_supp hh hh'
      e₀ z he₀ hPdiff he0z hz_le
  -- Step 5: Integrate over `y ∈ [-C₀, C₀]^2`
  let B_line : ℝ := P.2 * P'.2 * (2 * C_ns * (2 * C₀) * C_amp) * M * M' * (A / D) ^ l
  have hBline_nn : 0 ≤ B_line := by dsimp [B_line]; positivity
  let S_box : Set (ℝ × ℝ) := Icc (-C₀) C₀ ×ˢ Icc (-C₀) C₀
  have hS_meas : MeasurableSet S_box := measurableSet_Icc.prod measurableSet_Icc
  have hS_vol : (volume.prod volume : Measure (ℝ × ℝ)).real S_box = 4 * C₀ ^ 2 := by
    rw [Measure.real, Measure.prod_prod, Real.volume_Icc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have houter_eq : (∫ y : ℝ × ℝ, (∫ t : ℝ, F_cart (Φ_coord (t, y))) ∂(volume.prod volume)) =
      ∫ y in S_box, (∫ t : ℝ, F_cart (Φ_coord (t, y))) ∂(volume.prod volume) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    have h0 := hline_bd y
    rw [if_neg hy] at h0
    exact norm_le_zero_iff.1 h0
  rw [houter_eq]
  have hnorm_box : ‖∫ y in S_box, (∫ t : ℝ, F_cart (Φ_coord (t, y))) ∂(volume.prod volume)‖ ≤
      B_line * (volume.prod volume : Measure (ℝ × ℝ)).real S_box := by
    refine norm_setIntegral_le_of_norm_le_const (hs := by
        rw [Measure.prod_prod, Real.volume_Icc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) ?_
    intro y hy
    have h1 := hline_bd y
    rwa [if_pos hy] at h1
  rw [hS_vol] at hnorm_box
  calc _ ≤ B_line * (4 * C₀ ^ 2) := hnorm_box
    _ = C_ip * P.2 * P'.2 * M * M' * (A / D) ^ l := by dsimp [C_ip, B_line]; ring

/-! ### B3e: Cross-Group Shell Inner Product Bounds (`cross_group_ip_bound_shell_*`) -/

/-- Smooth 1D unit step `ψ₀ ∈ C^∞(ℝ)` with `0 ≤ ψ₀ ≤ 1`, `ψ₀ = 0` on `(-∞, 1/2]`,
`ψ₀ = 1` on `[1, ∞)`, and uniformly bounded derivatives of every order. -/
private lemma exists_smooth_unit_step :
    ∃ ψ₀ : ℝ → ℝ,
      ContDiff ℝ (∞ : WithTop ℕ∞) ψ₀ ∧
      (∀ x : ℝ, 0 ≤ ψ₀ x ∧ ψ₀ x ≤ 1) ∧
      (∀ x : ℝ, x ≤ 1 / 2 → ψ₀ x = 0) ∧
      (∀ x : ℝ, 1 ≤ x → ψ₀ x = 1) ∧
      (∀ k : ℕ, ∃ C_k : ℝ, 0 < C_k ∧ ∀ x : ℝ, ‖iteratedDeriv k ψ₀ x‖ ≤ C_k) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ψ₀ : ℝ → ℝ := fun x => if x ≤ 0 then 0 else 1 - b x
  have hzero_le : ∀ x : ℝ, x ≤ 1 / 2 → ψ₀ x = 0 := by
    intro x hx
    dsimp [ψ₀]
    split_ifs with h0
    · rfl
    · have hmem : x ∈ Metric.closedBall (0 : ℝ) (1 / 2) := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos (lt_of_not_ge h0)]
        exact hx
      rw [b.one_of_mem_closedBall hmem, sub_self]
  have hone_ge : ∀ x : ℝ, 1 ≤ x → ψ₀ x = 1 := by
    intro x hx
    dsimp [ψ₀]
    rw [if_neg (by linarith)]
    have hle : 1 ≤ dist x (0 : ℝ) := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (by linarith)]; exact hx
    rw [b.zero_of_le_dist hle, sub_zero]
  have hIcc : ∀ x : ℝ, 0 ≤ ψ₀ x ∧ ψ₀ x ≤ 1 := by
    intro x
    dsimp [ψ₀]
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨by linarith [b.le_one (x := x)], by linarith [b.nonneg (x := x)]⟩
  have hcd : ContDiff ℝ (∞ : WithTop ℕ∞) ψ₀ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases lt_or_ge x (1 / 2 : ℝ) with hlt | hge
    · have hEv : ψ₀ =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isOpen_Iio : IsOpen (Iio (1 / 2 : ℝ))).mem_nhds hlt] with y hy
        exact hzero_le y (le_of_lt hy)
      exact contDiffAt_const.congr_of_eventuallyEq hEv
    · have hpos : (0 : ℝ) < x := by linarith
      have hEv : ψ₀ =ᶠ[nhds x] (fun y => 1 - b y) := by
        filter_upwards [(isOpen_Ioi : IsOpen (Ioi (0 : ℝ))).mem_nhds hpos] with y hy
        dsimp [ψ₀]; rw [if_neg (not_le.2 hy)]
      exact (contDiff_const.sub b.contDiff).contDiffAt.congr_of_eventuallyEq hEv
  refine ⟨ψ₀, hcd, hIcc, hzero_le, hone_ge, fun k => ?_⟩
  rcases k with _ | k'
  · refine ⟨1, zero_lt_one, fun x => ?_⟩
    rw [iteratedDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (hIcc x).1]
    exact (hIcc x).2
  · have hcont : Continuous (fun x : ℝ => ‖iteratedDeriv (k' + 1) ψ₀ x‖) :=
      (hcd.continuous_iteratedDeriv (k' + 1) (by simp)).norm
    obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn (⟨1 / 2, by norm_num, by norm_num⟩ : (Icc (1 / 2 : ℝ) 1).Nonempty)
      hcont.continuousOn
    refine ⟨‖iteratedDeriv (k' + 1) ψ₀ x₀‖ + 1, by positivity, fun x => ?_⟩
    by_cases hx : x ∈ Icc (1 / 2 : ℝ) 1
    · have hle : ‖iteratedDeriv (k' + 1) ψ₀ x‖ ≤ ‖iteratedDeriv (k' + 1) ψ₀ x₀‖ := hx₀ hx
      linarith
    · have hzero : iteratedDeriv (k' + 1) ψ₀ x = 0 := by
        rcases lt_or_ge x (1 / 2 : ℝ) with hlt | hge
        · have hEv : ψ₀ =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
            filter_upwards [(isOpen_Iio : IsOpen (Iio (1 / 2 : ℝ))).mem_nhds hlt] with y hy
            exact hzero_le y (le_of_lt hy)
          rw [hEv.iteratedDeriv_eq (k' + 1)]; simp [iteratedDeriv_const]
        · have hgt : 1 < x := by
            by_contra hle; push Not at hle; exact hx ⟨hge, hle⟩
          have hEv : ψ₀ =ᶠ[nhds x] (fun _ => (1 : ℝ)) := by
            filter_upwards [(isOpen_Ioi : IsOpen (Ioi (1 : ℝ))).mem_nhds hgt] with y hy
            exact hone_ge y (le_of_lt hy)
          rw [hEv.iteratedDeriv_eq (k' + 1)]; simp [iteratedDeriv_const]
      rw [hzero, norm_zero]; positivity

/-- Exact formula for `iteratedDeriv n` of `t ↦ (1 + t)^r` on `(-1, ∞)`. -/
private lemma iteratedDeriv_one_add_rpow (n : ℕ) :
    ∀ (r x : ℝ), -1 < x →
      iteratedDeriv n (fun t : ℝ => (1 + t) ^ r) x =
        (∏ j ∈ Finset.range n, (r - (j : ℝ))) * (1 + x) ^ (r - (n : ℝ)) := by
  induction n with
  | zero => intro r x _; simp
  | succ m ih =>
    intro r x hx
    rw [iteratedDeriv_succ]
    have hopen : IsOpen (Ioi (-1 : ℝ)) := isOpen_Ioi
    have hEv : iteratedDeriv m (fun t : ℝ => (1 + t) ^ r) =ᶠ[nhds x]
        fun t : ℝ => (∏ j ∈ Finset.range m, (r - (j : ℝ))) * (1 + t) ^ (r - (m : ℝ)) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact ih r y hy
    rw [hEv.deriv_eq]
    have hpos : 0 < 1 + x := by linarith
    have hd1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)
    have hd2 : HasDerivAt (fun t : ℝ => (1 + t) ^ (r - (m : ℝ)))
        ((r - (m : ℝ)) * (1 + x) ^ ((r - (m : ℝ)) - 1)) x := by
      simpa using hd1.rpow_const (Or.inl hpos.ne')
    have hd3 := hd2.const_mul (∏ j ∈ Finset.range m, (r - (j : ℝ)))
    rw [hd3.deriv, Finset.prod_range_succ]
    push_cast
    rw [show r - ((m : ℝ) + 1) = (r - (m : ℝ)) - 1 by ring]
    ring

/-- Exact formula for `iteratedDeriv n` of `t ↦ (1 - t)^r` on `(-∞, 1)`. -/
private lemma iteratedDeriv_one_sub_rpow (n : ℕ) :
    ∀ (r x : ℝ), x < 1 →
      iteratedDeriv n (fun t : ℝ => (1 - t) ^ r) x =
        (-1 : ℝ) ^ n * (∏ j ∈ Finset.range n, (r - (j : ℝ))) * (1 - x) ^ (r - (n : ℝ)) := by
  induction n with
  | zero => intro r x _; simp
  | succ m ih =>
    intro r x hx
    rw [iteratedDeriv_succ]
    have hopen : IsOpen (Iio (1 : ℝ)) := isOpen_Iio
    have hEv : iteratedDeriv m (fun t : ℝ => (1 - t) ^ r) =ᶠ[nhds x]
        fun t : ℝ => (-1 : ℝ) ^ m * (∏ j ∈ Finset.range m, (r - (j : ℝ))) * (1 - t) ^ (r - (m : ℝ)) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact ih r y hy
    rw [hEv.deriv_eq]
    have hpos : 0 < 1 - x := by linarith
    have hd1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    have hd2 : HasDerivAt (fun t : ℝ => (1 - t) ^ (r - (m : ℝ)))
        ((r - (m : ℝ)) * (1 - x) ^ ((r - (m : ℝ)) - 1) * (-1)) x := by
      simpa using hd1.rpow_const (Or.inl hpos.ne')
    have hd3 := hd2.const_mul ((-1 : ℝ) ^ m * ∏ j ∈ Finset.range m, (r - (j : ℝ)))
    rw [hd3.deriv, Finset.prod_range_succ, pow_succ]
    push_cast
    rw [show r - ((m : ℝ) + 1) = (r - (m : ℝ)) - 1 by ring]
    ring

/-- Derivative bound for `t ↦ √(1 - t²)` on `(-1, 1)`:
`‖iteratedDeriv k (fun t => √(1 - t²)) u‖ ≤ C_k * (1 - u²)^(1/2 - k)`. -/
private lemma iteratedDeriv_sqrt_one_sub_sq_le (k : ℕ) :
    ∃ C_k : ℝ, 0 < C_k ∧
      ∀ u ∈ Ioo (-1 : ℝ) 1,
        ‖iteratedDeriv k (fun t : ℝ => Real.sqrt (1 - t ^ 2)) u‖ ≤
          C_k * (1 - u ^ 2) ^ ((1 / 2 : ℝ) - (k : ℝ)) := by
  let coeff : ℕ → ℝ := fun n => |∏ j ∈ Finset.range n, ((1 / 2 : ℝ) - (j : ℝ))|
  let C_k : ℝ := (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * coeff i * coeff (k - i)) * (2 : ℝ) ^ k + 1
  refine ⟨C_k, by positivity, fun u hu => ?_⟩
  have h1mu : 0 < 1 - u := by linarith [hu.2]
  have h1pu : 0 < 1 + u := by linarith [hu.1]
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hEv : (fun t : ℝ => Real.sqrt (1 - t ^ 2)) =ᶠ[nhds u]
      ((fun t : ℝ => (1 - t) ^ (1 / 2 : ℝ)) * (fun t : ℝ => (1 + t) ^ (1 / 2 : ℝ))) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with t ht
    dsimp only [Pi.mul_apply]
    rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, Real.sqrt_mul (by linarith [ht.2]),
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  rw [hEv.iteratedDeriv_eq k]
  have hcd1 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => (1 - t) ^ (1 / 2 : ℝ)) u :=
    ((contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne (by linarith : 1 - u ≠ 0))
  have hcd2 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => (1 + t) ^ (1 / 2 : ℝ)) u :=
    ((contDiffAt_const.add contDiffAt_id).rpow_const_of_ne (by linarith : 1 + u ≠ 0))
  rw [iteratedDeriv_mul (hcd1.of_le (by simp)) (hcd2.of_le (by simp))]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i ∈ Finset.range (k + 1),
      ‖(k.choose i : ℝ) * iteratedDeriv i (fun t : ℝ => (1 - t) ^ (1 / 2 : ℝ)) u *
        iteratedDeriv (k - i) (fun t : ℝ => (1 + t) ^ (1 / 2 : ℝ)) u‖ ≤
      ((k.choose i : ℝ) * coeff i * coeff (k - i)) * (2 : ℝ) ^ k *
        (1 - u ^ 2) ^ ((1 / 2 : ℝ) - (k : ℝ)) := by
    intro i hi
    have hi_le : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [iteratedDeriv_one_sub_rpow i (1 / 2) u hu.2,
      iteratedDeriv_one_add_rpow (k - i) (1 / 2) u hu.1]
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
      abs_of_pos (Real.rpow_pos_of_pos h1mu _),
      abs_of_pos (Real.rpow_pos_of_pos h1pu _)]
    have hpow_fac : (1 - u) ^ ((1 / 2 : ℝ) - (i : ℝ)) * (1 + u) ^ ((1 / 2 : ℝ) - ((k - i : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ k * (1 - u ^ 2) ^ ((1 / 2 : ℝ) - (k : ℝ)) := by
      have hsplit : (1 - u ^ 2) ^ ((1 / 2 : ℝ) - (k : ℝ)) =
          (1 - u) ^ ((1 / 2 : ℝ) - (k : ℝ)) * (1 + u) ^ ((1 / 2 : ℝ) - (k : ℝ)) := by
        rw [show 1 - u ^ 2 = (1 - u) * (1 + u) by ring, Real.mul_rpow h1mu.le h1pu.le]
      have h1 : (1 - u) ^ ((1 / 2 : ℝ) - (i : ℝ)) =
          (1 - u) ^ ((1 / 2 : ℝ) - (k : ℝ)) * (1 - u) ^ (k - i) := by
        rw [← Real.rpow_natCast (1 - u) (k - i), ← Real.rpow_add h1mu]
        congr 1; rw [Nat.cast_sub hi_le]; ring
      have h2 : (1 + u) ^ ((1 / 2 : ℝ) - ((k - i : ℕ) : ℝ)) =
          (1 + u) ^ ((1 / 2 : ℝ) - (k : ℝ)) * (1 + u) ^ i := by
        rw [← Real.rpow_natCast (1 + u) i, ← Real.rpow_add h1pu]
        congr 1; rw [Nat.cast_sub hi_le]; ring
      have h3 : (1 - u) ^ (k - i) * (1 + u) ^ i ≤ (2 : ℝ) ^ k := by
        have ha : (1 - u) ^ (k - i) ≤ (2 : ℝ) ^ (k - i) := pow_le_pow_left₀ h1mu.le (by linarith [hu.1]) _
        have hb : (1 + u) ^ i ≤ (2 : ℝ) ^ i := pow_le_pow_left₀ h1pu.le (by linarith [hu.2]) _
        calc (1 - u) ^ (k - i) * (1 + u) ^ i ≤ (2 : ℝ) ^ (k - i) * (2 : ℝ) ^ i :=
              mul_le_mul ha hb (by positivity) (by positivity)
          _ = (2 : ℝ) ^ k := by rw [← pow_add, Nat.sub_add_cancel hi_le]
      rw [h1, h2, hsplit]
      calc (1 - u) ^ ((1 / 2 : ℝ) - (k : ℝ)) * (1 - u) ^ (k - i) *
            ((1 + u) ^ ((1 / 2 : ℝ) - (k : ℝ)) * (1 + u) ^ i)
          = ((1 - u) ^ (k - i) * (1 + u) ^ i) *
              ((1 - u) ^ ((1 / 2 : ℝ) - (k : ℝ)) * (1 + u) ^ ((1 / 2 : ℝ) - (k : ℝ))) := by ring
        _ ≤ (2 : ℝ) ^ k * ((1 - u) ^ ((1 / 2 : ℝ) - (k : ℝ)) * (1 + u) ^ ((1 / 2 : ℝ) - (k : ℝ))) :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
    calc (k.choose i : ℝ) * (coeff i * (1 - u) ^ ((1 / 2 : ℝ) - (i : ℝ))) *
          (coeff (k - i) * (1 + u) ^ ((1 / 2 : ℝ) - ((k - i : ℕ) : ℝ)))
        = ((k.choose i : ℝ) * coeff i * coeff (k - i)) *
            ((1 - u) ^ ((1 / 2 : ℝ) - (i : ℝ)) * (1 + u) ^ ((1 / 2 : ℝ) - ((k - i : ℕ) : ℝ))) := by ring
      _ ≤ ((k.choose i : ℝ) * coeff i * coeff (k - i)) *
            ((2 : ℝ) ^ k * (1 - u ^ 2) ^ ((1 / 2 : ℝ) - (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow_fac (by dsimp [coeff]; positivity)
      _ = ((k.choose i : ℝ) * coeff i * coeff (k - i)) * (2 : ℝ) ^ k *
            (1 - u ^ 2) ^ ((1 / 2 : ℝ) - (k : ℝ)) := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hle : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * coeff i * coeff (k - i)) * (2 : ℝ) ^ k ≤ C_k := by
    dsimp [C_k]; linarith
  exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg h1u2.le _)

/-- Affine chain rule for 1D `iteratedDeriv`: `iteratedDeriv n (fun t => f (a * t + b)) x = a ^ n * iteratedDeriv n f (a * x + b)`. -/
private lemma iteratedDeriv_comp_affine (n : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (a b : ℝ) :
    ∀ x : ℝ, iteratedDeriv n (fun t : ℝ => f (a * t + b)) x = a ^ n * iteratedDeriv n f (a * x + b) := by
  induction n with
  | zero => intro x; simp
  | succ m ih =>
    intro x
    rw [iteratedDeriv_succ, show iteratedDeriv m (fun t : ℝ => f (a * t + b)) =
      fun t => a ^ m * iteratedDeriv m f (a * t + b) from funext ih]
    have hcdm : ContDiff ℝ (∞ : WithTop ℕ∞) (iteratedDeriv m f) := by
      clear ih
      induction m with
      | zero => simpa [iteratedDeriv_zero] using hf
      | succ k ihk => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.1 ihk).2
    have hlin : HasDerivAt (fun t : ℝ => a * t + b) a x := by
      simpa using ((hasDerivAt_id x).const_mul a).add_const b
    have hd := ((hcdm.differentiable (by simp) (a * x + b)).hasDerivAt.comp x hlin).const_mul (a ^ m)
    have hderiv : deriv (fun t : ℝ => a ^ m * iteratedDeriv m f (a * t + b)) x =
        a ^ m * (deriv (iteratedDeriv m f) (a * x + b) * a) := by
      simpa [Function.comp_def] using hd.deriv
    rw [hderiv, iteratedDeriv_succ, pow_succ]
    ring

set_option maxHeartbeats 1200000 in
/-- **Unified Cross-Group Shell Inner Product Bound (`R'/2 ≤ D ≤ 2R'`)**:
Splits `𝕊²` via Archimedes around `ω_* = (P.1 - P'.1)/D` at cap scale `1 - u = a²/D`
(`a ≥ 1`, `a²/D ≤ 1/4`) into:
- near cap `1 - u ≤ a²/D` (bounded by `M_in`),
- antipodal cap `1 + u ≤ 1/4` (bounded by `l`-fold `ρ`-IBP),
- intermediate zone `1 - u ≥ a²/(2D), 1 + u ≥ 1/8` (bounded by `l`-fold linear `u`-IBP). -/
private lemma cross_group_ip_bound_shell_cutoff
    (hArch : ∀ (e₁ e₂ ν : Space 3),
      ‖e₁‖ = 1 → ‖e₂‖ = 1 → ‖ν‖ = 1 →
      inner ℝ e₁ e₂ = 0 → inner ℝ e₁ ν = 0 → inner ℝ e₂ ν = 0 →
      ∀ (f : Space 3 → ℂ), Continuous f →
        (∫ ω_sph : Metric.sphere (0 : Space 3) 1, f (ω_sph : Space 3) ∂(volume : Measure (Space 3)).toSphere) =
        ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          f (u • ν + Real.sqrt (1 - u ^ 2) • (Real.cos φ • e₁ + Real.sin φ • e₂)))
    (l : ℕ) (hl : 3 ≤ l) (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀) :
    ∃ C_shell : ℝ, 0 < C_shell ∧
      ∀ (P P' : Param 3) (A M M' a M_in : ℝ) (h h' : ℝ → Space 3 → ℂ),
        0 < P.2 → 0 < P'.2 → P.2 < P'.2 / 2 →
        P'.2 / 2 ≤ ‖P'.1 - P.1‖ → ‖P'.1 - P.1‖ ≤ 2 * P'.2 →
        1 ≤ A → A ≤ Real.sqrt (2 * ‖P'.1 - P.1‖) →
        0 ≤ M → 0 ≤ M' → 0 ≤ M_in →
        1 ≤ a → a ^ 2 / ‖P'.1 - P.1‖ ≤ 1 / 4 →
        (∀ ρ, ρ ∉ Icc c₀ C₀ → ∀ u, h ρ u = 0) →
        (∀ ρ, ρ ∉ Icc c₀ C₀ → ∀ u, h' ρ u = 0) →
        HasAmpBoundJ l A M h → HasAmpBoundJ l A M' h' →
        (∀ w ∈ unitSphere 3,
          1 - inner ℝ w (‖P'.1 - P.1‖⁻¹ • (P.1 - P'.1)) ≤ a ^ 2 / ‖P'.1 - P.1‖ →
          ‖∫ ρ : ℝ, ePhase (ρ * ((P'.2 - P.2) + inner ℝ (P'.1 - P.1) w)) *
            h ρ w * starRingEnd ℂ (h' ρ w)‖ ≤ M_in) →
        ‖ipPolar (polarDensity P h) (polarDensity P' h')‖ ≤
          C_shell * P.2 * (M_in * a ^ 2 + M * M' * a ^ (2 - (l : ℤ))) := by
  obtain ⟨ψ₀, hψ_cd, hψ_Icc, hψ_zero, hψ_one, hψ_deriv⟩ := exists_smooth_unit_step
  have hψ_bd : ∀ k : ℕ, ∃ C_k : ℝ, 0 < C_k ∧ ∀ m ≤ k, ∀ x : ℝ, ‖iteratedDeriv m ψ₀ x‖ ≤ C_k := by
    intro k
    induction k with
    | zero =>
      obtain ⟨C0, hC0, h0⟩ := hψ_deriv 0
      refine ⟨C0, hC0, fun m hm => ?_⟩
      have hm0 : m = 0 := by omega
      rw [hm0]
      exact h0
    | succ n ih =>
      obtain ⟨Cn, hCn, hn⟩ := ih
      obtain ⟨Cs, hCs, hs⟩ := hψ_deriv (n + 1)
      refine ⟨max Cn Cs, lt_of_lt_of_le hCn (le_max_left _ _), fun m hm x => ?_⟩
      rcases eq_or_lt_of_le hm with rfl | hlt
      · exact (hs x).trans (le_max_right _ _)
      · exact (hn m (Nat.lt_succ_iff.1 hlt) x).trans (le_max_left _ _)
  obtain ⟨C_ψ, hCψ_pos, hCψ⟩ := hψ_bd l
  have hsq_bd : ∀ k : ℕ, ∃ C_k : ℝ, 0 < C_k ∧
      ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Ioo (-1 : ℝ) 1,
        ‖iteratedDeriv m (fun t : ℝ => Real.sqrt (1 - t ^ 2)) u‖ ≤
          C_k * (1 - u ^ 2) ^ ((1 / 2 : ℝ) - (m : ℝ)) := by
    intro k
    induction k with
    | zero => exact ⟨1, zero_lt_one, fun m hm1 hm0 => by omega⟩
    | succ n ih =>
      obtain ⟨Cn, hCn, hn⟩ := ih
      obtain ⟨Cs, hCs, hs⟩ := iteratedDeriv_sqrt_one_sub_sq_le (n + 1)
      refine ⟨max Cn Cs, lt_of_lt_of_le hCn (le_max_left _ _), fun m hm1 hm u hu => ?_⟩
      rcases eq_or_lt_of_le hm with rfl | hlt
      · exact (hs u hu).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _))
      · exact (hn m hm1 (Nat.lt_succ_iff.1 hlt) u hu).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _))
  obtain ⟨C_sq, hCsq_pos, hCsq⟩ := hsq_bd l
  -- Explicit constant `C_shell` depending only on `l, c₀, C₀, C_ψ, C_sq`
  let C_gamma : ℝ := max 4 (16 * (C_sq + 1))
  have hCgam_ge4 : 4 ≤ C_gamma := le_max_left _ _
  have hCgam_pos : 0 < C_gamma := by linarith
  let C_chi : ℝ := (2 : ℝ) ^ l * C_ψ ^ 2 * (4 : ℝ) ^ l
  let C_amp_u : ℝ := (l.factorial : ℝ) * (2 : ℝ) ^ l * C_gamma ^ l
  let C_F : ℝ := (4 : ℝ) ^ l * C_chi * C_amp_u ^ 2
  let C_mid : ℝ := 2 * (2 * Real.pi) * (C₀ - c₀) * (2 * Real.pi * c₀) ^ (-(l : ℤ)) * C_F *
    (2 : ℝ) ^ ((l : ℝ) / 2 - 1) / ((l : ℝ) / 2 - 1)
  let C_anti : ℝ := 2 * (2 * Real.pi) * 2 * (C₀ - c₀) * (2 : ℝ) ^ l * (2 : ℝ) ^ l
  let C_near : ℝ := 4 * Real.pi
  let C_shell : ℝ := C_near + C_anti + C_mid + 1
  have hl_half : (0 : ℝ) < (l : ℝ) / 2 - 1 := by
    have : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    linarith
  have hlen_pos : 0 < C₀ - c₀ := sub_pos.2 hc₀C₀
  have hCmid_pos : 0 < C_mid := by
    have hpi := Real.pi_pos
    dsimp [C_mid, C_F, C_chi, C_amp_u]
    positivity
  have hCanti_pos : 0 < C_anti := by
    have hpi := Real.pi_pos
    dsimp [C_anti]
    positivity
  have hCnear_pos : 0 < C_near := by
    have hpi := Real.pi_pos
    dsimp [C_near]
    positivity
  refine ⟨C_shell, by dsimp [C_shell]; linarith, ?_⟩
  intro P P' A M M' a M_in h h' hP2 hP'2 hP_lt hD_lo hD_hi hA1 hA_hi hM hM' hMin ha1 haD
    hh_supp hh'_supp hh hh' hnear_bd
  set D : ℝ := ‖P'.1 - P.1‖
  have hD_pos : 0 < D := by linarith
  have hD_ge4 : 4 ≤ D := by
    have h1 : 1 ≤ a ^ 2 := one_le_pow₀ ha1
    have h2 : a ^ 2 ≤ D / 4 := by
      have := (div_le_iff₀ hD_pos).1 haD; linarith
    linarith
  let ω_star : Space 3 := D⁻¹ • (P.1 - P'.1)
  have hω_norm : ‖ω_star‖ = 1 := by
    dsimp [ω_star]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hD_pos), norm_sub_rev,
      inv_mul_cancel₀ hD_pos.ne']
  obtain ⟨e₁, e₂, he₁, he₂, h12, h1ω, h2ω, _⟩ := exists_orthonormal_frame_3d ω_star hω_norm
  have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact h12
  have hω1 : inner ℝ ω_star e₁ = 0 := by rw [real_inner_comm]; exact h1ω
  have hω2 : inner ℝ ω_star e₂ = 0 := by rw [real_inner_comm]; exact h2ω
  -- Step 1: Express `ipPolar` via Archimedes' theorem as `P.2 * P'.2 * ∫_{u=-1}^1 ∫_{φ=0}^{2π} (∫_ρ ...)`
  let G_sph : Space 3 → ℂ := fun w =>
    ∫ ρ : ℝ, ePhase (ρ * ((P'.2 - P.2) + inner ℝ (P'.1 - P.1) w)) * h ρ w * starRingEnd ℂ (h' ρ w)
  have hG_cont : Continuous G_sph := by
    have hint_eq : ∀ w : Space 3, G_sph w =
        ∫ ρ in c₀..C₀, ePhase (ρ * ((P'.2 - P.2) + inner ℝ (P'.1 - P.1) w)) *
          h ρ w * starRingEnd ℂ (h' ρ w) := by
      intro w
      dsimp [G_sph]
      rw [intervalIntegral.integral_of_le hc₀C₀.le, setIntegral_congr_set Ioc_ae_eq_Icc]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => by
        simp [hh_supp ρ hρ]).symm
    have hcont_2 : Continuous (fun p : Space 3 × ℝ =>
        ePhase (p.2 * ((P'.2 - P.2) + inner ℝ (P'.1 - P.1) p.1)) *
          h p.2 p.1 * starRingEnd ℂ (h' p.2 p.1)) :=
      ((continuous_ePhase.comp (continuous_snd.mul
        (continuous_const.add (continuous_const.inner continuous_fst)))).mul
        (hh.2.continuous.comp (continuous_snd.prodMk continuous_fst))).mul
        (Complex.continuous_conj.comp (hh'.2.continuous.comp (continuous_snd.prodMk continuous_fst)))
    have hcont_int : Continuous (fun w : Space 3 =>
        ∫ ρ in c₀..C₀, ePhase (ρ * ((P'.2 - P.2) + inner ℝ (P'.1 - P.1) w)) *
          h ρ w * starRingEnd ℂ (h' ρ w)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_2 c₀ C₀
    simpa only [← hint_eq] using hcont_int
  have hip_eq : ipPolar (polarDensity P h) (polarDensity P' h') =
      ((P.2 * P'.2 : ℝ) : ℂ) * ∫ ω_sph : Metric.sphere (0 : Space 3) 1,
        G_sph (ω_sph : Space 3) ∂(volume : Measure (Space 3)).toSphere := by
    let g₁ := polarDensity P h
    let g₂ := polarDensity P' h'
    have hg_cont : Continuous (fun p : Metric.sphere (0 : Space 3) 1 × ℝ => g₁ p * starRingEnd ℂ (g₂ p)) := by
      have hg1 : Continuous g₁ := by
        dsimp [g₁, polarDensity]
        have hpi : Continuous (fun p : Metric.sphere (0 : Space 3) 1 × ℝ => piProj (p.1 : Space 3) P) :=
          continuous_const.add (continuous_const.inner (continuous_subtypeVal.comp continuous_fst))
        exact (continuous_const.mul (continuous_ePhase.comp (continuous_snd.mul hpi).neg)).mul
          (hh.2.continuous.comp (continuous_snd.prodMk (continuous_subtypeVal.comp continuous_fst)))
      have hg2 : Continuous g₂ := by
        dsimp [g₂, polarDensity]
        have hpi : Continuous (fun p : Metric.sphere (0 : Space 3) 1 × ℝ => piProj (p.1 : Space 3) P') :=
          continuous_const.add (continuous_const.inner (continuous_subtypeVal.comp continuous_fst))
        exact (continuous_const.mul (continuous_ePhase.comp (continuous_snd.mul hpi).neg)).mul
          (hh'.2.continuous.comp (continuous_snd.prodMk (continuous_subtypeVal.comp continuous_fst)))
      exact hg1.mul (Complex.continuous_conj.comp hg2)
    have hg_supp : HasCompactSupport (fun p : Metric.sphere (0 : Space 3) 1 × ℝ => g₁ p * starRingEnd ℂ (g₂ p)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        ((isCompact_iff_isCompact_univ.mp (isCompact_sphere (0 : Space 3) 1)).prod
          (isCompact_Icc : IsCompact (Icc c₀ C₀))) fun p hp => ⟨Set.mem_univ _, by
            by_contra hnot; exact hp (by simp [g₁, polarDensity, hh_supp p.2 hnot])⟩
    unfold ipPolar
    change (∫ p, g₁ p * starRingEnd ℂ (g₂ p) ∂_) = _
    rw [integral_prod _ (hg_cont.integrable_of_hasCompactSupport hg_supp), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    dsimp [G_sph]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ρ => ?_)
    dsimp [g₁, g₂, polarDensity]
    rw [map_mul, map_mul, Complex.conj_ofReal, ePhase_conj]
    have hph : ePhase (-(ρ * piProj (w : Space 3) P)) * ePhase (- -(ρ * piProj (w : Space 3) P')) =
        ePhase (ρ * ((P'.2 - P.2) + inner ℝ (P'.1 - P.1) (w : Space 3))) := by
      rw [← ePhase_add]; congr 1; unfold piProj; rw [inner_sub_left]; ring
    calc ((P.2 : ℝ) : ℂ) * ePhase (-(ρ * piProj (w : Space 3) P)) * h ρ (w : Space 3) *
          (((P'.2 : ℝ) : ℂ) * ePhase (- -(ρ * piProj (w : Space 3) P')) * starRingEnd ℂ (h' ρ (w : Space 3)))
        = ((P.2 : ℝ) : ℂ) * ((P'.2 : ℝ) : ℂ) *
            ((ePhase (-(ρ * piProj (w : Space 3) P)) * ePhase (- -(ρ * piProj (w : Space 3) P'))) *
              h ρ (w : Space 3) * starRingEnd ℂ (h' ρ (w : Space 3))) := by ring
      _ = ((P.2 * P'.2 : ℝ) : ℂ) *
            (ePhase (ρ * ((P'.2 - P.2) + inner ℝ (P'.1 - P.1) (w : Space 3))) *
              h ρ (w : Space 3) * starRingEnd ℂ (h' ρ (w : Space 3))) := by
          rw [hph, Complex.ofReal_mul]
  rw [hip_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hP2 hP'2),
    hArch e₁ e₂ ω_star he₁ he₂ hω_norm h12 h1ω h2ω G_sph hG_cont]
  -- Step 2: Smooth partition of unity in `u ∈ [-1, 1]` at `s₀ = a² / D ≤ 1/4`
  let s₀ : ℝ := a ^ 2 / D
  have hs₀_pos : 0 < s₀ := div_pos (sq_pos_of_pos (by linarith)) hD_pos
  have hs₀_le : s₀ ≤ 1 / 4 := haD
  let χ_near : ℝ → ℝ := fun u => 1 - ψ₀ ((1 - u) / s₀)
  let χ_anti : ℝ → ℝ := fun u => 1 - ψ₀ (4 * (1 + u))
  let χ_mid : ℝ → ℝ := fun u => ψ₀ ((1 - u) / s₀) * ψ₀ (4 * (1 + u))
  have hpart_1 : ∀ u ∈ Icc (-1 : ℝ) 1, χ_near u + χ_anti u + χ_mid u = 1 := by
    intro u _
    dsimp [χ_near, χ_anti, χ_mid]
    by_cases h1 : 1 - u < s₀
    · have h4 : 1 ≤ 4 * (1 + u) := by linarith
      rw [hψ_one _ h4]; ring
    · push Not at h1
      have hdiv : 1 ≤ (1 - u) / s₀ := (one_le_div hs₀_pos).2 h1
      rw [hψ_one _ hdiv]; ring
  let ωOf : ℝ → ℝ → Space 3 := fun u φ =>
    u • ω_star + Real.sqrt (1 - u ^ 2) • (Real.cos φ • e₁ + Real.sin φ • e₂)
  have hωOf_cont : Continuous (fun p : ℝ × ℝ => ωOf p.1 p.2) :=
    (continuous_fst.smul continuous_const).add
      ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))).smul
        ((Real.continuous_cos.comp continuous_snd).smul continuous_const |>.add
          ((Real.continuous_sin.comp continuous_snd).smul continuous_const)))
  have hωOf_sph : ∀ u ∈ Icc (-1 : ℝ) 1, ∀ φ : ℝ, ωOf u φ ∈ unitSphere 3 := by
    intro u hu φ
    have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hcs_norm : ‖Real.cos φ • e₁ + Real.sin φ • e₂‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, h12, h21, norm_smul, Real.norm_eq_abs, he₁, he₂, mul_one, sq_abs]
      nlinarith [Real.cos_sq_add_sin_sq φ]
    have hsq : ‖ωOf u φ‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp [ωOf]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, h1ω, h2ω, hω1, hω2, norm_smul, Real.norm_eq_abs, hω_norm,
        mul_one, mul_pow, sq_abs, hcs_norm]
      nlinarith [Real.sq_sqrt h1u]
    rw [unitSphere, Metric.mem_sphere, dist_zero_right]
    nlinarith [norm_nonneg (ωOf u φ)]
  have hωOf_inner : ∀ u φ : ℝ, inner ℝ (ωOf u φ) ω_star = u := by
    intro u φ
    dsimp [ωOf]
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h1ω, h2ω, hω_norm]
    ring
  have hinner_diff : ∀ u φ : ℝ, inner ℝ (P'.1 - P.1) (ωOf u φ) = -D * u := by
    intro u φ
    have hPdiff : P'.1 - P.1 = (-D) • ω_star := by
      dsimp [ω_star]; rw [neg_smul, smul_smul, mul_inv_cancel₀ hD_pos.ne', one_smul, neg_sub]
    rw [hPdiff, real_inner_smul_left, real_inner_comm, hωOf_inner]
  let I_u : ℝ → ℂ := fun u => ∫ φ in (0 : ℝ)..(2 * Real.pi), G_sph (ωOf u φ)
  have hIu_cont : Continuous I_u := by
    have hcomp : Continuous (Function.uncurry fun u φ => G_sph (ωOf u φ)) := hG_cont.comp hωOf_cont
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcomp 0 (2 * Real.pi)
  have hχn_cont : Continuous χ_near := continuous_const.sub (hψ_cd.continuous.comp ((continuous_const.sub continuous_id).div_const s₀))
  have hχa_cont : Continuous χ_anti := continuous_const.sub (hψ_cd.continuous.comp (continuous_const.mul (continuous_const.add continuous_id)))
  have hχm_cont : Continuous χ_mid :=
    (hψ_cd.continuous.comp ((continuous_const.sub continuous_id).div_const s₀)).mul
      (hψ_cd.continuous.comp (continuous_const.mul (continuous_const.add continuous_id)))
  have hsplit_u : (∫ u in (-1 : ℝ)..1, I_u u) =
      (∫ u in (-1 : ℝ)..1, (χ_near u : ℂ) * I_u u) +
      (∫ u in (-1 : ℝ)..1, (χ_anti u : ℂ) * I_u u) +
      (∫ u in (-1 : ℝ)..1, (χ_mid u : ℂ) * I_u u) := by
    have hi1 : IntervalIntegrable (fun u => (χ_near u : ℂ) * I_u u) volume (-1) 1 :=
      ((Complex.continuous_ofReal.comp hχn_cont).mul hIu_cont).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun u => (χ_anti u : ℂ) * I_u u) volume (-1) 1 :=
      ((Complex.continuous_ofReal.comp hχa_cont).mul hIu_cont).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun u => (χ_mid u : ℂ) * I_u u) volume (-1) 1 :=
      ((Complex.continuous_ofReal.comp hχm_cont).mul hIu_cont).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_add (hi1.add hi2) hi3]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    have h1 := hpart_1 u hu
    have hc : ((χ_near u : ℂ) + (χ_anti u : ℂ) + (χ_mid u : ℂ)) = 1 := by exact_mod_cast h1
    calc I_u u = 1 * I_u u := (one_mul _).symm
      _ = ((χ_near u : ℂ) + (χ_anti u : ℂ) + (χ_mid u : ℂ)) * I_u u := by rw [hc]
      _ = (χ_near u : ℂ) * I_u u + (χ_anti u : ℂ) * I_u u + (χ_mid u : ℂ) * I_u u := by ring
  -- Term 1: Near cap `1 - u ≤ s₀`
  have hbd_near : ‖∫ u in (-1 : ℝ)..1, (χ_near u : ℂ) * I_u u‖ ≤ (2 * Real.pi) * s₀ * M_in := by
    have hcut : (∫ u in (-1 : ℝ)..1, (χ_near u : ℂ) * I_u u) =
        ∫ u in (1 - s₀)..1, (χ_near u : ℂ) * I_u u := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (((Complex.continuous_ofReal.comp hχn_cont).mul hIu_cont).intervalIntegrable (μ := volume) (-1) (1 - s₀))
        (((Complex.continuous_ofReal.comp hχn_cont).mul hIu_cont).intervalIntegrable (μ := volume) (1 - s₀) 1)
      dsimp only [Pi.mul_apply, Function.comp_apply] at h1
      rw [← h1]
      have hz : (∫ u in (-1 : ℝ)..(1 - s₀), (χ_near u : ℂ) * I_u u) = 0 := by
        rw [show (∫ u in (-1 : ℝ)..(1 - s₀), (χ_near u : ℂ) * I_u u) = ∫ _ in (-1 : ℝ)..(1 - s₀), (0 : ℂ) from
          intervalIntegral.integral_congr fun u hu => by
            rw [uIcc_of_le (by linarith : (-1 : ℝ) ≤ 1 - s₀)] at hu
            have hge1 : 1 ≤ (1 - u) / s₀ := (one_le_div hs₀_pos).2 (by linarith [hu.2])
            simp [χ_near, hψ_one _ hge1]]
        exact intervalIntegral.integral_zero
      rw [hz, zero_add]
    rw [hcut]
    have hpt : ∀ u ∈ uIoc (1 - s₀) 1, ‖(χ_near u : ℂ) * I_u u‖ ≤ (2 * Real.pi) * M_in := by
      intro u hu
      rw [uIoc_of_le (by linarith : 1 - s₀ ≤ 1)] at hu
      have hu_Icc : u ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by dsimp only [χ_near]; linarith [(hψ_Icc ((1 - u) / s₀)).2])]
      have hχle : χ_near u ≤ 1 := by dsimp only [χ_near]; linarith [(hψ_Icc ((1 - u) / s₀)).1]
      have hIu_le : ‖I_u u‖ ≤ (2 * Real.pi) * M_in := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi)
          (C := M_in) (f := fun φ => G_sph (ωOf u φ)) fun φ _ => by
            refine hnear_bd (ωOf u φ) (hωOf_sph u hu_Icc φ) ?_
            rw [hωOf_inner u φ]; linarith [hu.1]
        rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h1
        linarith
      calc χ_near u * ‖I_u u‖ ≤ 1 * ((2 * Real.pi) * M_in) :=
            mul_le_mul hχle hIu_le (norm_nonneg _) zero_le_one
        _ = (2 * Real.pi) * M_in := one_mul _
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [show 1 - (1 - s₀) = s₀ by ring, abs_of_pos hs₀_pos] at h1
    linarith
  -- Term 2: Antipodal cap `1 + u ≤ 1/4` (IBP `l` times in `ρ`)
  have hbd_anti : ‖∫ u in (-1 : ℝ)..1, (χ_anti u : ℂ) * I_u u‖ ≤
      (2 * Real.pi) * 2 * (C₀ - c₀) * (2 : ℝ) ^ l * M * M' * (P'.2 / 2) ^ (-(l : ℤ)) := by
    have hpt : ∀ u ∈ uIoc (-1 : ℝ) 1,
        ‖(χ_anti u : ℂ) * I_u u‖ ≤
          (2 * Real.pi) * (C₀ - c₀) * (2 : ℝ) ^ l * M * M' * (P'.2 / 2) ^ (-(l : ℤ)) := by
      intro u hu
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
      by_cases hge : -(3 / 4 : ℝ) ≤ u
      · have h4 : 1 ≤ 4 * (1 + u) := by linarith
        simp only [χ_anti, hψ_one _ h4, sub_self, Complex.ofReal_zero, zero_mul, norm_zero]
        have hlen : 0 < C₀ - c₀ := sub_pos.2 hc₀C₀
        positivity
      · push Not at hge
        have hu_Icc : u ∈ Icc (-1 : ℝ) 1 := ⟨le_of_lt hu.1, hu.2⟩
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by dsimp only [χ_anti]; linarith [(hψ_Icc (4 * (1 + u))).2])]
        have hχle : χ_anti u ≤ 1 := by dsimp only [χ_anti]; linarith [(hψ_Icc (4 * (1 + u))).1]
        have hIu_le : ‖I_u u‖ ≤
            (2 * Real.pi) * (C₀ - c₀) * (2 : ℝ) ^ l * M * M' * (P'.2 / 2) ^ (-(l : ℤ)) := by
          have hG_le : ∀ φ ∈ uIoc (0 : ℝ) (2 * Real.pi),
              ‖G_sph (ωOf u φ)‖ ≤ (C₀ - c₀) * (2 : ℝ) ^ l * M * M' * (P'.2 / 2) ^ (-(l : ℤ)) := by
            intro φ _
            let w := ωOf u φ
            have hw_sph : w ∈ unitSphere 3 := hωOf_sph u hu_Icc φ
            let t : ℝ := (P'.2 - P.2) + inner ℝ (P'.1 - P.1) w
            have ht_ge : P'.2 / 2 ≤ t := by
              dsimp [t, w]; rw [hinner_diff u φ]; nlinarith
            have ht_pos : 0 < t := by linarith
            let f : ℝ → ℂ := fun ρ => h ρ w * starRingEnd ℂ (h' ρ w)
            have hf1_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ρ => h ρ w) :=
              hh.2.comp (contDiff_id.prodMk contDiff_const)
            have hf2_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ρ => h' ρ w) :=
              hh'.2.comp (contDiff_id.prodMk contDiff_const)
            have hf_cd : ContDiff ℝ (∞ : WithTop ℕ∞) f :=
              hf1_cd.mul (Complex.conjCLE.contDiff.comp hf2_cd)
            have hf_supp : ∀ ρ, ρ ∉ Icc c₀ C₀ → f ρ = 0 := fun ρ hρ => by simp [f, hh_supp ρ hρ]
            have hG_rew : G_sph w = ∫ ρ : ℝ, ePhase (t * ρ) * f ρ := by
              dsimp [G_sph, t, f]
              refine integral_congr_ae (Filter.Eventually.of_forall fun ρ => by dsimp only; rw [mul_comm ρ, mul_assoc])
            rw [hG_rew]
            have hibp := ibp_ePhase_compact l hc₀C₀.le ht_pos.ne' f hf_cd hf_supp
            have hderiv_bd : ∀ ρ ∈ uIoc c₀ C₀, ‖iteratedDeriv l f ρ‖ ≤ (2 : ℝ) ^ l * M * M' := by
              intro ρ _
              have hleib := iteratedDeriv_mul (n := l) (x := ρ)
                (hf1_cd.contDiffAt.of_le (by simp))
                ((Complex.conjCLE.contDiff.comp hf2_cd).contDiffAt.of_le (by simp))
              change ‖iteratedDeriv l ((fun ρ => h ρ w) * (Complex.conjCLE ∘ fun ρ => h' ρ w)) ρ‖ ≤ _
              rw [hleib]
              refine (norm_sum_le _ _).trans ?_
              have hsum_le : ∑ i ∈ Finset.range (l + 1),
                  ‖((l.choose i : ℕ) : ℂ) * iteratedDeriv i (fun r => h r w) ρ *
                    iteratedDeriv (l - i) (Complex.conjCLE ∘ fun r => h' r w) ρ‖ ≤
                  ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * (M * M') := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hi_le : i ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
                rw [norm_mul, norm_mul, Complex.norm_natCast]
                change (l.choose i : ℝ) * ‖iteratedDeriv i (fun r => h r w) ρ‖ *
                    ‖iteratedDeriv (l - i) (fun r => starRingEnd ℂ (h' r w)) ρ‖ ≤ _
                rw [norm_iteratedDeriv_conj (l - i) (fun r => h' r w) Set.univ isOpen_univ hf2_cd.contDiffOn ρ (Set.mem_univ _)]
                have h1 := norm_iteratedDeriv_rho_of_HasAmpBoundJ hh i hi_le w hw_sph ρ
                have h2 := norm_iteratedDeriv_rho_of_HasAmpBoundJ hh' (l - i) (by omega) w hw_sph ρ
                calc (l.choose i : ℝ) * ‖iteratedDeriv i (fun r => h r w) ρ‖ *
                      ‖iteratedDeriv (l - i) (fun r => h' r w) ρ‖
                    ≤ (l.choose i : ℝ) * M * M' :=
                      mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
                        (mul_nonneg (Nat.cast_nonneg _) hM)
                  _ = (l.choose i : ℝ) * (M * M') := by ring
              refine hsum_le.trans ?_
              rw [← Finset.sum_mul]
              have hbin : ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) = (2 : ℝ) ^ l := by
                exact_mod_cast Nat.sum_range_choose l
              rw [hbin]; ring_nf; exact le_rfl
            have hint_bd : ∫ ρ in c₀..C₀, ‖iteratedDeriv l f ρ‖ ≤ (2 : ℝ) ^ l * M * M' * (C₀ - c₀) := by
              have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := c₀) (b := C₀)
                (C := (2 : ℝ) ^ l * M * M') (f := fun ρ => ‖iteratedDeriv l f ρ‖)
                (fun ρ hρ => by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hderiv_bd ρ hρ)
              rw [Real.norm_eq_abs, abs_of_nonneg (intervalIntegral.integral_nonneg hc₀C₀.le fun _ _ => norm_nonneg _),
                abs_of_nonneg (sub_nonneg.2 hc₀C₀.le)] at h1
              exact h1
            have h2pi_ge : P'.2 / 2 ≤ 2 * Real.pi * |t| := by
              rw [abs_of_pos ht_pos]; nlinarith [Real.pi_gt_three]
            have hpow_le : (2 * Real.pi * |t|) ^ (-(l : ℤ)) ≤ (P'.2 / 2) ^ (-(l : ℤ)) := by
              rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
              exact inv_anti₀ (pow_pos (by linarith) l) (pow_le_pow_left₀ (by linarith) h2pi_ge l)
            calc ‖∫ ρ : ℝ, ePhase (t * ρ) * f ρ‖
                ≤ (2 * Real.pi * |t|) ^ (-(l : ℤ)) * ∫ ρ in c₀..C₀, ‖iteratedDeriv l f ρ‖ := hibp
              _ ≤ (P'.2 / 2) ^ (-(l : ℤ)) * ((2 : ℝ) ^ l * M * M' * (C₀ - c₀)) :=
                  mul_le_mul hpow_le hint_bd
                    (intervalIntegral.integral_nonneg hc₀C₀.le fun _ _ => norm_nonneg _)
                    (zpow_nonneg (by linarith) _)
              _ = (C₀ - c₀) * (2 : ℝ) ^ l * M * M' * (P'.2 / 2) ^ (-(l : ℤ)) := by ring
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hG_le
          rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h1
          linarith
        calc χ_anti u * ‖I_u u‖ ≤ 1 * ((2 * Real.pi) * (C₀ - c₀) * (2 : ℝ) ^ l * M * M' * (P'.2 / 2) ^ (-(l : ℤ))) :=
              mul_le_mul hχle hIu_le (norm_nonneg _) zero_le_one
          _ = (2 * Real.pi) * (C₀ - c₀) * (2 : ℝ) ^ l * M * M' * (P'.2 / 2) ^ (-(l : ℤ)) := one_mul _
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    linarith
  -- Term 3: Middle zone `1 - u ≥ s₀/2` and `1 + u ≥ 1/8` (swap integrals and IBP `l` times in `u`!)
  have hbd_mid : ‖∫ u in (-1 : ℝ)..1, (χ_mid u : ℂ) * I_u u‖ ≤
      (2 * Real.pi) * (C₀ - c₀) * (2 * Real.pi * c₀) ^ (-(l : ℤ)) * C_F *
        (2 : ℝ) ^ ((l : ℝ) / 2 - 1) / ((l : ℝ) / 2 - 1) * M * M' * D⁻¹ * a ^ (2 - (l : ℤ)) := by
    -- Express `∫ u in -1..1, χ_mid u * ∫ φ in 0..2π, ∫ ρ in c₀..C₀, ...` as `∫ φ in 0..2π, ∫ ρ in c₀..C₀, ∫ u in -1..1, ...`
    let K_mid : ℝ → ℝ → ℝ → ℂ := fun u φ ρ =>
      (χ_mid u : ℂ) * (ePhase (ρ * ((P'.2 - P.2) - D * u)) *
        h ρ (ωOf u φ) * starRingEnd ℂ (h' ρ (ωOf u φ)))
    have hK_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => K_mid p.1.1 p.1.2 p.2) :=
      ((Complex.continuous_ofReal.comp (hχm_cont.comp (continuous_fst.comp continuous_fst))).mul
        (((continuous_ePhase.comp (continuous_snd.mul (continuous_const.sub (continuous_const.mul (continuous_fst.comp continuous_fst))))).mul
          (hh.2.continuous.comp (continuous_snd.prodMk (hωOf_cont.comp continuous_fst)))).mul
          (Complex.continuous_conj.comp (hh'.2.continuous.comp (continuous_snd.prodMk (hωOf_cont.comp continuous_fst))))))
    have hIu_K : ∀ u : ℝ, (χ_mid u : ℂ) * I_u u =
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ρ in c₀..C₀, K_mid u φ ρ := by
      intro u
      dsimp [I_u]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ => ?_
      dsimp [G_sph, K_mid]
      have hG_int : (∫ ρ : ℝ, ePhase (ρ * ((P'.2 - P.2) + inner ℝ (P'.1 - P.1) (ωOf u φ))) *
          h ρ (ωOf u φ) * starRingEnd ℂ (h' ρ (ωOf u φ))) =
          ∫ ρ in c₀..C₀, ePhase (ρ * ((P'.2 - P.2) - D * u)) *
            h ρ (ωOf u φ) * starRingEnd ℂ (h' ρ (ωOf u φ)) := by
        rw [intervalIntegral.integral_of_le hc₀C₀.le, setIntegral_congr_set Ioc_ae_eq_Icc]
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc c₀ C₀) fun ρ hρ => by
          simp [hh_supp ρ hρ]).symm.trans ?_
        refine setIntegral_congr_fun measurableSet_Icc fun ρ _ => ?_
        rw [hinner_diff u φ]
        congr 3; ring
      rw [hG_int, ← intervalIntegral.integral_const_mul]
    simp_rw [hIu_K]
    -- Swap `∫ u` with `∫ φ`, then `∫ u` with `∫ ρ` via Fubini on compact boxes
    have hswap_uφ : (∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ρ in c₀..C₀, K_mid u φ ρ) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ u in (-1 : ℝ)..1, ∫ ρ in c₀..C₀, K_mid u φ ρ := by
      let J_uφ : ℝ × ℝ → ℂ := fun p => ∫ ρ in c₀..C₀, K_mid p.1 p.2 ρ
      have hJ_cont : Continuous J_uφ :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK_cont c₀ C₀
      have hJ_int : Integrable (fun p : ℝ × ℝ => J_uφ p)
          ((volume.restrict (Ioc (-1 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))) := by
        have hbox : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := isCompact_Icc.prod isCompact_Icc
        obtain ⟨C_J, hC_J⟩ := hbox.exists_bound_of_continuousOn hJ_cont.continuousOn
        have hfin : ((volume.restrict (Ioc (-1 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))) Set.univ < ⊤ := by
          rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
            Real.volume_Ioc, Real.volume_Ioc]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
        haveI : IsFiniteMeasure ((volume.restrict (Ioc (-1 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))) :=
          ⟨hfin⟩
        refine (integrable_const (max C_J 0)).mono' hJ_cont.aestronglyMeasurable ?_
        have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc (-1 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))),
            p ∈ Ioc (-1 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (2 * Real.pi) := by
          rw [Measure.prod_restrict]
          exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
        filter_upwards [hae] with p hp
        exact (hC_J p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩).trans (le_max_left _ _)
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      exact integral_integral_swap hJ_int
    have hswap_uρ : ∀ φ : ℝ,
        (∫ u in (-1 : ℝ)..1, ∫ ρ in c₀..C₀, K_mid u φ ρ) =
        ∫ ρ in c₀..C₀, ∫ u in (-1 : ℝ)..1, K_mid u φ ρ := by
      intro φ
      have hK_φ_cont : Continuous (fun p : ℝ × ℝ => K_mid p.1 φ p.2) :=
        hK_cont.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
      have hK_int : Integrable (fun p : ℝ × ℝ => K_mid p.1 φ p.2)
          ((volume.restrict (Ioc (-1 : ℝ) 1)).prod (volume.restrict (Ioc c₀ C₀))) := by
        have hbox : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc c₀ C₀) := isCompact_Icc.prod isCompact_Icc
        obtain ⟨C_K, hC_K⟩ := hbox.exists_bound_of_continuousOn hK_φ_cont.continuousOn
        have hfin : ((volume.restrict (Ioc (-1 : ℝ) 1)).prod (volume.restrict (Ioc c₀ C₀))) Set.univ < ⊤ := by
          rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
            Real.volume_Ioc, Real.volume_Ioc]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
        haveI : IsFiniteMeasure ((volume.restrict (Ioc (-1 : ℝ) 1)).prod (volume.restrict (Ioc c₀ C₀))) :=
          ⟨hfin⟩
        refine (integrable_const (max C_K 0)).mono' hK_φ_cont.aestronglyMeasurable ?_
        have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc (-1 : ℝ) 1)).prod (volume.restrict (Ioc c₀ C₀))),
            p ∈ Ioc (-1 : ℝ) 1 ×ˢ Ioc c₀ C₀ := by
          rw [Measure.prod_restrict]
          exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
        filter_upwards [hae] with p hp
        exact (hC_K p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩).trans (le_max_left _ _)
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le hc₀C₀.le]
      exact integral_integral_swap hK_int
    rw [hswap_uφ]
    simp_rw [hswap_uρ]
    -- Bound the innermost 1D `u`-integral for each fixed `φ ∈ [0, 2π]` and `ρ ∈ [c₀, C₀]`!
    have hinner_u : ∀ (φ : ℝ) (ρ : ℝ), ρ ∈ Icc c₀ C₀ →
        ‖∫ u in (-1 : ℝ)..1, K_mid u φ ρ‖ ≤
          (2 * Real.pi * c₀) ^ (-(l : ℤ)) * C_F *
            (2 : ℝ) ^ ((l : ℝ) / 2 - 1) / ((l : ℝ) / 2 - 1) * M * M' * D⁻¹ * a ^ (2 - (l : ℤ)) := by
      intro φ ρ hρ
      have hρ_pos : 0 < ρ := lt_of_lt_of_le hc₀ hρ.1
      let a_lo : ℝ := -(7 / 8 : ℝ)
      let b_hi : ℝ := 1 - s₀ / 2
      have hab : a_lo ≤ b_hi := by dsimp [a_lo, b_hi]; linarith
      let F_u : ℝ → ℂ := fun u =>
        if u ∈ Ioo (-1 : ℝ) 1 then (χ_mid u : ℂ) * h ρ (ωOf u φ) * starRingEnd ℂ (h' ρ (ωOf u φ)) else 0
      have hχm_zero_out : ∀ u : ℝ, u ∉ Icc a_lo b_hi → χ_mid u = 0 := by
        intro u hu
        dsimp [χ_mid]
        by_cases h1 : u < a_lo
        · have h4 : 4 * (1 + u) ≤ 1 / 2 := by dsimp [a_lo] at h1; linarith
          rw [hψ_zero _ h4, mul_zero]
        · push Not at h1
          have h2 : b_hi < u := by
            by_contra hle; push Not at hle; exact hu ⟨h1, hle⟩
          have hdiv : (1 - u) / s₀ ≤ 1 / 2 := by
            rw [div_le_iff₀ hs₀_pos]; dsimp [b_hi] at h2; linarith
          rw [hψ_zero _ hdiv, zero_mul]
      have hFu_supp : ∀ u : ℝ, u ∉ Icc a_lo b_hi → F_u u = 0 := by
        intro u hu
        dsimp [F_u]
        split_ifs
        · simp [hχm_zero_out u hu]
        · rfl
      have hFu_cd : ContDiff ℝ (∞ : WithTop ℕ∞) F_u := by
        rw [contDiff_iff_contDiffAt]
        intro u
        by_cases hu : u ∈ Ioo (-1 : ℝ) 1
        · have hEv : F_u =ᶠ[nhds u] fun t : ℝ =>
              (χ_mid t : ℂ) * h ρ (ωOf t φ) * starRingEnd ℂ (h' ρ (ωOf t φ)) := by
            filter_upwards [isOpen_Ioo.mem_nhds hu] with t ht
            dsimp [F_u]; rw [if_pos ht]
          have hω_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => ωOf t φ) u := by
            have h1u2 : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
            exact (contDiffAt_id.smul contDiffAt_const).add
              (((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt h1u2).smul contDiffAt_const)
          have hχm_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) χ_mid u :=
            (hψ_cd.comp ((contDiff_const.sub contDiff_id).div_const s₀)).mul
              (hψ_cd.comp (contDiff_const.mul (contDiff_const.add contDiff_id))) |>.contDiffAt
          have hprod : ContDiffAt ℝ (∞ : WithTop ℕ∞)
              (fun t : ℝ => (χ_mid t : ℂ) * h ρ (ωOf t φ) * starRingEnd ℂ (h' ρ (ωOf t φ))) u :=
            (((Complex.ofRealCLM.contDiff.contDiffAt.comp u hχm_cd).mul
              (hh.2.contDiffAt.comp u (contDiffAt_const.prodMk hω_cd))).mul
              (Complex.conjCLE.contDiff.contDiffAt.comp _ (hh'.2.contDiffAt.comp u (contDiffAt_const.prodMk hω_cd))))
          exact hprod.congr_of_eventuallyEq hEv
        · have hnot : u ∉ Icc a_lo b_hi := fun h => hu ⟨by dsimp [a_lo] at h; linarith [h.1],
            by dsimp [b_hi] at h; linarith [h.2]⟩
          have hEv : F_u =ᶠ[nhds u] (fun _ => (0 : ℂ)) := by
            filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hnot] with t ht
            exact hFu_supp t ht
          exact contDiffAt_const.congr_of_eventuallyEq hEv
      have hK_eq_Fu : (∫ u in (-1 : ℝ)..1, K_mid u φ ρ) =
          ePhase (ρ * (P'.2 - P.2)) * ∫ u : ℝ, ePhase ((-ρ * D) * u) * F_u u := by
        rw [← integral_const_mul, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        have h1 : (∫ u : ℝ, ePhase (ρ * (P'.2 - P.2)) * (ePhase ((-ρ * D) * u) * F_u u)) =
            ∫ u in Ioc (-1 : ℝ) 1, ePhase (ρ * (P'.2 - P.2)) * (ePhase ((-ρ * D) * u) * F_u u) := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_).symm
          have hnot : u ∉ Icc a_lo b_hi := fun h => hu ⟨by dsimp [a_lo] at h; linarith [h.1],
            by dsimp [b_hi] at h; linarith [h.2]⟩
          simp [hFu_supp u hnot]
        rw [h1]
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
        by_cases hlt1 : u < 1
        · have hu_Ioo : u ∈ Ioo (-1 : ℝ) 1 := ⟨hu.1, hlt1⟩
          dsimp [K_mid, F_u]; rw [if_pos hu_Ioo]
          have hph : ePhase (ρ * ((P'.2 - P.2) - D * u)) =
              ePhase (ρ * (P'.2 - P.2)) * ePhase ((-ρ * D) * u) := by
            rw [← ePhase_add]; congr 1; ring
          rw [hph]; ring
        · have hu1 : u = 1 := le_antisymm hu.2 (not_lt.1 hlt1)
          subst hu1
          have hnot : (1 : ℝ) ∉ Icc a_lo b_hi := fun h => by dsimp [b_hi] at h; linarith [h.2]
          simp [K_mid, hχm_zero_out 1 hnot, hFu_supp 1 hnot]
      rw [hK_eq_Fu, norm_mul, ePhase_norm, one_mul]
      have hfreq_ne : (-ρ * D) ≠ 0 := mul_ne_zero (neg_ne_zero.2 hρ_pos.ne') hD_pos.ne'
      have hibp_u := ibp_ePhase_compact l hab hfreq_ne F_u hFu_cd hFu_supp
      -- Pointwise bound on `‖iteratedDeriv l F_u u‖` for `u ∈ [a_lo, b_hi]`!
      have hderiv_Fu : ∀ u ∈ Icc a_lo b_hi,
          ‖iteratedDeriv l F_u u‖ ≤ C_F * M * M' * (Real.sqrt (D / (1 - u))) ^ l := by
        intro u hu
        have hu_Ioo : u ∈ Ioo (-1 : ℝ) 1 :=
          ⟨by dsimp [a_lo] at hu; linarith [hu.1], by dsimp [b_hi] at hu; linarith [hu.2]⟩
        set s : ℝ := 1 - u
        have hs_pos : 0 < s := by dsimp [s]; linarith [hu_Ioo.2]
        have hs_lo : s₀ / 2 ≤ s := by dsimp [s, b_hi] at hu ⊢; linarith [hu.2]
        have hs_hi : s ≤ 2 := by dsimp [s, a_lo] at hu ⊢; linarith [hu.1]
        have h1pu_lo : (1 / 8 : ℝ) ≤ 1 + u := by dsimp [a_lo] at hu; linarith [hu.1]
        have h1u2_lo : s / 8 ≤ 1 - u ^ 2 := by
          have : 1 - u ^ 2 = s * (1 + u) := by dsimp [s]; ring
          nlinarith
        have h1u2_pos : 0 < 1 - u ^ 2 := by linarith
        set W : ℝ := Real.sqrt (D / s)
        have hW_pos : 0 < W := Real.sqrt_pos.2 (div_pos hD_pos hs_pos)
        have hW_ge1 : 1 ≤ W := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div hs_pos).2 (by linarith))
        have hinv_s_le_W : s⁻¹ ≤ 2 * W := by
          have h1 : s⁻¹ ≤ 2 * D := by
            have h1a : (2 * D)⁻¹ ≤ s := by
              have ha2 : (1 : ℝ) ≤ a ^ 2 := one_le_pow₀ ha1
              have : (2 * D)⁻¹ ≤ s₀ / 2 := by
                dsimp [s₀]; rw [div_div, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
              linarith
            rw [inv_le_comm₀ hs_pos (by positivity)]; exact h1a
          have hsq : (s⁻¹) ^ 2 ≤ (2 * W) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (div_nonneg hD_pos.le hs_pos.le), sq, div_eq_mul_inv]
            have h2 : s⁻¹ * s⁻¹ ≤ (2 * D) * s⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hs_pos.le)
            nlinarith [mul_nonneg hD_pos.le (inv_nonneg.2 hs_pos.le)]
          exact le_of_sq_le_sq hsq (by positivity)
        -- Helper: bound `iteratedDeriv m` of `χ_mid` at `u`
        have hχm_deriv : ∀ m ≤ l, ‖iteratedDeriv m χ_mid u‖ ≤ C_chi * W ^ m := by
          intro m hm
          let f1 : ℝ → ℝ := fun t => ψ₀ ((1 - t) / s₀)
          let f2 : ℝ → ℝ := fun t => ψ₀ (4 * (1 + t))
          have hf1_cd : ContDiff ℝ (∞ : WithTop ℕ∞) f1 :=
            hψ_cd.comp ((contDiff_const.sub contDiff_id).div_const s₀)
          have hf2_cd : ContDiff ℝ (∞ : WithTop ℕ∞) f2 :=
            hψ_cd.comp (contDiff_const.mul (contDiff_const.add contDiff_id))
          have hf1_bd : ∀ j ≤ m, ‖iteratedDeriv j f1 u‖ ≤ C_ψ * (2 * W) ^ j := by
            intro j hj
            have hlin : f1 = fun t => ψ₀ ((-s₀⁻¹) * t + s₀⁻¹) := by ext t; dsimp [f1]; ring_nf
            rw [hlin, iteratedDeriv_comp_affine j ψ₀ hψ_cd (-s₀⁻¹) s₀⁻¹ u]
            rcases j with _ | j'
            · simp only [pow_zero, one_mul, iteratedDeriv_zero, Real.norm_eq_abs]
              have h0 := hCψ 0 (Nat.zero_le l) ((-s₀⁻¹) * u + s₀⁻¹)
              simpa [iteratedDeriv_zero] using h0
            · by_cases hs_le_s0 : s ≤ s₀
              · rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos hs₀_pos]
                have hs0_inv : s₀⁻¹ ≤ 2 * W := (inv_anti₀ hs_pos hs_le_s0).trans hinv_s_le_W
                have h1 := hCψ (j' + 1) (hj.trans hm) ((-s₀⁻¹) * u + s₀⁻¹)
                calc (s₀⁻¹) ^ (j' + 1) * ‖iteratedDeriv (j' + 1) ψ₀ ((-s₀⁻¹) * u + s₀⁻¹)‖
                    ≤ (2 * W) ^ (j' + 1) * C_ψ :=
                      mul_le_mul (pow_le_pow_left₀ (by positivity) hs0_inv _) h1 (norm_nonneg _) (by positivity)
                  _ = C_ψ * (2 * W) ^ (j' + 1) := by ring
              · push Not at hs_le_s0
                have hgt1 : 1 < (-s₀⁻¹) * u + s₀⁻¹ := by
                  have : (-s₀⁻¹) * u + s₀⁻¹ = s / s₀ := by dsimp [s]; ring
                  rw [this, one_lt_div hs₀_pos]; exact hs_le_s0
                have hEv : ψ₀ =ᶠ[nhds ((-s₀⁻¹) * u + s₀⁻¹)] (fun _ => (1 : ℝ)) := by
                  filter_upwards [(isOpen_Ioi : IsOpen (Ioi (1 : ℝ))).mem_nhds hgt1] with y hy
                  exact hψ_one y (le_of_lt hy)
                rw [hEv.iteratedDeriv_eq (j' + 1)]; simp [iteratedDeriv_const]; positivity
          have hf2_bd : ∀ j ≤ m, ‖iteratedDeriv j f2 u‖ ≤ C_ψ * (4 * W) ^ j := by
            intro j hj
            have hlin : f2 = fun t => ψ₀ (4 * t + 4) := by ext t; dsimp [f2]; ring_nf
            rw [hlin, iteratedDeriv_comp_affine j ψ₀ hψ_cd 4 4 u, norm_mul, norm_pow,
              Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
            have h4W : (4 : ℝ) ≤ 4 * W := by linarith
            calc (4 : ℝ) ^ j * ‖iteratedDeriv j ψ₀ (4 * u + 4)‖
                ≤ (4 * W) ^ j * C_ψ :=
                  mul_le_mul (pow_le_pow_left₀ (by norm_num) h4W j) (hCψ j (hj.trans hm) _) (norm_nonneg _) (by positivity)
              _ = C_ψ * (4 * W) ^ j := by ring
          change ‖iteratedDeriv m (f1 * f2) u‖ ≤ _
          rw [iteratedDeriv_mul (hf1_cd.contDiffAt.of_le (by simp)) (hf2_cd.contDiffAt.of_le (by simp))]
          refine (norm_sum_le _ _).trans ?_
          have hsum_le : ∑ i ∈ Finset.range (m + 1),
              ‖(m.choose i : ℝ) * iteratedDeriv i f1 u * iteratedDeriv (m - i) f2 u‖ ≤
              ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (C_ψ ^ 2 * (4 : ℝ) ^ m * W ^ m) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_le : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
            rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
            have h1 := hf1_bd i hi_le
            have h2 := hf2_bd (m - i) (by omega)
            have h24 : (2 * W) ^ i ≤ (4 * W) ^ i := pow_le_pow_left₀ (by positivity) (by linarith) i
            calc (m.choose i : ℝ) * ‖iteratedDeriv i f1 u‖ * ‖iteratedDeriv (m - i) f2 u‖
                ≤ (m.choose i : ℝ) * (C_ψ * (4 * W) ^ i) * (C_ψ * (4 * W) ^ (m - i)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h24 hCψ_pos.le))
                    (Nat.cast_nonneg _)) h2 (norm_nonneg _) (by positivity)
              _ = (m.choose i : ℝ) * (C_ψ ^ 2 * ((4 * W) ^ i * (4 * W) ^ (m - i))) := by ring
              _ = (m.choose i : ℝ) * (C_ψ ^ 2 * (4 : ℝ) ^ m * W ^ m) := by
                  rw [← pow_add, Nat.add_sub_of_le hi_le, mul_pow]; ring
          refine hsum_le.trans ?_
          rw [← Finset.sum_mul]
          have hbin : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) = (2 : ℝ) ^ m := by
            exact_mod_cast Nat.sum_range_choose m
          rw [hbin]
          have h2le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ l := pow_le_pow_right₀ (by norm_num) hm
          have h4le : (4 : ℝ) ^ m ≤ (4 : ℝ) ^ l := pow_le_pow_right₀ (by norm_num) hm
          calc (2 : ℝ) ^ m * (C_ψ ^ 2 * (4 : ℝ) ^ m * W ^ m)
              ≤ (2 : ℝ) ^ l * (C_ψ ^ 2 * (4 : ℝ) ^ l * W ^ m) :=
                mul_le_mul h2le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4le (sq_nonneg _)) (by positivity))
                  (by positivity) (by positivity)
            _ = C_chi * W ^ m := by dsimp [C_chi]; ring
        -- Helper: bound `iteratedDeriv m` of `t ↦ h ρ (ωOf t φ)` and `t ↦ h' ρ (ωOf t φ)` via `norm_iteratedDeriv_comp_amp_le`
        have hω_deriv : ∀ m, 1 ≤ m → m ≤ l →
            A * ‖iteratedDeriv m (fun t : ℝ => ωOf t φ) u‖ ≤ (C_gamma * W) ^ m := by
          intro m hm1 hml
          let vφ : Space 3 := Real.cos φ • e₁ + Real.sin φ • e₂
          have hvφ_norm : ‖vφ‖ = 1 := by
            have hsq : ‖vφ‖ ^ 2 = 1 := by
              rw [← real_inner_self_eq_norm_sq]
              dsimp [vφ]
              simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
                real_inner_self_eq_norm_sq, h12, h21, norm_smul, Real.norm_eq_abs, he₁, he₂, mul_one, sq_abs]
              nlinarith [Real.cos_sq_add_sin_sq φ]
            nlinarith [norm_nonneg vφ]
          have hsq_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => Real.sqrt (1 - t ^ 2)) u :=
            (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt h1u2_pos.ne'
          have hsmul_vφ : iteratedDeriv m (fun t : ℝ => Real.sqrt (1 - t ^ 2) • vφ) u =
              iteratedDeriv m (fun t : ℝ => Real.sqrt (1 - t ^ 2)) u • vφ := by
            have hL := (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) vφ).iteratedFDeriv_comp_left
              hsq_cd (i := m) (by simp)
            rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
            have h1 := congr_arg (fun T => T (fun _ => (1 : ℝ))) hL
            simpa [Function.comp_def] using h1
          have hsmul_ω : iteratedDeriv m (fun t : ℝ => t • ω_star) u =
              (if m = 1 then ω_star else 0) := by
            have hL := (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ω_star).iteratedFDeriv_comp_left
              (contDiffAt_id (n := (∞ : WithTop ℕ∞)) (x := u)) (i := m) (by simp)
            have hid : iteratedDeriv m (fun t : ℝ => t • ω_star) u = iteratedDeriv m id u • ω_star := by
              have hfn : (fun t : ℝ => t • ω_star) = (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ω_star) ∘ id := by
                ext t; simp
              rw [hfn, iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
              have h1 := congr_arg (fun T => T (fun _ => (1 : ℝ))) hL
              simpa using h1
            rw [hid]
            rcases m with _ | m'
            · omega
            · rcases m' with _ | m''
              · simp
              · have hzero : iteratedDeriv (m'' + 2) (id : ℝ → ℝ) u = 0 := by
                  rw [show m'' + 2 = (m'' + 1) + 1 by omega, iteratedDeriv_succ',
                    show deriv (id : ℝ → ℝ) = fun _ => (1 : ℝ) from deriv_id'', iteratedDeriv_const]
                  simp
                rw [hzero, zero_smul]
                simp
          have hadd_eq : iteratedDeriv m (fun t : ℝ => ωOf t φ) u =
              iteratedDeriv m (fun t : ℝ => t • ω_star) u +
              iteratedDeriv m (fun t : ℝ => Real.sqrt (1 - t ^ 2) • vφ) u := by
            let g1 : ℝ → Space 3 := fun t => t • ω_star
            let g2 : ℝ → Space 3 := fun t => Real.sqrt (1 - t ^ 2) • vφ
            have hg1_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) g1 u := contDiffAt_id.smul contDiffAt_const
            have hg2_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) g2 u := hsq_cd.smul contDiffAt_const
            have h1 : (fun t : ℝ => ωOf t φ) = g1 + g2 := rfl
            rw [h1, iteratedDeriv_eq_iteratedFDeriv,
              iteratedFDeriv_add_apply (hg1_cd.of_le (by simp)) (hg2_cd.of_le (by simp))]
            simp only [ContinuousMultilinearMap.add_apply, iteratedDeriv_eq_iteratedFDeriv]
            rfl
          rw [hadd_eq, hsmul_ω, hsmul_vφ]
          have hnorm_ω_le : ‖(if m = 1 then ω_star else 0) +
              iteratedDeriv m (fun t : ℝ => Real.sqrt (1 - t ^ 2)) u • vφ‖ ≤
              (1 + C_sq * (1 - u ^ 2) ^ ((1 / 2 : ℝ) - (m : ℝ))) := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · split_ifs <;> simp [hω_norm]
            · rw [norm_smul, hvφ_norm, mul_one]
              exact hCsq m hm1 hml u hu_Ioo
          have h1u2_pow : (1 - u ^ 2) ^ ((1 / 2 : ℝ) - (m : ℝ)) ≤ (8 : ℝ) ^ m * s ^ ((1 / 2 : ℝ) - (m : ℝ)) := by
            have hexp_neg : (1 / 2 : ℝ) - (m : ℝ) ≤ 0 := by
              have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
              linarith
            have h1 := Real.rpow_le_rpow_of_nonpos (div_pos hs_pos (by norm_num)) h1u2_lo hexp_neg
            rw [Real.div_rpow hs_pos.le (by norm_num : (0 : ℝ) ≤ 8),
              div_eq_mul_inv (s ^ _), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8)] at h1
            have h8 : (8 : ℝ) ^ (-((1 / 2 : ℝ) - (m : ℝ))) ≤ (8 : ℝ) ^ m := by
              rw [← Real.rpow_natCast (8 : ℝ) m]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            calc (1 - u ^ 2) ^ ((1 / 2 : ℝ) - (m : ℝ))
                ≤ s ^ ((1 / 2 : ℝ) - (m : ℝ)) * (8 : ℝ) ^ (-((1 / 2 : ℝ) - (m : ℝ))) := h1
              _ ≤ s ^ ((1 / 2 : ℝ) - (m : ℝ)) * (8 : ℝ) ^ m := mul_le_mul_of_nonneg_left h8 (by positivity)
              _ = (8 : ℝ) ^ m * s ^ ((1 / 2 : ℝ) - (m : ℝ)) := by ring
          have hs_pow : A * s ^ ((1 / 2 : ℝ) - (m : ℝ)) ≤ (2 : ℝ) ^ m * W ^ m := by
            have hA_le : A ≤ Real.sqrt 2 * Real.sqrt D := by
              rw [← Real.sqrt_mul (by norm_num)]; exact hA_hi
            have hs_split : s ^ ((1 / 2 : ℝ) - (m : ℝ)) = (Real.sqrt s)⁻¹ * (s⁻¹) ^ (m - 1) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs_pos.le, ← Real.rpow_neg_one s,
                ← Real.rpow_natCast (s ^ (-1 : ℝ)) (m - 1), ← Real.rpow_mul hs_pos.le,
                ← Real.rpow_add hs_pos]
              congr 1; rw [Nat.cast_sub hm1]; push_cast; ring
            rw [hs_split]
            have hW_eq : Real.sqrt D * (Real.sqrt s)⁻¹ = W := by
              dsimp [W]; rw [Real.sqrt_div hD_pos.le, div_eq_mul_inv]
            have hsinv_pow : (s⁻¹) ^ (m - 1) ≤ (2 * W) ^ (m - 1) :=
              pow_le_pow_left₀ (by positivity) hinv_s_le_W (m - 1)
            have hsq2 : Real.sqrt 2 ≤ 2 := by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
            calc A * ((Real.sqrt s)⁻¹ * (s⁻¹) ^ (m - 1))
                ≤ (Real.sqrt 2 * Real.sqrt D) * ((Real.sqrt s)⁻¹ * (2 * W) ^ (m - 1)) :=
                  mul_le_mul hA_le (mul_le_mul_of_nonneg_left hsinv_pow (by positivity)) (by positivity) (by positivity)
              _ = Real.sqrt 2 * (Real.sqrt D * (Real.sqrt s)⁻¹) * ((2 : ℝ) ^ (m - 1) * W ^ (m - 1)) := by
                  rw [mul_pow]; ring
              _ = Real.sqrt 2 * (2 : ℝ) ^ (m - 1) * (W * W ^ (m - 1)) := by rw [hW_eq]; ring
              _ ≤ 2 * (2 : ℝ) ^ (m - 1) * (W * W ^ (m - 1)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq2 (by positivity)) (by positivity)
              _ = (2 : ℝ) ^ m * W ^ m := by
                  rw [← pow_succ' 2 (m - 1), ← pow_succ' W (m - 1), Nat.sub_add_cancel hm1]
          have hA_le_W : A ≤ 2 * W := by
            have hsq2 : Real.sqrt (2 * D) ≤ 2 * Real.sqrt (D / s) := by
              rw [show (2 : ℝ) * Real.sqrt (D / s) = Real.sqrt (4 * (D / s)) by
                rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
              refine Real.sqrt_le_sqrt ?_
              rw [mul_div_assoc', le_div_iff₀ hs_pos]; nlinarith
            exact hA_hi.trans hsq2
          have hA_le_Wm : A ≤ 2 * W ^ m := hA_le_W.trans (mul_le_mul_of_nonneg_left
            (by simpa using pow_le_pow_right₀ hW_ge1 hm1) (by norm_num))
          calc A * ‖(if m = 1 then ω_star else 0) +
                iteratedDeriv m (fun t : ℝ => Real.sqrt (1 - t ^ 2)) u • vφ‖
              ≤ A * (1 + C_sq * ((8 : ℝ) ^ m * s ^ ((1 / 2 : ℝ) - (m : ℝ)))) :=
                mul_le_mul_of_nonneg_left (hnorm_ω_le.trans (add_le_add le_rfl
                  (mul_le_mul_of_nonneg_left h1u2_pow hCsq_pos.le))) (by linarith)
            _ = A + C_sq * (8 : ℝ) ^ m * (A * s ^ ((1 / 2 : ℝ) - (m : ℝ))) := by ring
            _ ≤ 2 * W ^ m + C_sq * (8 : ℝ) ^ m * ((2 : ℝ) ^ m * W ^ m) :=
                add_le_add hA_le_Wm (mul_le_mul_of_nonneg_left hs_pow (by positivity))
            _ = (2 + C_sq * (16 : ℝ) ^ m) * W ^ m := by
                rw [show (16 : ℝ) ^ m = (8 : ℝ) ^ m * (2 : ℝ) ^ m by rw [← mul_pow]; norm_num]; ring
            _ ≤ C_gamma ^ m * W ^ m := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have h1 : 2 + C_sq * (16 : ℝ) ^ m ≤ (16 * (C_sq + 1)) ^ m := by
                  have hbase : 1 ≤ 16 * (C_sq + 1) := by linarith
                  have h16m : (16 : ℝ) ^ m * (C_sq + 1) ≤ (16 * (C_sq + 1)) ^ m := by
                    rw [mul_pow]
                    exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith) (by omega)) (by positivity)
                  have h2_le : (2 : ℝ) ≤ (16 : ℝ) ^ m := by
                    calc (2 : ℝ) ≤ (16 : ℝ) ^ 1 := by norm_num
                      _ ≤ (16 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm1
                  nlinarith
                exact h1.trans (pow_le_pow_left₀ (by positivity) (le_max_right _ _) m)
            _ = (C_gamma * W) ^ m := (mul_pow _ _ _).symm
        have hω_cd_Ioo : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => ωOf t φ) (Ioo (-1 : ℝ) 1) := by
          intro t ht
          have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
          exact ((contDiffAt_id.smul contDiffAt_const).add
            (((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt h1t2).smul contDiffAt_const)).contDiffWithinAt
        have hh_u : ∀ j ≤ l, ‖iteratedDeriv j (fun t : ℝ => h ρ (ωOf t φ)) u‖ ≤ C_amp_u * M * W ^ j := by
          intro j hj
          have h1 := norm_iteratedDeriv_comp_amp_le (J := l) (A := A) (M := M) (h := h)
            (by linarith) hM hh isOpen_Ioo (ρ := fun _ => ρ) (u := fun t => ωOf t φ)
            contDiffOn_const hω_cd_Ioo hj hu_Ioo (by positivity)
            (hωOf_sph u ⟨le_of_lt hu_Ioo.1, le_of_lt hu_Ioo.2⟩ φ)
            (fun m hm1 _ => by simp [iteratedDeriv_const, show m ≠ 0 by omega]; positivity)
            (fun m hm1 hmj => hω_deriv m hm1 (hmj.trans hj))
          have hfac : (j.factorial : ℝ) ≤ (l.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hj
          have h2le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ l := pow_le_pow_right₀ (by norm_num) hj
          have hCle : C_gamma ^ j ≤ C_gamma ^ l := pow_le_pow_right₀ (by linarith) hj
          rw [mul_pow] at h1
          calc ‖iteratedDeriv j (fun t : ℝ => h ρ (ωOf t φ)) u‖
              ≤ (j.factorial : ℝ) * (2 : ℝ) ^ j * M * (C_gamma ^ j * W ^ j) := h1
            _ = ((j.factorial : ℝ) * (2 : ℝ) ^ j * C_gamma ^ j) * M * W ^ j := by ring
            _ ≤ ((l.factorial : ℝ) * (2 : ℝ) ^ l * C_gamma ^ l) * M * W ^ j :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul (mul_le_mul hfac h2le (by positivity) (by positivity)) hCle (by positivity) (by positivity)) hM) (by positivity)
            _ = C_amp_u * M * W ^ j := rfl
        have hh'_u : ∀ j ≤ l, ‖iteratedDeriv j (fun t : ℝ => starRingEnd ℂ (h' ρ (ωOf t φ))) u‖ ≤ C_amp_u * M' * W ^ j := by
          intro j hj
          have hcd_h' : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => h' ρ (ωOf t φ)) (Ioo (-1 : ℝ) 1) :=
            hh'.2.comp_contDiffOn (contDiffOn_const.prodMk hω_cd_Ioo)
          rw [norm_iteratedDeriv_conj j (fun t : ℝ => h' ρ (ωOf t φ)) (Ioo (-1 : ℝ) 1) isOpen_Ioo hcd_h' u hu_Ioo]
          have h1 := norm_iteratedDeriv_comp_amp_le (J := l) (A := A) (M := M') (h := h')
            (by linarith) hM' hh' isOpen_Ioo (ρ := fun _ => ρ) (u := fun t => ωOf t φ)
            contDiffOn_const hω_cd_Ioo hj hu_Ioo (by positivity)
            (hωOf_sph u ⟨le_of_lt hu_Ioo.1, le_of_lt hu_Ioo.2⟩ φ)
            (fun m hm1 _ => by simp [iteratedDeriv_const, show m ≠ 0 by omega]; positivity)
            (fun m hm1 hmj => hω_deriv m hm1 (hmj.trans hj))
          have hfac : (j.factorial : ℝ) ≤ (l.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hj
          have h2le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ l := pow_le_pow_right₀ (by norm_num) hj
          have hCle : C_gamma ^ j ≤ C_gamma ^ l := pow_le_pow_right₀ (by linarith) hj
          rw [mul_pow] at h1
          calc ‖iteratedDeriv j (fun t : ℝ => h' ρ (ωOf t φ)) u‖
              ≤ (j.factorial : ℝ) * (2 : ℝ) ^ j * M' * (C_gamma ^ j * W ^ j) := h1
            _ = ((j.factorial : ℝ) * (2 : ℝ) ^ j * C_gamma ^ j) * M' * W ^ j := by ring
            _ ≤ ((l.factorial : ℝ) * (2 : ℝ) ^ l * C_gamma ^ l) * M' * W ^ j :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul (mul_le_mul hfac h2le (by positivity) (by positivity)) hCle (by positivity) (by positivity)) hM') (by positivity)
            _ = C_amp_u * M' * W ^ j := rfl
        -- Combine 3-factor Leibniz rule on `F_u =ᶠ[nhds u] (χ_mid * h) * conj(h')`
        have hEv_u : F_u =ᶠ[nhds u]
            ((fun t : ℝ => (χ_mid t : ℂ) * h ρ (ωOf t φ)) *
              (fun t : ℝ => starRingEnd ℂ (h' ρ (ωOf t φ)))) := by
          filter_upwards [isOpen_Ioo.mem_nhds hu_Ioo] with t ht
          dsimp [F_u]; rw [if_pos ht]
        rw [hEv_u.iteratedDeriv_eq l]
        have hχ_c_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => (χ_mid t : ℂ)) u :=
          Complex.ofRealCLM.contDiff.contDiffAt.comp u
            (((hψ_cd.comp ((contDiff_const.sub contDiff_id).div_const s₀)).mul
              (hψ_cd.comp (contDiff_const.mul (contDiff_const.add contDiff_id)))).contDiffAt)
        have hh_cd_u : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => h ρ (ωOf t φ)) u :=
          hh.2.contDiffAt.comp u (contDiffAt_const.prodMk (hω_cd_Ioo.contDiffAt (isOpen_Ioo.mem_nhds hu_Ioo)))
        have hh'_cd_u : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => starRingEnd ℂ (h' ρ (ωOf t φ))) u :=
          Complex.conjCLE.contDiff.contDiffAt.comp _
            (hh'.2.contDiffAt.comp u (contDiffAt_const.prodMk (hω_cd_Ioo.contDiffAt (isOpen_Ioo.mem_nhds hu_Ioo))))
        have hχh_bd : ∀ j ≤ l,
            ‖iteratedDeriv j (fun t : ℝ => (χ_mid t : ℂ) * h ρ (ωOf t φ)) u‖ ≤
              (2 : ℝ) ^ j * C_chi * C_amp_u * M * W ^ j := by
          intro j hj
          change ‖iteratedDeriv j ((fun t : ℝ => (χ_mid t : ℂ)) * (fun t : ℝ => h ρ (ωOf t φ))) u‖ ≤ _
          rw [iteratedDeriv_mul (hχ_c_cd.of_le (by simp)) (hh_cd_u.of_le (by simp))]
          refine (norm_sum_le _ _).trans ?_
          have hsum : ∑ i ∈ Finset.range (j + 1),
              ‖((j.choose i : ℕ) : ℂ) * iteratedDeriv i (fun t : ℝ => (χ_mid t : ℂ)) u *
                iteratedDeriv (j - i) (fun t : ℝ => h ρ (ωOf t φ)) u‖ ≤
              ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (C_chi * C_amp_u * M * W ^ j) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_le : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
            rw [norm_mul, norm_mul, Complex.norm_natCast]
            have hχ_ofReal : ‖iteratedDeriv i (fun t : ℝ => (χ_mid t : ℂ)) u‖ = ‖iteratedDeriv i χ_mid u‖ := by
              have hχm_cd : ContDiff ℝ (∞ : WithTop ℕ∞) χ_mid :=
                (hψ_cd.comp ((contDiff_const.sub contDiff_id).div_const s₀)).mul
                  (hψ_cd.comp (contDiff_const.mul (contDiff_const.add contDiff_id)))
              have hL := Complex.ofRealCLM.iteratedFDeriv_comp_left (f := χ_mid) (x := u) hχm_cd.contDiffAt (i := i) (by simp)
              rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
              have h1 := congr_arg (fun T => T (fun _ => (1 : ℝ))) hL
              change ‖(iteratedFDeriv ℝ i (Complex.ofRealCLM ∘ χ_mid) u) (fun _ => 1)‖ = _
              rw [show (iteratedFDeriv ℝ i (Complex.ofRealCLM ∘ χ_mid) u) (fun _ => 1) =
                ((iteratedFDeriv ℝ i χ_mid u (fun _ => 1) : ℝ) : ℂ) by simpa [Function.comp_def] using h1]
              exact Complex.norm_real _
            rw [hχ_ofReal]
            have h1 := hχm_deriv i (hi_le.trans hj)
            have h2 := hh_u (j - i) (by omega)
            calc (j.choose i : ℝ) * ‖iteratedDeriv i χ_mid u‖ * ‖iteratedDeriv (j - i) (fun t => h ρ (ωOf t φ)) u‖
                ≤ (j.choose i : ℝ) * (C_chi * W ^ i) * (C_amp_u * M * W ^ (j - i)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _) (by positivity)
              _ = (j.choose i : ℝ) * (C_chi * C_amp_u * M * (W ^ i * W ^ (j - i))) := by ring
              _ = (j.choose i : ℝ) * (C_chi * C_amp_u * M * W ^ j) := by rw [← pow_add, Nat.add_sub_of_le hi_le]
          refine hsum.trans ?_
          rw [← Finset.sum_mul]
          have hbin : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = (2 : ℝ) ^ j := by
            exact_mod_cast Nat.sum_range_choose j
          rw [hbin]; ring_nf; exact le_rfl
        rw [iteratedDeriv_mul ((hχ_c_cd.mul hh_cd_u).of_le (by simp)) (hh'_cd_u.of_le (by simp))]
        refine (norm_sum_le _ _).trans ?_
        have hsum : ∑ i ∈ Finset.range (l + 1),
            ‖((l.choose i : ℕ) : ℂ) * iteratedDeriv i (fun t : ℝ => (χ_mid t : ℂ) * h ρ (ωOf t φ)) u *
              iteratedDeriv (l - i) (fun t : ℝ => starRingEnd ℂ (h' ρ (ωOf t φ))) u‖ ≤
            ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * ((2 : ℝ) ^ l * C_chi * C_amp_u ^ 2 * M * M' * W ^ l) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi_le : i ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          have h1 := hχh_bd i hi_le
          have h2 := hh'_u (l - i) (by omega)
          have h2le : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ l := pow_le_pow_right₀ (by norm_num) hi_le
          calc (l.choose i : ℝ) * ‖iteratedDeriv i (fun t => (χ_mid t : ℂ) * h ρ (ωOf t φ)) u‖ *
                ‖iteratedDeriv (l - i) (fun t => starRingEnd ℂ (h' ρ (ωOf t φ))) u‖
              ≤ (l.choose i : ℝ) * ((2 : ℝ) ^ l * C_chi * C_amp_u * M * W ^ i) *
                  (C_amp_u * M' * W ^ (l - i)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2le
                    (by dsimp [C_chi]; positivity)) (by dsimp [C_amp_u]; positivity)) hM) (by positivity)))
                  (Nat.cast_nonneg _)) h2 (norm_nonneg _) (by positivity)
            _ = (l.choose i : ℝ) * ((2 : ℝ) ^ l * C_chi * C_amp_u ^ 2 * M * M' * (W ^ i * W ^ (l - i))) := by ring
            _ = (l.choose i : ℝ) * ((2 : ℝ) ^ l * C_chi * C_amp_u ^ 2 * M * M' * W ^ l) := by
                rw [← pow_add, Nat.add_sub_of_le hi_le]
        refine hsum.trans ?_
        rw [← Finset.sum_mul]
        have hbin : ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) = (2 : ℝ) ^ l := by
          exact_mod_cast Nat.sum_range_choose l
        rw [hbin]
        have h4l : (2 : ℝ) ^ l * (2 : ℝ) ^ l = (4 : ℝ) ^ l := by rw [← mul_pow]; norm_num
        exact le_of_eq (by
          calc (2 : ℝ) ^ l * ((2 : ℝ) ^ l * C_chi * C_amp_u ^ 2 * M * M' * W ^ l)
              = ((2 : ℝ) ^ l * (2 : ℝ) ^ l) * C_chi * C_amp_u ^ 2 * M * M' * W ^ l := by ring
            _ = C_F * M * M' * (Real.sqrt (D / (1 - u))) ^ l := by rw [h4l])
      -- Integrate `(1 - u)^{-l/2}` on `[a_lo, b_hi]` by FTC!
      have hint_s : (∫ u in a_lo..b_hi, (Real.sqrt (D / (1 - u))) ^ l) ≤
          D ^ ((l : ℝ) / 2) * (s₀ / 2) ^ (1 - (l : ℝ) / 2) / ((l : ℝ) / 2 - 1) := by
        have hrew : ∀ u ∈ uIcc a_lo b_hi,
            (Real.sqrt (D / (1 - u))) ^ l = D ^ ((l : ℝ) / 2) * (1 - u) ^ (-((l : ℝ) / 2)) := by
          intro u hu
          rw [uIcc_of_le hab] at hu
          have h1u : 0 < 1 - u := by dsimp [b_hi] at hu; linarith [hu.2]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((D / (1 - u)) ^ (1 / 2 : ℝ)) l,
            ← Real.rpow_mul (div_nonneg hD_pos.le h1u.le), Real.div_rpow hD_pos.le h1u.le,
            div_eq_mul_inv, ← Real.rpow_neg h1u.le]
          congr 1 <;> [congr 1; congr 1] <;> ring
        rw [intervalIntegral.integral_congr hrew, intervalIntegral.integral_const_mul]
        have hftc : (∫ u in a_lo..b_hi, (1 - u) ^ (-((l : ℝ) / 2))) =
            ((1 - b_hi) ^ (1 - (l : ℝ) / 2) - (1 - a_lo) ^ (1 - (l : ℝ) / 2)) / ((l : ℝ) / 2 - 1) := by
          let G : ℝ → ℝ := fun u => (1 - u) ^ (1 - (l : ℝ) / 2) / ((l : ℝ) / 2 - 1)
          have hG_deriv : ∀ u ∈ uIcc a_lo b_hi, HasDerivAt G ((1 - u) ^ (-((l : ℝ) / 2))) u := by
            intro u hu
            rw [uIcc_of_le hab] at hu
            have h1u : 0 < 1 - u := by dsimp [b_hi] at hu; linarith [hu.2]
            have hd1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
              simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
            have hd2 := hd1.rpow_const (p := 1 - (l : ℝ) / 2) (Or.inl h1u.ne')
            have hd3 := hd2.div_const ((l : ℝ) / 2 - 1)
            convert hd3 using 1
            have hexp : (1 - (l : ℝ) / 2) - 1 = -((l : ℝ) / 2) := by ring
            have h2l : (l : ℝ) - 2 ≠ 0 := by linarith
            rw [hexp]; field_simp [hl_half.ne', h2l]; ring
          have hcont : ContinuousOn (fun u : ℝ => (1 - u) ^ (-((l : ℝ) / 2))) (uIcc a_lo b_hi) := by
            rw [uIcc_of_le hab]
            exact ContinuousOn.rpow_const (continuous_const.sub continuous_id).continuousOn
              fun u hu => Or.inl (by dsimp [b_hi] at hu; linarith [hu.2])
          have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hcont.intervalIntegrable
          rw [h1]; dsimp [G]; ring
        rw [hftc, show 1 - b_hi = s₀ / 2 by dsimp [b_hi]; ring, mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hD_pos.le _)
        have hsub_le : (s₀ / 2) ^ (1 - (l : ℝ) / 2) - (1 - a_lo) ^ (1 - (l : ℝ) / 2) ≤ (s₀ / 2) ^ (1 - (l : ℝ) / 2) := by
          have ha_nn : (0 : ℝ) ≤ 1 - a_lo := by dsimp [a_lo]; norm_num
          have : 0 ≤ (1 - a_lo) ^ (1 - (l : ℝ) / 2) := Real.rpow_nonneg ha_nn _
          linarith
        exact div_le_div_of_nonneg_right hsub_le hl_half.le
      have hfreq_le : (2 * Real.pi * |-ρ * D|) ^ (-(l : ℤ)) ≤ (2 * Real.pi * c₀) ^ (-(l : ℤ)) * D ^ (-(l : ℤ)) := by
        rw [abs_mul, abs_neg, abs_of_pos hρ_pos, abs_of_pos hD_pos, ← mul_assoc, mul_zpow]
        refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg hD_pos.le _)
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos (by positivity) l)
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hρ.1 (by positivity)) l)
      have hint_Fu_le : ∫ u in a_lo..b_hi, ‖iteratedDeriv l F_u u‖ ≤
          C_F * M * M' * (D ^ ((l : ℝ) / 2) * (s₀ / 2) ^ (1 - (l : ℝ) / 2) / ((l : ℝ) / 2 - 1)) := by
        have hcontL : ContinuousOn (fun u => ‖iteratedDeriv l F_u u‖) (uIcc a_lo b_hi) :=
          (hFu_cd.continuous_iteratedDeriv l (by simp)).norm.continuousOn
        have hcontR : ContinuousOn (fun u => C_F * M * M' * (Real.sqrt (D / (1 - u))) ^ l) (uIcc a_lo b_hi) := by
          rw [uIcc_of_le hab]
          refine continuousOn_const.mul ((Real.continuous_sqrt.comp_continuousOn
            (continuousOn_const.div (continuous_const.sub continuous_id).continuousOn
              fun u hu => show 1 - u ≠ 0 by dsimp [b_hi] at hu; linarith [hu.2])).pow l)
        have hmono := intervalIntegral.integral_mono_on hab
          (hcontL.intervalIntegrable (μ := volume)) (hcontR.intervalIntegrable (μ := volume)) hderiv_Fu
        rw [intervalIntegral.integral_const_mul] at hmono
        exact hmono.trans (mul_le_mul_of_nonneg_left hint_s (by dsimp [C_F, C_chi, C_amp_u]; positivity))
      -- Combine powers of `D` and `a`: `D^{-l} * D^{l/2} * (a²/(2D))^{1 - l/2} = 2^{l/2 - 1} * D^{-1} * a^{2 - l}`!
      have hpow_comb : D ^ (-(l : ℤ)) * (D ^ ((l : ℝ) / 2) * (s₀ / 2) ^ (1 - (l : ℝ) / 2)) =
          (2 : ℝ) ^ ((l : ℝ) / 2 - 1) * D⁻¹ * a ^ (2 - (l : ℤ)) := by
        have ha_pos : 0 < a := by linarith
        have hs02 : s₀ / 2 = a ^ 2 / (2 * D) := by dsimp [s₀]; ring
        rw [hs02, Real.div_rpow (sq_nonneg a) (by positivity : (0 : ℝ) ≤ 2 * D),
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hD_pos.le,
          show (a ^ 2) ^ (1 - (l : ℝ) / 2) = a ^ (2 - (l : ℤ)) by
            rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha_pos.le, ← Real.rpow_intCast a (2 - (l : ℤ))]
            congr 1; push_cast; ring]
        rw [← Real.rpow_intCast D (-(l : ℤ)), div_eq_mul_inv (a ^ (2 - (l : ℤ))), mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg hD_pos.le,
          show -(1 - (l : ℝ) / 2) = (l : ℝ) / 2 - 1 by ring]
        have hD_alg : D ^ ((-(l : ℤ) : ℤ) : ℝ) * (D ^ ((l : ℝ) / 2) * D ^ ((l : ℝ) / 2 - 1)) = D⁻¹ := by
          rw [← Real.rpow_add hD_pos, ← Real.rpow_add hD_pos, ← Real.rpow_neg_one D]
          congr 1; push_cast; ring
        calc D ^ ((-(l : ℤ) : ℤ) : ℝ) * (D ^ ((l : ℝ) / 2) * (a ^ (2 - (l : ℤ)) * ((2 : ℝ) ^ ((l : ℝ) / 2 - 1) * D ^ ((l : ℝ) / 2 - 1))))
            = (2 : ℝ) ^ ((l : ℝ) / 2 - 1) * (D ^ ((-(l : ℤ) : ℤ) : ℝ) * (D ^ ((l : ℝ) / 2) * D ^ ((l : ℝ) / 2 - 1))) * a ^ (2 - (l : ℤ)) := by ring
          _ = (2 : ℝ) ^ ((l : ℝ) / 2 - 1) * D⁻¹ * a ^ (2 - (l : ℤ)) := by rw [hD_alg]
      calc ‖∫ u : ℝ, ePhase ((-ρ * D) * u) * F_u u‖
          ≤ (2 * Real.pi * |-ρ * D|) ^ (-(l : ℤ)) * ∫ u in a_lo..b_hi, ‖iteratedDeriv l F_u u‖ := hibp_u
        _ ≤ ((2 * Real.pi * c₀) ^ (-(l : ℤ)) * D ^ (-(l : ℤ))) *
              (C_F * M * M' * (D ^ ((l : ℝ) / 2) * (s₀ / 2) ^ (1 - (l : ℝ) / 2) / ((l : ℝ) / 2 - 1))) :=
            mul_le_mul hfreq_le hint_Fu_le
              (intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _)
              (by positivity)
        _ = (2 * Real.pi * c₀) ^ (-(l : ℤ)) * C_F * M * M' *
              (D ^ (-(l : ℤ)) * (D ^ ((l : ℝ) / 2) * (s₀ / 2) ^ (1 - (l : ℝ) / 2))) / ((l : ℝ) / 2 - 1) := by ring
        _ = (2 * Real.pi * c₀) ^ (-(l : ℤ)) * C_F *
              (2 : ℝ) ^ ((l : ℝ) / 2 - 1) / ((l : ℝ) / 2 - 1) * M * M' * D⁻¹ * a ^ (2 - (l : ℤ)) := by
            rw [hpow_comb]; ring
    -- Integrate `hinner_u` over `ρ ∈ [c₀, C₀]` and `φ ∈ [0, 2π]`
    let B_u : ℝ := (2 * Real.pi * c₀) ^ (-(l : ℤ)) * C_F *
      (2 : ℝ) ^ ((l : ℝ) / 2 - 1) / ((l : ℝ) / 2 - 1) * M * M' * D⁻¹ * a ^ (2 - (l : ℤ))
    have hρ_int : ∀ φ ∈ uIoc (0 : ℝ) (2 * Real.pi),
        ‖∫ ρ in c₀..C₀, ∫ u in (-1 : ℝ)..1, K_mid u φ ρ‖ ≤ (C₀ - c₀) * B_u := by
      intro φ _
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := c₀) (b := C₀) (C := B_u)
        (f := fun ρ => ∫ u in (-1 : ℝ)..1, K_mid u φ ρ)
        fun ρ hρ => hinner_u φ ρ (Ioc_subset_Icc_self (by rwa [uIoc_of_le hc₀C₀.le] at hρ))
      rw [abs_of_pos (sub_pos.2 hc₀C₀), mul_comm] at h1
      exact h1
    have hφ_int := intervalIntegral.norm_integral_le_of_norm_le_const hρ_int
    rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hφ_int
    refine hφ_int.trans (le_of_eq (by dsimp [B_u]; ring))
  -- Step 3: Combine all 3 pieces and multiply by `P.2 * P'.2`!
  have hsum_norm : ‖∫ u in (-1 : ℝ)..1, I_u u‖ ≤
      (2 * Real.pi) * s₀ * M_in +
      (2 * Real.pi) * 2 * (C₀ - c₀) * (2 : ℝ) ^ l * M * M' * (P'.2 / 2) ^ (-(l : ℤ)) +
      (2 * Real.pi) * (C₀ - c₀) * (2 * Real.pi * c₀) ^ (-(l : ℤ)) * C_F *
        (2 : ℝ) ^ ((l : ℝ) / 2 - 1) / ((l : ℝ) / 2 - 1) * M * M' * D⁻¹ * a ^ (2 - (l : ℤ)) := by
    rw [hsplit_u]
    calc ‖(∫ u in (-1 : ℝ)..1, (χ_near u : ℂ) * I_u u) +
            (∫ u in (-1 : ℝ)..1, (χ_anti u : ℂ) * I_u u) +
            (∫ u in (-1 : ℝ)..1, (χ_mid u : ℂ) * I_u u)‖
        ≤ ‖(∫ u in (-1 : ℝ)..1, (χ_near u : ℂ) * I_u u) +
            (∫ u in (-1 : ℝ)..1, (χ_anti u : ℂ) * I_u u)‖ +
          ‖∫ u in (-1 : ℝ)..1, (χ_mid u : ℂ) * I_u u‖ := norm_add_le _ _
      _ ≤ (‖∫ u in (-1 : ℝ)..1, (χ_near u : ℂ) * I_u u‖ +
            ‖∫ u in (-1 : ℝ)..1, (χ_anti u : ℂ) * I_u u‖) +
          ‖∫ u in (-1 : ℝ)..1, (χ_mid u : ℂ) * I_u u‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add hbd_near hbd_anti) hbd_mid
  have hP'D : P'.2 * D⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hD_pos]; linarith
  have hnear_tot : P.2 * P'.2 * ((2 * Real.pi) * s₀ * M_in) ≤ C_near * P.2 * (M_in * a ^ 2) := by
    have h1 : P'.2 * s₀ = (P'.2 * D⁻¹) * a ^ 2 := by dsimp [s₀]; ring
    calc P.2 * P'.2 * ((2 * Real.pi) * s₀ * M_in)
        = (2 * Real.pi) * P.2 * (P'.2 * s₀) * M_in := by ring
      _ = (2 * Real.pi) * P.2 * ((P'.2 * D⁻¹) * a ^ 2) * M_in := by rw [h1]
      _ ≤ (2 * Real.pi) * P.2 * (2 * a ^ 2) * M_in :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hP'D (sq_nonneg a)) (by positivity)) hMin
      _ = C_near * P.2 * (M_in * a ^ 2) := by dsimp [C_near]; ring
  have hanti_tot : P.2 * P'.2 * ((2 * Real.pi) * 2 * (C₀ - c₀) * (2 : ℝ) ^ l * M * M' * (P'.2 / 2) ^ (-(l : ℤ))) ≤
      C_anti * P.2 * (M * M' * a ^ (2 - (l : ℤ))) := by
    have hR_ge : a ^ 2 ≤ P'.2 := by
      have h1 : a ^ 2 ≤ D / 4 := by have := (div_le_iff₀ hD_pos).1 haD; linarith
      linarith
    have hR_pow : P'.2 * (P'.2 / 2) ^ (-(l : ℤ)) ≤ (2 : ℝ) ^ l * a ^ (2 - (l : ℤ)) := by
      rw [div_zpow, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_inv_eq_mul]
      have hR1 : P'.2 * (P'.2 ^ l)⁻¹ = (P'.2 ^ (l - 1))⁻¹ := by
        have hfac : P'.2 ^ l = P'.2 * P'.2 ^ (l - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [hfac, mul_inv, ← mul_assoc, mul_inv_cancel₀ hP'2.ne', one_mul]
      have ha_pow : (P'.2 ^ (l - 1))⁻¹ ≤ a ^ (2 - (l : ℤ)) := by
        have h1 : a ^ (l - 2) ≤ P'.2 ^ (l - 1) := by
          have ha_le : a ≤ P'.2 := le_trans (le_self_pow₀ ha1 (by norm_num : 2 ≠ 0)) hR_ge
          calc a ^ (l - 2) ≤ P'.2 ^ (l - 2) := pow_le_pow_left₀ (by linarith) ha_le _
            _ ≤ P'.2 ^ (l - 1) := pow_le_pow_right₀ (by linarith) (by omega)
        have h2 : a ^ (2 - (l : ℤ)) = (a ^ (l - 2))⁻¹ := by
          rw [show (2 - (l : ℤ)) = -((l - 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
        rw [h2]
        exact inv_anti₀ (pow_pos (by linarith) _) h1
      calc P'.2 * ((P'.2 ^ l)⁻¹ * (2 : ℝ) ^ l)
          = (2 : ℝ) ^ l * (P'.2 ^ (l - 1))⁻¹ := by rw [← hR1]; ring
        _ ≤ (2 : ℝ) ^ l * a ^ (2 - (l : ℤ)) := mul_le_mul_of_nonneg_left ha_pow (by positivity)
    calc P.2 * P'.2 * ((2 * Real.pi) * 2 * (C₀ - c₀) * (2 : ℝ) ^ l * M * M' * (P'.2 / 2) ^ (-(l : ℤ)))
        = (2 * Real.pi) * 2 * (C₀ - c₀) * (2 : ℝ) ^ l * P.2 * M * M' * (P'.2 * (P'.2 / 2) ^ (-(l : ℤ))) := by ring
      _ ≤ (2 * Real.pi) * 2 * (C₀ - c₀) * (2 : ℝ) ^ l * P.2 * M * M' * ((2 : ℝ) ^ l * a ^ (2 - (l : ℤ))) :=
          mul_le_mul_of_nonneg_left hR_pow (by have := sub_pos.2 hc₀C₀; positivity)
      _ ≤ C_anti * P.2 * (M * M' * a ^ (2 - (l : ℤ))) := by
          have h1 : (2 * Real.pi) * 2 * (C₀ - c₀) * (2 : ℝ) ^ l * P.2 * M * M' * ((2 : ℝ) ^ l * a ^ (2 - (l : ℤ))) =
              1 * ((2 * Real.pi) * 2 * (C₀ - c₀) * (2 : ℝ) ^ l * (2 : ℝ) ^ l * P.2 * (M * M' * a ^ (2 - (l : ℤ)))) := by ring
          have h2 : C_anti * P.2 * (M * M' * a ^ (2 - (l : ℤ))) =
              2 * ((2 * Real.pi) * 2 * (C₀ - c₀) * (2 : ℝ) ^ l * (2 : ℝ) ^ l * P.2 * (M * M' * a ^ (2 - (l : ℤ)))) := by
            dsimp [C_anti]; ring
          rw [h1, h2]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hmid_tot : P.2 * P'.2 * ((2 * Real.pi) * (C₀ - c₀) * (2 * Real.pi * c₀) ^ (-(l : ℤ)) * C_F *
      (2 : ℝ) ^ ((l : ℝ) / 2 - 1) / ((l : ℝ) / 2 - 1) * M * M' * D⁻¹ * a ^ (2 - (l : ℤ))) ≤
      C_mid * P.2 * (M * M' * a ^ (2 - (l : ℤ))) := by
    calc P.2 * P'.2 * ((2 * Real.pi) * (C₀ - c₀) * (2 * Real.pi * c₀) ^ (-(l : ℤ)) * C_F *
            (2 : ℝ) ^ ((l : ℝ) / 2 - 1) / ((l : ℝ) / 2 - 1) * M * M' * D⁻¹ * a ^ (2 - (l : ℤ)))
        = ((2 * Real.pi) * (C₀ - c₀) * (2 * Real.pi * c₀) ^ (-(l : ℤ)) * C_F *
            (2 : ℝ) ^ ((l : ℝ) / 2 - 1) / ((l : ℝ) / 2 - 1)) * P.2 * (P'.2 * D⁻¹) * (M * M' * a ^ (2 - (l : ℤ))) := by ring
      _ ≤ ((2 * Real.pi) * (C₀ - c₀) * (2 * Real.pi * c₀) ^ (-(l : ℤ)) * C_F *
            (2 : ℝ) ^ ((l : ℝ) / 2 - 1) / ((l : ℝ) / 2 - 1)) * P.2 * 2 * (M * M' * a ^ (2 - (l : ℤ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP'D (by
            have := sub_pos.2 hc₀C₀; dsimp [C_F, C_chi, C_amp_u]; positivity)) (by positivity)
      _ = C_mid * P.2 * (M * M' * a ^ (2 - (l : ℤ))) := by dsimp [C_mid]; ring
  calc P.2 * P'.2 * ‖∫ u in (-1 : ℝ)..1, I_u u‖
      ≤ P.2 * P'.2 * ((2 * Real.pi) * s₀ * M_in +
          (2 * Real.pi) * 2 * (C₀ - c₀) * (2 : ℝ) ^ l * M * M' * (P'.2 / 2) ^ (-(l : ℤ)) +
          (2 * Real.pi) * (C₀ - c₀) * (2 * Real.pi * c₀) ^ (-(l : ℤ)) * C_F *
            (2 : ℝ) ^ ((l : ℝ) / 2 - 1) / ((l : ℝ) / 2 - 1) * M * M' * D⁻¹ * a ^ (2 - (l : ℤ))) :=
        mul_le_mul_of_nonneg_left hsum_norm (mul_nonneg hP2.le hP'2.le)
    _ = P.2 * P'.2 * ((2 * Real.pi) * s₀ * M_in) +
        P.2 * P'.2 * ((2 * Real.pi) * 2 * (C₀ - c₀) * (2 : ℝ) ^ l * M * M' * (P'.2 / 2) ^ (-(l : ℤ))) +
        P.2 * P'.2 * ((2 * Real.pi) * (C₀ - c₀) * (2 * Real.pi * c₀) ^ (-(l : ℤ)) * C_F *
          (2 : ℝ) ^ ((l : ℝ) / 2 - 1) / ((l : ℝ) / 2 - 1) * M * M' * D⁻¹ * a ^ (2 - (l : ℤ))) := by ring
    _ ≤ C_near * P.2 * (M_in * a ^ 2) +
        C_anti * P.2 * (M * M' * a ^ (2 - (l : ℤ))) +
        C_mid * P.2 * (M * M' * a ^ (2 - (l : ℤ))) := add_le_add (add_le_add hnear_tot hanti_tot) hmid_tot
    _ ≤ C_shell * P.2 * (M_in * a ^ 2 + M * M' * a ^ (2 - (l : ℤ))) := by
        have h1 : 0 ≤ P.2 * (M_in * a ^ 2) := by positivity
        have h2 : 0 ≤ P.2 * (M * M' * a ^ (2 - (l : ℤ))) := by positivity
        have hle1 : C_near ≤ C_shell := by dsimp [C_shell]; linarith
        have hle2 : C_anti + C_mid ≤ C_shell := by dsimp [C_shell]; linarith
        calc C_near * P.2 * (M_in * a ^ 2) +
              C_anti * P.2 * (M * M' * a ^ (2 - (l : ℤ))) +
              C_mid * P.2 * (M * M' * a ^ (2 - (l : ℤ)))
            = C_near * (P.2 * (M_in * a ^ 2)) + (C_anti + C_mid) * (P.2 * (M * M' * a ^ (2 - (l : ℤ)))) := by ring
          _ ≤ C_shell * (P.2 * (M_in * a ^ 2)) + C_shell * (P.2 * (M * M' * a ^ (2 - (l : ℤ)))) :=
              add_le_add (mul_le_mul_of_nonneg_right hle1 h1) (mul_le_mul_of_nonneg_right hle2 h2)
          _ = C_shell * P.2 * (M_in * a ^ 2 + M * M' * a ^ (2 - (l : ℤ))) := by ring

/-- **Cross-Group Shell Bound (Mid-Shell `Δ`-Decay)**:
When `R'/2 ≤ D ≤ 2 R'` and `P.2 < R'/2`, `‖ipPolar (g_P[h]) (g_{P'}[h'])‖ ≤ C * P.2 * M * M' * (1 + |R' - P.2 - D|)^(-40)`. -/
lemma cross_group_ip_bound_shell_delta
    (hArch : ∀ (e₁ e₂ ν : Space 3),
      ‖e₁‖ = 1 → ‖e₂‖ = 1 → ‖ν‖ = 1 →
      inner ℝ e₁ e₂ = 0 → inner ℝ e₁ ν = 0 → inner ℝ e₂ ν = 0 →
      ∀ (f : Space 3 → ℂ), Continuous f →
        (∫ ω_sph : Metric.sphere (0 : Space 3) 1, f (ω_sph : Space 3) ∂(volume : Measure (Space 3)).toSphere) =
        ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          f (u • ν + Real.sqrt (1 - u ^ 2) • (Real.cos φ • e₁ + Real.sin φ • e₂)))
    (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀) :
    ∃ C_mid : ℝ, 0 < C_mid ∧
      ∀ (P P' : Param 3) (A M M' : ℝ) (h h' : ℝ → Space 3 → ℂ),
        0 < P.2 → 0 < P'.2 → P.2 < P'.2 / 2 →
        P'.2 / 2 ≤ ‖P'.1 - P.1‖ → ‖P'.1 - P.1‖ ≤ 2 * P'.2 →
        8 ≤ ‖P'.1 - P.1‖ →
        1 ≤ A → A ≤ Real.sqrt (2 * ‖P'.1 - P.1‖) →
        0 ≤ M → 0 ≤ M' →
        (∀ ρ, ρ ∉ Icc c₀ C₀ → ∀ u, h ρ u = 0) →
        (∀ ρ, ρ ∉ Icc c₀ C₀ → ∀ u, h' ρ u = 0) →
        HasAmpBoundJ 82 A M h → HasAmpBoundJ 82 A M' h' →
        ‖ipPolar (polarDensity P h) (polarDensity P' h')‖ ≤
          C_mid * P.2 * M * M' * (1 + |P'.2 - P.2 - ‖P'.1 - P.1‖|) ^ (-(40 : ℤ)) := by
  obtain ⟨C_sh, hCsh_pos, hSh⟩ := cross_group_ip_bound_shell_cutoff hArch 82 (by norm_num) c₀ C₀ hc₀ hc₀C₀
  let C_mid : ℝ := C_sh * ((C₀ - c₀ + 1) * (17 : ℝ) ^ 40 + (C₀ - c₀) * (2 : ℝ) ^ 81 * (2 : ℝ) ^ 40 + (12 : ℝ) ^ 40 * (2 : ℝ) ^ 40)
  have hlen : 0 < C₀ - c₀ := sub_pos.2 hc₀C₀
  refine ⟨C_mid, by dsimp [C_mid]; positivity, ?_⟩
  intro P P' A M M' h h' hP2 hP'2 hP_lt hD_lo hD_hi hD8 hA1 hA_hi hM hM' hh_supp hh'_supp hh hh'
  set D : ℝ := ‖P'.1 - P.1‖
  set Δ : ℝ := |P'.2 - P.2 - D|
  have hD_pos : 0 < D := by linarith
  by_cases hΔ16 : Δ ≤ 16
  · have htriv : ∀ w ∈ unitSphere 3,
        1 - inner ℝ w (D⁻¹ • (P.1 - P'.1)) ≤ (1 : ℝ) ^ 2 / D →
        ‖∫ ρ : ℝ, ePhase (ρ * ((P'.2 - P.2) + inner ℝ (P'.1 - P.1) w)) *
          h ρ w * starRingEnd ℂ (h' ρ w)‖ ≤ (C₀ - c₀) * M * M' := by
      intro w hw _
      have hrew : (∫ ρ : ℝ, ePhase (ρ * ((P'.2 - P.2) + inner ℝ (P'.1 - P.1) w)) *
          h ρ w * starRingEnd ℂ (h' ρ w)) =
          ∫ ρ in c₀..C₀, ePhase (ρ * ((P'.2 - P.2) + inner ℝ (P'.1 - P.1) w)) *
            h ρ w * starRingEnd ℂ (h' ρ w) := by
        rw [intervalIntegral.integral_of_le hc₀C₀.le, setIntegral_congr_set Ioc_ae_eq_Icc]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => by simp [hh_supp ρ hρ]).symm
      rw [hrew]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := c₀) (b := C₀) (C := M * M')
        (f := fun ρ => ePhase (ρ * ((P'.2 - P.2) + inner ℝ (P'.1 - P.1) w)) * h ρ w * starRingEnd ℂ (h' ρ w))
        fun ρ _ => by
          rw [norm_mul, norm_mul, ePhase_norm, one_mul, Complex.norm_conj]
          have h1a := norm_iteratedDeriv_rho_of_HasAmpBoundJ hh 0 (Nat.zero_le _) w hw ρ
          have h2a := norm_iteratedDeriv_rho_of_HasAmpBoundJ hh' 0 (Nat.zero_le _) w hw ρ
          simp only [iteratedDeriv_zero] at h1a h2a
          exact mul_le_mul h1a h2a (norm_nonneg _) hM
      rw [abs_of_pos hlen, mul_comm] at h1; linarith
    have h1 := hSh P P' A M M' 1 ((C₀ - c₀) * M * M') h h' hP2 hP'2 hP_lt hD_lo hD_hi hA1 hA_hi
      hM hM' (by positivity) le_rfl (by rw [one_pow, div_le_iff₀ hD_pos]; linarith)
      hh_supp hh'_supp hh hh' htriv
    have hinv17 : (1 : ℝ) ≤ (17 : ℝ) ^ 40 * (1 + Δ) ^ (-(40 : ℤ)) := by
      rw [zpow_neg, show (40 : ℤ) = ((40 : ℕ) : ℤ) from rfl, zpow_natCast,
        ← div_eq_mul_inv, one_le_div (pow_pos (by linarith [abs_nonneg (P'.2 - P.2 - D)]) 40)]
      exact pow_le_pow_left₀ (by linarith [abs_nonneg (P'.2 - P.2 - D)]) (by linarith) 40
    simp only [one_pow, one_zpow, mul_one] at h1
    calc ‖ipPolar (polarDensity P h) (polarDensity P' h')‖
        ≤ C_sh * P.2 * ((C₀ - c₀) * M * M' + M * M') := h1
      _ = C_sh * (C₀ - c₀ + 1) * P.2 * M * M' * 1 := by ring
      _ ≤ C_sh * (C₀ - c₀ + 1) * P.2 * M * M' * ((17 : ℝ) ^ 40 * (1 + Δ) ^ (-(40 : ℤ))) :=
          mul_le_mul_of_nonneg_left hinv17 (by positivity)
      _ ≤ C_mid * P.2 * M * M' * (1 + Δ) ^ (-(40 : ℤ)) := by
          have hC_le : C_sh * (C₀ - c₀ + 1) * (17 : ℝ) ^ 40 ≤ C_mid := by
            dsimp [C_mid]
            have hnn1 : 0 ≤ C_sh * ((C₀ - c₀) * (2 : ℝ) ^ 81 * (2 : ℝ) ^ 40 + (12 : ℝ) ^ 40 * (2 : ℝ) ^ 40) := by
              positivity
            linarith [show C_sh * ((C₀ - c₀ + 1) * (17 : ℝ) ^ 40 +
                (C₀ - c₀) * (2 : ℝ) ^ 81 * (2 : ℝ) ^ 40 + (12 : ℝ) ^ 40 * (2 : ℝ) ^ 40) =
              C_sh * (C₀ - c₀ + 1) * (17 : ℝ) ^ 40 +
                C_sh * ((C₀ - c₀) * (2 : ℝ) ^ 81 * (2 : ℝ) ^ 40 + (12 : ℝ) ^ 40 * (2 : ℝ) ^ 40) by ring]
          calc C_sh * (C₀ - c₀ + 1) * P.2 * M * M' * ((17 : ℝ) ^ 40 * (1 + Δ) ^ (-(40 : ℤ)))
              = (C_sh * (C₀ - c₀ + 1) * (17 : ℝ) ^ 40) * (P.2 * M * M' * (1 + Δ) ^ (-(40 : ℤ))) := by ring
            _ ≤ C_mid * (P.2 * M * M' * (1 + Δ) ^ (-(40 : ℤ))) :=
                mul_le_mul_of_nonneg_right hC_le (by positivity)
            _ = C_mid * P.2 * M * M' * (1 + Δ) ^ (-(40 : ℤ)) := by ring
  · push Not at hΔ16
    set a2 : ℝ := min (Δ / 2) (D / 4)
    have ha2_ge2 : 2 ≤ a2 := le_min (by linarith) (by linarith)
    set a : ℝ := Real.sqrt a2
    have ha1 : 1 ≤ a := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have ha_sq : a ^ 2 = a2 := Real.sq_sqrt (by linarith)
    have haD : a ^ 2 / D ≤ 1 / 4 := by
      rw [ha_sq, div_le_iff₀ hD_pos]; linarith [min_le_right (Δ / 2) (D / 4)]
    have hΔ_le_3D : Δ ≤ 3 * D := by
      dsimp [Δ]; rw [abs_le]; constructor <;> linarith
    have ha2_ge_Δ : Δ / 12 ≤ a2 := le_min (by linarith) (by linarith)
    -- On `1 - ⟨ω, ω_*⟩ ≤ a²/D`, `|(P'.2 - P.2) + ⟨P'.1 - P.1, ω⟩| ≥ Δ/2`, so 41-fold `ρ`-IBP bounds the integral!
    let M_in : ℝ := (C₀ - c₀) * (2 : ℝ) ^ 41 * M * M' * (Δ / 2) ^ (-(41 : ℤ))
    have hnear : ∀ w ∈ unitSphere 3,
        1 - inner ℝ w (D⁻¹ • (P.1 - P'.1)) ≤ a ^ 2 / D →
        ‖∫ ρ : ℝ, ePhase (ρ * ((P'.2 - P.2) + inner ℝ (P'.1 - P.1) w)) *
          h ρ w * starRingEnd ℂ (h' ρ w)‖ ≤ M_in := by
      intro w hw hcap
      let t : ℝ := (P'.2 - P.2) + inner ℝ (P'.1 - P.1) w
      have ht_eq : t = (P'.2 - P.2 - D) + D * (1 - inner ℝ w (D⁻¹ • (P.1 - P'.1))) := by
        dsimp [t]
        rw [real_inner_smul_right, real_inner_comm (P.1 - P'.1) w, inner_sub_left, inner_sub_left]
        field_simp [hD_pos.ne']; ring
      have hDcap : D * (1 - inner ℝ w (D⁻¹ • (P.1 - P'.1))) ≤ Δ / 2 := by
        have h1 := (mul_le_mul_of_nonneg_left hcap hD_pos.le)
        rw [mul_div_cancel₀ _ hD_pos.ne', ha_sq] at h1
        exact h1.trans (min_le_left _ _)
      have hDcap_nn : 0 ≤ D * (1 - inner ℝ w (D⁻¹ • (P.1 - P'.1))) := by
        have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
        have hst1 : ‖D⁻¹ • (P.1 - P'.1)‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hD_pos), norm_sub_rev,
            inv_mul_cancel₀ hD_pos.ne']
        have hcs : inner ℝ w (D⁻¹ • (P.1 - P'.1)) ≤ 1 := by
          have := (abs_le.1 (abs_real_inner_le_norm w (D⁻¹ • (P.1 - P'.1)))).2
          simpa [hw1, hst1] using this
        exact mul_nonneg hD_pos.le (by linarith)
      have ht_abs : Δ / 2 ≤ |t| := by
        rw [ht_eq]
        have htri := abs_sub_abs_le_abs_sub (P'.2 - P.2 - D) (-(D * (1 - inner ℝ w (D⁻¹ • (P.1 - P'.1)))))
        rw [sub_neg_eq_add, abs_neg, abs_of_nonneg hDcap_nn] at htri
        dsimp [Δ]; linarith
      have ht_ne : t ≠ 0 := fun h0 => by rw [h0, abs_zero] at ht_abs; linarith
      let f : ℝ → ℂ := fun ρ => h ρ w * starRingEnd ℂ (h' ρ w)
      have hf1_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ρ => h ρ w) :=
        hh.2.comp (contDiff_id.prodMk contDiff_const)
      have hf2_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ρ => h' ρ w) :=
        hh'.2.comp (contDiff_id.prodMk contDiff_const)
      have hf_cd : ContDiff ℝ (∞ : WithTop ℕ∞) f := hf1_cd.mul (Complex.conjCLE.contDiff.comp hf2_cd)
      have hf_supp : ∀ ρ, ρ ∉ Icc c₀ C₀ → f ρ = 0 := fun ρ hρ => by simp [f, hh_supp ρ hρ]
      have hrew : (∫ ρ : ℝ, ePhase (ρ * ((P'.2 - P.2) + inner ℝ (P'.1 - P.1) w)) *
          h ρ w * starRingEnd ℂ (h' ρ w)) = ∫ ρ : ℝ, ePhase (t * ρ) * f ρ :=
        integral_congr_ae (Filter.Eventually.of_forall fun ρ => by dsimp [t, f]; rw [mul_comm ρ, mul_assoc])
      rw [hrew]
      have hibp := ibp_ePhase_compact 41 hc₀C₀.le ht_ne f hf_cd hf_supp
      have hderiv_bd : ∀ ρ ∈ uIoc c₀ C₀, ‖iteratedDeriv 41 f ρ‖ ≤ (2 : ℝ) ^ 41 * M * M' := by
        intro ρ _
        have hleib := iteratedDeriv_mul (n := 41) (x := ρ)
          (hf1_cd.contDiffAt.of_le (by simp))
          ((Complex.conjCLE.contDiff.comp hf2_cd).contDiffAt.of_le (by simp))
        change ‖iteratedDeriv 41 ((fun ρ => h ρ w) * (Complex.conjCLE ∘ fun ρ => h' ρ w)) ρ‖ ≤ _
        rw [hleib]
        refine (norm_sum_le _ _).trans ?_
        have hsum_le : ∑ i ∈ Finset.range 42,
            ‖((Nat.choose 41 i : ℕ) : ℂ) * iteratedDeriv i (fun r => h r w) ρ *
              iteratedDeriv (41 - i) (Complex.conjCLE ∘ fun r => h' r w) ρ‖ ≤
            ∑ i ∈ Finset.range 42, (Nat.choose 41 i : ℝ) * (M * M') := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi_le : i ≤ 41 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          change (Nat.choose 41 i : ℝ) * ‖iteratedDeriv i (fun r => h r w) ρ‖ *
              ‖iteratedDeriv (41 - i) (fun r => starRingEnd ℂ (h' r w)) ρ‖ ≤ _
          rw [norm_iteratedDeriv_conj (41 - i) (fun r => h' r w) Set.univ isOpen_univ hf2_cd.contDiffOn ρ (Set.mem_univ _)]
          have h1 := norm_iteratedDeriv_rho_of_HasAmpBoundJ hh i (by omega) w hw ρ
          have h2 := norm_iteratedDeriv_rho_of_HasAmpBoundJ hh' (41 - i) (by omega) w hw ρ
          calc (Nat.choose 41 i : ℝ) * ‖iteratedDeriv i (fun r => h r w) ρ‖ *
                ‖iteratedDeriv (41 - i) (fun r => h' r w) ρ‖
              ≤ (Nat.choose 41 i : ℝ) * M * M' :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
                  (mul_nonneg (Nat.cast_nonneg _) hM)
            _ = (Nat.choose 41 i : ℝ) * (M * M') := by ring
        refine hsum_le.trans ?_
        rw [← Finset.sum_mul]
        have hbin : ∑ i ∈ Finset.range 42, (Nat.choose 41 i : ℝ) = (2 : ℝ) ^ 41 := by
          exact_mod_cast Nat.sum_range_choose 41
        rw [hbin]; ring_nf; exact le_rfl
      have hint_bd : ∫ ρ in c₀..C₀, ‖iteratedDeriv 41 f ρ‖ ≤ (2 : ℝ) ^ 41 * M * M' * (C₀ - c₀) := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := c₀) (b := C₀)
          (C := (2 : ℝ) ^ 41 * M * M') (f := fun ρ => ‖iteratedDeriv 41 f ρ‖)
          (fun ρ hρ => by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hderiv_bd ρ hρ)
        rw [Real.norm_eq_abs, abs_of_nonneg (intervalIntegral.integral_nonneg hc₀C₀.le fun _ _ => norm_nonneg _),
          abs_of_nonneg (sub_nonneg.2 hc₀C₀.le)] at h1
        exact h1
      have h2pi_ge : Δ / 2 ≤ 2 * Real.pi * |t| := by nlinarith [Real.pi_gt_three]
      have hpow_le : (2 * Real.pi * |t|) ^ (-(41 : ℤ)) ≤ (Δ / 2) ^ (-(41 : ℤ)) := by
        rw [zpow_neg, zpow_neg, show (41 : ℤ) = ((41 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos (by linarith) 41) (pow_le_pow_left₀ (by linarith) h2pi_ge 41)
      calc ‖∫ ρ : ℝ, ePhase (t * ρ) * f ρ‖
          ≤ (2 * Real.pi * |t|) ^ (-(41 : ℤ)) * ∫ ρ in c₀..C₀, ‖iteratedDeriv 41 f ρ‖ := hibp
        _ ≤ (Δ / 2) ^ (-(41 : ℤ)) * ((2 : ℝ) ^ 41 * M * M' * (C₀ - c₀)) :=
            mul_le_mul hpow_le hint_bd
              (intervalIntegral.integral_nonneg hc₀C₀.le fun _ _ => norm_nonneg _) (by positivity)
        _ = M_in := by dsimp [M_in]; ring
    have h1 := hSh P P' A M M' a M_in h h' hP2 hP'2 hP_lt hD_lo hD_hi hA1 hA_hi
      hM hM' (by dsimp [M_in]; positivity) ha1 haD hh_supp hh'_supp hh hh' hnear
    have hΔ_inv : Δ ^ (-(40 : ℤ)) ≤ (2 : ℝ) ^ 40 * (1 + Δ) ^ (-(40 : ℤ)) := by
      have h1d : 1 + Δ ≤ 2 * Δ := by linarith
      rw [zpow_neg, zpow_neg, show (40 : ℤ) = ((40 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast,
        ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (pow_pos (by linarith) 40) (pow_pos (by linarith) 40)]
      have hpow := pow_le_pow_left₀ (by linarith) h1d 40
      rw [mul_pow] at hpow; linarith
    have hterm1 : M_in * a ^ 2 ≤ (C₀ - c₀) * (2 : ℝ) ^ 81 * (2 : ℝ) ^ 40 * M * M' * (1 + Δ) ^ (-(40 : ℤ)) := by
      rw [ha_sq]
      have ha2_le : a2 ≤ Δ / 2 := min_le_left _ _
      have hpow40 : (Δ / 2) ^ (-(41 : ℤ)) * (Δ / 2) = (2 : ℝ) ^ 40 * Δ ^ (-(40 : ℤ)) := by
        have h41 : (Δ / 2) ^ (-(41 : ℤ)) = (2 : ℝ) ^ 41 / Δ ^ 41 := by
          rw [div_zpow, zpow_neg, zpow_neg, show (41 : ℤ) = ((41 : ℕ) : ℤ) from rfl,
            zpow_natCast, zpow_natCast, div_inv_eq_mul, inv_mul_eq_div]
        have h40 : Δ ^ (-(40 : ℤ)) = (Δ ^ 40)⁻¹ := by
          rw [zpow_neg, show (40 : ℤ) = ((40 : ℕ) : ℤ) from rfl, zpow_natCast]
        have hΔ0 : Δ ≠ 0 := by linarith
        rw [h41, h40, show Δ ^ 41 = Δ ^ 40 * Δ by ring, show (2 : ℝ) ^ 41 = (2 : ℝ) ^ 40 * 2 by ring]
        field_simp [hΔ0]
      calc M_in * a2 ≤ M_in * (Δ / 2) := mul_le_mul_of_nonneg_left ha2_le (by dsimp [M_in]; positivity)
        _ = (C₀ - c₀) * (2 : ℝ) ^ 41 * M * M' * ((Δ / 2) ^ (-(41 : ℤ)) * (Δ / 2)) := by dsimp [M_in]; ring
        _ = (C₀ - c₀) * (2 : ℝ) ^ 81 * M * M' * Δ ^ (-(40 : ℤ)) := by rw [hpow40]; ring
        _ ≤ (C₀ - c₀) * (2 : ℝ) ^ 81 * M * M' * ((2 : ℝ) ^ 40 * (1 + Δ) ^ (-(40 : ℤ))) :=
            mul_le_mul_of_nonneg_left hΔ_inv (by positivity)
        _ = (C₀ - c₀) * (2 : ℝ) ^ 81 * (2 : ℝ) ^ 40 * M * M' * (1 + Δ) ^ (-(40 : ℤ)) := by ring
    have hterm2 : M * M' * a ^ (2 - (82 : ℤ)) ≤ (12 : ℝ) ^ 40 * (2 : ℝ) ^ 40 * M * M' * (1 + Δ) ^ (-(40 : ℤ)) := by
      have ha80 : a ^ (2 - (82 : ℤ)) = a2 ^ (-(40 : ℤ)) := by
        rw [show (2 - (82 : ℤ)) = -((80 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_neg,
          show (40 : ℤ) = ((40 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast,
          show a ^ 80 = (a ^ 2) ^ 40 by ring, ha_sq]
      have ha2_40 : a2 ^ (-(40 : ℤ)) ≤ (12 : ℝ) ^ 40 * Δ ^ (-(40 : ℤ)) := by
        rw [zpow_neg, zpow_neg, show (40 : ℤ) = ((40 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast]
        have h1 := inv_anti₀ (pow_pos (by linarith : 0 < Δ / 12) 40) (pow_le_pow_left₀ (by linarith) ha2_ge_Δ 40)
        rw [div_pow, inv_div, div_eq_mul_inv] at h1
        exact h1
      rw [ha80]
      calc M * M' * a2 ^ (-(40 : ℤ))
          ≤ M * M' * ((12 : ℝ) ^ 40 * Δ ^ (-(40 : ℤ))) := mul_le_mul_of_nonneg_left ha2_40 (mul_nonneg hM hM')
        _ ≤ M * M' * ((12 : ℝ) ^ 40 * ((2 : ℝ) ^ 40 * (1 + Δ) ^ (-(40 : ℤ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΔ_inv (by positivity)) (mul_nonneg hM hM')
        _ = (12 : ℝ) ^ 40 * (2 : ℝ) ^ 40 * M * M' * (1 + Δ) ^ (-(40 : ℤ)) := by ring
    refine h1.trans ?_
    calc C_sh * P.2 * (M_in * a ^ 2 + M * M' * a ^ (2 - (82 : ℤ)))
        ≤ C_sh * P.2 * ((C₀ - c₀) * (2 : ℝ) ^ 81 * (2 : ℝ) ^ 40 * M * M' * (1 + Δ) ^ (-(40 : ℤ)) +
            (12 : ℝ) ^ 40 * (2 : ℝ) ^ 40 * M * M' * (1 + Δ) ^ (-(40 : ℤ))) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
      _ ≤ C_mid * P.2 * M * M' * (1 + Δ) ^ (-(40 : ℤ)) := by
          have hC_le : C_sh * ((C₀ - c₀) * (2 : ℝ) ^ 81 * (2 : ℝ) ^ 40 + (12 : ℝ) ^ 40 * (2 : ℝ) ^ 40) ≤ C_mid := by
            dsimp [C_mid]
            have hnn1 : 0 ≤ C_sh * ((C₀ - c₀ + 1) * (17 : ℝ) ^ 40) := by positivity
            linarith [show C_sh * ((C₀ - c₀ + 1) * (17 : ℝ) ^ 40 +
                (C₀ - c₀) * (2 : ℝ) ^ 81 * (2 : ℝ) ^ 40 + (12 : ℝ) ^ 40 * (2 : ℝ) ^ 40) =
              C_sh * ((C₀ - c₀ + 1) * (17 : ℝ) ^ 40) +
                C_sh * ((C₀ - c₀) * (2 : ℝ) ^ 81 * (2 : ℝ) ^ 40 + (12 : ℝ) ^ 40 * (2 : ℝ) ^ 40) by ring]
          calc C_sh * P.2 * ((C₀ - c₀) * (2 : ℝ) ^ 81 * (2 : ℝ) ^ 40 * M * M' * (1 + Δ) ^ (-(40 : ℤ)) +
                (12 : ℝ) ^ 40 * (2 : ℝ) ^ 40 * M * M' * (1 + Δ) ^ (-(40 : ℤ)))
              = (C_sh * ((C₀ - c₀) * (2 : ℝ) ^ 81 * (2 : ℝ) ^ 40 + (12 : ℝ) ^ 40 * (2 : ℝ) ^ 40)) *
                  (P.2 * M * M' * (1 + Δ) ^ (-(40 : ℤ))) := by ring
            _ ≤ C_mid * (P.2 * M * M' * (1 + Δ) ^ (-(40 : ℤ))) :=
                mul_le_mul_of_nonneg_right hC_le (by positivity)
            _ = C_mid * P.2 * M * M' * (1 + Δ) ^ (-(40 : ℤ)) := by ring

/-- **Cross-Group Shell Bound (Near-Shell Killed Cap)**:
When `R'/2 ≤ D ≤ 2 R'`, `T ≥ 100`, `T^8 ≤ R'`, and `‖h ρ ω‖ ≤ M_kill` on the cap
`‖ω - (P.1 - P'.1)/D‖ ≤ 2 T / √D`:
`‖ipPolar (g_P[h]) (g_{P'}[h'])‖ ≤ C_kill * P.2 * (M_kill * M' * T² + M * M' * T^(-14))`. -/
lemma cross_group_ip_bound_shell_killed
    (hArch : ∀ (e₁ e₂ ν : Space 3),
      ‖e₁‖ = 1 → ‖e₂‖ = 1 → ‖ν‖ = 1 →
      inner ℝ e₁ e₂ = 0 → inner ℝ e₁ ν = 0 → inner ℝ e₂ ν = 0 →
      ∀ (f : Space 3 → ℂ), Continuous f →
        (∫ ω_sph : Metric.sphere (0 : Space 3) 1, f (ω_sph : Space 3) ∂(volume : Measure (Space 3)).toSphere) =
        ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          f (u • ν + Real.sqrt (1 - u ^ 2) • (Real.cos φ • e₁ + Real.sin φ • e₂)))
    (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀) :
    ∃ C_near : ℝ, 0 < C_near ∧
      ∀ (T : ℝ) (P P' : Param 3) (A M M' M_kill : ℝ) (h h' : ℝ → Space 3 → ℂ),
        100 ≤ T → T ^ 8 ≤ P'.2 →
        0 < P.2 → P.2 < T →
        P'.2 / 2 ≤ ‖P'.1 - P.1‖ → ‖P'.1 - P.1‖ ≤ 2 * P'.2 →
        1 ≤ A → A ≤ Real.sqrt (2 * ‖P'.1 - P.1‖) →
        0 ≤ M → 0 ≤ M' → 0 ≤ M_kill →
        (∀ ρ, ρ ∉ Icc c₀ C₀ → ∀ u, h ρ u = 0) →
        (∀ ρ, ρ ∉ Icc c₀ C₀ → ∀ u, h' ρ u = 0) →
        HasAmpBoundJ 16 A M h → HasAmpBoundJ 16 A M' h' →
        (∀ ρ, ∀ w ∈ unitSphere 3,
          ‖w - ‖P'.1 - P.1‖⁻¹ • (P.1 - P'.1)‖ ≤ 2 * T / Real.sqrt ‖P'.1 - P.1‖ →
          ‖h ρ w‖ ≤ M_kill) →
        ‖ipPolar (polarDensity P h) (polarDensity P' h')‖ ≤
          C_near * P.2 * (M_kill * M' * T ^ 2 + M * M' * T ^ (-(14 : ℤ))) := by
  obtain ⟨C_sh, hCsh_pos, hSh⟩ := cross_group_ip_bound_shell_cutoff hArch 16 (by norm_num) c₀ C₀ hc₀ hc₀C₀
  have hlen : 0 < C₀ - c₀ := sub_pos.2 hc₀C₀
  refine ⟨C_sh * max (C₀ - c₀) 1, by positivity, ?_⟩
  intro T P P' A M M' M_kill h h' hT hR' hP2 hPT hD_lo hD_hi hA1 hA_hi hM hM' hMkill
    hh_supp hh'_supp hh hh' hkill
  set D : ℝ := ‖P'.1 - P.1‖
  have hT_pos : 0 < T := by linarith
  have hP'2 : 0 < P'.2 := lt_of_lt_of_le (pow_pos hT_pos 8) hR'
  have hD_pos : 0 < D := by linarith
  have hP_lt : P.2 < P'.2 / 2 := by
    have h1 : 2 * T ≤ T ^ 8 := by
      have h2 : T ≤ T ^ 7 := le_self_pow₀ (by linarith) (by norm_num)
      have h3 : 2 ≤ T := by linarith
      nlinarith [show T * T ^ 7 = T ^ 8 by ring]
    linarith
  have hTD : T ^ 2 / D ≤ 1 / 4 := by
    rw [div_le_iff₀ hD_pos]
    have h1 : 8 * T ^ 2 ≤ T ^ 8 := by
      have h2 : (8 : ℝ) ≤ T ^ 6 := by
        calc (8 : ℝ) ≤ (2 : ℝ) ^ 6 := by norm_num
          _ ≤ T ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith) 6
      nlinarith [sq_nonneg T, show T ^ 2 * T ^ 6 = T ^ 8 by ring]
    linarith
  have hnear : ∀ w ∈ unitSphere 3,
      1 - inner ℝ w (D⁻¹ • (P.1 - P'.1)) ≤ T ^ 2 / D →
      ‖∫ ρ : ℝ, ePhase (ρ * ((P'.2 - P.2) + inner ℝ (P'.1 - P.1) w)) *
        h ρ w * starRingEnd ℂ (h' ρ w)‖ ≤ (C₀ - c₀) * M_kill * M' := by
    intro w hw hcap
    have hdist : ‖w - D⁻¹ • (P.1 - P'.1)‖ ≤ 2 * T / Real.sqrt D := by
      have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
      have hst1 : ‖D⁻¹ • (P.1 - P'.1)‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hD_pos), norm_sub_rev,
          inv_mul_cancel₀ hD_pos.ne']
      have hsq : ‖w - D⁻¹ • (P.1 - P'.1)‖ ^ 2 ≤ (2 * T / Real.sqrt D) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hw1, hst1,
          real_inner_comm (D⁻¹ • (P.1 - P'.1)) w, div_pow, Real.sq_sqrt hD_pos.le, mul_pow]
        have h1 : 2 * (1 - inner ℝ w (D⁻¹ • (P.1 - P'.1))) ≤ 2 * (T ^ 2 / D) :=
          mul_le_mul_of_nonneg_left hcap (by norm_num)
        have h2 : 2 * (T ^ 2 / D) ≤ 2 ^ 2 * T ^ 2 / D := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg T]) hD_pos.le
        have hcomm := real_inner_comm w (D⁻¹ • (P.1 - P'.1))
        linarith
      exact le_of_sq_le_sq hsq (by positivity)
    have hrew : (∫ ρ : ℝ, ePhase (ρ * ((P'.2 - P.2) + inner ℝ (P'.1 - P.1) w)) *
        h ρ w * starRingEnd ℂ (h' ρ w)) =
        ∫ ρ in c₀..C₀, ePhase (ρ * ((P'.2 - P.2) + inner ℝ (P'.1 - P.1) w)) *
          h ρ w * starRingEnd ℂ (h' ρ w) := by
      rw [intervalIntegral.integral_of_le hc₀C₀.le, setIntegral_congr_set Ioc_ae_eq_Icc]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => by simp [hh_supp ρ hρ]).symm
    rw [hrew]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := c₀) (b := C₀) (C := M_kill * M')
      (f := fun ρ => ePhase (ρ * ((P'.2 - P.2) + inner ℝ (P'.1 - P.1) w)) * h ρ w * starRingEnd ℂ (h' ρ w))
      fun ρ _ => by
        rw [norm_mul, norm_mul, ePhase_norm, one_mul, Complex.norm_conj]
        have h1a := hkill ρ w hw hdist
        have h2a := norm_iteratedDeriv_rho_of_HasAmpBoundJ hh' 0 (Nat.zero_le _) w hw ρ
        simp only [iteratedDeriv_zero] at h2a
        exact mul_le_mul h1a h2a (norm_nonneg _) hMkill
    rw [abs_of_pos hlen, mul_comm] at h1; linarith
  have h1 := hSh P P' A M M' T ((C₀ - c₀) * M_kill * M') h h' hP2 hP'2 hP_lt hD_lo hD_hi hA1 hA_hi
    hM hM' (by positivity) (by linarith) hTD hh_supp hh'_supp hh hh' hnear
  refine h1.trans ?_
  have h216 : (2 - ((16 : ℕ) : ℤ)) = -(14 : ℤ) := by norm_num
  rw [h216]
  calc C_sh * P.2 * ((C₀ - c₀) * M_kill * M' * T ^ 2 + M * M' * T ^ (-(14 : ℤ)))
      ≤ C_sh * P.2 * (max (C₀ - c₀) 1 * (M_kill * M' * T ^ 2) + max (C₀ - c₀) 1 * (M * M' * T ^ (-(14 : ℤ)))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · calc (C₀ - c₀) * M_kill * M' * T ^ 2 = (C₀ - c₀) * (M_kill * M' * T ^ 2) := by ring
            _ ≤ max (C₀ - c₀) 1 * (M_kill * M' * T ^ 2) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        · calc M * M' * T ^ (-(14 : ℤ)) = 1 * (M * M' * T ^ (-(14 : ℤ))) := (one_mul _).symm
            _ ≤ max (C₀ - c₀) 1 * (M * M' * T ^ (-(14 : ℤ))) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ = C_sh * max (C₀ - c₀) 1 * P.2 * (M_kill * M' * T ^ 2 + M * M' * T ^ (-(14 : ℤ))) := by ring

end

end ZeroLossLocalSmoothing.Proofs.Assembly3DProp63IP
