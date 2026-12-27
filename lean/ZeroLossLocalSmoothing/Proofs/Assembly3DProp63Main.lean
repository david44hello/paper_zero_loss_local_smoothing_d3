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

namespace ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Main

noncomputable section

/-! ### Module B4: Step 1–4 Algebraic & Combinatorial Assembly Helpers for Proposition 6.3 -/

def HasAmpBoundJ (J : ℕ) (A C : ℝ) (h : ℝ → Space 3 → ℂ) : Prop :=
  (∀ a b : ℕ, a + b ≤ J → ∀ ρ : ℝ, ∀ u : Space 3, u ∈ unitSphere 3 →
    ‖iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) u) ρ‖ ≤ C * A ^ b) ∧
  ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h p.1 p.2)

/-- **Uniform Product-of-Multipliers Derivative Bound** (Step 2):
If each `m_s : Space 3 → ℂ` satisfies `|m_s u| ≤ 1` and `‖D^j m_s u‖ ≤ C_m * A_s^j` for `1 ≤ j ≤ J₀`
(with `C_m ≥ 1`, `A_s ≥ 0`), then for EVERY finite index set `I` and EVERY `b ≤ J₀`:
`‖iteratedFDeriv ℝ b (fun u => ∏ s ∈ I, m_s u) u‖ ≤ C_m ^ b * (∑ s ∈ I, A_s) ^ b`! -/
lemma finset_prod_iteratedFDeriv_le {ι : Type*} [DecidableEq ι]
    (J₀ : ℕ) (C_m : ℝ) (hCm : 1 ≤ C_m)
    (m_fn : ι → Space 3 → ℂ) (A_fn : ι → ℝ)
    (hA_nn : ∀ s, 0 ≤ A_fn s)
    (hm_cd : ∀ s, ContDiff ℝ (∞ : WithTop ℕ∞) (m_fn s))
    (u : Space 3)
    (hm0 : ∀ s, ‖m_fn s u‖ ≤ 1)
    (hm_d : ∀ s, ∀ j ≤ J₀, 1 ≤ j → ‖iteratedFDeriv ℝ j (m_fn s) u‖ ≤ C_m * A_fn s ^ j) :
    ∀ (I : Finset ι), ∀ b ≤ J₀,
      ‖iteratedFDeriv ℝ b (fun y => ∏ s ∈ I, m_fn s y) u‖ ≤ C_m ^ b * (∑ s ∈ I, A_fn s) ^ b := by
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro b _
    rcases b with _ | k
    · simp [norm_iteratedFDeriv_zero]
    · simp only [Finset.prod_empty, Finset.sum_empty]
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]
      positivity
  | insert s₀ I' hs₀ ih =>
    intro b hb
    have hprod_eq : (fun y : Space 3 => ∏ s ∈ insert s₀ I', m_fn s y) =
        fun y => m_fn s₀ y * ∏ s ∈ I', m_fn s y := by
      ext y; exact Finset.prod_insert hs₀
    have hI'_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : Space 3 => ∏ s ∈ I', m_fn s y) := by
      clear hs₀ ih hprod_eq
      induction I' using Finset.induction_on with
      | empty => simpa using (contDiff_const (c := (1 : ℂ)))
      | insert a s ha iha =>
        have h1 : (fun y : Space 3 => ∏ x ∈ insert a s, m_fn x y) = fun y => m_fn a y * ∏ x ∈ s, m_fn x y := by
          ext y; exact Finset.prod_insert ha
        rw [h1]; exact (hm_cd a).mul iha
    rw [hprod_eq, Finset.sum_insert hs₀]
    have hmul := norm_iteratedFDeriv_mul_le (hm_cd s₀) hI'_cd u
      (by simp : (b : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    refine hmul.trans ?_
    have hterm : ∀ i ∈ Finset.range (b + 1),
        (b.choose i : ℝ) * ‖iteratedFDeriv ℝ i (m_fn s₀) u‖ *
          ‖iteratedFDeriv ℝ (b - i) (fun y => ∏ s ∈ I', m_fn s y) u‖ ≤
        C_m ^ b * ((b.choose i : ℝ) * A_fn s₀ ^ i * (∑ s ∈ I', A_fn s) ^ (b - i)) := by
      intro i hi
      have hib : i ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hsub := ih (b - i) (by omega)
      have hS_nn : 0 ≤ ∑ s ∈ I', A_fn s := Finset.sum_nonneg fun s _ => hA_nn s
      rcases i with _ | k
      · rw [norm_iteratedFDeriv_zero, Nat.sub_zero, pow_zero, mul_one]
        have h1 : ‖m_fn s₀ u‖ ≤ 1 := hm0 s₀
        calc (b.choose 0 : ℝ) * ‖m_fn s₀ u‖ * ‖iteratedFDeriv ℝ b (fun y => ∏ s ∈ I', m_fn s y) u‖
            ≤ (b.choose 0 : ℝ) * 1 * (C_m ^ b * (∑ s ∈ I', A_fn s) ^ b) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) hsub (norm_nonneg _) (by positivity)
          _ = C_m ^ b * ((b.choose 0 : ℝ) * (∑ s ∈ I', A_fn s) ^ b) := by ring
      · have h1 := hm_d s₀ (k + 1) (hib.trans hb) (Nat.succ_pos k)
        have hCm_pow : C_m * C_m ^ (b - (k + 1)) ≤ C_m ^ b := by
          rw [← pow_succ']
          exact pow_le_pow_right₀ hCm (by omega)
        calc (b.choose (k + 1) : ℝ) * ‖iteratedFDeriv ℝ (k + 1) (m_fn s₀) u‖ *
              ‖iteratedFDeriv ℝ (b - (k + 1)) (fun y => ∏ s ∈ I', m_fn s y) u‖
            ≤ (b.choose (k + 1) : ℝ) * (C_m * A_fn s₀ ^ (k + 1)) *
                (C_m ^ (b - (k + 1)) * (∑ s ∈ I', A_fn s) ^ (b - (k + 1))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) hsub (norm_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (pow_nonneg (hA_nn s₀) _)))
          _ = (C_m * C_m ^ (b - (k + 1))) *
                ((b.choose (k + 1) : ℝ) * A_fn s₀ ^ (k + 1) * (∑ s ∈ I', A_fn s) ^ (b - (k + 1))) := by ring
          _ ≤ C_m ^ b * ((b.choose (k + 1) : ℝ) * A_fn s₀ ^ (k + 1) * (∑ s ∈ I', A_fn s) ^ (b - (k + 1))) :=
              mul_le_mul_of_nonneg_right hCm_pow
                (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hA_nn s₀) _))
                  (pow_nonneg hS_nn _))
    calc ∑ i ∈ Finset.range (b + 1), (b.choose i : ℝ) * ‖iteratedFDeriv ℝ i (m_fn s₀) u‖ *
            ‖iteratedFDeriv ℝ (b - i) (fun y => ∏ s ∈ I', m_fn s y) u‖
        ≤ ∑ i ∈ Finset.range (b + 1),
            C_m ^ b * ((b.choose i : ℝ) * A_fn s₀ ^ i * (∑ s ∈ I', A_fn s) ^ (b - i)) :=
          Finset.sum_le_sum hterm
      _ = C_m ^ b * ∑ i ∈ Finset.range (b + 1),
            A_fn s₀ ^ i * (∑ s ∈ I', A_fn s) ^ (b - i) * (b.choose i : ℝ) := by
          rw [← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      _ = C_m ^ b * (A_fn s₀ + ∑ s ∈ I', A_fn s) ^ b := by rw [← add_pow]

/-- **Geometric Sum of Exponentially Growing Angular Resolutions**:
If `2 * A_s ≤ A_{s+1}` and `0 ≤ A_s`, then for every `a ≤ j`,
`∑ s ∈ Finset.Ico a j, A_s ≤ 2 * A_j` (and for `Icc`, `∑ s ∈ Finset.Icc a j, A_s ≤ 2 * A_j`). -/
lemma geom_sum_A_le (A : ℕ → ℝ) (hA_nn : ∀ s, 0 ≤ A s)
    (hgrow : ∀ s, 2 * A s ≤ A (s + 1)) :
    ∀ a j : ℕ, ∑ s ∈ Finset.Icc a j, A s ≤ 2 * A j := by
  intro a j
  induction j with
  | zero =>
    by_cases ha : a = 0
    · subst ha; simp; linarith [hA_nn 0]
    · have hempty : Finset.Icc a 0 = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]; linarith [hA_nn 0]
  | succ n ih =>
    by_cases ha : a ≤ n + 1
    · rw [Finset.sum_Icc_succ_top ha]
      have hstep := hgrow n
      linarith [ih]
    · have hempty : Finset.Icc a (n + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]; linarith [hA_nn (n + 1)]

/-- **Product of `m(u) * h(ρ, u)` preserves `HasAmpBoundJ`** cleanly via Leibniz rule in `u`
(since `m` is independent of `ρ`, `iteratedDeriv a` in `ρ` passes straight through `m`!). -/
lemma mul_spatial_hasAmpBoundJ (J₀ : ℕ) (A M_m M_h : ℝ)
    (hA : 1 ≤ A) (hMm : 0 ≤ M_m) (hMh : 0 ≤ M_h)
    (m : Space 3 → ℂ) (h : ℝ → Space 3 → ℂ)
    (hm_cd : ContDiff ℝ (∞ : WithTop ℕ∞) m)
    (hm_bd : ∀ j ≤ J₀, ∀ u ∈ unitSphere 3, ‖iteratedFDeriv ℝ j m u‖ ≤ M_m * A ^ j)
    (hh : HasAmpBoundJ J₀ A M_h h) :
    HasAmpBoundJ J₀ A ((2 : ℝ) ^ J₀ * M_m * M_h) (fun ρ u => m u * h ρ u) := by
  refine ⟨?_, (hm_cd.comp contDiff_snd).mul hh.2⟩
  intro a b hab ρ u hu
  -- First prove pointwise in `r` that `iteratedFDeriv ℝ b (m * h r) u` is linear in `h r` derivatives
  -- Better: use `iteratedDeriv a` commutativity with `ContinuousMultilinearMap`!
  -- Wait: for fixed `u`, `iteratedFDeriv ℝ b (fun y => m y * h r y) u` equals
  -- `∑ i ∈ range (b+1), ...`? Even simpler: prove by induction on `b` for ALL `a`!
  -- Actually: `iteratedDeriv a (fun r => m y * h r y) ρ = m y * iteratedDeriv a (fun r => h r y) ρ`!
  -- Wait: `iteratedDeriv a` is on the OUTSIDE of `iteratedFDeriv ℝ b`!
  -- Prove `∀ a b, a + b ≤ J₀ → iteratedDeriv a (fun r => iteratedFDeriv ℝ b (fun y => m y * h r y) u) ρ = iteratedFDeriv ℝ b (fun y => m y * iteratedDeriv a (fun r => h r y) ρ) u`!
  -- Even simpler: prove `iteratedDeriv a (fun r => iteratedFDeriv ℝ b (h r) u) ρ = iteratedFDeriv ℝ b (fun y => iteratedDeriv a (fun r => h r y) ρ) u` for ANY jointly smooth `h`!
  have hcomm_iter : ∀ (k : ℕ) (f : ℝ → Space 3 → ℂ),
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => f p.1 p.2) →
      ∀ (n : ℕ) (r : ℝ) (y : Space 3),
        iteratedDeriv k (fun s => iteratedFDeriv ℝ n (f s) y) r =
          iteratedFDeriv ℝ n (fun z => iteratedDeriv k (fun s => f s z) r) y := by
    intro k
    induction k with
    | zero => intro f _ n r y; simp [iteratedDeriv_zero]
    | succ k ih =>
      intro f hf n r y
      -- Step: `deriv (fun s => iteratedFDeriv ℝ n (g s) y) r = iteratedFDeriv ℝ n (fun z => deriv (fun s => g s z) r) y`
      have hcd_k : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => iteratedDeriv k (fun s => f s p.2) p.1) := by
        -- Prove by induction on `k` directly (or via `fderiv (1, 0)`)
        have hstep_cd : ∀ j : ℕ, ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => iteratedDeriv j (fun s => f s p.2) p.1) := by
          intro j
          induction j with
          | zero => simpa [iteratedDeriv_zero] using hf
          | succ m ihm =>
            have heq : (fun p : ℝ × Space 3 => iteratedDeriv (m + 1) (fun s => f s p.2) p.1) =
                fun p => fderiv ℝ (fun q : ℝ × Space 3 => iteratedDeriv m (fun s => f s q.2) q.1) p ((1 : ℝ), (0 : Space 3)) := by
              ext p
              rw [iteratedDeriv_succ]
              have hpath : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : Space 3)) p.1 :=
                (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
              exact ((ihm.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 hpath).deriv
            rw [heq]
            exact (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : Space 3))).contDiff.comp
              (ihm.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp))
        exact hstep_cd k
      have hfn_eq : iteratedDeriv k (fun s => iteratedFDeriv ℝ n (f s) y) =
          fun s => iteratedFDeriv ℝ n (fun z => iteratedDeriv k (fun t => f t z) s) y :=
        funext fun s => ih f hf n s y
      rw [iteratedDeriv_succ, hfn_eq]
      -- Now swap `deriv` in `s` and `iteratedFDeriv ℝ n` in `z` for `g(s, z) := iteratedDeriv k (fun t => f t z) s`!
      let g : ℝ → Space 3 → ℂ := fun s z => iteratedDeriv k (fun t => f t z) s
      have hg_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => g p.1 p.2) := hcd_k
      have hswap1 : ∀ (m : ℕ) (s : ℝ) (z : Space 3),
          deriv (fun t => iteratedFDeriv ℝ m (g t) z) s =
            iteratedFDeriv ℝ m (fun w => deriv (fun t => g t w) s) z := by
        intro m
        induction m with
        | zero =>
          intro s z
          ext v
          -- Evaluate both sides on `v : Fin 0 → Space 3`
          let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Space 3) ℂ v
          have hcd_s : ContDiff ℝ (∞ : WithTop ℕ∞) (fun t => iteratedFDeriv ℝ 0 (g t) z) := by
            have h0 : (fun t => iteratedFDeriv ℝ 0 (g t) z) =
                fun t => (continuousMultilinearCurryFin0 ℝ (Space 3) ℂ).symm (g t z) := by
              ext t w; simp [iteratedFDeriv_zero_apply]
            rw [h0]
            exact (continuousMultilinearCurryFin0 ℝ (Space 3) ℂ).symm.contDiff.comp
              (hg_cd.comp (contDiff_id.prodMk contDiff_const))
          have h1 := (ev.hasFDerivAt.comp_hasDerivAt s (hcd_s.differentiable (by simp) s).hasDerivAt).deriv
          have h2 : (ev ∘ fun t => iteratedFDeriv ℝ 0 (g t) z) = fun t => g t z := by
            ext t; simp [ev, iteratedFDeriv_zero_apply]
          rw [h2] at h1
          simpa [ev, iteratedFDeriv_zero_apply] using h1.symm
        | succ m ihm =>
          intro s z
          -- Evaluate on any `v : Fin (m + 1) → Space 3` and use Schwarz symmetry in `(s, t)` along `z + t • v 0`!
          ext v
          let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) => Space 3) ℂ v
          let evT := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Space 3) ℂ (Fin.tail v)
          have hcd_m1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => iteratedFDeriv ℝ (m + 1) (g p.1) p.2) := by
            have hmap : (fun p : ℝ × Space 3 => iteratedFDeriv ℝ (m + 1) (g p.1) p.2) =
                fun p => (iteratedFDeriv ℝ (m + 1) (fun q : ℝ × Space 3 => g q.1 q.2) p).compContinuousLinearMap
                  (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3)) := by
              ext p w
              have h1 := (ContinuousLinearMap.inr ℝ ℝ (Space 3)).iteratedFDeriv_comp_right
                (f := fun q : ℝ × Space 3 => g (p.1 + q.1) q.2)
                (hg_cd.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)) p.2
                (by simp : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
              have h2 : (fun q : ℝ × Space 3 => g (p.1 + q.1) q.2) ∘ ContinuousLinearMap.inr ℝ ℝ (Space 3) = g p.1 := by
                ext x; simp
              rw [h2] at h1
              have h3 : iteratedFDeriv ℝ (m + 1) (fun q : ℝ × Space 3 => g (p.1 + q.1) q.2) (0, p.2) =
                  iteratedFDeriv ℝ (m + 1) (fun q : ℝ × Space 3 => g q.1 q.2) p := by
                have hadd : (fun q : ℝ × Space 3 => g (p.1 + q.1) q.2) =
                    fun q => (fun z' : ℝ × Space 3 => g z'.1 z'.2) (q + (p.1, 0)) := by
                  ext ⟨a', b'⟩; simp [add_comm]
                rw [hadd]
                simpa using iteratedFDeriv_comp_add_right (m + 1) (p.1, (0 : Space 3))
                  (f := fun z' : ℝ × Space 3 => g z'.1 z'.2) (0, p.2)
              have h4 := congr_arg (fun T => T w) h1
              simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply, h3] using h4
            rw [hmap]
            let compL : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => ℝ × Space 3) ℂ →L[ℝ]
                ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => Space 3) ℂ :=
              LinearMap.mkContinuous
                { toFun := fun M => M.compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3))
                  map_add' := fun M₁ M₂ => by ext w; simp
                  map_smul' := fun c M => by ext w; simp }
                1
                (fun M => by
                  rw [one_mul]
                  refine (M.norm_compContinuousLinearMap_le (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3))).trans ?_
                  have hinr_le : ‖ContinuousLinearMap.inr ℝ ℝ (Space 3)‖ ≤ 1 :=
                    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
                  have hprod_le : (∏ _i : Fin (m + 1), ‖ContinuousLinearMap.inr ℝ ℝ (Space 3)‖) ≤ 1 := by
                    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                    exact pow_le_one₀ (norm_nonneg _) hinr_le
                  exact mul_le_of_le_one_right (norm_nonneg M) hprod_le)
            exact compL.contDiff.comp (hg_cd.iteratedFDeriv_right (m := (∞ : WithTop ℕ∞)) (by simp))
          have hcd_m : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => iteratedFDeriv ℝ m (g p.1) p.2) := by
            have hmap : (fun p : ℝ × Space 3 => iteratedFDeriv ℝ m (g p.1) p.2) =
                fun p => (iteratedFDeriv ℝ m (fun q : ℝ × Space 3 => g q.1 q.2) p).compContinuousLinearMap
                  (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3)) := by
              ext p w
              have h1 := (ContinuousLinearMap.inr ℝ ℝ (Space 3)).iteratedFDeriv_comp_right
                (f := fun q : ℝ × Space 3 => g (p.1 + q.1) q.2)
                (hg_cd.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)) p.2
                (by simp : (m : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
              have h2 : (fun q : ℝ × Space 3 => g (p.1 + q.1) q.2) ∘ ContinuousLinearMap.inr ℝ ℝ (Space 3) = g p.1 := by
                ext x; simp
              rw [h2] at h1
              have h3 : iteratedFDeriv ℝ m (fun q : ℝ × Space 3 => g (p.1 + q.1) q.2) (0, p.2) =
                  iteratedFDeriv ℝ m (fun q : ℝ × Space 3 => g q.1 q.2) p := by
                have hadd : (fun q : ℝ × Space 3 => g (p.1 + q.1) q.2) =
                    fun q => (fun z' : ℝ × Space 3 => g z'.1 z'.2) (q + (p.1, 0)) := by
                  ext ⟨a', b'⟩; simp [add_comm]
                rw [hadd]
                simpa using iteratedFDeriv_comp_add_right m (p.1, (0 : Space 3))
                  (f := fun z' : ℝ × Space 3 => g z'.1 z'.2) (0, p.2)
              have h4 := congr_arg (fun T => T w) h1
              simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply, h3] using h4
            rw [hmap]
            let compL : ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ × Space 3) ℂ →L[ℝ]
                ContinuousMultilinearMap ℝ (fun _ : Fin m => Space 3) ℂ :=
              LinearMap.mkContinuous
                { toFun := fun M => M.compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3))
                  map_add' := fun M₁ M₂ => by ext w; simp
                  map_smul' := fun c M => by ext w; simp }
                1
                (fun M => by
                  rw [one_mul]
                  refine (M.norm_compContinuousLinearMap_le (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3))).trans ?_
                  have hinr_le : ‖ContinuousLinearMap.inr ℝ ℝ (Space 3)‖ ≤ 1 :=
                    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
                  have hprod_le : (∏ _i : Fin m, ‖ContinuousLinearMap.inr ℝ ℝ (Space 3)‖) ≤ 1 := by
                    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                    exact pow_le_one₀ (norm_nonneg _) hinr_le
                  exact mul_le_of_le_one_right (norm_nonneg M) hprod_le)
            exact compL.contDiff.comp (hg_cd.iteratedFDeriv_right (m := (∞ : WithTop ℕ∞)) (by simp))
          -- 2D scalar function `Φ(t₁, t₂) := iteratedFDeriv ℝ m (g t₁) (z + t₂ • v 0) (Fin.tail v)`
          let Φ : ℝ × ℝ → ℂ := fun q => evT (iteratedFDeriv ℝ m (g q.1) (z + q.2 • v 0))
          have hΦ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) Φ :=
            evT.contDiff.comp (hcd_m.comp (contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.smul contDiff_const))))
          have hsymm := ((hΦ_cd.contDiffAt (x := (s, (0 : ℝ)))).isSymmSndFDerivAt (by simp)).eq
            ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
          -- LHS of goal: `deriv (fun t₁ => ev (iteratedFDeriv ℝ (m + 1) (g t₁) z)) s`
          have hLHS_goal : deriv (fun t₁ => iteratedFDeriv ℝ (m + 1) (g t₁) z) s v =
              deriv (fun t₁ => ev (iteratedFDeriv ℝ (m + 1) (g t₁) z)) s :=
            (ev.hasFDerivAt.comp_hasDerivAt s
              ((hcd_m1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) s).hasDerivAt).deriv.symm
          have hΦ_d2 : ∀ t₁ : ℝ, fderiv ℝ Φ (t₁, (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) =
              ev (iteratedFDeriv ℝ (m + 1) (g t₁) z) := by
            intro t₁
            have hpt : HasDerivAt (fun t₂ : ℝ => (t₁, t₂)) ((0 : ℝ), (1 : ℝ)) (0 : ℝ) :=
              (hasDerivAt_const (0 : ℝ) t₁).prodMk (hasDerivAt_id (0 : ℝ))
            have h1 := ((hΦ_cd.differentiable (by simp) (t₁, (0 : ℝ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpt).deriv
            -- Also compute `deriv (fun t₂ => evT (iteratedFDeriv ℝ m (g t₁) (z + t₂ • v 0))) 0`
            have hg_t1 : ContDiff ℝ (∞ : WithTop ℕ∞) (g t₁) := hg_cd.comp (contDiff_const.prodMk contDiff_id)
            have hline : HasDerivAt (fun t₂ : ℝ => z + t₂ • v 0) (v 0) (0 : ℝ) := by
              simpa using (hasDerivAt_const (0 : ℝ) z).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const (v 0))
            have hfd := (hg_t1.differentiable_iteratedFDeriv (m := m)
              (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top m)) z).hasFDerivAt
            have hcomp : HasFDerivAt (evT ∘ iteratedFDeriv ℝ m (g t₁))
                (evT.comp (fderiv ℝ (iteratedFDeriv ℝ m (g t₁)) z)) (z + (0 : ℝ) • v 0) := by
              simpa [zero_smul, add_zero] using evT.hasFDerivAt.comp z hfd
            have h2 := (hcomp.comp_hasDerivAt (0 : ℝ) hline).deriv
            rw [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
              ← iteratedFDeriv_succ_apply_left (m := v)] at h2
            exact h1.symm.trans h2
          have hΦ_d1 : ∀ t₂ : ℝ, fderiv ℝ Φ (s, t₂) ((1 : ℝ), (0 : ℝ)) =
              evT (iteratedFDeriv ℝ m (fun w => deriv (fun t => g t w) s) (z + t₂ • v 0)) := by
            intro t₂
            have hpt : HasDerivAt (fun t₁ : ℝ => (t₁, t₂)) ((1 : ℝ), (0 : ℝ)) s :=
              (hasDerivAt_id s).prodMk (hasDerivAt_const s t₂)
            have h1 := ((hΦ_cd.differentiable (by simp) (s, t₂)).hasFDerivAt.comp_hasDerivAt s hpt).deriv
            have h2 := (evT.hasFDerivAt.comp_hasDerivAt s
              ((hcd_m.comp (contDiff_id.prodMk (contDiff_const (c := z + t₂ • v 0)))).differentiable (by simp) s).hasDerivAt).deriv
            change deriv (fun t => evT (iteratedFDeriv ℝ m (g t) (z + t₂ • v 0))) s =
              evT (deriv (fun t => iteratedFDeriv ℝ m (g t) (z + t₂ • v 0)) s) at h2
            rw [ihm s (z + t₂ • v 0)] at h2
            exact h1.symm.trans h2
          -- Evaluate `hsymm`
          have hL_symm : fderiv ℝ (fderiv ℝ Φ) (s, (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) =
              deriv (fun t₁ => ev (iteratedFDeriv ℝ (m + 1) (g t₁) z)) s := by
            have hfd_f := ((hΦ_cd.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).differentiable (by simp)
              (s, (0 : ℝ))).hasFDerivAt
            have hcomp := (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (s, (0 : ℝ)) hfd_f
            have hpt : HasDerivAt (fun t₁ : ℝ => (t₁, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) s :=
              (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
            have hd := (hcomp.comp_hasDerivAt s hpt).deriv
            change deriv (fun t₁ => fderiv ℝ Φ (t₁, (0 : ℝ)) ((0 : ℝ), (1 : ℝ))) s = _ at hd
            simp_rw [hΦ_d2] at hd
            simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using hd.symm
          have hR_symm : fderiv ℝ (fderiv ℝ Φ) (s, (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) =
              iteratedFDeriv ℝ (m + 1) (fun w => deriv (fun t => g t w) s) z v := by
            have hfd_f := ((hΦ_cd.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).differentiable (by simp)
              (s, (0 : ℝ))).hasFDerivAt
            have hcomp := (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (s, (0 : ℝ)) hfd_f
            have hpt : HasDerivAt (fun t₂ : ℝ => (s, t₂)) ((0 : ℝ), (1 : ℝ)) (0 : ℝ) :=
              (hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ))
            have hd := (hcomp.comp_hasDerivAt (0 : ℝ) hpt).deriv
            change deriv (fun t₂ => fderiv ℝ Φ (s, t₂) ((1 : ℝ), (0 : ℝ))) (0 : ℝ) = _ at hd
            simp_rw [hΦ_d1] at hd
            -- Compute `deriv (fun t₂ => evT (iteratedFDeriv ℝ m (fun w => deriv (fun t => g t w) s) (z + t₂ • v 0))) 0`
            have hdg_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun w => deriv (fun t => g t w) s) := by
              have heq : (fun w => deriv (fun t => g t w) s) =
                  fun w => fderiv ℝ (fun q : ℝ × Space 3 => g q.1 q.2) (s, w) ((1 : ℝ), (0 : Space 3)) := by
                ext w
                have hp : HasDerivAt (fun t : ℝ => (t, w)) ((1 : ℝ), (0 : Space 3)) s :=
                  (hasDerivAt_id s).prodMk (hasDerivAt_const s w)
                exact ((hg_cd.differentiable (by simp) (s, w)).hasFDerivAt.comp_hasDerivAt s hp).deriv
              rw [heq]
              exact (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : Space 3))).contDiff.comp
                ((hg_cd.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).comp (contDiff_const.prodMk contDiff_id))
            have hline : HasDerivAt (fun t₂ : ℝ => z + t₂ • v 0) (v 0) (0 : ℝ) := by
              simpa using (hasDerivAt_const (0 : ℝ) z).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const (v 0))
            have hfd := (hdg_cd.differentiable_iteratedFDeriv (m := m)
              (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top m)) z).hasFDerivAt
            have hcomp2 : HasFDerivAt (evT ∘ iteratedFDeriv ℝ m (fun w => deriv (fun t => g t w) s))
                (evT.comp (fderiv ℝ (iteratedFDeriv ℝ m (fun w => deriv (fun t => g t w) s)) z))
                (z + (0 : ℝ) • v 0) := by
              simpa [zero_smul, add_zero] using evT.hasFDerivAt.comp z hfd
            have h2 := (hcomp2.comp_hasDerivAt (0 : ℝ) hline).deriv
            rw [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
              ← iteratedFDeriv_succ_apply_left (m := v)] at h2
            change deriv (fun t₂ => evT (iteratedFDeriv ℝ m (fun w => deriv (fun t => g t w) s) (z + t₂ • v 0))) 0 = _ at h2
            rw [h2] at hd
            simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using hd.symm
          rw [hLHS_goal, ← hL_symm, hsymm, hR_symm]
      simpa [g, iteratedDeriv_succ] using hswap1 n r y
  rw [hcomm_iter a (fun r y => m y * h r y) ((hm_cd.comp contDiff_snd).mul hh.2) b ρ u]
  have hmul_in : (fun z => iteratedDeriv a (fun s => m z * h s z) ρ) =
      fun z => m z * iteratedDeriv a (fun s => h s z) ρ := by
    ext z
    have h1 : (fun s => m z * h s z) = m z • (fun s => h s z) := by ext s; simp
    rw [h1, iteratedDeriv_const_smul_field]
    simp
  rw [hmul_in]
  have hha_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z => iteratedDeriv a (fun s => h s z) ρ) := by
    have hstep_cd : ∀ j : ℕ, ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => iteratedDeriv j (fun s => h s p.2) p.1) := by
      intro j
      induction j with
      | zero => simpa [iteratedDeriv_zero] using hh.2
      | succ n ihn =>
        have heq : (fun p : ℝ × Space 3 => iteratedDeriv (n + 1) (fun s => h s p.2) p.1) =
            fun p => fderiv ℝ (fun q : ℝ × Space 3 => iteratedDeriv n (fun s => h s q.2) q.1) p ((1 : ℝ), (0 : Space 3)) := by
          ext p
          rw [iteratedDeriv_succ]
          have hpath : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : Space 3)) p.1 :=
            (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
          exact ((ihn.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 hpath).deriv
        rw [heq]
        exact (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : Space 3))).contDiff.comp
          (ihn.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp))
    exact (hstep_cd a).comp (contDiff_const.prodMk contDiff_id)
  have hleib := norm_iteratedFDeriv_mul_le hm_cd hha_cd u (by simp : (b : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  refine hleib.trans ?_
  calc ∑ i ∈ Finset.range (b + 1), (b.choose i : ℝ) * ‖iteratedFDeriv ℝ i m u‖ *
          ‖iteratedFDeriv ℝ (b - i) (fun z => iteratedDeriv a (fun s => h s z) ρ) u‖
      ≤ ∑ i ∈ Finset.range (b + 1), (b.choose i : ℝ) * (M_m * A ^ i) * (M_h * A ^ (b - i)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hib : i ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have h1 := hm_bd i (by omega) u hu
        have h2 : ‖iteratedFDeriv ℝ (b - i) (fun z => iteratedDeriv a (fun s => h s z) ρ) u‖ ≤ M_h * A ^ (b - i) := by
          rw [← hcomm_iter a h hh.2 (b - i) ρ u]
          exact hh.1 a (b - i) (by omega) ρ u hu
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hMm (pow_nonneg (by linarith) _)))
    _ = (∑ i ∈ Finset.range (b + 1), (b.choose i : ℝ)) * (M_m * M_h * A ^ b) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hib : i ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have hpow : A ^ i * A ^ (b - i) = A ^ b := by rw [← pow_add, Nat.add_sub_cancel' hib]
        calc _ = (b.choose i : ℝ) * (M_m * M_h * (A ^ i * A ^ (b - i))) := by ring
          _ = _ := by rw [hpow]
    _ = (2 : ℝ) ^ b * (M_m * M_h * A ^ b) := by
        have hsum2 : (∑ i ∈ Finset.range (b + 1), (b.choose i : ℝ)) = (2 : ℝ) ^ b := by
          exact_mod_cast Nat.sum_range_choose b
        rw [hsum2]
    _ ≤ (2 : ℝ) ^ J₀ * M_m * M_h * A ^ b := by
        have h2b : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ J₀ := pow_le_pow_right₀ (by norm_num) (by omega)
        have hnn : 0 ≤ M_m * M_h * A ^ b := mul_nonneg (mul_nonneg hMm hMh) (pow_nonneg (by linarith) _)
        calc (2 : ℝ) ^ b * (M_m * M_h * A ^ b)
            ≤ (2 : ℝ) ^ J₀ * (M_m * M_h * A ^ b) := mul_le_mul_of_nonneg_right h2b hnn
          _ = (2 : ℝ) ^ J₀ * M_m * M_h * A ^ b := by ring

/-- **Step 2 Uniform Low-Derivative Recurrence Bound (`B_{j₀}(A_j, h_j) ≤ C_B` uniformly in `j`)**:
Given `h_seq 0, ..., h_seq m` satisfying `h_seq (s + 1) ρ u = m_seq (s + 1) u * h_seq s ρ u + e_seq (s + 1) ρ u`,
with `1 ≤ A 0`, `2 * A s ≤ A (s + 1)`, `HasAmpBoundJ J₀ (A 0) 1 (h_seq 0)`,
`‖m_seq s u‖ ≤ 1`, `‖D^l (m_seq s) u‖ ≤ C_m * (A s)^l` (`1 ≤ l ≤ J₀`),
`HasAmpBoundJ J₀ (A s) (eps s * (1 + M_inf (s - 1))) (e_seq s)`, and `∑ s ∈ Icc 1 m, eps s ≤ 1 / 4`:
then for EVERY `j ≤ m`:
1. `∀ ρ u ∈ unitSphere 3, ‖h_seq j ρ u‖ ≤ 4`,
2. `HasAmpBoundJ J₀ (A j) ((2 : ℝ) ^ (2 * J₀ + 3) * C_m ^ J₀) (h_seq j)`! -/
lemma chain_amp_recurrence
    (J₀ m : ℕ) (C_m : ℝ) (hCm : 1 ≤ C_m)
    (A : ℕ → ℝ) (hA0 : 1 ≤ A 0) (hAgrow : ∀ s, 2 * A s ≤ A (s + 1))
    (eps : ℕ → ℝ) (heps_nn : ∀ s, 0 ≤ eps s)
    (heps_sum : ∑ s ∈ Finset.Icc 1 m, eps s ≤ 1 / 4)
    (h_seq : ℕ → ℝ → Space 3 → ℂ)
    (m_seq : ℕ → Space 3 → ℂ) (e_seq : ℕ → ℝ → Space 3 → ℂ)
    (hh0 : HasAmpBoundJ J₀ (A 0) 1 (h_seq 0))
    (hm_cd : ∀ s, ContDiff ℝ (∞ : WithTop ℕ∞) (m_seq s))
    (hm0 : ∀ s, ∀ u ∈ unitSphere 3, ‖m_seq s u‖ ≤ 1)
    (hm_d : ∀ s, ∀ j ≤ J₀, 1 ≤ j → ∀ u ∈ unitSphere 3, ‖iteratedFDeriv ℝ j (m_seq s) u‖ ≤ C_m * A s ^ j)
    (hrec : ∀ s < m, ∀ ρ u, h_seq (s + 1) ρ u = m_seq (s + 1) u * h_seq s ρ u + e_seq (s + 1) ρ u)
    (he_bd : ∀ s, 1 ≤ s → s ≤ m →
      ∀ M_prev : ℝ, 0 ≤ M_prev → (∀ ρ, ∀ u ∈ unitSphere 3, ‖h_seq (s - 1) ρ u‖ ≤ M_prev) →
        HasAmpBoundJ J₀ (A s) (eps s * (1 + M_prev)) (e_seq s)) :
    ∀ j ≤ m,
      (∀ ρ, ∀ u ∈ unitSphere 3, ‖h_seq j ρ u‖ ≤ 4) ∧
      HasAmpBoundJ J₀ (A j) ((2 : ℝ) ^ (2 * J₀ + 3) * C_m ^ J₀) (h_seq j) := by
  have hA_ge1 : ∀ s, 1 ≤ A s := by
    intro s
    induction s with
    | zero => exact hA0
    | succ n ih => linarith [hAgrow n]
  have hA_mono : ∀ s t, s ≤ t → A s ≤ A t := by
    intro s t hst
    induction hst with
    | refl => exact le_rfl
    | @step n hsn ih => linarith [hAgrow n, hA_ge1 n]
  -- Step A: Uniform `L^∞` bound `1 + ‖h_seq j‖_∞ ≤ 2 * (1 + ∑_{s=1}^j eps s) ≤ 5/2`? Even simpler:
  -- Prove by induction on `j ≤ m` that `‖h_seq j ρ u‖ ≤ 1 + 4 * ∑ s ∈ Icc 1 j, eps s` (≤ 2 ≤ 4)!
  have hLinf : ∀ j ≤ m, ∀ ρ, ∀ u ∈ unitSphere 3,
      ‖h_seq j ρ u‖ ≤ 1 + 5 * ∑ s ∈ Finset.Icc 1 j, eps s := by
    intro j
    induction j with
    | zero =>
      intro _ ρ u hu
      have h0 := hh0.1 0 0 (Nat.zero_le _) ρ u hu
      simp only [iteratedDeriv_zero, norm_iteratedFDeriv_zero, pow_zero, mul_one] at h0
      have hemp : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty, mul_zero, add_zero]
      exact h0
    | succ n ih =>
      intro hn1 ρ u hu
      have hM_prev : ∀ ρ', ∀ u' ∈ unitSphere 3, ‖h_seq n ρ' u'‖ ≤ 1 + 5 * ∑ s ∈ Finset.Icc 1 n, eps s :=
        ih (by omega)
      have hsum_n_le : ∑ s ∈ Finset.Icc 1 n, eps s ≤ 1 / 4 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
          (fun s _ _ => heps_nn s)).trans heps_sum
      have hM_le4 : 1 + 5 * ∑ s ∈ Finset.Icc 1 n, eps s ≤ 4 := by linarith
      have hM_nn : 0 ≤ 1 + 5 * ∑ s ∈ Finset.Icc 1 n, eps s := by
        have : 0 ≤ ∑ s ∈ Finset.Icc 1 n, eps s := Finset.sum_nonneg fun s _ => heps_nn s
        linarith
      have he_n1 := he_bd (n + 1) (Nat.succ_pos n) hn1 _ hM_nn (by simpa using hM_prev)
      have he0 := he_n1.1 0 0 (Nat.zero_le _) ρ u hu
      simp only [iteratedDeriv_zero, norm_iteratedFDeriv_zero, pow_zero, mul_one] at he0
      rw [hrec n (by omega) ρ u]
      have h1 : ‖m_seq (n + 1) u * h_seq n ρ u‖ ≤ ‖h_seq n ρ u‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hm0 (n + 1) u hu)
      have hsum_succ : ∑ s ∈ Finset.Icc 1 (n + 1), eps s =
          (∑ s ∈ Finset.Icc 1 n, eps s) + eps (n + 1) := Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1) eps
      rw [hsum_succ]
      calc ‖m_seq (n + 1) u * h_seq n ρ u + e_seq (n + 1) ρ u‖
          ≤ ‖m_seq (n + 1) u * h_seq n ρ u‖ + ‖e_seq (n + 1) ρ u‖ := norm_add_le _ _
        _ ≤ (1 + 5 * ∑ s ∈ Finset.Icc 1 n, eps s) + eps (n + 1) * (1 + (1 + 5 * ∑ s ∈ Finset.Icc 1 n, eps s)) :=
            add_le_add (h1.trans (hM_prev ρ u hu)) he0
        _ ≤ (1 + 5 * ∑ s ∈ Finset.Icc 1 n, eps s) + eps (n + 1) * 5 := by
            have : 1 + (1 + 5 * ∑ s ∈ Finset.Icc 1 n, eps s) ≤ 5 := by linarith
            linarith [mul_le_mul_of_nonneg_left this (heps_nn (n + 1))]
        _ = 1 + 5 * ((∑ s ∈ Finset.Icc 1 n, eps s) + eps (n + 1)) := by ring
  have hLinf4 : ∀ j ≤ m, ∀ ρ, ∀ u ∈ unitSphere 3, ‖h_seq j ρ u‖ ≤ 4 := by
    intro j hj ρ u hu
    have h1 := hLinf j hj ρ u hu
    have h2 : ∑ s ∈ Finset.Icc 1 j, eps s ≤ 1 / 4 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hj)
        (fun s _ _ => heps_nn s)).trans heps_sum
    linarith
  -- Step B: Closed-form expansion `h_seq j ρ u = (∏_{s=1}^j m_seq s u) * h_seq 0 ρ u + ∑_{a=1}^j (∏_{s=a+1}^j m_seq s u) * e_seq a ρ u`
  let prodM : ℕ → ℕ → Space 3 → ℂ := fun a j u => ∏ s ∈ Finset.Icc (a + 1) j, m_seq s u
  have hexpand : ∀ j ≤ m, ∀ ρ u,
      h_seq j ρ u = prodM 0 j u * h_seq 0 ρ u +
        ∑ a ∈ Finset.Icc 1 j, prodM a j u * e_seq a ρ u := by
    intro j
    induction j with
    | zero =>
      intro _ ρ u
      simp [prodM]
    | succ n ih =>
      intro hn1 ρ u
      rw [hrec n (by omega) ρ u, ih (by omega) ρ u]
      have hprod0 : m_seq (n + 1) u * prodM 0 n u = prodM 0 (n + 1) u := by
        dsimp [prodM]
        rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), mul_comm]
      have hprod_a : ∀ a ∈ Finset.Icc 1 n, m_seq (n + 1) u * prodM a n u = prodM a (n + 1) u := by
        intro a ha
        have han : a ≤ n := (Finset.mem_Icc.1 ha).2
        dsimp [prodM]
        rw [Finset.prod_Icc_succ_top (by omega : a + 1 ≤ n + 1), mul_comm]
      have hprod_self : prodM (n + 1) (n + 1) u = 1 := by
        dsimp [prodM]
        rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), hprod_self, one_mul,
        mul_add, ← mul_assoc, hprod0, Finset.mul_sum]
      have hsum_eq : ∑ a ∈ Finset.Icc 1 n, m_seq (n + 1) u * (prodM a n u * e_seq a ρ u) =
          ∑ a ∈ Finset.Icc 1 n, prodM a (n + 1) u * e_seq a ρ u := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [← mul_assoc, hprod_a a ha]
      rw [hsum_eq, add_assoc]
  -- Step C: Bound `HasAmpBoundJ J₀ (A j)` for each term in `hexpand`!
  intro j hj
  refine ⟨hLinf4 j hj, ?_⟩
  have hprod_cd : ∀ a : ℕ, ContDiff ℝ (∞ : WithTop ℕ∞) (prodM a j) := by
    intro a
    dsimp [prodM]
    induction (Finset.Icc (a + 1) j) using Finset.induction_on with
    | empty => simpa using (contDiff_const (c := (1 : ℂ)))
    | insert x s hx ihs =>
      have h1 : (fun u => ∏ y ∈ insert x s, m_seq y u) = fun u => m_seq x u * ∏ y ∈ s, m_seq y u := by
        ext u; exact Finset.prod_insert hx
      rw [h1]; exact (hm_cd x).mul ihs
  have hprod_bd : ∀ a : ℕ, ∀ l ≤ J₀, ∀ u ∈ unitSphere 3,
      ‖iteratedFDeriv ℝ l (prodM a j) u‖ ≤ ((2 : ℝ) * C_m) ^ J₀ * A j ^ l := by
    intro a l hl u hu
    have h1 := finset_prod_iteratedFDeriv_le J₀ C_m hCm m_seq A (fun s => by linarith [hA_ge1 s])
      hm_cd u (fun s => hm0 s u hu) (fun s k hk hk1 => hm_d s k hk hk1 u hu)
      (Finset.Icc (a + 1) j) l hl
    have hsumA : ∑ s ∈ Finset.Icc (a + 1) j, A s ≤ 2 * A j :=
      geom_sum_A_le A (fun s => by linarith [hA_ge1 s]) hAgrow (a + 1) j
    have h2 : C_m ^ l * (∑ s ∈ Finset.Icc (a + 1) j, A s) ^ l ≤ ((2 : ℝ) * C_m) ^ l * A j ^ l := by
      have hpow : (∑ s ∈ Finset.Icc (a + 1) j, A s) ^ l ≤ (2 * A j) ^ l :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun s _ => by linarith [hA_ge1 s]) hsumA l
      calc C_m ^ l * (∑ s ∈ Finset.Icc (a + 1) j, A s) ^ l
          ≤ C_m ^ l * (2 * A j) ^ l := mul_le_mul_of_nonneg_left hpow (pow_nonneg (by linarith) l)
        _ = (2 * C_m) ^ l * A j ^ l := by rw [mul_pow, mul_pow]; ring
    have h3 : (2 * C_m) ^ l ≤ (2 * C_m) ^ J₀ := pow_le_pow_right₀ (by linarith) hl
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (pow_nonneg (by linarith [hA_ge1 j]) l)))
  -- Apply `mul_spatial_hasAmpBoundJ` to the `0`-th term and each `a ∈ Icc 1 j` term!
  have hh0_Aj : HasAmpBoundJ J₀ (A j) 1 (h_seq 0) :=
    ⟨fun a b hab ρ u hu => (hh0.1 a b hab ρ u hu).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (hA_mono 0 j (Nat.zero_le j)) b) zero_le_one),
      hh0.2⟩
  have ht0 := mul_spatial_hasAmpBoundJ J₀ (A j) ((2 * C_m) ^ J₀) 1 (hA_ge1 j) (by positivity) zero_le_one
    (prodM 0 j) (h_seq 0) (hprod_cd 0) (hprod_bd 0) hh0_Aj
  have hta : ∀ a ∈ Finset.Icc 1 j,
      HasAmpBoundJ J₀ (A j) ((2 : ℝ) ^ J₀ * (2 * C_m) ^ J₀ * (5 * eps a))
        (fun ρ u => prodM a j u * e_seq a ρ u) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.1 ha).1
    have haj : a ≤ j := (Finset.mem_Icc.1 ha).2
    have he_a := he_bd a ha1 (haj.trans hj) 4 (by norm_num) (hLinf4 (a - 1) (by omega))
    have he_Aj : HasAmpBoundJ J₀ (A j) (5 * eps a) (e_seq a) :=
      ⟨fun r b hab ρ u hu => by
        have h1 := he_a.1 r b hab ρ u hu
        have h2 : A a ^ b ≤ A j ^ b := pow_le_pow_left₀ (by linarith [hA_ge1 a]) (hA_mono a j haj) b
        calc ‖iteratedDeriv r (fun s => iteratedFDeriv ℝ b (e_seq a s) u) ρ‖
            ≤ eps a * (1 + 4) * A a ^ b := h1
          _ = 5 * eps a * A a ^ b := by ring
          _ ≤ 5 * eps a * A j ^ b := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) (heps_nn a)),
        he_a.2⟩
    exact mul_spatial_hasAmpBoundJ J₀ (A j) ((2 * C_m) ^ J₀) (5 * eps a) (hA_ge1 j)
      (by positivity) (mul_nonneg (by norm_num) (heps_nn a)) (prodM a j) (e_seq a)
      (hprod_cd a) (hprod_bd a) he_Aj
  -- Combine `ht0` and `∑_{a ∈ Icc 1 j} hta a` via linearity of `iteratedDeriv` and `iteratedFDeriv`
  have hfn_j : h_seq j = fun ρ u => prodM 0 j u * h_seq 0 ρ u +
      ∑ a ∈ Finset.Icc 1 j, prodM a j u * e_seq a ρ u := by
    ext ρ u; exact hexpand j hj ρ u
  have hsum_hab : ∀ (S : Finset ℕ), S ⊆ Finset.Icc 1 j →
      HasAmpBoundJ J₀ (A j) (∑ a ∈ S, ((2 : ℝ) ^ J₀ * (2 * C_m) ^ J₀ * (5 * eps a)))
        (fun ρ u => ∑ a ∈ S, prodM a j u * e_seq a ρ u) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨fun a b _ ρ u _ => ?_, ?_⟩
      · simp only [Finset.sum_empty]
        have hz : (fun r : ℝ => iteratedFDeriv ℝ b (fun _ : Space 3 => (0 : ℂ)) u) = fun _ => 0 := by
          funext r; rcases b with _ | k
          · ext v; simp [iteratedFDeriv_zero_apply]
          · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply]
        rw [hz, iteratedDeriv_const]
        split_ifs <;> simp
      · simpa using contDiff_const (c := (0 : ℂ))
    | insert a s ha ihs =>
      intro hsub
      have ha_mem : a ∈ Finset.Icc 1 j := hsub (Finset.mem_insert_self a s)
      have hs_sub : s ⊆ Finset.Icc 1 j := (Finset.subset_insert a s).trans hsub
      have h1 := hta a ha_mem
      have h2 := ihs hs_sub
      have hfn_ins : (fun ρ u => ∑ x ∈ insert a s, prodM x j u * e_seq x ρ u) =
          fun ρ u => (prodM a j u * e_seq a ρ u) + ∑ x ∈ s, prodM x j u * e_seq x ρ u := by
        ext ρ u; exact Finset.sum_insert ha
      rw [hfn_ins, Finset.sum_insert ha]
      refine ⟨fun r b hab ρ u hu => ?_, h1.2.add h2.2⟩
      have hf1_r : ∀ t, ContDiff ℝ (∞ : WithTop ℕ∞) (fun y => prodM a j y * e_seq a t y) :=
        fun t => h1.2.comp (contDiff_const.prodMk contDiff_id)
      have hf2_r : ∀ t, ContDiff ℝ (∞ : WithTop ℕ∞) (fun y => ∑ x ∈ s, prodM x j y * e_seq x t y) :=
        fun t => h2.2.comp (contDiff_const.prodMk contDiff_id)
      have hadd_f : (fun t => iteratedFDeriv ℝ b (fun y => (prodM a j y * e_seq a t y) +
          ∑ x ∈ s, prodM x j y * e_seq x t y) u) =
          (fun t => iteratedFDeriv ℝ b (fun y => prodM a j y * e_seq a t y) u) +
          (fun t => iteratedFDeriv ℝ b (fun y => ∑ x ∈ s, prodM x j y * e_seq x t y) u) := by
        funext t
        exact iteratedFDeriv_add_apply (i := b) (x := u) ((hf1_r t).contDiffAt.of_le (by simp))
          ((hf2_r t).contDiffAt.of_le (by simp))
      have hcd_d1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun t => iteratedFDeriv ℝ b (fun y => prodM a j y * e_seq a t y) u) := by
        have hmap : (fun t => iteratedFDeriv ℝ b (fun y => prodM a j y * e_seq a t y) u) =
            fun t => (iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => prodM a j q.2 * e_seq a q.1 q.2) (t, u)).compContinuousLinearMap
              (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3)) := by
          ext t w
          have hi := (ContinuousLinearMap.inr ℝ ℝ (Space 3)).iteratedFDeriv_comp_right
            (f := fun q : ℝ × Space 3 => prodM a j q.2 * e_seq a (t + q.1) q.2)
            (h1.2.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)) u
            (by simp : (b : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
          have hi2 : (fun q : ℝ × Space 3 => prodM a j q.2 * e_seq a (t + q.1) q.2) ∘
              ContinuousLinearMap.inr ℝ ℝ (Space 3) = fun y => prodM a j y * e_seq a t y := by ext y; simp
          rw [hi2] at hi
          have hi3 : iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => prodM a j q.2 * e_seq a (t + q.1) q.2) (0, u) =
              iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => prodM a j q.2 * e_seq a q.1 q.2) (t, u) := by
            have hadd : (fun q : ℝ × Space 3 => prodM a j q.2 * e_seq a (t + q.1) q.2) =
                fun q => (fun z : ℝ × Space 3 => prodM a j z.2 * e_seq a z.1 z.2) (q + (t, 0)) := by
              ext ⟨a', b'⟩; simp [add_comm]
            rw [hadd]
            simpa using iteratedFDeriv_comp_add_right b (t, (0 : Space 3))
              (f := fun z : ℝ × Space 3 => prodM a j z.2 * e_seq a z.1 z.2) (0, u)
          simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply, hi3] using congr_arg (fun T => T w) hi
        rw [hmap]
        let compL : ContinuousMultilinearMap ℝ (fun _ : Fin b => ℝ × Space 3) ℂ →L[ℝ]
            ContinuousMultilinearMap ℝ (fun _ : Fin b => Space 3) ℂ :=
          LinearMap.mkContinuous
            { toFun := fun M => M.compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3))
              map_add' := fun M₁ M₂ => by ext w; simp
              map_smul' := fun c M => by ext w; simp }
            1
            (fun M => by
              rw [one_mul]
              refine (M.norm_compContinuousLinearMap_le (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3))).trans ?_
              have hinr : ‖ContinuousLinearMap.inr ℝ ℝ (Space 3)‖ ≤ 1 :=
                ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
              have hpr : (∏ _i : Fin b, ‖ContinuousLinearMap.inr ℝ ℝ (Space 3)‖) ≤ 1 := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                exact pow_le_one₀ (norm_nonneg _) hinr
              exact mul_le_of_le_one_right (norm_nonneg M) hpr)
        exact compL.contDiff.comp ((h1.2.iteratedFDeriv_right (m := (∞ : WithTop ℕ∞)) (by simp)).comp
          (contDiff_id.prodMk contDiff_const))
      have hcd_d2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun t => iteratedFDeriv ℝ b (fun y => ∑ x ∈ s, prodM x j y * e_seq x t y) u) := by
        have hmap : (fun t => iteratedFDeriv ℝ b (fun y => ∑ x ∈ s, prodM x j y * e_seq x t y) u) =
            fun t => (iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => ∑ x ∈ s, prodM x j q.2 * e_seq x q.1 q.2) (t, u)).compContinuousLinearMap
              (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3)) := by
          ext t w
          have hi := (ContinuousLinearMap.inr ℝ ℝ (Space 3)).iteratedFDeriv_comp_right
            (f := fun q : ℝ × Space 3 => ∑ x ∈ s, prodM x j q.2 * e_seq x (t + q.1) q.2)
            (h2.2.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)) u
            (by simp : (b : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
          have hi2 : (fun q : ℝ × Space 3 => ∑ x ∈ s, prodM x j q.2 * e_seq x (t + q.1) q.2) ∘
              ContinuousLinearMap.inr ℝ ℝ (Space 3) = fun y => ∑ x ∈ s, prodM x j y * e_seq x t y := by ext y; simp
          rw [hi2] at hi
          have hi3 : iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => ∑ x ∈ s, prodM x j q.2 * e_seq x (t + q.1) q.2) (0, u) =
              iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => ∑ x ∈ s, prodM x j q.2 * e_seq x q.1 q.2) (t, u) := by
            have hadd : (fun q : ℝ × Space 3 => ∑ x ∈ s, prodM x j q.2 * e_seq x (t + q.1) q.2) =
                fun q => (fun z : ℝ × Space 3 => ∑ x ∈ s, prodM x j z.2 * e_seq x z.1 z.2) (q + (t, 0)) := by
              ext ⟨a', b'⟩; simp [add_comm]
            rw [hadd]
            simpa using iteratedFDeriv_comp_add_right b (t, (0 : Space 3))
              (f := fun z : ℝ × Space 3 => ∑ x ∈ s, prodM x j z.2 * e_seq x z.1 z.2) (0, u)
          simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply, hi3] using congr_arg (fun T => T w) hi
        rw [hmap]
        let compL : ContinuousMultilinearMap ℝ (fun _ : Fin b => ℝ × Space 3) ℂ →L[ℝ]
            ContinuousMultilinearMap ℝ (fun _ : Fin b => Space 3) ℂ :=
          LinearMap.mkContinuous
            { toFun := fun M => M.compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3))
              map_add' := fun M₁ M₂ => by ext w; simp
              map_smul' := fun c M => by ext w; simp }
            1
            (fun M => by
              rw [one_mul]
              refine (M.norm_compContinuousLinearMap_le (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3))).trans ?_
              have hinr : ‖ContinuousLinearMap.inr ℝ ℝ (Space 3)‖ ≤ 1 :=
                ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
              have hpr : (∏ _i : Fin b, ‖ContinuousLinearMap.inr ℝ ℝ (Space 3)‖) ≤ 1 := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                exact pow_le_one₀ (norm_nonneg _) hinr
              exact mul_le_of_le_one_right (norm_nonneg M) hpr)
        exact compL.contDiff.comp ((h2.2.iteratedFDeriv_right (m := (∞ : WithTop ℕ∞)) (by simp)).comp
          (contDiff_id.prodMk contDiff_const))
      rw [hadd_f, iteratedDeriv_add (hcd_d1.contDiffAt.of_le (by simp)) (hcd_d2.contDiffAt.of_le (by simp))]
      refine (norm_add_le _ _).trans ?_
      rw [add_mul]
      exact add_le_add (h1.1 r b hab ρ u hu) (h2.1 r b hab ρ u hu)
  have hsum_full := hsum_hab (Finset.Icc 1 j) Finset.Subset.rfl
  rw [hfn_j]
  -- Add `ht0` and `hsum_full`
  have hadd_hab : ∀ (f₁ f₂ : ℝ → Space 3 → ℂ) (C₁ C₂ : ℝ),
      HasAmpBoundJ J₀ (A j) C₁ f₁ → HasAmpBoundJ J₀ (A j) C₂ f₂ →
      HasAmpBoundJ J₀ (A j) (C₁ + C₂) (fun ρ u => f₁ ρ u + f₂ ρ u) := by
    intro f₁ f₂ C₁ C₂ hf₁ hf₂
    refine ⟨fun r b hab ρ u hu => ?_, hf₁.2.add hf₂.2⟩
    have hadd_f : (fun t => iteratedFDeriv ℝ b (fun y => f₁ t y + f₂ t y) u) =
        (fun t => iteratedFDeriv ℝ b (f₁ t) u) + (fun t => iteratedFDeriv ℝ b (f₂ t) u) := by
      funext t
      have hf1_t : ContDiff ℝ (∞ : WithTop ℕ∞) (f₁ t) := hf₁.2.comp (contDiff_const.prodMk contDiff_id)
      have hf2_t : ContDiff ℝ (∞ : WithTop ℕ∞) (f₂ t) := hf₂.2.comp (contDiff_const.prodMk contDiff_id)
      exact iteratedFDeriv_add_apply (i := b) (x := u) (hf1_t.contDiffAt.of_le (by simp))
        (hf2_t.contDiffAt.of_le (by simp))
    have hcd_of : ∀ (f : ℝ → Space 3 → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => f p.1 p.2) →
        ContDiff ℝ (∞ : WithTop ℕ∞) (fun t => iteratedFDeriv ℝ b (f t) u) := by
      intro f hf
      have hmap : (fun t => iteratedFDeriv ℝ b (f t) u) =
          fun t => (iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => f q.1 q.2) (t, u)).compContinuousLinearMap
            (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3)) := by
        ext t w
        have hi := (ContinuousLinearMap.inr ℝ ℝ (Space 3)).iteratedFDeriv_comp_right
          (f := fun q : ℝ × Space 3 => f (t + q.1) q.2)
          (hf.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)) u
          (by simp : (b : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
        have hi2 : (fun q : ℝ × Space 3 => f (t + q.1) q.2) ∘ ContinuousLinearMap.inr ℝ ℝ (Space 3) = f t := by
          ext y; simp
        rw [hi2] at hi
        have hi3 : iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => f (t + q.1) q.2) (0, u) =
            iteratedFDeriv ℝ b (fun q : ℝ × Space 3 => f q.1 q.2) (t, u) := by
          have hadd : (fun q : ℝ × Space 3 => f (t + q.1) q.2) =
              fun q => (fun z : ℝ × Space 3 => f z.1 z.2) (q + (t, 0)) := by ext ⟨a', b'⟩; simp [add_comm]
          rw [hadd]
          simpa using iteratedFDeriv_comp_add_right b (t, (0 : Space 3))
            (f := fun z : ℝ × Space 3 => f z.1 z.2) (0, u)
        simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply, hi3] using congr_arg (fun T => T w) hi
      rw [hmap]
      let compL : ContinuousMultilinearMap ℝ (fun _ : Fin b => ℝ × Space 3) ℂ →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin b => Space 3) ℂ :=
        LinearMap.mkContinuous
          { toFun := fun M => M.compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3))
            map_add' := fun M₁ M₂ => by ext w; simp
            map_smul' := fun c M => by ext w; simp }
          1
          (fun M => by
            rw [one_mul]
            refine (M.norm_compContinuousLinearMap_le (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space 3))).trans ?_
            have hinr : ‖ContinuousLinearMap.inr ℝ ℝ (Space 3)‖ ≤ 1 :=
              ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
            have hpr : (∏ _i : Fin b, ‖ContinuousLinearMap.inr ℝ ℝ (Space 3)‖) ≤ 1 := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              exact pow_le_one₀ (norm_nonneg _) hinr
            exact mul_le_of_le_one_right (norm_nonneg M) hpr)
      exact compL.contDiff.comp ((hf.iteratedFDeriv_right (m := (∞ : WithTop ℕ∞)) (by simp)).comp
        (contDiff_id.prodMk contDiff_const))
    rw [hadd_f, iteratedDeriv_add ((hcd_of f₁ hf₁.2).contDiffAt.of_le (by simp))
      ((hcd_of f₂ hf₂.2).contDiffAt.of_le (by simp))]
    exact (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add (hf₁.1 r b hab ρ u hu) (hf₂.1 r b hab ρ u hu))
  have hcomb := hadd_hab _ _ _ _ ht0 hsum_full
  refine ⟨fun r b hab ρ u hu => (hcomb.1 r b hab ρ u hu).trans
    (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith [hA_ge1 j]) b)), hcomb.2⟩
  have hsum_eps : ∑ a ∈ Finset.Icc 1 j, eps a ≤ 1 / 4 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hj)
      (fun s _ _ => heps_nn s)).trans heps_sum
  have hfactor : ∑ a ∈ Finset.Icc 1 j, (2 : ℝ) ^ J₀ * (2 * C_m) ^ J₀ * (5 * eps a) =
      (2 : ℝ) ^ J₀ * (2 * C_m) ^ J₀ * 5 * ∑ a ∈ Finset.Icc 1 j, eps a := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
  rw [hfactor]
  have hpow_eq : (2 : ℝ) ^ J₀ * (2 * C_m) ^ J₀ = (2 : ℝ) ^ (2 * J₀) * C_m ^ J₀ := by
    rw [mul_pow, ← mul_assoc, ← pow_add, two_mul]
  have hpow_big : (2 : ℝ) ^ (2 * J₀ + 3) * C_m ^ J₀ = 8 * ((2 : ℝ) ^ (2 * J₀) * C_m ^ J₀) := by
    rw [pow_add]; norm_num; ring
  rw [mul_one, hpow_eq, hpow_big]
  have hpos_p : 0 ≤ (2 : ℝ) ^ (2 * J₀) * C_m ^ J₀ := by positivity
  nlinarith

/-! ### Step 4 `L²` Cauchy-Schwarz & Near/Far Orthogonality Expansion Lemmas -/

/-- Finite-sum `L²` Cauchy-Schwarz:
`(eLpNorm (fun p => ∑ i ∈ s, f i p) 2 μ) ^ 2 ≤ s.card * ∑ i ∈ s, (eLpNorm (f i) 2 μ) ^ 2`. -/
lemma eLpNorm_two_sq_finset_sum_le {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℂ)
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    (eLpNorm (fun p => ∑ i ∈ s, f i p) 2 μ) ^ (2 : ℕ) ≤
      (s.card : ℝ≥0∞) * ∑ i ∈ s, (eLpNorm (f i) 2 μ) ^ (2 : ℕ) := by
  have hsq_eq : ∀ (g : α → ℂ), AEStronglyMeasurable g μ →
      (eLpNorm g 2 μ) ^ (2 : ℕ) = ∫⁻ p, ‖g p‖ₑ ^ (2 : ℕ) ∂μ := by
    intro g hg
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have hmul : (1 / (2 : ℝ)) * (2 : ℕ) = 1 := by norm_num
    rw [hmul, ENNReal.rpow_one]
    congr 1; ext p; exact ENNReal.rpow_two ‖g p‖ₑ
  have hsum_meas : AEStronglyMeasurable (fun p => ∑ i ∈ s, f i p) μ := by
    induction s using Finset.induction_on with
    | empty => simpa using (aestronglyMeasurable_const (b := (0 : ℂ)))
    | insert a t ha ih =>
      have hfn : (fun p => ∑ i ∈ insert a t, f i p) = f a + fun p => ∑ i ∈ t, f i p := by
        ext p; exact Finset.sum_insert ha
      rw [hfn]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
  rw [hsq_eq _ hsum_meas]
  have hsum_sq : ∑ i ∈ s, (eLpNorm (f i) 2 μ) ^ (2 : ℕ) = ∑ i ∈ s, ∫⁻ p, ‖f i p‖ₑ ^ (2 : ℕ) ∂μ :=
    Finset.sum_congr rfl fun i hi => hsq_eq _ (hf i hi)
  rw [hsum_sq]
  have hpt : ∀ p : α, ‖∑ i ∈ s, f i p‖ₑ ^ (2 : ℕ) ≤
      (s.card : ℝ≥0∞) * ∑ i ∈ s, ‖f i p‖ₑ ^ (2 : ℕ) := by
    intro p
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    have hnorm_le : ‖∑ i ∈ s, f i p‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i p‖ ^ 2 := by
      have h1 : ‖∑ i ∈ s, f i p‖ ≤ ∑ i ∈ s, ‖f i p‖ := norm_sum_le _ _
      have hsq1 : ‖∑ i ∈ s, f i p‖ ^ 2 ≤ (∑ i ∈ s, ‖f i p‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hcs : (∑ i ∈ s, (1 : ℝ) * ‖f i p‖) ^ 2 ≤ (∑ _i ∈ s, (1 : ℝ) ^ 2) * (∑ i ∈ s, ‖f i p‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖f i p‖)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      exact hsq1.trans hcs
    calc ENNReal.ofReal (‖∑ i ∈ s, f i p‖ ^ 2)
        ≤ ENNReal.ofReal ((s.card : ℝ) * ∑ i ∈ s, ‖f i p‖ ^ 2) := ENNReal.ofReal_le_ofReal hnorm_le
      _ = (s.card : ℝ≥0∞) * ∑ i ∈ s, ‖f i p‖ₑ ^ (2 : ℕ) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
            ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  calc (∫⁻ p, ‖∑ i ∈ s, f i p‖ₑ ^ (2 : ℕ) ∂μ)
      ≤ ∫⁻ p, (s.card : ℝ≥0∞) * ∑ i ∈ s, ‖f i p‖ₑ ^ (2 : ℕ) ∂μ := lintegral_mono hpt
    _ = (s.card : ℝ≥0∞) * ∫⁻ p, ∑ i ∈ s, ‖f i p‖ₑ ^ (2 : ℕ) ∂μ :=
        lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)
    _ = (s.card : ℝ≥0∞) * ∑ i ∈ s, ∫⁻ p, ‖f i p‖ₑ ^ (2 : ℕ) ∂μ := by
        congr 1
        have hsum_l : ∀ (t : Finset ι), (∀ i ∈ t, AEStronglyMeasurable (f i) μ) →
            (∫⁻ p, ∑ i ∈ t, ‖f i p‖ₑ ^ (2 : ℕ) ∂μ) = ∑ i ∈ t, ∫⁻ p, ‖f i p‖ₑ ^ (2 : ℕ) ∂μ := by
          intro t
          induction t using Finset.induction_on with
          | empty => intro _; simp
          | insert a t' ha ih =>
            intro ht
            have ha_m : AEMeasurable (fun p => ‖f a p‖ₑ ^ (2 : ℕ)) μ :=
              ((ht a (Finset.mem_insert_self a t')).eNorm.pow_const (2 : ℝ)).congr
                (Filter.Eventually.of_forall fun p => ENNReal.rpow_two _)
            simp_rw [Finset.sum_insert ha]
            rw [lintegral_add_left' ha_m, ih (fun i hi => ht i (Finset.mem_insert_of_mem hi))]
        exact hsum_l s hf

/-- **Near/Far `L²` Expansion Lemma** (serves BOTH Step 4 within-group cubes AND cross-group sums!):
For a symmetric relation `near` on `s` where every `i ∈ s` has at most `K_near` near neighbors,
`(eLpNorm (∑ i ∈ s, f i) 2 μ)² ≤ K_near * ∑ i ∈ s, (eLpNorm (f i) 2 μ)² +
  ENNReal.ofReal (∑ i ∈ s, ∑ j ∈ s.filter (fun j => ¬ near i j), ‖∫ p, f i p * conj (f j p) ∂μ‖)`. -/
lemma l2_sq_sum_near_far_le {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℂ)
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ)
    (near : ι → ι → Prop) [DecidableRel near]
    (hnear_symm : ∀ i ∈ s, ∀ j ∈ s, near i j → near j i)
    (K_near : ℕ) (hK_near : ∀ i ∈ s, (s.filter (fun j => near i j)).card ≤ K_near) :
    (eLpNorm (fun p => ∑ i ∈ s, f i p) 2 μ) ^ (2 : ℕ) ≤
      (K_near : ℝ≥0∞) * ∑ i ∈ s, (eLpNorm (f i) 2 μ) ^ (2 : ℕ) +
      ENNReal.ofReal (∑ i ∈ s, ∑ j ∈ s.filter (fun j => ¬ near i j),
        ‖∫ p, f i p * starRingEnd ℂ (f j p) ∂μ‖) := by
  have hsq_eq : ∀ (g : α → ℂ), AEStronglyMeasurable g μ →
      (eLpNorm g 2 μ) ^ (2 : ℕ) = ∫⁻ p, ‖g p‖ₑ ^ (2 : ℕ) ∂μ := by
    intro g hg
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have hmul : (1 / (2 : ℝ)) * (2 : ℕ) = 1 := by norm_num
    rw [hmul, ENNReal.rpow_one]
    congr 1; ext p; exact ENNReal.rpow_two ‖g p‖ₑ
  have hint_prod : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun p => f i p * starRingEnd ℂ (f j p)) μ := by
    intro i hi j hj
    have h1 := hf i hi
    have h2 : MemLp (fun p => starRingEnd ℂ (f j p)) 2 μ :=
      Complex.conjCLE.toContinuousLinearMap.comp_memLp' (hf j hj)
    exact h1.integrable_mul h2
  have hint_sq : ∀ i ∈ s, Integrable (fun p => ‖f i p‖ ^ 2) μ := fun i hi =>
    (hf i hi).norm.integrable_sq
  have hsq_ofReal : ∀ i ∈ s, (eLpNorm (f i) 2 μ) ^ (2 : ℕ) = ENNReal.ofReal (∫ p, ‖f i p‖ ^ 2 ∂μ) := by
    intro i hi
    rw [hsq_eq _ (hf i hi).aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal (hint_sq i hi) (Filter.Eventually.of_forall fun p => sq_nonneg _)]
    congr 1; ext p; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hsum_memLp : MemLp (fun p => ∑ i ∈ s, f i p) 2 μ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      have hfn : (fun p => ∑ i ∈ insert a t, f i p) = f a + fun p => ∑ i ∈ t, f i p := by
        ext p; exact Finset.sum_insert ha
      rw [hfn]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            (fun i hi j hj => hnear_symm i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
            (fun i hi => (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert a t))).trans
              (hK_near i (Finset.mem_insert_of_mem hi)))
            (fun i hi j hj => hint_prod i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
            (fun i hi => hint_sq i (Finset.mem_insert_of_mem hi))
            (fun i hi => hsq_ofReal i (Finset.mem_insert_of_mem hi)))
  have hLHS_ofReal : (eLpNorm (fun p => ∑ i ∈ s, f i p) 2 μ) ^ (2 : ℕ) =
      ENNReal.ofReal (∫ p, ‖∑ i ∈ s, f i p‖ ^ 2 ∂μ) := by
    rw [hsq_eq _ hsum_memLp.aestronglyMeasurable, ofReal_integral_eq_lintegral_ofReal hsum_memLp.norm.integrable_sq
      (Filter.Eventually.of_forall fun p => sq_nonneg _)]
    congr 1; ext p; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  -- Expand `‖∑ i ∈ s, f i p‖² = ∑ i ∈ s, ∑ j ∈ s, (f i p * conj (f j p)).re`
  have hpt_expand : ∀ p : α,
      ‖∑ i ∈ s, f i p‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, (f i p * starRingEnd ℂ (f j p)).re := by
    intro p
    have hc : (((‖∑ i ∈ s, f i p‖ ^ 2 : ℝ) : ℂ)) = (∑ i ∈ s, f i p) * starRingEnd ℂ (∑ j ∈ s, f j p) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre := congr_arg Complex.re hc
    simp only [Complex.ofReal_re, map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum] at hre
    exact hre.trans Finset.sum_comm
  have hint_sum_real : ∀ (t : Finset ι) (g : ι → α → ℝ), (∀ i ∈ t, Integrable (g i) μ) →
      Integrable (fun p => ∑ i ∈ t, g i p) μ ∧ (∫ p, ∑ i ∈ t, g i p ∂μ) = ∑ i ∈ t, ∫ p, g i p ∂μ := by
    intro t g
    induction t using Finset.induction_on with
    | empty => intro _; exact ⟨integrable_zero _ _ _, by simp⟩
    | insert a t' ha ih =>
      intro ht
      obtain ⟨h1, h2⟩ := ih (fun i hi => ht i (Finset.mem_insert_of_mem hi))
      simp_rw [Finset.sum_insert ha]
      exact ⟨(ht a (Finset.mem_insert_self a t')).add h1,
        by rw [integral_add (ht a (Finset.mem_insert_self a t')) h1, h2]⟩
  have hint_expand : (∫ p, ‖∑ i ∈ s, f i p‖ ^ 2 ∂μ) =
      ∑ i ∈ s, ∑ j ∈ s, (∫ p, f i p * starRingEnd ℂ (f j p) ∂μ).re := by
    simp_rw [hpt_expand]
    have hinner : ∀ i ∈ s, Integrable (fun p => ∑ j ∈ s, (f i p * starRingEnd ℂ (f j p)).re) μ ∧
        (∫ p, ∑ j ∈ s, (f i p * starRingEnd ℂ (f j p)).re ∂μ) =
        ∑ j ∈ s, ∫ p, (f i p * starRingEnd ℂ (f j p)).re ∂μ :=
      fun i hi => hint_sum_real s (fun j p => (f i p * starRingEnd ℂ (f j p)).re)
        (fun j hj => (hint_prod i hi j hj).re)
    rw [(hint_sum_real s _ (fun i hi => (hinner i hi).1)).2]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(hinner i hi).2]
    refine Finset.sum_congr rfl fun j hj => ?_
    exact Complex.reCLM.integral_comp_comm (hint_prod i hi j hj)
  -- Real inequality: split each inner sum into `near i j` and `¬ near i j`
  have hreal_le : (∫ p, ‖∑ i ∈ s, f i p‖ ^ 2 ∂μ) ≤
      (K_near : ℝ) * ∑ i ∈ s, (∫ p, ‖f i p‖ ^ 2 ∂μ) +
      ∑ i ∈ s, ∑ j ∈ s.filter (fun j => ¬ near i j), ‖∫ p, f i p * starRingEnd ℂ (f j p) ∂μ‖ := by
    rw [hint_expand]
    have hsplit : ∀ i ∈ s,
        ∑ j ∈ s, (∫ p, f i p * starRingEnd ℂ (f j p) ∂μ).re =
        (∑ j ∈ s.filter (fun j => near i j), (∫ p, f i p * starRingEnd ℂ (f j p) ∂μ).re) +
        (∑ j ∈ s.filter (fun j => ¬ near i j), (∫ p, f i p * starRingEnd ℂ (f j p) ∂μ).re) :=
      fun i _ => (Finset.sum_filter_add_sum_filter_not s (fun j => near i j) _).symm
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    refine add_le_add ?_ (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Complex.re_le_norm _)
    -- Near sum: bound each `Re ∫ f_i conj(f_j) ≤ (1/2) (∫ ‖f_i‖² + ∫ ‖f_j‖²)`
    have hnear_term : ∀ i ∈ s, ∀ j ∈ s,
        (∫ p, f i p * starRingEnd ℂ (f j p) ∂μ).re ≤
          (1 / 2 : ℝ) * (∫ p, ‖f i p‖ ^ 2 ∂μ) + (1 / 2 : ℝ) * (∫ p, ‖f j p‖ ^ 2 ∂μ) := by
      intro i hi j hj
      change Complex.reCLM (∫ p, f i p * starRingEnd ℂ (f j p) ∂μ) ≤ _
      rw [← Complex.reCLM.integral_comp_comm (hint_prod i hi j hj)]
      have hpt_am : ∀ p : α, (f i p * starRingEnd ℂ (f j p)).re ≤
          (1 / 2 : ℝ) * ‖f i p‖ ^ 2 + (1 / 2 : ℝ) * ‖f j p‖ ^ 2 := by
        intro p
        have h1 : (f i p * starRingEnd ℂ (f j p)).re ≤ ‖f i p‖ * ‖f j p‖ := by
          calc (f i p * starRingEnd ℂ (f j p)).re
              ≤ ‖f i p * starRingEnd ℂ (f j p)‖ := Complex.re_le_norm _
            _ = ‖f i p‖ * ‖f j p‖ := by rw [norm_mul, Complex.norm_conj]
        nlinarith [sq_nonneg (‖f i p‖ - ‖f j p‖)]
      calc ∫ p, (f i p * starRingEnd ℂ (f j p)).re ∂μ
          ≤ ∫ p, ((1 / 2 : ℝ) * ‖f i p‖ ^ 2 + (1 / 2 : ℝ) * ‖f j p‖ ^ 2) ∂μ :=
            integral_mono (hint_prod i hi j hj).re
              (((hint_sq i hi).const_mul _).add ((hint_sq j hj).const_mul _)) hpt_am
        _ = (1 / 2 : ℝ) * (∫ p, ‖f i p‖ ^ 2 ∂μ) + (1 / 2 : ℝ) * (∫ p, ‖f j p‖ ^ 2 ∂μ) := by
            rw [integral_add ((hint_sq i hi).const_mul _) ((hint_sq j hj).const_mul _),
              integral_const_mul, integral_const_mul]
    calc ∑ i ∈ s, ∑ j ∈ s.filter (fun j => near i j), (∫ p, f i p * starRingEnd ℂ (f j p) ∂μ).re
        ≤ ∑ i ∈ s, ∑ j ∈ s.filter (fun j => near i j),
            ((1 / 2 : ℝ) * (∫ p, ‖f i p‖ ^ 2 ∂μ) + (1 / 2 : ℝ) * (∫ p, ‖f j p‖ ^ 2 ∂μ)) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
            hnear_term i hi j (Finset.mem_filter.1 hj).1
      _ = (1 / 2 : ℝ) * (∑ i ∈ s, ((s.filter (fun j => near i j)).card : ℝ) * (∫ p, ‖f i p‖ ^ 2 ∂μ)) +
          (1 / 2 : ℝ) * (∑ i ∈ s, ∑ j ∈ s.filter (fun j => near i j), (∫ p, ‖f j p‖ ^ 2 ∂μ)) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          congr 1
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i ∈ s, ((s.filter (fun j => near i j)).card : ℝ) * (∫ p, ‖f i p‖ ^ 2 ∂μ)) := by
          -- Swap the double sum in the second term using symmetry of `near`!
          have hswap : (∑ i ∈ s, ∑ j ∈ s.filter (fun j => near i j), (∫ p, ‖f j p‖ ^ 2 ∂μ)) =
              ∑ j ∈ s, ((s.filter (fun i => near j i)).card : ℝ) * (∫ p, ‖f j p‖ ^ 2 ∂μ) := by
            simp_rw [Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hsymm_if : ∀ i ∈ s, (if near i j then ∫ p, ‖f j p‖ ^ 2 ∂μ else 0) =
                (if near j i then ∫ p, ‖f j p‖ ^ 2 ∂μ else 0) := by
              intro i hi
              by_cases h : near i j
              · rw [if_pos h, if_pos (hnear_symm i hi j hj h)]
              · have h' : ¬ near j i := fun hji => h (hnear_symm j hj i hi hji)
                rw [if_neg h, if_neg h']
            rw [Finset.sum_congr rfl hsymm_if, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rw [hswap]; ring
      _ ≤ ∑ i ∈ s, (K_near : ℝ) * (∫ p, ‖f i p‖ ^ 2 ∂μ) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
            (by exact_mod_cast hK_near i hi) (integral_nonneg fun p => sq_nonneg _)
      _ = (K_near : ℝ) * ∑ i ∈ s, (∫ p, ‖f i p‖ ^ 2 ∂μ) := by rw [Finset.mul_sum]
  rw [hLHS_ofReal]
  calc ENNReal.ofReal (∫ p, ‖∑ i ∈ s, f i p‖ ^ 2 ∂μ)
      ≤ ENNReal.ofReal ((K_near : ℝ) * ∑ i ∈ s, (∫ p, ‖f i p‖ ^ 2 ∂μ) +
          ∑ i ∈ s, ∑ j ∈ s.filter (fun j => ¬ near i j), ‖∫ p, f i p * starRingEnd ℂ (f j p) ∂μ‖) :=
        ENNReal.ofReal_le_ofReal hreal_le
    _ = ENNReal.ofReal ((K_near : ℝ) * ∑ i ∈ s, (∫ p, ‖f i p‖ ^ 2 ∂μ)) +
        ENNReal.ofReal (∑ i ∈ s, ∑ j ∈ s.filter (fun j => ¬ near i j),
          ‖∫ p, f i p * starRingEnd ℂ (f j p) ∂μ‖) :=
        ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _))
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    _ = (K_near : ℝ≥0∞) * ∑ i ∈ s, (eLpNorm (f i) 2 μ) ^ (2 : ℕ) +
        ENNReal.ofReal (∑ i ∈ s, ∑ j ∈ s.filter (fun j => ¬ near i j),
          ‖∫ p, f i p * starRingEnd ℂ (f j p) ∂μ‖) := by
        congr 1
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg fun _ => sq_nonneg _)]
        congr 1
        exact Finset.sum_congr rfl fun i hi => (hsq_ofReal i hi).symm

/-! ### Step 1/2/4 Chain Growth & Cube-Shell Summation Helpers -/

def IsValidChainM (e_top : ℕ) : List ℕ → Prop
  | [] => False
  | [x] => x = e_top
  | a :: b :: rest =>
    2000000000000000000 ≤ a ∧
    a + 1000000000 ≤ b ∧
    a + a / 2000000000 ≤ b ∧
    b * 999999998 ≤ a * 1000000000 ∧
    b ≤ e_top ∧
    IsValidChainM e_top (b :: rest)

/-- Along any valid chain `ch` starting at `e₀`, the `j`-th exponent satisfies
`e₀ + j * (e₀ / 2000000000) ≤ ch[j]` and `e₀ + j * 1000000000 ≤ ch[j]`. -/
lemma validChain_exp_growth (e_top : ℕ) :
    ∀ (ch : List ℕ) (hval : IsValidChainM e_top ch) (hne : ch ≠ []),
      let e₀ := ch.head hne
      ∀ (j : ℕ) (hj : j < ch.length),
        e₀ + j * (e₀ / 2000000000) ≤ ch[j] ∧
        e₀ + j * 1000000000 ≤ ch[j] ∧
        ch[j] ≤ e_top := by
  intro ch
  induction ch with
  | nil => intro hval; exact False.elim hval
  | cons a rest ih =>
    intro hval _ e₀ j hj
    have he₀ : e₀ = a := rfl
    rw [he₀]
    cases rest with
    | nil =>
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      have ha_eq : a = e_top := hval
      simp [ha_eq]
    | cons b tail =>
      obtain ⟨ha_big, hab_1e9, hab_div, _, hb_top, hrest_val⟩ := hval
      cases j with
      | zero =>
        simp; omega
      | succ k =>
        have hk : k < (b :: tail).length := by simpa using hj
        have hrec := ih hrest_val (List.cons_ne_nil b tail) k hk
        simp only [List.head_cons] at hrec
        have hba : a ≤ b := by omega
        have hdiv_le : a / 2000000000 ≤ b / 2000000000 := Nat.div_le_div_right hba
        have hmul_le : k * (a / 2000000000) ≤ k * (b / 2000000000) := Nat.mul_le_mul_left k hdiv_le
        refine ⟨?_, ?_, hrec.2.2⟩
        · change a + (k + 1) * (a / 2000000000) ≤ (b :: tail)[k]
          have : a + (k + 1) * (a / 2000000000) = (a + a / 2000000000) + k * (a / 2000000000) := by ring
          omega
        · change a + (k + 1) * 1000000000 ≤ (b :: tail)[k]
          have : a + (k + 1) * 1000000000 = (a + 1000000000) + k * 1000000000 := by ring
          omega

/-- Geometric series bound along a valid chain for any negative exponent `-α` (`α ≥ 1 / 10^9`):
`∑ j ∈ range ch.length, ((2 : ℝ) ^ ch[j]) ^ (-α) ≤ 2 * ((2 : ℝ) ^ e₀) ^ (-α)`. -/
lemma validChain_neg_rpow_sum_le (e_top : ℕ) (ch : List ℕ)
    (hval : IsValidChainM e_top ch) (hne : ch ≠ [])
    (α : ℝ) (hα : (1 : ℝ) / 1000000000 ≤ α) :
    ∑ j : Fin ch.length, ((2 : ℝ) ^ (ch[j.1] : ℕ)) ^ (-α) ≤
      2 * ((2 : ℝ) ^ (ch.head hne : ℕ)) ^ (-α) := by
  set e₀ : ℕ := ch.head hne
  have hterm : ∀ j : Fin ch.length,
      ((2 : ℝ) ^ (ch[j.1] : ℕ)) ^ (-α) ≤ ((2 : ℝ) ^ e₀) ^ (-α) * (1 / 2 : ℝ) ^ j.1 := by
    intro j
    have hgr := (validChain_exp_growth e_top ch hval hne j.1 j.2).2.1
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hpow_ge : (2 : ℝ) ^ (e₀ + j.1 * 1000000000) ≤ (2 : ℝ) ^ (ch[j.1] : ℕ) :=
      pow_le_pow_right₀ (by norm_num) hgr
    have hα_pos : 0 < α := by linarith
    have hrpow : ((2 : ℝ) ^ (ch[j.1] : ℕ)) ^ (-α) ≤ ((2 : ℝ) ^ (e₀ + j.1 * 1000000000)) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hpow_ge (by linarith)
    refine hrpow.trans ?_
    rw [pow_add, Real.mul_rpow (by positivity) (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hexp : ((j.1 * 1000000000 : ℕ) : ℝ) * (-α) ≤ -(j.1 : ℝ) := by
      push_cast
      have hj_nn : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hle2 : (2 : ℝ) ^ (((j.1 * 1000000000 : ℕ) : ℝ) * (-α)) ≤ (2 : ℝ) ^ (-(j.1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    refine hle2.trans ?_
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]
    simp [one_div]
  have hgeom : ∀ n : ℕ, ∑ j : Fin n, (1 / 2 : ℝ) ^ j.1 ≤ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ']
      rw [← Finset.mul_sum]
      linarith
  calc ∑ j : Fin ch.length, ((2 : ℝ) ^ (ch[j.1] : ℕ)) ^ (-α)
      ≤ ∑ j : Fin ch.length, ((2 : ℝ) ^ e₀) ^ (-α) * (1 / 2 : ℝ) ^ j.1 :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = ((2 : ℝ) ^ e₀) ^ (-α) * ∑ j : Fin ch.length, (1 / 2 : ℝ) ^ j.1 := by rw [← Finset.mul_sum]
    _ ≤ ((2 : ℝ) ^ e₀) ^ (-α) * 2 :=
        mul_le_mul_of_nonneg_left (hgeom ch.length) (Real.rpow_nonneg (by positivity) _)
    _ = 2 * ((2 : ℝ) ^ e₀) ^ (-α) := by ring

/-- **3D Lattice Shell Cardinality Bound**:
For any center `c₀ : Fin 3 → ℤ` and integer shell `d ≥ 1`, the number of `c : Fin 3 → ℤ`
with `max_i |c i - c₀ i| = d` is at most `24 * d ^ 2`. -/
private lemma lattice_shell_card_le (c₀ : Fin 3 → ℤ) (d : ℕ) (hd : 1 ≤ d)
    (I : Finset (Fin 3 → ℤ))
    (hI : ∀ c ∈ I, (∀ i : Fin 3, |c i - c₀ i| ≤ (d : ℤ)) ∧ (∃ i : Fin 3, |c i - c₀ i| = (d : ℤ))) :
    (I.card : ℝ) ≤ 54 * (d : ℝ) ^ 2 := by
  -- Every `c ∈ I` lies in one of 6 faces: `c i = c₀ i ± d` and other two coords in `[c₀ j - d, c₀ j + d]`!
  let box : Finset (Fin 3 → ℤ) :=
    Fintype.piFinset fun i : Fin 3 => Finset.Icc (c₀ i - (d : ℤ)) (c₀ i + (d : ℤ))
  let face (i : Fin 3) (sgn : Bool) : Finset (Fin 3 → ℤ) :=
    box.filter fun c => c i = if sgn then c₀ i + (d : ℤ) else c₀ i - (d : ℤ)
  have hsub : I ⊆ (Finset.univ : Finset (Fin 3 × Bool)).biUnion (fun p => face p.1 p.2) := by
    intro c hc
    obtain ⟨hall, ⟨i, hi⟩⟩ := hI c hc
    have hc_box : c ∈ box := by
      simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
      intro j; have := abs_le.1 (hall j); omega
    rcases eq_or_eq_neg_of_abs_eq hi with hpos | hneg
    · refine Finset.mem_biUnion.2 ⟨(i, true), Finset.mem_univ _, Finset.mem_filter.2 ⟨hc_box, ?_⟩⟩
      simp; omega
    · refine Finset.mem_biUnion.2 ⟨(i, false), Finset.mem_univ _, Finset.mem_filter.2 ⟨hc_box, ?_⟩⟩
      simp; omega
  have hface_card : ∀ (i : Fin 3) (sgn : Bool), (face i sgn).card ≤ (2 * d + 1) ^ 2 := by
    intro i sgn
    let v_i : ℤ := if sgn then c₀ i + (d : ℤ) else c₀ i - (d : ℤ)
    -- Map `face i sgn` injectively into `Icc (-d) d × Icc (-d) d` (other two coordinates)
    let f_inj : (Fin 3 → ℤ) → ℤ × ℤ := fun c =>
      match i with
      | 0 => (c 1 - c₀ 1, c 2 - c₀ 2)
      | 1 => (c 0 - c₀ 0, c 2 - c₀ 2)
      | 2 => (c 0 - c₀ 0, c 1 - c₀ 1)
    let tgt : Finset (ℤ × ℤ) := Finset.Icc (-(d : ℤ)) (d : ℤ) ×ˢ Finset.Icc (-(d : ℤ)) (d : ℤ)
    have himg : (face i sgn).image f_inj ⊆ tgt := by
      intro p hp
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hp
      have hc_box := (Finset.mem_filter.1 hc).1
      simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hc_box
      simp only [tgt, Finset.mem_product, Finset.mem_Icc, f_inj]
      have h0 := hc_box 0; have h1 := hc_box 1; have h2 := hc_box 2
      fin_cases i <;> simp only [Fin.isValue] <;> exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    have hinj : Set.InjOn f_inj (face i sgn) := by
      intro c₁ h1 c₂ h2 heq
      have he1 := (Finset.mem_filter.1 h1).2
      have he2 := (Finset.mem_filter.1 h2).2
      funext j
      fin_cases i <;> fin_cases j <;> simp [f_inj] at heq he1 he2 ⊢ <;> omega
    calc (face i sgn).card = ((face i sgn).image f_inj).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ tgt.card := Finset.card_le_card himg
      _ = (2 * d + 1) ^ 2 := by
          dsimp [tgt]; rw [Finset.card_product, Int.card_Icc]
          have hto : ((d : ℤ) + 1 - -(d : ℤ)).toNat = 2 * d + 1 := by omega
          rw [hto, sq]
  have hcard_nat : I.card ≤ 6 * (2 * d + 1) ^ 2 := by
    calc I.card ≤ ∑ p : Fin 3 × Bool, (face p.1 p.2).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _p : Fin 3 × Bool, (2 * d + 1) ^ 2 := Finset.sum_le_sum fun p _ => hface_card p.1 p.2
      _ = 6 * (2 * d + 1) ^ 2 := by simp
  have hreal : (I.card : ℝ) ≤ 6 * (2 * (d : ℝ) + 1) ^ 2 := by exact_mod_cast hcard_nat
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h3 : (2 * (d : ℝ) + 1) ^ 2 ≤ 9 * (d : ℝ) ^ 2 := by nlinarith
  linarith

/-- Elementary telescoping sum: for any `N : ℕ`, `∑ d ∈ Finset.Icc 2 N, ((d - 1 : ℝ) * (d : ℝ))⁻¹ ≤ 1`. -/
private lemma sum_inv_pred_mul_le (N : ℕ) :
    ∑ d ∈ Finset.Icc 2 N, (((d : ℝ) - 1) * (d : ℝ))⁻¹ ≤ 1 := by
  induction N with
  | zero => simp
  | succ n ih =>
    by_cases h2 : 2 ≤ n + 1
    · rw [Finset.sum_Icc_succ_top h2]
      -- Better: prove `≤ 1 - 1 / max 1 N` directly by induction!
      -- Wait: do it with the exact formula `1 - 1 / (N : ℝ)` for `N ≥ 1`!
      have hexact : ∀ m : ℕ, 1 ≤ m →
          ∑ d ∈ Finset.Icc 2 m, (((d : ℝ) - 1) * (d : ℝ))⁻¹ = 1 - ((m : ℝ))⁻¹ := by
        intro m
        induction m with
        | zero => intro h0; omega
        | succ k ihk =>
          intro _
          by_cases hk : 1 ≤ k
          · rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1), ihk hk]
            have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
            have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
            push_cast
            field_simp [hk_pos.ne', hk1_pos.ne']
            ring
          · have hk0 : k = 0 := by omega
            subst hk0; simp
      rw [← Finset.sum_Icc_succ_top h2, hexact (n + 1) (by omega)]
      have hpos : (0 : ℝ) ≤ (((n + 1 : ℕ) : ℝ))⁻¹ := by positivity
      linarith
    · have hemp : Finset.Icc 2 (n + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]; norm_num

/-- **Step 4 Within-Group Far-Cube Sum Bound**:
For any `T ≥ 2`, `Y : Finset (Param 3)` where every parameter has `T^{1 - τ} ≤ P.2 < T`
and every `T`-cube contains at most `T^{1 + 1/100000}` parameters:
fixing `P ∈ Y` in `T`-cube `idx₁`, the sum over all `P' ∈ Y` in far `T`-cubes `idx₂`
(`∃ c : Fin 3, 25 < |idx₁.1 c - idx₂.1 c|`) of `P.2 * P'.2 * (√T / ‖P'.1 - P.1‖)^16`
is at most `1000 * P.2 ^ 2`. -/
lemma step4_within_group_far_sum_le
    (T : ℝ) (hT : 2 ≤ T) (v : Param 3) (Y : Finset (Param 3))
    (hY_rad : ∀ P ∈ Y, T ^ (1 - (1 : ℝ) / 10 ^ 16) ≤ P.2 ∧ P.2 < T)
    (hY_cube : ∀ idx : (Fin 3 → ℤ) × ℤ,
      ((Y.filter (fun P => P ∈ paramCube T v idx)).card : ℝ) ≤ T ^ (1 + (1 : ℝ) / 100000))
    (idx₁ : (Fin 3 → ℤ) × ℤ) (P : Param 3) (hP : P ∈ Y) (hP_cube : P ∈ paramCube T v idx₁) :
    let cubeIdx : Param 3 → (Fin 3 → ℤ) × ℤ := fun Q =>
      (fun c => Int.floor ((Q.1 c - v.1 c) / T), Int.floor ((Q.2 - v.2) / T))
    let Y_far : Finset (Param 3) :=
      Y.filter (fun P' => ∃ c : Fin 3, 25 < |(cubeIdx P').1 c - idx₁.1 c|)
    ∑ P' ∈ Y_far, P.2 * P'.2 * (Real.sqrt T / ‖P'.1 - P.1‖) ^ 16 ≤ 1000 * P.2 ^ 2 := by
  intro cubeIdx Y_far
  have hT_pos : 0 < T := by linarith
  have hP_rad := hY_rad P hP
  have hP_ge1 : 1 ≤ P.2 := by
    have h1 : (1 : ℝ) ≤ T ^ (1 - (1 : ℝ) / 10 ^ 16) := Real.one_le_rpow (by linarith) (by norm_num)
    linarith [hP_rad.1]
  -- Every `Q` lies in `paramCube T v (cubeIdx Q)`
  have hQ_in : ∀ Q : Param 3, Q ∈ paramCube T v (cubeIdx Q) := by
    intro Q
    refine ⟨fun c => ?_, ?_⟩
    · have hfl := Int.floor_le ((Q.1 c - v.1 c) / T)
      have hlt := Int.lt_floor_add_one ((Q.1 c - v.1 c) / T)
      constructor
      · have := (le_div_iff₀ hT_pos).1 hfl; linarith
      · have := (div_lt_iff₀ hT_pos).1 hlt; linarith
    · have hfl := Int.floor_le ((Q.2 - v.2) / T)
      have hlt := Int.lt_floor_add_one ((Q.2 - v.2) / T)
      constructor
      · have := (le_div_iff₀ hT_pos).1 hfl; linarith
      · have := (div_lt_iff₀ hT_pos).1 hlt; linarith
  -- Any `P' ∈ Y` has `|cubeIdx P'.2 - idx₁.2| ≤ 1` since `|P'.2 - P.2| < T`
  have hrad_idx : ∀ P' ∈ Y, |(cubeIdx P').2 - idx₁.2| ≤ 1 := by
    intro P' hP'
    have h1 := (hQ_in P').2
    have h2 := hP_cube.2
    have hP'_rad := hY_rad P' hP'
    have hP'_ge1 : 1 ≤ P'.2 := le_trans (Real.one_le_rpow (by linarith) (by norm_num)) hP'_rad.1
    have hdiff_lt : |P'.2 - P.2| < T := by
      rw [abs_lt]; constructor <;> linarith [hP_rad.1, hP_rad.2, hP'_rad.1, hP'_rad.2, hP_ge1, hP'_ge1]
    have h12 : ((cubeIdx P').2 - idx₁.2 : ℝ) * T < 2 * T := by
      have : ((cubeIdx P').2 : ℝ) * T - ((idx₁.2 : ℝ) + 1) * T < P'.2 - P.2 := by linarith
      linarith [(abs_lt.1 hdiff_lt).2]
    have h21 : -2 * T < ((cubeIdx P').2 - idx₁.2 : ℝ) * T := by
      have : P'.2 - P.2 < (((cubeIdx P').2 : ℝ) + 1) * T - (idx₁.2 : ℝ) * T := by linarith
      linarith [(abs_lt.1 hdiff_lt).1]
    have hlt2 : ((cubeIdx P').2 - idx₁.2 : ℝ) < 2 := by nlinarith
    have hgt2 : -2 < ((cubeIdx P').2 - idx₁.2 : ℝ) := by nlinarith
    have hlt_z : (cubeIdx P').2 - idx₁.2 < 2 := by exact_mod_cast hlt2
    have hgt_z : -2 < (cubeIdx P').2 - idx₁.2 := by exact_mod_cast hgt2
    rw [abs_le]; omega
  -- Distance shell `shellOf P' := sup_c |(cubeIdx P').1 c - idx₁.1 c|.toNat`
  let shellOf : Param 3 → ℕ := fun P' =>
    Finset.univ.sup fun c : Fin 3 => ((|(cubeIdx P').1 c - idx₁.1 c|).toNat)
  have hshell_ge : ∀ P' ∈ Y_far, 26 ≤ shellOf P' := by
    intro P' hP'
    obtain ⟨_, c, hc⟩ := Finset.mem_filter.1 hP'
    have hle : (|(cubeIdx P').1 c - idx₁.1 c|).toNat ≤ shellOf P' :=
      Finset.le_sup (f := fun c : Fin 3 => (|(cubeIdx P').1 c - idx₁.1 c|).toNat) (Finset.mem_univ c)
    omega
  have hdist_ge : ∀ P' ∈ Y_far, (((shellOf P' : ℝ) - 1) * T) ≤ ‖P'.1 - P.1‖ := by
    intro P' hP'
    have hge26 := hshell_ge P' hP'
    have hex : ∃ c : Fin 3, (|(cubeIdx P').1 c - idx₁.1 c|).toNat = shellOf P' := by
      obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin 3)))
        Finset.univ_nonempty (fun c : Fin 3 => (|(cubeIdx P').1 c - idx₁.1 c|).toNat)
      exact ⟨c, hc.symm⟩
    obtain ⟨c, hc⟩ := hex
    have hcoord_le : |P'.1 c - P.1 c| ≤ ‖P'.1 - P.1‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (P'.1 - P.1) c
    have h1 := (hQ_in P').1 c
    have h2 := hP_cube.1 c
    have habs_z : |(cubeIdx P').1 c - idx₁.1 c| = (shellOf P' : ℤ) := by omega
    have hcoord_ge : ((shellOf P' : ℝ) - 1) * T ≤ |P'.1 c - P.1 c| := by
      rcases eq_or_eq_neg_of_abs_eq habs_z with hpos | hneg
      · have hcast : ((cubeIdx P').1 c : ℝ) - (idx₁.1 c : ℝ) = (shellOf P' : ℝ) := by exact_mod_cast hpos
        have hdiff : ((shellOf P' : ℝ) - 1) * T ≤ P'.1 c - P.1 c := by nlinarith
        exact hdiff.trans (le_abs_self _)
      · have hcast : (idx₁.1 c : ℝ) - ((cubeIdx P').1 c : ℝ) = (shellOf P' : ℝ) := by
          have : idx₁.1 c - (cubeIdx P').1 c = (shellOf P' : ℤ) := by omega
          exact_mod_cast this
        have hdiff : ((shellOf P' : ℝ) - 1) * T ≤ -(P'.1 c - P.1 c) := by nlinarith
        exact hdiff.trans (neg_le_abs _)
    exact hcoord_ge.trans hcoord_le
  -- Bound each shell `d` (for `d ∈ Finset.Icc 26 D_max`)
  let D_max : ℕ := max 26 (Y_far.sup shellOf)
  have hsub_shells : Y_far ⊆ (Finset.Icc 26 D_max).biUnion (fun d => Y_far.filter (fun P' => shellOf P' = d)) := by
    intro P' hP'
    refine Finset.mem_biUnion.2 ⟨shellOf P', Finset.mem_Icc.2 ⟨hshell_ge P' hP', ?_⟩,
      Finset.mem_filter.2 ⟨hP', rfl⟩⟩
    exact le_trans (Finset.le_sup hP') (le_max_right _ _)
  have hsum_le_shells :
      ∑ P' ∈ Y_far, P.2 * P'.2 * (Real.sqrt T / ‖P'.1 - P.1‖) ^ 16 ≤
      ∑ d ∈ Finset.Icc 26 D_max, ∑ P' ∈ Y_far.filter (fun P' => shellOf P' = d),
        P.2 * P'.2 * (Real.sqrt T / ‖P'.1 - P.1‖) ^ 16 := by
    have hpart : (Finset.Icc 26 D_max).biUnion (fun d => Y_far.filter (fun P' => shellOf P' = d)) = Y_far := by
      refine Finset.Subset.antisymm ?_ hsub_shells
      intro P' hP'
      obtain ⟨_, _, hmem⟩ := Finset.mem_biUnion.1 hP'
      exact (Finset.mem_filter.1 hmem).1
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 26 D_max)) (fun d => Y_far.filter (fun P' => shellOf P' = d)) := by
      intro d₁ _ d₂ _ hne
      refine Finset.disjoint_left.2 fun P' h1 h2 => hne ?_
      rw [← (Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2]
    conv_lhs => rw [← hpart]
    rw [Finset.sum_biUnion hdisj]
  rw [show (∑ P' ∈ Y_far, P.2 * P'.2 * (Real.sqrt T / ‖P'.1 - P.1‖) ^ 16) = _ from rfl]
  refine hsum_le_shells.trans ?_
  -- Bound each shell `d ≥ 26`
  have hshell_bd : ∀ d ∈ Finset.Icc 26 D_max,
      ∑ P' ∈ Y_far.filter (fun P' => shellOf P' = d), P.2 * P'.2 * (Real.sqrt T / ‖P'.1 - P.1‖) ^ 16 ≤
        500 * P.2 ^ 2 * (((d : ℝ) - 1) * (d : ℝ))⁻¹ := by
    intro d hd
    have hd26 : 26 ≤ d := (Finset.mem_Icc.1 hd).1
    have hd_r : (26 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd26
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    -- Bound the cardinality of `S_d := Y_far.filter (shellOf · = d)` by `162 * d^2 * T^{1 + 1/100000}`!
    let S_d : Finset (Param 3) := Y_far.filter (fun P' => shellOf P' = d)
    let C_d : Finset ((Fin 3 → ℤ) × ℤ) := S_d.image cubeIdx
    let C_sp : Finset (Fin 3 → ℤ) := C_d.image Prod.fst
    have hCsp_card : (C_sp.card : ℝ) ≤ 54 * (d : ℝ) ^ 2 := by
      refine lattice_shell_card_le idx₁.1 d (by omega) C_sp ?_
      intro c hc
      obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨P', hP'S, rfl⟩ := Finset.mem_image.1 hidx
      have hsh : shellOf P' = d := (Finset.mem_filter.1 hP'S).2
      refine ⟨fun i => ?_, ?_⟩
      · have hle : (|(cubeIdx P').1 i - idx₁.1 i|).toNat ≤ d := by
          rw [← hsh]
          exact Finset.le_sup (f := fun j : Fin 3 => (|(cubeIdx P').1 j - idx₁.1 j|).toNat) (Finset.mem_univ i)
        omega
      · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin 3)))
          Finset.univ_nonempty (fun j : Fin 3 => (|(cubeIdx P').1 j - idx₁.1 j|).toNat)
        refine ⟨i, ?_⟩
        have : (|(cubeIdx P').1 i - idx₁.1 i|).toNat = d := by rw [← hsh]; exact hi.symm
        omega
    have hCd_sub : C_d ⊆ C_sp ×ˢ Finset.Icc (idx₁.2 - 1) (idx₁.2 + 1) := by
      intro idx hidx
      obtain ⟨P', hP'S, rfl⟩ := Finset.mem_image.1 hidx
      refine Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨cubeIdx P', hidx, rfl⟩, Finset.mem_Icc.2 ?_⟩
      have h1 := hrad_idx P' (Finset.mem_filter.1 (Finset.mem_filter.1 hP'S).1).1
      have := abs_le.1 h1; omega
    have hCd_card : (C_d.card : ℝ) ≤ 162 * (d : ℝ) ^ 2 := by
      have hnat : C_d.card ≤ C_sp.card * 3 := by
        calc C_d.card ≤ (C_sp ×ˢ Finset.Icc (idx₁.2 - 1) (idx₁.2 + 1)).card := Finset.card_le_card hCd_sub
          _ = C_sp.card * (Finset.Icc (idx₁.2 - 1) (idx₁.2 + 1)).card := Finset.card_product _ _
          _ = C_sp.card * 3 := by rw [Int.card_Icc]; congr 1; omega
      have hreal : (C_d.card : ℝ) ≤ (C_sp.card : ℝ) * 3 := by exact_mod_cast hnat
      linarith
    have hSd_card : (S_d.card : ℝ) ≤ 162 * (d : ℝ) ^ 2 * T ^ (1 + (1 : ℝ) / 100000) := by
      have hsub : S_d ⊆ C_d.biUnion (fun idx => Y.filter (fun Q => Q ∈ paramCube T v idx)) := by
        intro Q hQ
        exact Finset.mem_biUnion.2 ⟨cubeIdx Q, Finset.mem_image.2 ⟨Q, hQ, rfl⟩,
          Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hQ).1).1, hQ_in Q⟩⟩
      have hnat : S_d.card ≤ ∑ idx ∈ C_d, (Y.filter (fun Q => Q ∈ paramCube T v idx)).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have hreal : (S_d.card : ℝ) ≤ ∑ idx ∈ C_d, ((Y.filter (fun Q => Q ∈ paramCube T v idx)).card : ℝ) := by
        exact_mod_cast hnat
      calc (S_d.card : ℝ)
          ≤ ∑ _idx ∈ C_d, T ^ (1 + (1 : ℝ) / 100000) := hreal.trans (Finset.sum_le_sum fun idx _ => hY_cube idx)
        _ = (C_d.card : ℝ) * T ^ (1 + (1 : ℝ) / 100000) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (162 * (d : ℝ) ^ 2) * T ^ (1 + (1 : ℝ) / 100000) :=
            mul_le_mul_of_nonneg_right hCd_card (Real.rpow_nonneg hT_pos.le _)
    -- Bound each summand `P.2 * P'.2 * (√T / ‖P'.1 - P.1‖)^16` by `T^2 * T^(-8) * (d - 1)^(-16)`
    have hpt_bd : ∀ P' ∈ S_d,
        P.2 * P'.2 * (Real.sqrt T / ‖P'.1 - P.1‖) ^ 16 ≤ T ^ (-(6 : ℤ)) * ((d : ℝ) - 1) ^ (-(16 : ℤ)) := by
      intro P' hP'S
      have hP'far : P' ∈ Y_far := (Finset.mem_filter.1 hP'S).1
      have hP'Y : P' ∈ Y := (Finset.mem_filter.1 hP'far).1
      have hsh : shellOf P' = d := (Finset.mem_filter.1 hP'S).2
      have hdist : ((d : ℝ) - 1) * T ≤ ‖P'.1 - P.1‖ := by rw [← hsh]; exact hdist_ge P' hP'far
      have hdiv_le : Real.sqrt T / ‖P'.1 - P.1‖ ≤ Real.sqrt T / (((d : ℝ) - 1) * T) :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg T) (mul_pos hd1_pos hT_pos) hdist
      have hpow16 : (Real.sqrt T / ‖P'.1 - P.1‖) ^ 16 ≤ T ^ (-(8 : ℤ)) * ((d : ℝ) - 1) ^ (-(16 : ℤ)) := by
        have h1 : (Real.sqrt T / ‖P'.1 - P.1‖) ^ 16 ≤ (Real.sqrt T / (((d : ℝ) - 1) * T)) ^ 16 :=
          pow_le_pow_left₀ (by positivity) hdiv_le 16
        have h2 : (Real.sqrt T / (((d : ℝ) - 1) * T)) ^ 16 = T ^ (-(8 : ℤ)) * ((d : ℝ) - 1) ^ (-(16 : ℤ)) := by
          rw [div_pow, mul_pow, show (Real.sqrt T) ^ 16 = ((Real.sqrt T) ^ 2) ^ 8 by ring,
            Real.sq_sqrt hT_pos.le]
          rw [zpow_neg, zpow_neg]
          field_simp [hT_pos.ne', hd1_pos.ne']
        rwa [h2] at h1
      have hPP' : P.2 * P'.2 ≤ T ^ 2 := by
        have hP'_pos : 0 < P'.2 := lt_of_lt_of_le (Real.rpow_pos_of_pos hT_pos _) (hY_rad P' hP'Y).1
        have h1 : P.2 * P'.2 ≤ T * T := mul_le_mul hP_rad.2.le (hY_rad P' hP'Y).2.le hP'_pos.le hT_pos.le
        simpa [sq] using h1
      have hT28 : T ^ 2 * T ^ (-(8 : ℤ)) = T ^ (-(6 : ℤ)) := by
        rw [zpow_neg, zpow_neg]; field_simp [hT_pos.ne']
      calc P.2 * P'.2 * (Real.sqrt T / ‖P'.1 - P.1‖) ^ 16
          ≤ T ^ 2 * (T ^ (-(8 : ℤ)) * ((d : ℝ) - 1) ^ (-(16 : ℤ))) :=
            mul_le_mul hPP' hpow16 (by positivity) (by positivity)
        _ = (T ^ 2 * T ^ (-(8 : ℤ))) * ((d : ℝ) - 1) ^ (-(16 : ℤ)) := by ring
        _ = T ^ (-(6 : ℤ)) * ((d : ℝ) - 1) ^ (-(16 : ℤ)) := by rw [hT28]
    calc ∑ P' ∈ S_d, P.2 * P'.2 * (Real.sqrt T / ‖P'.1 - P.1‖) ^ 16
        ≤ ∑ _P' ∈ S_d, T ^ (-(6 : ℤ)) * ((d : ℝ) - 1) ^ (-(16 : ℤ)) := Finset.sum_le_sum hpt_bd
      _ = (S_d.card : ℝ) * (T ^ (-(6 : ℤ)) * ((d : ℝ) - 1) ^ (-(16 : ℤ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (162 * (d : ℝ) ^ 2 * T ^ (1 + (1 : ℝ) / 100000)) * (T ^ (-(6 : ℤ)) * ((d : ℝ) - 1) ^ (-(16 : ℤ))) :=
          mul_le_mul_of_nonneg_right hSd_card (by positivity)
      _ = 162 * (T ^ (1 + (1 : ℝ) / 100000) * T ^ (-(6 : ℤ))) * ((d : ℝ) ^ 2 * ((d : ℝ) - 1) ^ (-(16 : ℤ))) := by ring
      _ ≤ 500 * P.2 ^ 2 * (((d : ℝ) - 1) * (d : ℝ))⁻¹ := by
          -- First: `T^(1 + 1/100000) * T^(-6) ≤ 1 ≤ P.2^2`
          have hT_le : T ^ (1 + (1 : ℝ) / 100000) * T ^ (-(6 : ℤ)) ≤ 1 := by
            rw [← Real.rpow_intCast, ← Real.rpow_add hT_pos]
            exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
          have hP2_ge1 : 1 ≤ P.2 ^ 2 := by nlinarith [hP_ge1]
          have hT_P2 : T ^ (1 + (1 : ℝ) / 100000) * T ^ (-(6 : ℤ)) ≤ P.2 ^ 2 := hT_le.trans hP2_ge1
          -- Second: `d^2 * (d - 1)^(-16) ≤ 2 * ((d - 1) * d)^(-1)` (since `d^3 ≤ 2 * (d - 1)^15` for `d ≥ 26`)
          have hd_le : (d : ℝ) ^ 2 * ((d : ℝ) - 1) ^ (-(16 : ℤ)) ≤ 2 * (((d : ℝ) - 1) * (d : ℝ))⁻¹ := by
            rw [zpow_neg, show ((d : ℝ) - 1) ^ (16 : ℤ) = ((d : ℝ) - 1) ^ (16 : ℕ) from zpow_natCast _ 16]
            have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
            rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hd1_pos 16)]
            have hinv : 2 * (((d : ℝ) - 1) * (d : ℝ))⁻¹ * ((d : ℝ) - 1) ^ 16 =
                2 * ((d : ℝ) - 1) ^ 15 / (d : ℝ) := by
              field_simp [hd1_pos.ne', hd_pos.ne']
            rw [hinv, le_div_iff₀ hd_pos]
            have hbase : (d : ℝ) ≤ 2 * ((d : ℝ) - 1) := by linarith
            have hpow3 : (d : ℝ) ^ 3 ≤ (2 * ((d : ℝ) - 1)) ^ 3 := pow_le_pow_left₀ hd_pos.le hbase 3
            have hpow15 : (2 * ((d : ℝ) - 1)) ^ 3 ≤ 2 * ((d : ℝ) - 1) ^ 15 := by
              have h1 : (8 : ℝ) ≤ 2 * ((d : ℝ) - 1) ^ 12 := by
                have h25 : (4 : ℝ) ≤ ((d : ℝ) - 1) ^ 12 := by
                  have hle : (2 : ℝ) ≤ (d : ℝ) - 1 := by linarith
                  calc (4 : ℝ) ≤ (2 : ℝ) ^ 12 := by norm_num
                    _ ≤ ((d : ℝ) - 1) ^ 12 := pow_le_pow_left₀ (by norm_num) hle 12
                linarith
              calc (2 * ((d : ℝ) - 1)) ^ 3 = 8 * ((d : ℝ) - 1) ^ 3 := by ring
                _ ≤ (2 * ((d : ℝ) - 1) ^ 12) * ((d : ℝ) - 1) ^ 3 :=
                    mul_le_mul_of_nonneg_right h1 (pow_nonneg hd1_pos.le 3)
                _ = 2 * ((d : ℝ) - 1) ^ 15 := by ring
            have hcube : (d : ℝ) ^ 2 * (d : ℝ) = (d : ℝ) ^ 3 := by ring
            linarith
          calc 162 * (T ^ (1 + (1 : ℝ) / 100000) * T ^ (-(6 : ℤ))) * ((d : ℝ) ^ 2 * ((d : ℝ) - 1) ^ (-(16 : ℤ)))
              ≤ 162 * P.2 ^ 2 * (2 * (((d : ℝ) - 1) * (d : ℝ))⁻¹) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hT_P2 (by norm_num)) hd_le (by positivity) (by positivity)
            _ = 324 * P.2 ^ 2 * (((d : ℝ) - 1) * (d : ℝ))⁻¹ := by ring
            _ ≤ 500 * P.2 ^ 2 * (((d : ℝ) - 1) * (d : ℝ))⁻¹ := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) (by positivity)
  calc ∑ d ∈ Finset.Icc 26 D_max, ∑ P' ∈ Y_far.filter (fun P' => shellOf P' = d),
          P.2 * P'.2 * (Real.sqrt T / ‖P'.1 - P.1‖) ^ 16
      ≤ ∑ d ∈ Finset.Icc 26 D_max, 500 * P.2 ^ 2 * (((d : ℝ) - 1) * (d : ℝ))⁻¹ :=
        Finset.sum_le_sum hshell_bd
    _ = 500 * P.2 ^ 2 * ∑ d ∈ Finset.Icc 26 D_max, (((d : ℝ) - 1) * (d : ℝ))⁻¹ := by
        rw [← Finset.mul_sum]
    _ ≤ 500 * P.2 ^ 2 * ∑ d ∈ Finset.Icc 2 D_max, (((d : ℝ) - 1) * (d : ℝ))⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega))
          (fun d hd _ => by
            have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hd).1
            have : 0 < ((d : ℝ) - 1) * (d : ℝ) := by nlinarith
            exact inv_nonneg.2 this.le)
    _ ≤ 500 * P.2 ^ 2 * 1 := mul_le_mul_of_nonneg_left (sum_inv_pred_mul_le D_max) (by positivity)
    _ ≤ 1000 * P.2 ^ 2 := by linarith [sq_nonneg P.2]

set_option maxHeartbeats 800000 in
/-- **Step 4 Cross-Group Sum Bound** (for a fixed later parameter `P' = (Y', R')` with `T^8 ≤ R'`):
Summing a pointwise inner-product bound `ip_bd P` over all `P ∈ P_grp` (group `T`,
`T^{1-τ} ≤ P.2 < T`, `≤ T^{1 + 1/100000}` points per `T`-cube) across all four spatial regions
(near shell `|D - R'| ≤ 4 T`, mid shell `R'/2 ≤ D ≤ 2 R' ∧ 4 T < |D - R'|`,
interior `D < R'/2`, exterior `D > 2 R'`) yields `≤ C_cross * C_ip * R'^2 * T^(-2)`. -/
lemma step4_cross_group_sum_le
    (hSphCount : ∀ (v_sp : Space 3) (T : ℝ) (Y : Space 3) (R : ℝ) (I : Finset (Fin 3 → ℤ)),
      0 < T → 22 * T ≤ R →
      (∀ idx ∈ I,
        let x₀ : Space 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
          (fun i => v_sp i + ((idx i : ℝ) + 1 / 2) * T)
        |‖x₀ - Y‖ - R| ≤ 20 * T) →
      (I.card : ℝ) ≤ 1600 * (R / T) ^ 2)
    (T : ℝ) (hT : 100 ≤ T) (v : Param 3) (P_grp : Finset (Param 3))
    (hP_rad : ∀ P ∈ P_grp, T ^ (1 - (1 : ℝ) / 10 ^ 16) ≤ P.2 ∧ P.2 < T)
    (hP_cube : ∀ idx : (Fin 3 → ℤ) × ℤ,
      ((P_grp.filter (fun P => P ∈ paramCube T v idx)).card : ℝ) ≤ T ^ (1 + (1 : ℝ) / 100000))
    (Y' : Space 3) (R' C_ip : ℝ) (hR' : T ^ 8 ≤ R') (hC_ip : 0 ≤ C_ip)
    (ip_bd : Param 3 → ℝ) (hip_nn : ∀ P ∈ P_grp, 0 ≤ ip_bd P)
    (h_near : ∀ P ∈ P_grp, |‖P.1 - Y'‖ - R'| ≤ 4 * T →
      ip_bd P ≤ C_ip * P.2 * T ^ (-2 - (1 : ℝ) / 100))
    (h_mid : ∀ P ∈ P_grp, R' / 2 ≤ ‖P.1 - Y'‖ → ‖P.1 - Y'‖ ≤ 2 * R' → 4 * T < |‖P.1 - Y'‖ - R'| →
      ip_bd P ≤ C_ip * P.2 * (1 + |R' - P.2 - ‖P.1 - Y'‖|) ^ (-(40 : ℤ)))
    (h_int : ∀ P ∈ P_grp, ‖P.1 - Y'‖ < R' / 2 →
      ip_bd P ≤ C_ip * P.2 * R' * (R' - P.2) ^ (-(16 : ℤ)))
    (h_ext : ∀ P ∈ P_grp, 2 * R' < ‖P.1 - Y'‖ →
      ip_bd P ≤ C_ip * P.2 * R' * (Real.sqrt R' / ‖P.1 - Y'‖) ^ 16) :
    ∑ P ∈ P_grp, ip_bd P ≤ 10 ^ 9 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) := by
  have hT_pos : 0 < T := by linarith
  have hT_ge1 : 1 ≤ T := by linarith
  have hR'_pos : 0 < R' := lt_of_lt_of_le (pow_pos hT_pos 8) hR'
  have hT2_le_R' : 100 * T ≤ R' := by
    have h1 : 100 * T ≤ T ^ 2 := by nlinarith
    have h2 : T ^ 2 ≤ T ^ 8 := pow_le_pow_right₀ hT_ge1 (by norm_num)
    linarith
  let cubeIdx : Param 3 → (Fin 3 → ℤ) × ℤ := fun Q =>
    (fun c => Int.floor ((Q.1 c - v.1 c) / T), Int.floor ((Q.2 - v.2) / T))
  have hQ_in : ∀ Q : Param 3, Q ∈ paramCube T v (cubeIdx Q) := by
    intro Q
    refine ⟨fun c => ?_, ?_⟩
    · have hfl := Int.floor_le ((Q.1 c - v.1 c) / T)
      have hlt := Int.lt_floor_add_one ((Q.1 c - v.1 c) / T)
      exact ⟨by have := (le_div_iff₀ hT_pos).1 hfl; linarith,
             by have := (div_lt_iff₀ hT_pos).1 hlt; linarith⟩
    · have hfl := Int.floor_le ((Q.2 - v.2) / T)
      have hlt := Int.lt_floor_add_one ((Q.2 - v.2) / T)
      exact ⟨by have := (le_div_iff₀ hT_pos).1 hfl; linarith,
             by have := (div_lt_iff₀ hT_pos).1 hlt; linarith⟩
  -- Radial indices in `P_grp` span at most 3 integers (since `P.2 ∈ [1, T)`)
  have hrad_range : ∃ z₀ : ℤ, ∀ P ∈ P_grp, (cubeIdx P).2 ∈ Finset.Icc z₀ (z₀ + 2) := by
    refine ⟨Int.floor ((-v.2) / T), fun P hP => ?_⟩
    have hP_pos : 0 ≤ P.2 := le_trans (Real.rpow_nonneg hT_pos.le _) (hP_rad P hP).1
    have hP_lt : P.2 < T := (hP_rad P hP).2
    have h1 : (-v.2) / T ≤ (P.2 - v.2) / T := div_le_div_of_nonneg_right (by linarith) hT_pos.le
    have h2 : (P.2 - v.2) / T < (-v.2) / T + 1 := by
      rw [div_lt_iff₀ hT_pos]
      have : ((-v.2) / T + 1) * T = -v.2 + T := by field_simp [hT_pos.ne']
      linarith
    have hfl1 : Int.floor ((-v.2) / T) ≤ Int.floor ((P.2 - v.2) / T) := Int.floor_mono h1
    have hfl2 : Int.floor ((P.2 - v.2) / T) ≤ Int.floor ((-v.2) / T) + 2 := by
      have hlt_fl := Int.lt_floor_add_one ((-v.2) / T)
      have hle_fl := Int.floor_le ((P.2 - v.2) / T)
      have hlt_r : (Int.floor ((P.2 - v.2) / T) : ℝ) < (Int.floor ((-v.2) / T) : ℝ) + 2 := by linarith
      have hlt_z : Int.floor ((P.2 - v.2) / T) < Int.floor ((-v.2) / T) + 2 := by exact_mod_cast hlt_r
      omega
    exact Finset.mem_Icc.2 ⟨hfl1, hfl2⟩
  obtain ⟨z₀, hz₀⟩ := hrad_range
  -- Helper: bound cardinality of any `S ⊆ P_grp` by `3 * (#spatial cubes) * T^{1 + 1/100000}`
  have hcard_from_sp : ∀ S : Finset (Param 3), S ⊆ P_grp →
      (S.card : ℝ) ≤ 3 * ((S.image (fun P => (cubeIdx P).1)).card : ℝ) * T ^ (1 + (1 : ℝ) / 100000) := by
    intro S hS
    let C_sp : Finset (Fin 3 → ℤ) := S.image (fun P => (cubeIdx P).1)
    let C_full : Finset ((Fin 3 → ℤ) × ℤ) := C_sp ×ˢ Finset.Icc z₀ (z₀ + 2)
    have hsub : S ⊆ C_full.biUnion (fun idx => P_grp.filter (fun Q => Q ∈ paramCube T v idx)) := by
      intro Q hQ
      have hQ_grp := hS hQ
      refine Finset.mem_biUnion.2 ⟨cubeIdx Q, Finset.mem_product.2
        ⟨Finset.mem_image.2 ⟨Q, hQ, rfl⟩, hz₀ Q hQ_grp⟩,
        Finset.mem_filter.2 ⟨hQ_grp, hQ_in Q⟩⟩
    have hnat : S.card ≤ ∑ idx ∈ C_full, (P_grp.filter (fun Q => Q ∈ paramCube T v idx)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hreal : (S.card : ℝ) ≤ ∑ idx ∈ C_full, ((P_grp.filter (fun Q => Q ∈ paramCube T v idx)).card : ℝ) := by
      exact_mod_cast hnat
    have hCfull_card : (C_full.card : ℝ) = 3 * (C_sp.card : ℝ) := by
      dsimp [C_full]
      rw [Finset.card_product, Int.card_Icc]
      have h3 : (z₀ + 2 + 1 - z₀).toNat = 3 := by omega
      rw [h3]; push_cast; ring
    calc (S.card : ℝ)
        ≤ ∑ _idx ∈ C_full, T ^ (1 + (1 : ℝ) / 100000) := hreal.trans (Finset.sum_le_sum fun idx _ => hP_cube idx)
      _ = (C_full.card : ℝ) * T ^ (1 + (1 : ℝ) / 100000) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 3 * (C_sp.card : ℝ) * T ^ (1 + (1 : ℝ) / 100000) := by rw [hCfull_card]
  -- Helper: spatial cube center `x₀(c)` is within `2 * T` of any `P` in that spatial cube
  have hcenter_dist : ∀ P : Param 3,
      let x₀ : Space 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (fun i => v.1 i + (((cubeIdx P).1 i : ℝ) + 1 / 2) * T)
      ‖x₀ - P.1‖ ≤ 2 * T := by
    intro P x₀
    have hsq : ‖x₀ - P.1‖ ^ 2 ≤ (2 * T) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      have hcoord : ∀ i : Fin 3, ((x₀ - P.1) i) ^ 2 ≤ T ^ 2 := by
        intro i
        have hi := (hQ_in P).1 i
        have hxi : x₀ i = v.1 i + (((cubeIdx P).1 i : ℝ) + 1 / 2) * T := rfl
        have hdiff : |(x₀ - P.1) i| ≤ T := by
          change |x₀ i - P.1 i| ≤ T
          rw [hxi, abs_le]; constructor <;> linarith
        exact sq_le_sq' (by linarith [(abs_le.1 hdiff).1]) (abs_le.1 hdiff).2
      have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2
      nlinarith [sq_nonneg T]
    exact le_of_sq_le_sq hsq (by linarith)
  -- Partition `P_grp` into the 4 regions
  let S_near := P_grp.filter fun P => |‖P.1 - Y'‖ - R'| ≤ 4 * T
  let S_mid := P_grp.filter fun P => R' / 2 ≤ ‖P.1 - Y'‖ ∧ ‖P.1 - Y'‖ ≤ 2 * R' ∧ 4 * T < |‖P.1 - Y'‖ - R'|
  let S_int := P_grp.filter fun P => ‖P.1 - Y'‖ < R' / 2
  let S_ext := P_grp.filter fun P => 2 * R' < ‖P.1 - Y'‖
  have hcover_4 : P_grp ⊆ S_near ∪ S_mid ∪ S_int ∪ S_ext := by
    intro P hP
    by_cases h1 : ‖P.1 - Y'‖ < R' / 2
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hP, h1⟩))
    · by_cases h2 : 2 * R' < ‖P.1 - Y'‖
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hP, h2⟩)
      · by_cases h3 : |‖P.1 - Y'‖ - R'| ≤ 4 * T
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hP, h3⟩)))
        · push Not at h1 h2 h3
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.2 ⟨hP, h1, h2, h3⟩)))
  have hsum_4 : ∑ P ∈ P_grp, ip_bd P ≤
      (∑ P ∈ S_near, ip_bd P) + (∑ P ∈ S_mid, ip_bd P) + (∑ P ∈ S_int, ip_bd P) + (∑ P ∈ S_ext, ip_bd P) := by
    have hnn_u : ∀ S₁ S₂ : Finset (Param 3), S₁ ⊆ P_grp → S₂ ⊆ P_grp →
        ∑ P ∈ S₁ ∪ S₂, ip_bd P ≤ (∑ P ∈ S₁, ip_bd P) + (∑ P ∈ S₂, ip_bd P) := by
      intro S₁ S₂ h1 h2
      have h12 := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := ip_bd)
      have hint_nn : 0 ≤ ∑ P ∈ S₁ ∩ S₂, ip_bd P :=
        Finset.sum_nonneg fun P hP => hip_nn P (h1 (Finset.mem_inter.1 hP).1)
      linarith
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcover_4 (fun P hP _ => by
      have : P ∈ P_grp := by
        simp only [Finset.mem_union, S_near, S_mid, S_int, S_ext, Finset.mem_filter] at hP
        rcases hP with (((h | h) | h) | h) <;> exact h.1
      exact hip_nn P this)
    have hsub1 : S_near ⊆ P_grp := Finset.filter_subset _ _
    have hsub2 : S_mid ⊆ P_grp := Finset.filter_subset _ _
    have hsub3 : S_int ⊆ P_grp := Finset.filter_subset _ _
    have hsub4 : S_ext ⊆ P_grp := Finset.filter_subset _ _
    have hu1 := hnn_u (S_near ∪ S_mid ∪ S_int) S_ext (Finset.union_subset (Finset.union_subset hsub1 hsub2) hsub3) hsub4
    have hu2 := hnn_u (S_near ∪ S_mid) S_int (Finset.union_subset hsub1 hsub2) hsub3
    have hu3 := hnn_u S_near S_mid hsub1 hsub2
    linarith
  -- Region 1: `S_near` (`≤ 4800 * C_ip * R'^2 * T^(-2)`)
  have hbd_near : ∑ P ∈ S_near, ip_bd P ≤ 10 ^ 5 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) := by
    let C_sp := S_near.image (fun P => (cubeIdx P).1)
    have hCsp : (C_sp.card : ℝ) ≤ 1600 * (R' / T) ^ 2 := by
      refine hSphCount v.1 T Y' R' C_sp hT_pos (by linarith) fun idx hidx => ?_
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hidx
      have hP_near : |‖P.1 - Y'‖ - R'| ≤ 4 * T := (Finset.mem_filter.1 hP).2
      have hcd := hcenter_dist P
      set x₀ : Space 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (fun i => v.1 i + (((cubeIdx P).1 i : ℝ) + 1 / 2) * T)
      have htri : |‖x₀ - Y'‖ - ‖P.1 - Y'‖| ≤ ‖x₀ - P.1‖ := by
        simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x₀ - Y') (P.1 - Y')
      have hcomb : |‖x₀ - Y'‖ - R'| ≤ |‖x₀ - Y'‖ - ‖P.1 - Y'‖| + |‖P.1 - Y'‖ - R'| := by
        simpa [sub_add_sub_cancel] using abs_add_le (‖x₀ - Y'‖ - ‖P.1 - Y'‖) (‖P.1 - Y'‖ - R')
      linarith
    have hcard := (hcard_from_sp S_near (Finset.filter_subset _ _)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCsp (by norm_num))
        (Real.rpow_nonneg hT_pos.le _))
    have hpt : ∀ P ∈ S_near, ip_bd P ≤ C_ip * T * T ^ (-2 - (1 : ℝ) / 100) := fun P hP => by
      have h1 := h_near P (Finset.mem_filter.1 hP).1 (Finset.mem_filter.1 hP).2
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hP_rad P (Finset.mem_filter.1 hP).1).2.le hC_ip)
        (Real.rpow_nonneg hT_pos.le _))
    calc ∑ P ∈ S_near, ip_bd P
        ≤ (S_near.card : ℝ) * (C_ip * T * T ^ (-2 - (1 : ℝ) / 100)) := by
          simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hpt
      _ ≤ (3 * (1600 * (R' / T) ^ 2) * T ^ (1 + (1 : ℝ) / 100000)) *
            (C_ip * T * T ^ (-2 - (1 : ℝ) / 100)) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg (mul_nonneg hC_ip hT_pos.le) (Real.rpow_nonneg hT_pos.le _))
      _ = 4800 * C_ip * R' ^ 2 * (T ^ (1 + (1 : ℝ) / 100000) * T ^ (-2 - (1 : ℝ) / 100) * T⁻¹) := by
          rw [div_pow]; field_simp [hT_pos.ne']; ring
      _ ≤ 10 ^ 5 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) := by
          have hTpow : T ^ (1 + (1 : ℝ) / 100000) * T ^ (-2 - (1 : ℝ) / 100) * T⁻¹ ≤ T ^ (-(2 : ℤ)) := by
            rw [← Real.rpow_neg_one T, ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos, ← Real.rpow_intCast]
            exact Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
          have h1 : 4800 * C_ip * R' ^ 2 * (T ^ (1 + (1 : ℝ) / 100000) * T ^ (-2 - (1 : ℝ) / 100) * T⁻¹) ≤
              4800 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) :=
            mul_le_mul_of_nonneg_left hTpow (by positivity)
          have h2 : (4800 : ℝ) ≤ 10 ^ 5 := by norm_num
          exact h1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hC_ip) (sq_nonneg R'))
            (by positivity))
  -- Region 2: `S_mid` (grouped by shell `m = ⌊|D - R'| / T⌋ ≥ 4`)
  have hbd_mid : ∑ P ∈ S_mid, ip_bd P ≤ 10 ^ 6 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) := by
    let mOf : Param 3 → ℕ := fun P => Nat.floor (|‖P.1 - Y'‖ - R'| / T)
    let M_max : ℕ := max 4 (S_mid.sup mOf)
    have hm_ge4 : ∀ P ∈ S_mid, 4 ≤ mOf P := by
      intro P hP
      have hgt : 4 * T < |‖P.1 - Y'‖ - R'| := (Finset.mem_filter.1 hP).2.2.2
      have h4 : (4 : ℝ) ≤ |‖P.1 - Y'‖ - R'| / T := (le_div_iff₀ hT_pos).2 hgt.le
      exact Nat.le_floor h4
    have hpart : (Finset.Icc 4 M_max).biUnion (fun m => S_mid.filter (fun P => mOf P = m)) = S_mid := by
      refine Finset.Subset.antisymm (fun P hP => by
        obtain ⟨_, _, hm⟩ := Finset.mem_biUnion.1 hP; exact (Finset.mem_filter.1 hm).1) (fun P hP => ?_)
      exact Finset.mem_biUnion.2 ⟨mOf P, Finset.mem_Icc.2 ⟨hm_ge4 P hP, le_trans (Finset.le_sup hP) (le_max_right _ _)⟩,
        Finset.mem_filter.2 ⟨hP, rfl⟩⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 4 M_max)) (fun m => S_mid.filter (fun P => mOf P = m)) := by
      intro m₁ _ m₂ _ hne
      refine Finset.disjoint_left.2 fun P h1 h2 => hne ?_
      rw [← (Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2]
    rw [← hpart, Finset.sum_biUnion hdisj]
    have hshell : ∀ m ∈ Finset.Icc 4 M_max,
        ∑ P ∈ S_mid.filter (fun P => mOf P = m), ip_bd P ≤
          5 * 10 ^ 5 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) * (((m : ℝ) - 1) * (m : ℝ))⁻¹ := by
      intro m hm
      have hm4 : 4 ≤ m := (Finset.mem_Icc.1 hm).1
      have hm_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
      let Sm := S_mid.filter (fun P => mOf P = m)
      change ∑ P ∈ Sm, ip_bd P ≤ _
      by_cases hSm_emp : Sm = ∅
      · rw [hSm_emp, Finset.sum_empty]
        have : 0 < ((m : ℝ) - 1) * (m : ℝ) := by nlinarith
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC_ip) (sq_nonneg R'))
          (by positivity)) (inv_nonneg.2 this.le)
      · -- Split `Sm` into `‖P.1 - Y'‖ ≥ R'` (radius `R' + m T`) and `‖P.1 - Y'‖ < R'` (radius `R' - m T`)
        obtain ⟨P_ex, hP_ex⟩ := Finset.nonempty_iff_ne_empty.2 hSm_emp
        have hmT_le_R' : (m : ℝ) * T ≤ R' := by
          have hP_mid := (Finset.mem_filter.1 hP_ex).1
          have hD_bd := (Finset.mem_filter.1 hP_mid).2
          have hfl : (m : ℝ) ≤ |‖P_ex.1 - Y'‖ - R'| / T := by
            rw [← (Finset.mem_filter.1 hP_ex).2]; exact Nat.floor_le (by positivity)
          have h1 : (m : ℝ) * T ≤ |‖P_ex.1 - Y'‖ - R'| := (le_div_iff₀ hT_pos).1 hfl
          have h2 : |‖P_ex.1 - Y'‖ - R'| ≤ R' := by rw [abs_le]; constructor <;> linarith [hD_bd.1, hD_bd.2.1]
          linarith
        let C_sp := Sm.image (fun P => (cubeIdx P).1)
        let C_pos := (Sm.filter (fun P => R' ≤ ‖P.1 - Y'‖)).image (fun P => (cubeIdx P).1)
        let C_neg := (Sm.filter (fun P => ‖P.1 - Y'‖ < R')).image (fun P => (cubeIdx P).1)
        have hC_sub : C_sp ⊆ C_pos ∪ C_neg := by
          intro c hc
          obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hc
          by_cases hge : R' ≤ ‖P.1 - Y'‖
          · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨P, Finset.mem_filter.2 ⟨hP, hge⟩, rfl⟩)
          · push Not at hge
            exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨P, Finset.mem_filter.2 ⟨hP, hge⟩, rfl⟩)
        have hCpos_card : (C_pos.card : ℝ) ≤ 1600 * ((R' + (m : ℝ) * T) / T) ^ 2 := by
          refine hSphCount v.1 T Y' (R' + (m : ℝ) * T) C_pos hT_pos (by nlinarith [hT_pos, hm_r, hT2_le_R']) fun idx hidx => ?_
          obtain ⟨P, hPf, rfl⟩ := Finset.mem_image.1 hidx
          obtain ⟨hPSm, hgeR'⟩ := Finset.mem_filter.1 hPf
          have hm_eq : mOf P = m := (Finset.mem_filter.1 hPSm).2
          have hfl : (m : ℝ) * T ≤ |‖P.1 - Y'‖ - R'| := (le_div_iff₀ hT_pos).1 (by rw [← hm_eq]; exact Nat.floor_le (by positivity))
          have hlt : |‖P.1 - Y'‖ - R'| < ((m : ℝ) + 1) * T := (div_lt_iff₀ hT_pos).1 (by rw [← hm_eq]; exact Nat.lt_floor_add_one _)
          rw [abs_of_nonneg (sub_nonneg.2 hgeR')] at hfl hlt
          have hcd := hcenter_dist P
          set x₀ : Space 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
            (fun i => v.1 i + (((cubeIdx P).1 i : ℝ) + 1 / 2) * T)
          have htri : |‖x₀ - Y'‖ - ‖P.1 - Y'‖| ≤ ‖x₀ - P.1‖ := by
            simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x₀ - Y') (P.1 - Y')
          rw [abs_le] at htri ⊢; constructor <;> linarith
        have hCneg_card : (C_neg.card : ℝ) ≤ 1600 * (R' / T) ^ 2 := by
          by_cases hCn_emp : C_neg = ∅
          · rw [hCn_emp]; simp; positivity
          · obtain ⟨c₀, hc₀⟩ := Finset.nonempty_iff_ne_empty.2 hCn_emp
            obtain ⟨P₀, hP₀f, _⟩ := Finset.mem_image.1 hc₀
            obtain ⟨hP₀Sm, hltR'⟩ := Finset.mem_filter.1 hP₀f
            have hD₀_ge : R' / 2 ≤ ‖P₀.1 - Y'‖ := (Finset.mem_filter.1 (Finset.mem_filter.1 hP₀Sm).1).2.1
            have hfl₀ : (m : ℝ) * T ≤ R' - ‖P₀.1 - Y'‖ := by
              have h1 : (m : ℝ) * T ≤ |‖P₀.1 - Y'‖ - R'| :=
                (le_div_iff₀ hT_pos).1 (by rw [← (Finset.mem_filter.1 hP₀Sm).2]; exact Nat.floor_le (by positivity))
              rwa [abs_of_neg (sub_neg.2 hltR'), neg_sub] at h1
            have hRneg_ge : 22 * T ≤ R' - (m : ℝ) * T := by linarith
            have h1 := hSphCount v.1 T Y' (R' - (m : ℝ) * T) C_neg hT_pos hRneg_ge fun idx hidx => by
              obtain ⟨P, hPf, rfl⟩ := Finset.mem_image.1 hidx
              obtain ⟨hPSm, hltP⟩ := Finset.mem_filter.1 hPf
              have hm_eq : mOf P = m := (Finset.mem_filter.1 hPSm).2
              have hfl : (m : ℝ) * T ≤ |‖P.1 - Y'‖ - R'| := (le_div_iff₀ hT_pos).1 (by rw [← hm_eq]; exact Nat.floor_le (by positivity))
              have hlt : |‖P.1 - Y'‖ - R'| < ((m : ℝ) + 1) * T := (div_lt_iff₀ hT_pos).1 (by rw [← hm_eq]; exact Nat.lt_floor_add_one _)
              rw [abs_of_neg (sub_neg.2 hltP), neg_sub] at hfl hlt
              have hcd := hcenter_dist P
              set x₀ : Space 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
                (fun i => v.1 i + (((cubeIdx P).1 i : ℝ) + 1 / 2) * T)
              have htri : |‖x₀ - Y'‖ - ‖P.1 - Y'‖| ≤ ‖x₀ - P.1‖ := by
                simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x₀ - Y') (P.1 - Y')
              rw [abs_le] at htri ⊢; constructor <;> linarith
            have hle_R' : ((R' - (m : ℝ) * T) / T) ^ 2 ≤ (R' / T) ^ 2 := by
              have hdiv : (R' - (m : ℝ) * T) / T ≤ R' / T := div_le_div_of_nonneg_right (by nlinarith) hT_pos.le
              exact pow_le_pow_left₀ (div_nonneg (by linarith) hT_pos.le) hdiv 2
            exact h1.trans (mul_le_mul_of_nonneg_left hle_R' (by norm_num))
        have hCsp_card : (C_sp.card : ℝ) ≤ 8000 * (R' / T) ^ 2 := by
          have hnat : C_sp.card ≤ C_pos.card + C_neg.card :=
            (Finset.card_le_card hC_sub).trans (Finset.card_union_le _ _)
          have hreal : (C_sp.card : ℝ) ≤ (C_pos.card : ℝ) + (C_neg.card : ℝ) := by exact_mod_cast hnat
          have hpos_le : ((R' + (m : ℝ) * T) / T) ^ 2 ≤ 4 * (R' / T) ^ 2 := by
            have h1 : (R' + (m : ℝ) * T) / T ≤ 2 * (R' / T) := by
              rw [show 2 * (R' / T) = (2 * R') / T by ring]
              exact div_le_div_of_nonneg_right (by linarith) hT_pos.le
            have h2 := pow_le_pow_left₀ (by positivity) h1 2
            rw [mul_pow] at h2
            norm_num at h2
            exact h2
          linarith
        have hSm_card := (hcard_from_sp Sm ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCsp_card (by norm_num))
            (Real.rpow_nonneg hT_pos.le _))
        have hpt : ∀ P ∈ Sm, ip_bd P ≤ C_ip * T * (((m : ℝ) - 1) * T) ^ (-(40 : ℤ)) := by
          intro P hPSm
          have hPmid := (Finset.mem_filter.1 hPSm).1
          have hPgrp := (Finset.mem_filter.1 hPmid).1
          have hD := (Finset.mem_filter.1 hPmid).2
          have h1 := h_mid P hPgrp hD.1 hD.2.1 hD.2.2
          have hm_eq : mOf P = m := (Finset.mem_filter.1 hPSm).2
          have hfl : (m : ℝ) * T ≤ |‖P.1 - Y'‖ - R'| :=
            (le_div_iff₀ hT_pos).1 (by rw [← hm_eq]; exact Nat.floor_le (by positivity))
          have hΔ_ge : ((m : ℝ) - 1) * T ≤ 1 + |R' - P.2 - ‖P.1 - Y'‖| := by
            have hP_lt : P.2 < T := (hP_rad P hPgrp).2
            have hP_pos : 0 ≤ P.2 := le_trans (Real.rpow_nonneg hT_pos.le _) (hP_rad P hPgrp).1
            have habs : |‖P.1 - Y'‖ - R'| ≤ |R' - P.2 - ‖P.1 - Y'‖| + P.2 := by
              have hrev : |‖P.1 - Y'‖ - R'| = |R' - ‖P.1 - Y'‖| := abs_sub_comm _ _
              rw [hrev]
              have htri := abs_add_le (R' - P.2 - ‖P.1 - Y'‖) P.2
              rw [show R' - P.2 - ‖P.1 - Y'‖ + P.2 = R' - ‖P.1 - Y'‖ by ring, abs_of_nonneg hP_pos] at htri
              exact htri
            linarith
          have hz_le : (1 + |R' - P.2 - ‖P.1 - Y'‖|) ^ (-(40 : ℤ)) ≤ (((m : ℝ) - 1) * T) ^ (-(40 : ℤ)) := by
            rw [zpow_neg, zpow_neg]
            exact inv_anti₀ (zpow_pos (by nlinarith) 40)
              (by exact_mod_cast pow_le_pow_left₀ (by nlinarith) hΔ_ge 40)
          exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hP_rad P hPgrp).2.le hC_ip) hz_le
            (by positivity) (by positivity))
        calc ∑ P ∈ Sm, ip_bd P
            ≤ (Sm.card : ℝ) * (C_ip * T * (((m : ℝ) - 1) * T) ^ (-(40 : ℤ))) := by
              simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hpt
          _ ≤ (3 * (8000 * (R' / T) ^ 2) * T ^ (1 + (1 : ℝ) / 100000)) *
                (C_ip * T * (((m : ℝ) - 1) * T) ^ (-(40 : ℤ))) :=
              mul_le_mul_of_nonneg_right hSm_card (by positivity)
          _ ≤ 5 * 10 ^ 5 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) * (((m : ℝ) - 1) * (m : ℝ))⁻¹ := by
              have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
              have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
              have hpow_split : (((m : ℝ) - 1) * T) ^ (-(40 : ℤ)) =
                  ((m : ℝ) - 1) ^ (-(40 : ℤ)) * T ^ (-(40 : ℤ)) := mul_zpow _ _ _
              rw [hpow_split, div_pow]
              have hm_inv : ((m : ℝ) - 1) ^ (-(40 : ℤ)) ≤ 2 * (((m : ℝ) - 1) * (m : ℝ))⁻¹ := by
                rw [zpow_neg, show ((m : ℝ) - 1) ^ (40 : ℤ) = ((m : ℝ) - 1) ^ (40 : ℕ) from zpow_natCast _ 40]
                rw [inv_le_comm₀ (pow_pos hm1_pos 40) (by positivity)]
                have h2 : (m : ℝ) ≤ 2 * ((m : ℝ) - 1) := by linarith
                have h3 : (2 : ℝ) ≤ ((m : ℝ) - 1) ^ 38 := by
                  calc (2 : ℝ) ≤ (3 : ℝ) ^ 38 := by norm_num
                    _ ≤ ((m : ℝ) - 1) ^ 38 := pow_le_pow_left₀ (by norm_num) (by linarith) 38
                have hprod : ((m : ℝ) - 1) * (m : ℝ) ≤ 2 * ((m : ℝ) - 1) ^ 2 := by nlinarith
                have h40 : 2 * ((m : ℝ) - 1) ^ 2 ≤ 2 * ((m : ℝ) - 1) ^ 40 := by
                  have : ((m : ℝ) - 1) ^ 2 ≤ ((m : ℝ) - 1) ^ 40 :=
                    pow_le_pow_right₀ (by linarith) (by omega)
                  linarith
                have hrhs : (2 * (((m : ℝ) - 1) * (m : ℝ))⁻¹)⁻¹ = (((m : ℝ) - 1) * (m : ℝ)) / 2 := by
                  field_simp [hm1_pos.ne', hm_pos.ne']
                rw [hrhs, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
                linarith
              have hT_comb : T ^ (1 + (1 : ℝ) / 100000) * T * T ^ (-(40 : ℤ)) / T ^ 2 ≤ T ^ (-(2 : ℤ)) := by
                have h1 : T ^ (1 + (1 : ℝ) / 100000) * T = T ^ (2 + (1 : ℝ) / 100000) := by
                  rw [show (2 + (1 : ℝ) / 100000 : ℝ) = (1 + (1 : ℝ) / 100000) + 1 by ring,
                    Real.rpow_add_one hT_pos.ne']
                have h2 : T ^ (-(40 : ℤ)) / T ^ 2 = T ^ (-42 : ℝ) := by
                  rw [← Real.rpow_intCast T (-40),
                    show T ^ 2 = T ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
                    ← Real.rpow_sub hT_pos]
                  congr 1; norm_num
                rw [mul_div_assoc, h1, h2, ← Real.rpow_add hT_pos, ← Real.rpow_intCast T (-2)]
                exact Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
              have hrew : 3 * (8000 * (R' ^ 2 / T ^ 2)) * T ^ (1 + (1 : ℝ) / 100000) *
                  (C_ip * T * (((m : ℝ) - 1) ^ (-(40 : ℤ)) * T ^ (-(40 : ℤ)))) =
                  24000 * C_ip * R' ^ 2 * (T ^ (1 + (1 : ℝ) / 100000) * T * T ^ (-(40 : ℤ)) / T ^ 2) *
                  ((m : ℝ) - 1) ^ (-(40 : ℤ)) := by ring
              rw [hrew]
              calc 24000 * C_ip * R' ^ 2 * (T ^ (1 + (1 : ℝ) / 100000) * T * T ^ (-(40 : ℤ)) / T ^ 2) *
                    ((m : ℝ) - 1) ^ (-(40 : ℤ))
                  ≤ 24000 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) * (2 * (((m : ℝ) - 1) * (m : ℝ))⁻¹) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hT_comb (by positivity)) hm_inv (by positivity) (by positivity)
                _ = 48000 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) * (((m : ℝ) - 1) * (m : ℝ))⁻¹ := by ring
                _ ≤ 5 * 10 ^ 5 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) * (((m : ℝ) - 1) * (m : ℝ))⁻¹ := by
                    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hC_ip) (sq_nonneg R'))
                      (by positivity)) (by positivity)
    calc ∑ m ∈ Finset.Icc 4 M_max, ∑ P ∈ S_mid.filter (fun P => mOf P = m), ip_bd P
        ≤ ∑ m ∈ Finset.Icc 4 M_max, 5 * 10 ^ 5 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) * (((m : ℝ) - 1) * (m : ℝ))⁻¹ :=
          Finset.sum_le_sum hshell
      _ = 5 * 10 ^ 5 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) * ∑ m ∈ Finset.Icc 4 M_max, (((m : ℝ) - 1) * (m : ℝ))⁻¹ := by
          rw [← Finset.mul_sum]
      _ ≤ 5 * 10 ^ 5 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) * ∑ m ∈ Finset.Icc 2 M_max, (((m : ℝ) - 1) * (m : ℝ))⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega))
            (fun m hm _ => by
              have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hm).1
              have : 0 < ((m : ℝ) - 1) * (m : ℝ) := by nlinarith
              exact inv_nonneg.2 this.le)
      _ ≤ 5 * 10 ^ 5 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) * 1 :=
          mul_le_mul_of_nonneg_left (sum_inv_pred_mul_le M_max) (by positivity)
      _ ≤ 10 ^ 6 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) := by
          have hnn : 0 ≤ C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) := by positivity
          nlinarith
  -- Region 3: `S_int` (`D < R'/2`, `≤ (3 R'/T)^3` spatial cubes!)
  have hbd_int : ∑ P ∈ S_int, ip_bd P ≤ 10 ^ 8 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) := by
    let cY : Fin 3 → ℤ := fun i => Int.floor ((Y' i - v.1 i) / T)
    let K_int : ℕ := Nat.ceil (R' / T) + 2
    let C_sp := S_int.image (fun P => (cubeIdx P).1)
    have hCsp_sub : C_sp ⊆ Fintype.piFinset fun i : Fin 3 => Finset.Icc (cY i - (K_int : ℤ)) (cY i + (K_int : ℤ)) := by
      intro c hc
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hc
      have hD : ‖P.1 - Y'‖ < R' / 2 := (Finset.mem_filter.1 hP).2
      simp only [Fintype.mem_piFinset, Finset.mem_Icc]
      intro i
      have hci : |P.1 i - Y' i| < R' / 2 := lt_of_le_of_lt
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (P.1 - Y') i) hD
      have hdiv_diff : |(P.1 i - v.1 i) / T - (Y' i - v.1 i) / T| < R' / T := by
        rw [← sub_div, show P.1 i - v.1 i - (Y' i - v.1 i) = P.1 i - Y' i by ring,
          abs_div, abs_of_pos hT_pos]
        exact div_lt_div_of_pos_right (by linarith [hR'_pos]) hT_pos
      have hfl_P := Int.floor_le ((P.1 i - v.1 i) / T)
      have hlt_P := Int.lt_floor_add_one ((P.1 i - v.1 i) / T)
      have hfl_Y := Int.floor_le ((Y' i - v.1 i) / T)
      have hlt_Y := Int.lt_floor_add_one ((Y' i - v.1 i) / T)
      have hK_ge : R' / T + 2 ≤ (K_int : ℝ) := by
        dsimp [K_int]; push_cast; linarith [Nat.le_ceil (R' / T)]
      have hlo : (cY i : ℝ) - (K_int : ℝ) < ((cubeIdx P).1 i : ℝ) := by
        dsimp [cY, cubeIdx]; linarith [(abs_lt.1 hdiv_diff).1]
      have hhi : ((cubeIdx P).1 i : ℝ) < (cY i : ℝ) + (K_int : ℝ) := by
        dsimp [cY, cubeIdx]; linarith [(abs_lt.1 hdiv_diff).2]
      have hlo_z : cY i - (K_int : ℤ) < (cubeIdx P).1 i := by exact_mod_cast hlo
      have hhi_z : (cubeIdx P).1 i < cY i + (K_int : ℤ) := by exact_mod_cast hhi
      omega
    have hCsp_card : (C_sp.card : ℝ) ≤ 27 * (R' / T) ^ 3 := by
      have hnat : C_sp.card ≤ (2 * K_int + 1) ^ 3 := by
        calc C_sp.card ≤ (Fintype.piFinset fun i : Fin 3 => Finset.Icc (cY i - (K_int : ℤ)) (cY i + (K_int : ℤ))).card :=
              Finset.card_le_card hCsp_sub
          _ = ∏ i : Fin 3, (Finset.Icc (cY i - (K_int : ℤ)) (cY i + (K_int : ℤ))).card := Fintype.card_piFinset _
          _ = (2 * K_int + 1) ^ 3 := by
              have hcard_i : ∀ i : Fin 3, (Finset.Icc (cY i - (K_int : ℤ)) (cY i + (K_int : ℤ))).card = 2 * K_int + 1 := fun i => by
                rw [Int.card_Icc]; omega
              simp_rw [hcard_i]; simp
      have hreal : (C_sp.card : ℝ) ≤ (2 * (K_int : ℝ) + 1) ^ 3 := by exact_mod_cast hnat
      have hK_le : 2 * (K_int : ℝ) + 1 ≤ 3 * (R' / T) := by
        have hceil : (Nat.ceil (R' / T) : ℝ) < R' / T + 1 := Nat.ceil_lt_add_one (by positivity)
        have hRT : (100 : ℝ) ≤ R' / T := (le_div_iff₀ hT_pos).2 hT2_le_R'
        dsimp [K_int]; push_cast; linarith
      exact hreal.trans ((pow_le_pow_left₀ (by positivity) hK_le 3).trans (by ring_nf; exact le_rfl))
    have hSint_card := (hcard_from_sp S_int (Finset.filter_subset _ _)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCsp_card (by norm_num))
        (Real.rpow_nonneg hT_pos.le _))
    have hpt : ∀ P ∈ S_int, ip_bd P ≤ C_ip * T * R' * (R' / 2) ^ (-(16 : ℤ)) := by
      intro P hP
      have hPgrp := (Finset.mem_filter.1 hP).1
      have h1 := h_int P hPgrp (Finset.mem_filter.1 hP).2
      have hR_sub : R' / 2 ≤ R' - P.2 := by linarith [(hP_rad P hPgrp).2, hT2_le_R']
      have hz_le : (R' - P.2) ^ (-(16 : ℤ)) ≤ (R' / 2) ^ (-(16 : ℤ)) := by
        rw [zpow_neg, zpow_neg]
        exact inv_anti₀ (zpow_pos (by linarith) 16)
          (by exact_mod_cast pow_le_pow_left₀ (by linarith) hR_sub 16)
      exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hP_rad P hPgrp).2.le hC_ip) hR'_pos.le) hz_le
        (by positivity) (by positivity))
    calc ∑ P ∈ S_int, ip_bd P
        ≤ (S_int.card : ℝ) * (C_ip * T * R' * (R' / 2) ^ (-(16 : ℤ))) := by
          simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hpt
      _ ≤ (3 * (27 * (R' / T) ^ 3) * T ^ (1 + (1 : ℝ) / 100000)) *
            (C_ip * T * R' * (R' / 2) ^ (-(16 : ℤ))) :=
          mul_le_mul_of_nonneg_right hSint_card (by positivity)
      _ ≤ 10 ^ 8 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) := by
          have hpow16 : (R' / 2) ^ (-(16 : ℤ)) = 65536 * R' ^ (-(16 : ℤ)) := by
            rw [div_zpow, zpow_neg, zpow_neg,
              show (2 : ℝ) ^ (16 : ℤ) = (2 : ℝ) ^ (16 : ℕ) from zpow_natCast _ 16,
              show R' ^ (16 : ℤ) = R' ^ (16 : ℕ) from zpow_natCast _ 16]
            norm_num; field_simp [hR'_pos.ne']
          rw [hpow16, div_pow]
          -- Bound `R'^(3 + 1 - 16) * T^(1 + 1/100000 + 1 - 3) = R'^(-12) * T^(-1 + 1/100000) ≤ R'^2 * T^(-2)`
          have hRT_le : R' ^ 3 / T ^ 3 * T ^ (1 + (1 : ℝ) / 100000) * T * R' * R' ^ (-(16 : ℤ)) ≤
              R' ^ 2 * T ^ (-(2 : ℤ)) := by
            have hR14 : R' ^ (-(12 : ℤ)) ≤ R' ^ 2 * T ^ (-(2 : ℤ)) := by
              have h1 : T ^ 2 ≤ R' ^ 14 := by
                have h2 : T ^ 2 ≤ R' := le_trans (pow_le_pow_right₀ hT_ge1 (by norm_num : 2 ≤ 8)) hR'
                have h3 : R' ≤ R' ^ 14 := le_self_pow₀ (by linarith) (by norm_num)
                exact h2.trans h3
              rw [zpow_neg, zpow_neg,
                show R' ^ (12 : ℤ) = R' ^ (12 : ℕ) from zpow_natCast _ 12,
                show T ^ (2 : ℤ) = T ^ (2 : ℕ) from zpow_natCast _ 2]
              rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (pow_pos hR'_pos 12) (sq_pos_of_pos hT_pos)]
              nlinarith [show R' ^ 2 * R' ^ 12 = R' ^ 14 by ring]
            have hT_le1 : T ^ (1 + (1 : ℝ) / 100000) * T / T ^ 3 ≤ 1 := by
              rw [div_le_one (pow_pos hT_pos 3)]
              have h1 : T ^ (1 + (1 : ℝ) / 100000) * T = T ^ (2 + (1 : ℝ) / 100000) := by
                rw [show (2 + (1 : ℝ) / 100000 : ℝ) = (1 + (1 : ℝ) / 100000) + 1 by ring,
                  Real.rpow_add_one hT_pos.ne']
              rw [h1, show T ^ 3 = T ^ (3 : ℝ) by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
              exact Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
            have hR_eq : R' ^ 3 * R' * R' ^ (-(16 : ℤ)) = R' ^ (-(12 : ℤ)) := by
              rw [zpow_neg, zpow_neg,
                show R' ^ (16 : ℤ) = R' ^ (16 : ℕ) from zpow_natCast _ 16,
                show R' ^ (12 : ℤ) = R' ^ (12 : ℕ) from zpow_natCast _ 12]
              field_simp [hR'_pos.ne']
            calc R' ^ 3 / T ^ 3 * T ^ (1 + (1 : ℝ) / 100000) * T * R' * R' ^ (-(16 : ℤ))
                = (R' ^ 3 * R' * R' ^ (-(16 : ℤ))) * (T ^ (1 + (1 : ℝ) / 100000) * T / T ^ 3) := by ring
              _ = R' ^ (-(12 : ℤ)) * (T ^ (1 + (1 : ℝ) / 100000) * T / T ^ 3) := by rw [hR_eq]
              _ ≤ R' ^ (-(12 : ℤ)) * 1 := mul_le_mul_of_nonneg_left hT_le1 (by positivity)
              _ = R' ^ (-(12 : ℤ)) := mul_one _
              _ ≤ R' ^ 2 * T ^ (-(2 : ℤ)) := hR14
          have hrew : 3 * (27 * (R' ^ 3 / T ^ 3)) * T ^ (1 + (1 : ℝ) / 100000) *
              (C_ip * T * R' * (65536 * R' ^ (-(16 : ℤ)))) =
              5308416 * C_ip * (R' ^ 3 / T ^ 3 * T ^ (1 + (1 : ℝ) / 100000) * T * R' * R' ^ (-(16 : ℤ))) := by ring
          rw [hrew]
          have h1 := mul_le_mul_of_nonneg_left hRT_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5308416) hC_ip)
          have h2 : (5308416 : ℝ) ≤ 10 ^ 8 := by norm_num
          calc _ ≤ 5308416 * C_ip * (R' ^ 2 * T ^ (-(2 : ℤ))) := h1
            _ = 5308416 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) := by ring
            _ ≤ 10 ^ 8 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h2 hC_ip) (sq_nonneg R')) (by positivity)
  -- Region 4: `S_ext` (`D > 2 R'`, grouped by lattice shell around `cY`)
  have hbd_ext : ∑ P ∈ S_ext, ip_bd P ≤ 10 ^ 8 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) := by
    let cY : Fin 3 → ℤ := fun i => Int.floor ((Y' i - v.1 i) / T)
    let shellY : Param 3 → ℕ := fun P =>
      Finset.univ.sup fun c : Fin 3 => (|(cubeIdx P).1 c - cY c|).toNat
    have hsh_ge : ∀ P ∈ S_ext, 2 ≤ shellY P ∧ (((shellY P : ℝ) - 1) * T) ≤ ‖P.1 - Y'‖ ∧
        R' / T ≤ (shellY P : ℝ) := by
      intro P hP
      have hD : 2 * R' < ‖P.1 - Y'‖ := (Finset.mem_filter.1 hP).2
      -- Find max coordinate of `P.1 - Y'` (at least `‖P.1 - Y'‖ / 2 > R'`)
      have hex_big : ∃ c : Fin 3, R' < |P.1 c - Y' c| := by
        by_contra hall; push Not at hall
        have hsq : ‖P.1 - Y'‖ ^ 2 ≤ 3 * R' ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
          have h0 : (P.1 0 - Y' 0) ^ 2 ≤ R' ^ 2 := by
            have := hall 0; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
          have h1 : (P.1 1 - Y' 1) ^ 2 ≤ R' ^ 2 := by
            have := hall 1; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
          have h2 : (P.1 2 - Y' 2) ^ 2 ≤ R' ^ 2 := by
            have := hall 2; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
          linarith
        have h4 : 4 * R' ^ 2 < ‖P.1 - Y'‖ ^ 2 := by nlinarith
        nlinarith [sq_pos_of_pos hR'_pos]
      obtain ⟨c_big, hc_big⟩ := hex_big
      have hRT_le_sh : R' / T ≤ (shellY P : ℝ) := by
        have hdiv : R' / T < |(P.1 c_big - v.1 c_big) / T - (Y' c_big - v.1 c_big) / T| := by
          rw [← sub_div, show P.1 c_big - v.1 c_big - (Y' c_big - v.1 c_big) = P.1 c_big - Y' c_big by ring,
            abs_div, abs_of_pos hT_pos]
          exact div_lt_div_of_pos_right hc_big hT_pos
        have hfl_P := Int.floor_le ((P.1 c_big - v.1 c_big) / T)
        have hlt_P := Int.lt_floor_add_one ((P.1 c_big - v.1 c_big) / T)
        have hfl_Y := Int.floor_le ((Y' c_big - v.1 c_big) / T)
        have hlt_Y := Int.lt_floor_add_one ((Y' c_big - v.1 c_big) / T)
        have hdiff_fl : R' / T - 1 ≤ |((cubeIdx P).1 c_big : ℝ) - (cY c_big : ℝ)| := by
          rcases le_or_gt ((P.1 c_big - v.1 c_big) / T) ((Y' c_big - v.1 c_big) / T) with hle | hgt
          · rw [abs_of_nonpos (sub_nonpos.2 hle), neg_sub] at hdiv
            have h1 : R' / T - 1 ≤ (cY c_big : ℝ) - ((cubeIdx P).1 c_big : ℝ) := by
              dsimp [cY, cubeIdx]; linarith
            exact h1.trans (by rw [abs_sub_comm]; exact le_abs_self _)
          · rw [abs_of_pos (sub_pos.2 hgt)] at hdiv
            have h1 : R' / T - 1 ≤ ((cubeIdx P).1 c_big : ℝ) - (cY c_big : ℝ) := by
              dsimp [cY, cubeIdx]; linarith
            exact h1.trans (le_abs_self _)
        -- Actually `|P.1 c - Y' c| > R'`, even better: `‖P.1 - Y'‖ > 2 R'`, so `max_c |P.1 c - Y' c| > (2 / √3) R' > 1.1 R'`, giving `R'/T ≤ shellY P`!
        have hex_big2 : ∃ c : Fin 3, (11 / 10 : ℝ) * R' < |P.1 c - Y' c| := by
          by_contra hall; push Not at hall
          have hsq : ‖P.1 - Y'‖ ^ 2 ≤ 3 * ((11 / 10 : ℝ) * R') ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
            simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
            have h0 : (P.1 0 - Y' 0) ^ 2 ≤ ((11 / 10 : ℝ) * R') ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hall 0) 2
            have h1 : (P.1 1 - Y' 1) ^ 2 ≤ ((11 / 10 : ℝ) * R') ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hall 1) 2
            have h2 : (P.1 2 - Y' 2) ^ 2 ≤ ((11 / 10 : ℝ) * R') ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hall 2) 2
            linarith
          have h4 : 4 * R' ^ 2 < ‖P.1 - Y'‖ ^ 2 := by nlinarith
          have h363 : 3 * ((11 / 10 : ℝ) * R') ^ 2 = (363 / 100 : ℝ) * R' ^ 2 := by ring
          nlinarith [sq_pos_of_pos hR'_pos]
        obtain ⟨c2, hc2⟩ := hex_big2
        have hdiv2 : (11 / 10 : ℝ) * (R' / T) < |(P.1 c2 - v.1 c2) / T - (Y' c2 - v.1 c2) / T| := by
          rw [← sub_div, show P.1 c2 - v.1 c2 - (Y' c2 - v.1 c2) = P.1 c2 - Y' c2 by ring,
            abs_div, abs_of_pos hT_pos, show (11 / 10 : ℝ) * (R' / T) = ((11 / 10 : ℝ) * R') / T by ring]
          exact div_lt_div_of_pos_right hc2 hT_pos
        have hfl_P2 := Int.floor_le ((P.1 c2 - v.1 c2) / T)
        have hlt_P2 := Int.lt_floor_add_one ((P.1 c2 - v.1 c2) / T)
        have hfl_Y2 := Int.floor_le ((Y' c2 - v.1 c2) / T)
        have hlt_Y2 := Int.lt_floor_add_one ((Y' c2 - v.1 c2) / T)
        have hRT100 : (100 : ℝ) ≤ R' / T := (le_div_iff₀ hT_pos).2 hT2_le_R'
        have hdiff2 : R' / T ≤ |((cubeIdx P).1 c2 : ℝ) - (cY c2 : ℝ)| := by
          rcases le_or_gt ((P.1 c2 - v.1 c2) / T) ((Y' c2 - v.1 c2) / T) with hle | hgt
          · rw [abs_of_nonpos (sub_nonpos.2 hle), neg_sub] at hdiv2
            have h1 : R' / T ≤ (cY c2 : ℝ) - ((cubeIdx P).1 c2 : ℝ) := by dsimp [cY, cubeIdx]; linarith
            exact h1.trans (by rw [abs_sub_comm]; exact le_abs_self _)
          · rw [abs_of_pos (sub_pos.2 hgt)] at hdiv2
            have h1 : R' / T ≤ ((cubeIdx P).1 c2 : ℝ) - (cY c2 : ℝ) := by dsimp [cY, cubeIdx]; linarith
            exact h1.trans (le_abs_self _)
        have hle_sh : (|(cubeIdx P).1 c2 - cY c2|).toNat ≤ shellY P :=
          Finset.le_sup (f := fun c : Fin 3 => (|(cubeIdx P).1 c - cY c|).toNat) (Finset.mem_univ c2)
        have hle_r : |((cubeIdx P).1 c2 : ℝ) - (cY c2 : ℝ)| ≤ (shellY P : ℝ) := by
          have hz_eq : ((|(cubeIdx P).1 c2 - cY c2|).toNat : ℤ) = |(cubeIdx P).1 c2 - cY c2| :=
            Int.toNat_of_nonneg (abs_nonneg _)
          have h1 : ((|(cubeIdx P).1 c2 - cY c2| : ℤ) : ℝ) ≤ (shellY P : ℝ) := by
            rw [← hz_eq]; exact_mod_cast hle_sh
          simpa [Int.cast_abs, Int.cast_sub] using h1
        exact hdiff2.trans hle_r
      have hsh2 : 2 ≤ shellY P := by
        have h100 : (100 : ℝ) ≤ (shellY P : ℝ) := le_trans ((le_div_iff₀ hT_pos).2 hT2_le_R') hRT_le_sh
        have hnat : 100 ≤ shellY P := by exact_mod_cast h100
        omega
      -- Lower bound `((shellY P : ℝ) - 1) * T ≤ ‖P.1 - Y'‖`
      have hdist_ge : (((shellY P : ℝ) - 1) * T) ≤ ‖P.1 - Y'‖ := by
        obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin 3)))
          Finset.univ_nonempty (fun j : Fin 3 => (|(cubeIdx P).1 j - cY j|).toNat)
        have hcoord_le : |P.1 c - Y' c| ≤ ‖P.1 - Y'‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (P.1 - Y') c
        have habs_z : |(cubeIdx P).1 c - cY c| = (shellY P : ℤ) := by
          have : (|(cubeIdx P).1 c - cY c|).toNat = shellY P := hc.symm
          omega
        have h1 := (hQ_in P).1 c
        have hY_lo : v.1 c + (cY c : ℝ) * T ≤ Y' c := by
          have := (le_div_iff₀ hT_pos).1 (Int.floor_le ((Y' c - v.1 c) / T)); linarith
        have hY_hi : Y' c < v.1 c + ((cY c : ℝ) + 1) * T := by
          have := (div_lt_iff₀ hT_pos).1 (Int.lt_floor_add_one ((Y' c - v.1 c) / T)); linarith
        have hcoord_ge : ((shellY P : ℝ) - 1) * T ≤ |P.1 c - Y' c| := by
          rcases eq_or_eq_neg_of_abs_eq habs_z with hpos | hneg
          · have hcast : ((cubeIdx P).1 c : ℝ) - (cY c : ℝ) = (shellY P : ℝ) := by exact_mod_cast hpos
            have : ((shellY P : ℝ) - 1) * T ≤ P.1 c - Y' c := by nlinarith
            exact this.trans (le_abs_self _)
          · have hcast : (cY c : ℝ) - ((cubeIdx P).1 c : ℝ) = (shellY P : ℝ) := by
              have : cY c - (cubeIdx P).1 c = (shellY P : ℤ) := by omega
              exact_mod_cast this
            have : ((shellY P : ℝ) - 1) * T ≤ -(P.1 c - Y' c) := by nlinarith
            exact this.trans (neg_le_abs _)
        exact hcoord_ge.trans hcoord_le
      exact ⟨hsh2, hdist_ge, hRT_le_sh⟩
    let D_max : ℕ := max 2 (S_ext.sup shellY)
    have hpart : (Finset.Icc 2 D_max).biUnion (fun d => S_ext.filter (fun P => shellY P = d)) = S_ext := by
      refine Finset.Subset.antisymm (fun P hP => by
        obtain ⟨_, _, hm⟩ := Finset.mem_biUnion.1 hP; exact (Finset.mem_filter.1 hm).1) (fun P hP => ?_)
      exact Finset.mem_biUnion.2 ⟨shellY P, Finset.mem_Icc.2 ⟨(hsh_ge P hP).1,
        le_trans (Finset.le_sup hP) (le_max_right _ _)⟩, Finset.mem_filter.2 ⟨hP, rfl⟩⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 2 D_max)) (fun d => S_ext.filter (fun P => shellY P = d)) := by
      intro d₁ _ d₂ _ hne
      refine Finset.disjoint_left.2 fun P h1 h2 => hne ?_
      rw [← (Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2]
    rw [← hpart, Finset.sum_biUnion hdisj]
    have hshell : ∀ d ∈ Finset.Icc 2 D_max,
        ∑ P ∈ S_ext.filter (fun P => shellY P = d), ip_bd P ≤
          10 ^ 8 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) * (((d : ℝ) - 1) * (d : ℝ))⁻¹ := by
      intro d hd
      have hd2 : 2 ≤ d := (Finset.mem_Icc.1 hd).1
      have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
      let Sd := S_ext.filter (fun P => shellY P = d)
      change ∑ P ∈ Sd, ip_bd P ≤ _
      by_cases hSd_emp : Sd = ∅
      · rw [hSd_emp, Finset.sum_empty]
        have : 0 < ((d : ℝ) - 1) * (d : ℝ) := by nlinarith
        exact mul_nonneg (by positivity) (inv_nonneg.2 this.le)
      · obtain ⟨P_ex, hP_ex⟩ := Finset.nonempty_iff_ne_empty.2 hSd_emp
        have hRT_le_d : R' / T ≤ (d : ℝ) := by
          rw [← (Finset.mem_filter.1 hP_ex).2]; exact (hsh_ge P_ex (Finset.mem_filter.1 hP_ex).1).2.2
        have hd_ge100 : (100 : ℝ) ≤ (d : ℝ) := le_trans ((le_div_iff₀ hT_pos).2 hT2_le_R') hRT_le_d
        have hCsp : ((Sd.image (fun P => (cubeIdx P).1)).card : ℝ) ≤ 54 * (d : ℝ) ^ 2 := by
          refine lattice_shell_card_le cY d (by omega) _ ?_
          intro c hc
          obtain ⟨P, hPSd, rfl⟩ := Finset.mem_image.1 hc
          have hsh : shellY P = d := (Finset.mem_filter.1 hPSd).2
          refine ⟨fun i => ?_, ?_⟩
          · have hle : (|(cubeIdx P).1 i - cY i|).toNat ≤ d := by
              rw [← hsh]
              exact Finset.le_sup (f := fun j : Fin 3 => (|(cubeIdx P).1 j - cY j|).toNat) (Finset.mem_univ i)
            omega
          · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin 3)))
              Finset.univ_nonempty (fun j : Fin 3 => (|(cubeIdx P).1 j - cY j|).toNat)
            refine ⟨i, ?_⟩
            have : (|(cubeIdx P).1 i - cY i|).toNat = d := by rw [← hsh]; exact hi.symm
            omega
        have hSd_card := (hcard_from_sp Sd ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCsp (by norm_num))
            (Real.rpow_nonneg hT_pos.le _))
        have hpt : ∀ P ∈ Sd, ip_bd P ≤ C_ip * T * R' ^ 9 * (((d : ℝ) - 1) * T) ^ (-(16 : ℤ)) := by
          intro P hPSd
          have hPext := (Finset.mem_filter.1 hPSd).1
          have hPgrp := (Finset.mem_filter.1 hPext).1
          have h1 := h_ext P hPgrp (Finset.mem_filter.1 hPext).2
          have hdist : ((d : ℝ) - 1) * T ≤ ‖P.1 - Y'‖ := by
            rw [← (Finset.mem_filter.1 hPSd).2]; exact (hsh_ge P hPext).2.1
          have hdiv : Real.sqrt R' / ‖P.1 - Y'‖ ≤ Real.sqrt R' / (((d : ℝ) - 1) * T) :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg R') (mul_pos hd1_pos hT_pos) hdist
          have hpow16 : (Real.sqrt R' / ‖P.1 - Y'‖) ^ 16 ≤ R' ^ 8 * (((d : ℝ) - 1) * T) ^ (-(16 : ℤ)) := by
            have h2 := pow_le_pow_left₀ (by positivity) hdiv 16
            have h3 : (Real.sqrt R' / (((d : ℝ) - 1) * T)) ^ 16 = R' ^ 8 * (((d : ℝ) - 1) * T) ^ (-(16 : ℤ)) := by
              rw [div_pow, show (Real.sqrt R') ^ 16 = ((Real.sqrt R') ^ 2) ^ 8 by ring,
                Real.sq_sqrt hR'_pos.le, zpow_neg,
                show (((d : ℝ) - 1) * T) ^ (16 : ℤ) = (((d : ℝ) - 1) * T) ^ (16 : ℕ) from zpow_natCast _ 16,
                div_eq_mul_inv]
            rwa [h3] at h2
          calc ip_bd P ≤ C_ip * P.2 * R' * (Real.sqrt R' / ‖P.1 - Y'‖) ^ 16 := h1
            _ ≤ C_ip * T * R' * (R' ^ 8 * (((d : ℝ) - 1) * T) ^ (-(16 : ℤ))) :=
                mul_le_mul (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hP_rad P hPgrp).2.le hC_ip) hR'_pos.le) hpow16
                  (by positivity) (by positivity)
            _ = C_ip * T * R' ^ 9 * (((d : ℝ) - 1) * T) ^ (-(16 : ℤ)) := by ring
        calc ∑ P ∈ Sd, ip_bd P
            ≤ (Sd.card : ℝ) * (C_ip * T * R' ^ 9 * (((d : ℝ) - 1) * T) ^ (-(16 : ℤ))) := by
              simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hpt
          _ ≤ (3 * (54 * (d : ℝ) ^ 2) * T ^ (1 + (1 : ℝ) / 100000)) *
                (C_ip * T * R' ^ 9 * (((d : ℝ) - 1) * T) ^ (-(16 : ℤ))) :=
              mul_le_mul_of_nonneg_right hSd_card (by positivity)
          _ ≤ 10 ^ 8 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) * (((d : ℝ) - 1) * (d : ℝ))⁻¹ := by
              rw [mul_zpow]
              -- Split `(d - 1)^(-16) = (d - 1)^(-12) * (d - 1)^(-4)`:
              -- `(d - 1)^(-12) ≤ (2 T / R')^12` and `d^2 * (d - 1)^(-4) ≤ 8 * ((d - 1) * d)^(-1)`!
              have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
              have hd_split : (d : ℝ) ^ 2 * ((d : ℝ) - 1) ^ (-(16 : ℤ)) ≤
                  2 ^ 15 * (T / R') ^ 12 * (((d : ℝ) - 1) * (d : ℝ))⁻¹ := by
                have hd1_ge : R' / (2 * T) ≤ (d : ℝ) - 1 := by
                  have : (d : ℝ) / 2 ≤ (d : ℝ) - 1 := by linarith
                  have h1 : R' / (2 * T) = (R' / T) / 2 := by ring
                  linarith
                have h12 : ((d : ℝ) - 1) ^ (-(12 : ℤ)) ≤ (2 * T / R') ^ 12 := by
                  rw [zpow_neg, show ((d : ℝ) - 1) ^ (12 : ℤ) = ((d : ℝ) - 1) ^ (12 : ℕ) from zpow_natCast _ 12]
                  have hinv : (2 * T / R') ^ 12 = ((R' / (2 * T)) ^ 12)⁻¹ := by
                    rw [← inv_pow]; congr 1; field_simp [hR'_pos.ne', hT_pos.ne']
                  rw [hinv]
                  exact inv_anti₀ (pow_pos (by positivity) 12) (pow_le_pow_left₀ (by positivity) hd1_ge 12)
                have h4 : (d : ℝ) ^ 2 * ((d : ℝ) - 1) ^ (-(4 : ℤ)) ≤ 8 * (((d : ℝ) - 1) * (d : ℝ))⁻¹ := by
                  rw [zpow_neg, show ((d : ℝ) - 1) ^ (4 : ℤ) = ((d : ℝ) - 1) ^ (4 : ℕ) from zpow_natCast _ 4,
                    ← div_eq_mul_inv, div_le_iff₀ (pow_pos hd1_pos 4)]
                  have hinv : 8 * (((d : ℝ) - 1) * (d : ℝ))⁻¹ * ((d : ℝ) - 1) ^ 4 =
                      8 * ((d : ℝ) - 1) ^ 3 / (d : ℝ) := by field_simp [hd1_pos.ne', hd_pos.ne']
                  rw [hinv, le_div_iff₀ hd_pos]
                  have h2 : (d : ℝ) ≤ 2 * ((d : ℝ) - 1) := by linarith
                  have hcube : (d : ℝ) ^ 3 ≤ (2 * ((d : ℝ) - 1)) ^ 3 := pow_le_pow_left₀ hd_pos.le h2 3
                  have h3_eq : (d : ℝ) ^ 2 * (d : ℝ) = (d : ℝ) ^ 3 := by ring
                  have h8_eq : (2 * ((d : ℝ) - 1)) ^ 3 = 8 * ((d : ℝ) - 1) ^ 3 := by ring
                  linarith
                have hsplit16 : ((d : ℝ) - 1) ^ (-(16 : ℤ)) =
                    ((d : ℝ) - 1) ^ (-(12 : ℤ)) * ((d : ℝ) - 1) ^ (-(4 : ℤ)) := by
                  rw [← zpow_add₀ hd1_pos.ne']; norm_num
                rw [hsplit16]
                calc (d : ℝ) ^ 2 * (((d : ℝ) - 1) ^ (-(12 : ℤ)) * ((d : ℝ) - 1) ^ (-(4 : ℤ)))
                    = ((d : ℝ) - 1) ^ (-(12 : ℤ)) * ((d : ℝ) ^ 2 * ((d : ℝ) - 1) ^ (-(4 : ℤ))) := by ring
                  _ ≤ (2 * T / R') ^ 12 * (8 * (((d : ℝ) - 1) * (d : ℝ))⁻¹) :=
                      mul_le_mul h12 h4 (by positivity) (by positivity)
                  _ = 2 ^ 15 * (T / R') ^ 12 * (((d : ℝ) - 1) * (d : ℝ))⁻¹ := by
                      rw [show (2 * T / R') = 2 * (T / R') by ring, mul_pow]; norm_num; ring
              have hRT_ext : T ^ (1 + (1 : ℝ) / 100000) * T * R' ^ 9 * T ^ (-(16 : ℤ)) * (T / R') ^ 12 ≤
                  R' ^ 2 * T ^ (-(2 : ℤ)) := by
                have h1 : R' ^ 9 * (T / R') ^ 12 = T ^ 12 * R' ^ (-(3 : ℤ)) := by
                  rw [div_pow, zpow_neg, show R' ^ (3 : ℤ) = R' ^ (3 : ℕ) from zpow_natCast _ 3]
                  field_simp [hR'_pos.ne']
                have h2 : T ^ (1 + (1 : ℝ) / 100000) * T * T ^ (-(16 : ℤ)) * T ^ 12 =
                    T ^ (-2 + (1 : ℝ) / 100000) := by
                  have ha : T ^ (1 + (1 : ℝ) / 100000) * T = T ^ (2 + (1 : ℝ) / 100000) := by
                    rw [show (2 + (1 : ℝ) / 100000 : ℝ) = (1 + (1 : ℝ) / 100000) + 1 by ring,
                      Real.rpow_add_one hT_pos.ne']
                  have hb : T ^ (-(16 : ℤ)) * T ^ 12 = T ^ (-4 : ℝ) := by
                    rw [← Real.rpow_intCast T (-16), ← Real.rpow_natCast T 12, ← Real.rpow_add hT_pos]
                    congr 1; norm_num
                  rw [mul_assoc (T ^ (1 + (1 : ℝ) / 100000) * T), ha, hb, ← Real.rpow_add hT_pos]
                  congr 1; norm_num
                have h3 : T ^ ((1 : ℝ) / 100000) * R' ^ (-(3 : ℤ)) ≤ R' ^ 2 := by
                  have hT_le_R : T ^ ((1 : ℝ) / 100000) ≤ R' := by
                    have hle1 : T ^ ((1 : ℝ) / 100000) ≤ T ^ (8 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
                    exact hle1.trans (by simpa using hR')
                  have hR_le : R' * R' ^ (-(3 : ℤ)) ≤ R' ^ 2 := by
                    rw [zpow_neg, show R' ^ (3 : ℤ) = R' ^ (3 : ℕ) from zpow_natCast _ 3,
                      ← div_eq_mul_inv, div_le_iff₀ (pow_pos hR'_pos 3)]
                    have hR5 : R' ≤ R' ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
                    have : R' ^ 2 * R' ^ 3 = R' ^ 5 := by ring
                    linarith
                  exact (mul_le_mul_of_nonneg_right hT_le_R (by positivity)).trans hR_le
                calc T ^ (1 + (1 : ℝ) / 100000) * T * R' ^ 9 * T ^ (-(16 : ℤ)) * (T / R') ^ 12
                    = (T ^ (1 + (1 : ℝ) / 100000) * T * T ^ (-(16 : ℤ))) * (R' ^ 9 * (T / R') ^ 12) := by ring
                  _ = (T ^ (1 + (1 : ℝ) / 100000) * T * T ^ (-(16 : ℤ)) * T ^ 12) * R' ^ (-(3 : ℤ)) := by
                      rw [h1]; ring
                  _ = T ^ (-2 + (1 : ℝ) / 100000) * R' ^ (-(3 : ℤ)) := by rw [h2]
                  _ = T ^ (-(2 : ℤ)) * (T ^ ((1 : ℝ) / 100000) * R' ^ (-(3 : ℤ))) := by
                      rw [Real.rpow_add hT_pos, show T ^ (-2 : ℝ) = T ^ (-(2 : ℤ)) by
                        rw [← Real.rpow_intCast]; norm_num]; ring
                  _ ≤ T ^ (-(2 : ℤ)) * R' ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
                  _ = R' ^ 2 * T ^ (-(2 : ℤ)) := by ring
              have hrew : 3 * (54 * (d : ℝ) ^ 2) * T ^ (1 + (1 : ℝ) / 100000) *
                  (C_ip * T * R' ^ 9 * (((d : ℝ) - 1) ^ (-(16 : ℤ)) * T ^ (-(16 : ℤ)))) =
                  162 * C_ip * (T ^ (1 + (1 : ℝ) / 100000) * T * R' ^ 9 * T ^ (-(16 : ℤ))) *
                  ((d : ℝ) ^ 2 * ((d : ℝ) - 1) ^ (-(16 : ℤ))) := by ring
              rw [hrew]
              calc 162 * C_ip * (T ^ (1 + (1 : ℝ) / 100000) * T * R' ^ 9 * T ^ (-(16 : ℤ))) *
                    ((d : ℝ) ^ 2 * ((d : ℝ) - 1) ^ (-(16 : ℤ)))
                  ≤ 162 * C_ip * (T ^ (1 + (1 : ℝ) / 100000) * T * R' ^ 9 * T ^ (-(16 : ℤ))) *
                      (2 ^ 15 * (T / R') ^ 12 * (((d : ℝ) - 1) * (d : ℝ))⁻¹) :=
                    mul_le_mul_of_nonneg_left hd_split (by positivity)
                _ = (162 * 2 ^ 15) * C_ip *
                      (T ^ (1 + (1 : ℝ) / 100000) * T * R' ^ 9 * T ^ (-(16 : ℤ)) * (T / R') ^ 12) *
                      (((d : ℝ) - 1) * (d : ℝ))⁻¹ := by ring
                _ ≤ (162 * 2 ^ 15) * C_ip * (R' ^ 2 * T ^ (-(2 : ℤ))) * (((d : ℝ) - 1) * (d : ℝ))⁻¹ :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRT_ext (by positivity)) (by positivity)
                _ = (162 * 2 ^ 15) * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) * (((d : ℝ) - 1) * (d : ℝ))⁻¹ := by ring
                _ ≤ 10 ^ 8 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) * (((d : ℝ) - 1) * (d : ℝ))⁻¹ := by
                    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hC_ip) (sq_nonneg R'))
                      (by positivity)) (by positivity)
    calc ∑ d ∈ Finset.Icc 2 D_max, ∑ P ∈ S_ext.filter (fun P => shellY P = d), ip_bd P
        ≤ ∑ d ∈ Finset.Icc 2 D_max, 10 ^ 8 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) * (((d : ℝ) - 1) * (d : ℝ))⁻¹ :=
          Finset.sum_le_sum hshell
      _ = 10 ^ 8 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) * ∑ d ∈ Finset.Icc 2 D_max, (((d : ℝ) - 1) * (d : ℝ))⁻¹ := by
          rw [← Finset.mul_sum]
      _ ≤ 10 ^ 8 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) * 1 :=
          mul_le_mul_of_nonneg_left (sum_inv_pred_mul_le D_max) (by positivity)
      _ = 10 ^ 8 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) := mul_one _
  have hnn_tot : 0 ≤ C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) := by positivity
  calc ∑ P ∈ P_grp, ip_bd P
      ≤ (∑ P ∈ S_near, ip_bd P) + (∑ P ∈ S_mid, ip_bd P) + (∑ P ∈ S_int, ip_bd P) + (∑ P ∈ S_ext, ip_bd P) := hsum_4
    _ ≤ 10 ^ 5 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) + 10 ^ 6 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) +
        10 ^ 8 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) + 10 ^ 8 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) :=
        add_le_add (add_le_add (add_le_add hbd_near hbd_mid) hbd_int) hbd_ext
    _ ≤ 10 ^ 9 * C_ip * R' ^ 2 * T ^ (-(2 : ℤ)) := by nlinarith

end

end ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Main
