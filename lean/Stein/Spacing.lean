-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

theorem strip_decay {ι : Type*} (S : Finset ι) (u : ι → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hs : ∀ v : ℝ, ((S.filter fun i => u i ∈ Icc v (v + 1)).card : ℝ) ≤ L) (t : ℝ) :
    ∑ i ∈ S, (1 + |u i - t|)⁻¹ ^ 2 ≤ 4 * L := by
  have hcard : ∀ m : ℕ, ((S.filter fun i => Nat.floor |u i - t| = m).card : ℝ) ≤ 2 * L := by
    intro m
    set C := S.filter fun i => Nat.floor |u i - t| = m
    set A := S.filter fun i => u i ∈ Icc (t + (m : ℝ)) ((t + (m : ℝ)) + 1)
    set B := S.filter fun i => u i ∈ Icc (t - (m : ℝ) - 1) ((t - (m : ℝ) - 1) + 1)
    have hA : (A.card : ℝ) ≤ L := hs (t + (m : ℝ))
    have hB : (B.card : ℝ) ≤ L := hs (t - (m : ℝ) - 1)
    classical
    have hsub : C ⊆ A ∪ B := by
      intro i hi
      simp only [C, A, B, Finset.mem_union, Finset.mem_filter, Set.mem_Icc] at hi ⊢
      rcases hi with ⟨hiS, hm⟩
      have h1 : (m : ℝ) ≤ |u i - t| := by
        rw [← hm]
        exact Nat.floor_le (abs_nonneg (u i - t))
      have h2 : |u i - t| ≤ (m : ℝ) + 1 := by
        have hlt : |u i - t| < (m : ℝ) + 1 := by
          rw [← hm]
          exact Nat.lt_floor_add_one |u i - t|
        exact hlt.le
      rcases le_total t (u i) with hle | hle
      · left
        have habs : |u i - t| = u i - t := abs_of_nonneg (sub_nonneg.mpr hle)
        rw [habs] at h1 h2
        exact ⟨hiS, by linarith, by linarith⟩
      · right
        have habs : |u i - t| = t - u i := by
          rw [abs_of_nonpos (sub_nonpos.mpr hle)]
          ring
        rw [habs] at h1 h2
        exact ⟨hiS, by linarith, by linarith⟩
    have hle_nat : C.card ≤ A.card + B.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
    have hle_real : (C.card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
      calc
        (C.card : ℝ) ≤ ((A.card + B.card : ℕ) : ℝ) := Nat.cast_le.mpr hle_nat
        _ = (A.card : ℝ) + (B.card : ℝ) := Nat.cast_add A.card B.card
    linarith
  let N : ℕ := S.sup (fun i => Nat.floor |u i - t|) + 1
  have hmaps : ∀ i ∈ S, Nat.floor |u i - t| < N := fun i hi =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i => Nat.floor |u i - t|) hi)
  have hpart :
      ∑ i ∈ S, (1 + |u i - t|)⁻¹ ^ 2 =
        ∑ m ∈ Finset.range N,
          ∑ i ∈ S.filter (fun i => Nat.floor |u i - t| = m), (1 + |u i - t|)⁻¹ ^ 2 := by
    calc
      ∑ i ∈ S, (1 + |u i - t|)⁻¹ ^ 2
          = ∑ i ∈ S, ∑ m ∈ Finset.range N,
              if Nat.floor |u i - t| = m then (1 + |u i - t|)⁻¹ ^ 2 else 0 := by
              refine Finset.sum_congr rfl fun i hi => ?_
              simp [hmaps i hi]
      _ = ∑ m ∈ Finset.range N, ∑ i ∈ S,
              if Nat.floor |u i - t| = m then (1 + |u i - t|)⁻¹ ^ 2 else 0 := by
              rw [Finset.sum_comm]
      _ = ∑ m ∈ Finset.range N,
              ∑ i ∈ S.filter (fun i => Nat.floor |u i - t| = m), (1 + |u i - t|)⁻¹ ^ 2 := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.sum_filter]
  have hbucket : ∀ m : ℕ,
      ∑ i ∈ S.filter (fun i => Nat.floor |u i - t| = m), (1 + |u i - t|)⁻¹ ^ 2 ≤
        (2 * L) * (1 + (m : ℝ))⁻¹ ^ 2 := by
    intro m
    calc
      ∑ i ∈ S.filter (fun i => Nat.floor |u i - t| = m), (1 + |u i - t|)⁻¹ ^ 2
          ≤ ∑ _i ∈ S.filter (fun i => Nat.floor |u i - t| = m), (1 + (m : ℝ))⁻¹ ^ 2 := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hm : Nat.floor |u i - t| = m := (Finset.mem_filter.mp hi).2
              have hle : (m : ℝ) ≤ |u i - t| := by
                rw [← hm]
                exact Nat.floor_le (abs_nonneg (u i - t))
              have hle' : 1 + (m : ℝ) ≤ 1 + |u i - t| := by linarith
              have hpos1 : (0 : ℝ) < 1 + (m : ℝ) := by positivity
              have hpos2 : (0 : ℝ) < 1 + |u i - t| := by positivity
              have hmul1 : (1 + (m : ℝ)) * (1 + (m : ℝ))⁻¹ = 1 := mul_inv_cancel₀ hpos1.ne'
              have hmul2 : (1 + |u i - t|) * (1 + |u i - t|)⁻¹ = 1 := mul_inv_cancel₀ hpos2.ne'
              have hinv_nonneg1 : (0 : ℝ) ≤ (1 + (m : ℝ))⁻¹ := by positivity
              have hinv_nonneg2 : (0 : ℝ) ≤ (1 + |u i - t|)⁻¹ := by positivity
              have hinv : (1 + |u i - t|)⁻¹ ≤ (1 + (m : ℝ))⁻¹ := by nlinarith
              nlinarith
      _ = ((S.filter (fun i => Nat.floor |u i - t| = m)).card : ℝ) * (1 + (m : ℝ))⁻¹ ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * L) * (1 + (m : ℝ))⁻¹ ^ 2 :=
              mul_le_mul_of_nonneg_right (hcard m) (by positivity)
  have hterm : ∀ m : ℕ, (1 + (m : ℝ))⁻¹ ^ 2 ≤ 2 / ((m : ℝ) + 1) - 2 / ((m : ℝ) + 2) := by
    intro m
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hinv1 : ((m : ℝ) + 1)⁻¹ * ((m : ℝ) + 1) = 1 := inv_mul_cancel₀ hm1.ne'
    have hinv2 : ((m : ℝ) + 2)⁻¹ * ((m : ℝ) + 2) = 1 := inv_mul_cancel₀ hm2.ne'
    have hL_eq :
        (1 + (m : ℝ))⁻¹ ^ 2 * (((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2)) = (m : ℝ) + 2 := by
      rw [add_comm (1 : ℝ) (m : ℝ)]
      calc
        ((m : ℝ) + 1)⁻¹ ^ 2 * (((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2))
            = (((m : ℝ) + 1)⁻¹ * ((m : ℝ) + 1)) ^ 2 * ((m : ℝ) + 2) := by ring
        _ = 1 ^ 2 * ((m : ℝ) + 2) := by rw [hinv1]
        _ = (m : ℝ) + 2 := by ring
    have hR_eq :
        (2 / ((m : ℝ) + 1) - 2 / ((m : ℝ) + 2)) * (((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2)) =
          2 * ((m : ℝ) + 1) := by
      simp only [div_eq_mul_inv]
      calc
        (2 * ((m : ℝ) + 1)⁻¹ - 2 * ((m : ℝ) + 2)⁻¹) * (((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2))
            = 2 * (((m : ℝ) + 1)⁻¹ * ((m : ℝ) + 1)) * (((m : ℝ) + 1) * ((m : ℝ) + 2)) -
                2 * (((m : ℝ) + 2)⁻¹ * ((m : ℝ) + 2)) * ((m : ℝ) + 1) ^ 2 := by ring
        _ = 2 * 1 * (((m : ℝ) + 1) * ((m : ℝ) + 2)) - 2 * 1 * ((m : ℝ) + 1) ^ 2 := by
              rw [hinv1, hinv2]
        _ = 2 * ((m : ℝ) + 1) := by ring
    have hD_pos : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2) := by positivity
    have hmul_le :
        (1 + (m : ℝ))⁻¹ ^ 2 * (((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2)) ≤
          (2 / ((m : ℝ) + 1) - 2 / ((m : ℝ) + 2)) * (((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2)) := by
      rw [hL_eq, hR_eq]
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    nlinarith
  have htel : ∀ n : ℕ,
      ∑ m ∈ Finset.range n, (2 / ((m : ℝ) + 1) - 2 / ((m : ℝ) + 2)) =
        2 - 2 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
      norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h2 : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
      rw [h2]
      ring
  have hsum_le_two : ∑ m ∈ Finset.range N, (1 + (m : ℝ))⁻¹ ^ 2 ≤ 2 := by
    calc
      ∑ m ∈ Finset.range N, (1 + (m : ℝ))⁻¹ ^ 2
          ≤ ∑ m ∈ Finset.range N, (2 / ((m : ℝ) + 1) - 2 / ((m : ℝ) + 2)) :=
              Finset.sum_le_sum fun m _ => hterm m
      _ = 2 - 2 / ((N : ℝ) + 1) := htel N
      _ ≤ 2 := by
              have hnonneg : (0 : ℝ) ≤ 2 / ((N : ℝ) + 1) := by positivity
              linarith
  have hstep1 :
      ∑ m ∈ Finset.range N,
        ∑ i ∈ S.filter (fun i => Nat.floor |u i - t| = m), (1 + |u i - t|)⁻¹ ^ 2 ≤
          (2 * L) * ∑ m ∈ Finset.range N, (1 + (m : ℝ))⁻¹ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun m _ => hbucket m
  calc
    ∑ i ∈ S, (1 + |u i - t|)⁻¹ ^ 2
        = ∑ m ∈ Finset.range N,
            ∑ i ∈ S.filter (fun i => Nat.floor |u i - t| = m), (1 + |u i - t|)⁻¹ ^ 2 := hpart
    _ ≤ (2 * L) * ∑ m ∈ Finset.range N, (1 + (m : ℝ))⁻¹ ^ 2 := hstep1
    _ ≤ (2 * L) * 2 := mul_le_mul_of_nonneg_left hsum_le_two (by linarith)
    _ = 4 * L := by ring
end Stein
