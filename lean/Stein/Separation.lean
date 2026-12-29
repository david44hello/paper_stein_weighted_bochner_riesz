-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Definitions
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

variable {n : ℕ}

/-- Fubini along one coordinate of the unit cube. The transverse cube has volume one. -/
private theorem cube_integral_le_of_slice (i : Fin (n + 1)) {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : IntegrableOn f (Icc 0 1)) {C : ℝ}
    (hslice : ∀ y : Fin n → ℝ, (∫ t in Icc (0 : ℝ) 1, f (i.insertNth t y)) ≤ C) :
    (∫ z in Icc (0 : Fin (n + 1) → ℝ) 1, f z) ≤ C := by
  let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have hem : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm _
  have hpre : e ⁻¹' Icc 0 1 = Icc (0 : ℝ) 1 ×ˢ Icc (0 : Fin n → ℝ) 1 :=
    ((Fin.insertNthOrderIso (fun _ => ℝ) i).preimage_Icc _ _).trans (Icc_prod_eq _ _)
  have hint := (hem.integrableOn_comp_preimage e.measurableEmbedding).mpr hf
  rw [hpre, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint
  simp only [Function.comp_def] at hint
  rw [← hem.map_eq, setIntegral_map_equiv, hpre, Measure.volume_eq_prod,
    ← Measure.prod_restrict, integral_prod_symm _ hint]
  calc
    _ ≤ ∫ _y in Icc (0 : Fin n → ℝ) 1, C :=
      integral_mono hint.integral_prod_right (continuous_const.integrableOn_Icc) hslice
    _ = C := by simp [measureReal_def, Real.volume_Icc_pi]

/-- Rescale a unit interval to a segment and bound it by the entire line. -/
private theorem segment_le_of_XBound {w : Space n → ℝ} (hc : Continuous w)
    (hk : HasCompactSupport w) (hw : ∀ x, 0 ≤ w x) {X : ℝ} (hx : XBound w X)
    (z u : Space n) (hu : ‖u‖ = 1) {L : ℝ} (hL : 0 < L) :
    (∫ t in Icc (0 : ℝ) 1, w (z + (L * t) • u)) ≤ L⁻¹ * X := by
  have hi : Isometry (fun t : ℝ => z + t • u) := by
    refine isometry_iff_dist_eq.mpr fun t r => ?_
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one, dist_eq_norm]
  have hint : Integrable (fun t : ℝ => w (z + t • u)) :=
    (hc.comp hi.continuous).integrable_of_hasCompactSupport
      (hk.comp_isClosedEmbedding hi.isClosedEmbedding)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left (fun t => w (z + t • u)) hL.ne',
    mul_zero, mul_one, intervalIntegral.integral_of_le hL.le, smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hL.le)
  exact (setIntegral_le_integral hint (Eventually.of_forall fun t => hw _)).trans (hx z u hu)

/-- Slicing an oriented box along any chosen edge controls its average by the
X-ray bound divided by the edge length. -/
theorem boxAvg_le_of_XBound {w : Space n → ℝ} (hc : Continuous w)
    (hk : HasCompactSupport w) (hw : ∀ x, 0 ≤ w x) {X : ℝ} (hx : XBound w X)
    (x : Space n) (e : OrthonormalBasis (Fin n) ℝ (Space n)) (l a : Fin n → ℝ)
    (i : Fin n) (hi : 0 < l i) :
    boxAvg w x e l a ≤ (l i)⁻¹ * X := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    unfold boxAvg
    refine cube_integral_le_of_slice i (Continuous.integrableOn_Icc ?_) ?_
    · apply hc.comp
      fun_prop
    intro y
    let z := x + ∑ j : Fin n,
      (l (i.succAbove j) * (y j - a (i.succAbove j))) • e (i.succAbove j)
    have hs := segment_le_of_XBound hc hk hw hx (z - (l i * a i) • e i) (e i)
      (e.orthonormal.norm_eq_one i) hi
    refine le_trans (le_of_eq ?_) hs
    apply setIntegral_congr_fun measurableSet_Icc
    intro t _
    dsimp only
    congr 1
    rw [i.sum_univ_succAbove]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, z, mul_sub, sub_smul]
    abel

/-- A box based at parameters `a` has distance at most √n times its longest edge
from the point represented by `a`. -/
private theorem box_displacement_le (e : OrthonormalBasis (Fin n) ℝ (Space n))
    {l a t : Fin n → ℝ} (hl : ∀ j, 0 < l j) (ha : a ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
    (i : Fin n) (hi : ∀ j, l j ≤ l i) :
    ‖∑ j, (l j * (t j - a j)) • e j‖ ≤ Real.sqrt n * l i := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hl i).le)).mp
  rw [← real_inner_self_eq_norm_sq, e.orthonormal.inner_sum, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg n)]
  calc
    _ ≤ ∑ _j : Fin n, l i ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      have ha₀ : 0 ≤ a j := ha.1 j
      have ha₁ : a j ≤ 1 := ha.2 j
      have ht₀ : 0 ≤ t j := ht.1 j
      have ht₁ : t j ≤ 1 := ht.2 j
      have hd : |t j - a j| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [starRingEnd_apply, star_trivial, ← sq, sq_le_sq, abs_mul,
        abs_of_pos (hl i), abs_of_pos (hl j)]
      exact (mul_le_of_le_one_right (hl j).le hd).trans (hi j)
    _ = n * l i ^ 2 := by simp

private theorem boxAvg_rpow_le {w : Space n → ℝ} (hc : Continuous w)
    (hw : ∀ x, 0 ≤ w x) {W s : ℝ} (hs : 1 ≤ s) (hb : ∀ y, w y ≤ W)
    (x : Space n) (e : OrthonormalBasis (Fin n) ℝ (Space n)) (l a : Fin n → ℝ) :
    boxAvg (fun y => w y ^ s) x e l a ≤ W ^ (s - 1) * boxAvg w x e l a := by
  have hs' : 0 ≤ s - 1 := sub_nonneg.mpr hs
  have hpow (y : Space n) : w y ^ s ≤ W ^ (s - 1) * w y := by
    calc
      _ = w y ^ (s - 1) * w y := by
        rw [← Real.rpow_add_one' (hw y) (show s - 1 + 1 ≠ 0 by linarith), sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hw y) (hb y) hs') (hw y)
  unfold boxAvg
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun t => Real.rpow_nonneg (hw _) s)
    (Continuous.integrableOn_Icc ?_) (Eventually.of_forall fun t => hpow _)
  fun_prop

private theorem boxAvg_separated (hn : 2 ≤ n) {w : Space n → ℝ}
    (hc : Continuous w) (hk : HasCompactSupport w) (hw : ∀ x, 0 ≤ w x)
    {X D : ℝ} (hX : 0 < X) (hD : 0 < D) (hx : XBound w X) (x : Space n)
    (hd : ∀ y, w y ≠ 0 → D ≤ ‖y - x‖)
    (e : OrthonormalBasis (Fin n) ℝ (Space n)) {l a : Fin n → ℝ}
    (hl : ∀ j, 0 < l j) (ha : a ∈ Icc 0 1) :
    boxAvg w x e l a ≤ Real.sqrt n / D * X := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ l
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  by_cases h : D ≤ Real.sqrt n * l i
  · refine (boxAvg_le_of_XBound hc hk hw hx x e l a i (hl i)).trans ?_
    apply mul_le_mul_of_nonneg_right _ hX.le
    rwa [← one_div, div_le_div_iff₀ (hl i) hD, one_mul]
  · refine le_trans (le_of_eq ?_ : boxAvg w x e l a ≤ 0) (by positivity)
    unfold boxAvg
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    by_contra hne
    have hdist := hd _ hne
    rw [add_sub_cancel_left] at hdist
    exact h (hdist.trans (box_displacement_le e hl ha ht i fun j => hi j (Finset.mem_univ _)))

/-- Fubini bound under macroscopic separation (Lemma 2.2). -/
theorem rectMax_separated {n : ℕ} (hn : 2 ≤ n) {w : Space n → ℝ}
    (hc : Continuous w) (hk : HasCompactSupport w) (hw : ∀ x, 0 ≤ w x)
    {X W D s : ℝ} (hX : 0 < X) (hW : 0 < W) (hD : 0 < D) (hs : 1 ≤ s)
    (hx : XBound w X) (hb : ∀ y, w y ≤ W) (x : Space n)
    (hd : ∀ y, w y ≠ 0 → D ≤ ‖y - x‖) :
    (rectMax (fun y => w y ^ s) x) ^ (1 / s) ≤
      W ^ (1 - 1 / s) * (Real.sqrt n / D * X) ^ (1 / s) := by
  have hs₀ : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hnonneg : 0 ≤ rectMax (fun y => w y ^ s) x := by
    apply Real.sSup_nonneg
    rintro _ ⟨e, l, a, _, _, rfl⟩
    exact integral_nonneg fun t => Real.rpow_nonneg (hw _) s
  have hmax : rectMax (fun y => w y ^ s) x ≤ W ^ (s - 1) * (Real.sqrt n / D * X) := by
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨e, l, a, hl, ha, rfl⟩
    exact (boxAvg_rpow_le hc hw hs hb x e l a).trans
      (mul_le_mul_of_nonneg_left (boxAvg_separated hn hc hk hw hX hD hx x hd e hl ha)
        (Real.rpow_nonneg hW.le _))
  refine (Real.rpow_le_rpow hnonneg hmax (one_div_nonneg.mpr hs₀.le)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hW.le _) (by positivity), ← Real.rpow_mul hW.le,
    sub_mul, one_mul, mul_one_div_cancel hs₀.ne']

end Stein
