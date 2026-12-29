-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Definitions
public import Stein.Maximal
public import Stein.Separation
public import Stein.WeightCost
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

variable {n : ℕ} {R s : ℝ} {f : Space n → ℂ} {w : Space n → ℝ}

lemma TestPair.power (ht : TestPair R f w) (hs : 1 ≤ s) :
    Continuous (fun x => w x ^ s) ∧ HasCompactSupport (fun x => w x ^ s) ∧
      ∀ x, 0 ≤ w x ^ s := by
  have hs' : 0 < s := by linarith
  exact ⟨ht.smoothW.continuous.rpow_const (fun _ => Or.inr hs'.le),
    ht.compactW.comp_left (g := fun y : ℝ => y ^ s) (Real.zero_rpow hs'.ne'),
    fun x => Real.rpow_nonneg (ht.positive x) s⟩

lemma TestPair.mono (ht : TestPair R f w) {R' : ℝ} (h : R ≤ R') : TestPair R' f w :=
  {ht with insideF := ht.insideF.trans (Metric.ball_subset_ball h)
           insideW := ht.insideW.trans (Metric.ball_subset_ball h)}

lemma Witness.weaken {m : Space n → ℝ} {M : Maximal n} {a b R' : ℝ}
    (hw : Witness m M s R a) (hR : R ≤ R') (hb : b ≤ a)
    (hM : ∀ w : Space n → ℝ, (∀ x, 0 ≤ w x) → ∀ x, 0 ≤ M w x) (hs : 1 ≤ s) :
    Witness m M s R' b := by
  obtain ⟨f, w, ht, hpos, hi, hle⟩ := hw
  refine ⟨f, w, ht.mono hR, hpos, hi, (mul_le_mul_of_nonneg_right hb ?_).trans hle⟩
  exact integral_nonneg fun x => mul_nonneg (sq_nonneg _)
    (Real.rpow_nonneg (hM _ (ht.power hs).2.2 x) _)

lemma Witness.line {m : Space n → ℝ} {a : ℝ} (hw : Witness m rectMax s R a)
    (hn : 2 ≤ n) (hs : 1 ≤ s) (ha : 0 ≤ a) : Witness m lineMax s R a := by
  obtain ⟨f, w, ht, hpos, hi, hle⟩ := hw
  obtain ⟨hc, hk, hp⟩ := ht.power hs
  have hl := measurable_lineMax hc hk
  have hdom (x : Space n) :
      ‖f x‖ ^ 2 * (lineMax (fun y => w y ^ s) x) ^ (1/s) ≤
      ‖f x‖ ^ 2 * (rectMax (fun y => w y ^ s) x) ^ (1/s) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (lineMax_nonneg hp x)
      (lineMax_le_rectMax hn hc hk hp x) (div_nonneg zero_le_one (by linarith))) (sq_nonneg _)
  have hf := ht.smoothF.continuous.measurable
  have hli : Integrable (fun x => ‖f x‖ ^ 2 * (lineMax (fun y => w y ^ s) x) ^ (1/s)) := by
    refine hi.mono' (((hf.norm.pow_const 2).mul (hl.pow_const (1/s))).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (lineMax_nonneg hp x) _))]
    exact hdom x
  exact ⟨f, w, ht, hpos, hli,
    (mul_le_mul_of_nonneg_left (integral_mono hli hi hdom) ha).trans hle⟩

theorem line_loss {m : Space n → ℝ} {C p κ δ : ℝ} (hn : 2 ≤ n)
    (h : Loss m rectMax C p κ δ) (hC : 0 < C) (hκ : 0 < κ) :
    Loss m lineMax C p κ δ := by
  obtain ⟨R₀,c,j₀,hR,hc,hj,h⟩ := h
  refine ⟨R₀,c,j₀,hR,hc,hj,fun s hs hb => ⟨fun R hR' => ?_, fun j hj' => ?_⟩⟩
  · have hp : 0 < R := by linarith
    exact ((h s hs hb).1 R hR').line hn hs (by positivity)
  · exact ((h s hs hb).2 j hj').line hn hs (by unfold radius; positivity)

def boxCost (n : ℕ) (D : ℝ) := 3 * (1 + Real.sqrt n * D)

theorem input_bound (hn : 2 ≤ n) (ht : TestPair R f w) (hs : 1 ≤ s)
    {B L H D T : ℝ} (hB : 0 < B) (hL : 1 ≤ L) (hH : 1 ≤ H)
    (hD : 1 ≤ D) (hT : 0 < T) (hcard : B ≤ 3 * H * L)
    (hx : XBound w (D*T*L*B)) (hb : ∀ y, w y ≤ B^2)
    (hd : ∀ x, f x ≠ 0 → ∀ y, w y ≠ 0 → T ≤ ‖y-x‖) :
    Integrable (fun x => ‖f x‖ ^ 2 * (rectMax (fun y => w y ^ s) x) ^ (1/s)) ∧
    charge rectMax s f w ≤ (∫ x, ‖f x‖ ^ 2) * (boxCost n D * L * B * H ^ (1 - 1/s)) := by
  have hDp : 0 < D := by linarith
  have hLp : 0 < L := by linarith
  have hs' : 0 < s := by linarith
  obtain ⟨hc, hk, hp⟩ := ht.power hs
  have hdom (x : Space n) :
      ‖f x‖ ^ 2 * (rectMax (fun y => w y ^ s) x) ^ (1/s) ≤
      ‖f x‖ ^ 2 * (boxCost n D * L * B * H ^ (1 - 1/s)) := by
    by_cases hfx : f x = 0
    · simp [hfx]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hr := rectMax_separated hn ht.smoothW.continuous ht.compactW ht.positive
      (by positivity) (by positivity) hT hs hx hb x (hd x hfx)
    refine hr.trans (le_trans ?_ (cost_bound hB hL hH (D := 1 + Real.sqrt n * D)
      (le_add_of_nonneg_right (by positivity)) hs hcard))
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
      (by positivity)
    rw [show Real.sqrt n / T * (D*T*L*B) = (Real.sqrt n * D) * L * B by field_simp]
    gcongr
    linarith
  have hf := ht.smoothF.continuous
  have hfm := hf.measurable
  have hM := measurable_rectMax hc hk
  have hii : Integrable (fun x => ‖f x‖ ^ 2) :=
    (show Continuous (fun x => ‖f x‖ ^ 2) by fun_prop).integrable_of_hasCompactSupport
      (ht.compactF.comp_left (g := fun t : ℂ => ‖t‖ ^ 2) (by norm_num))
  have hj := hii.mul_const (boxCost n D * L * B * H ^ (1 - 1/s))
  have hi : Integrable (fun x => ‖f x‖ ^ 2 * (rectMax (fun y => w y ^ s) x) ^ (1/s)) := by
    refine hj.mono' (((hfm.norm.pow_const 2).mul (hM.pow_const (1/s))).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (rectMax_nonneg hp x) _))]
    exact hdom x
  refine ⟨hi, ?_⟩
  simpa only [charge, integral_mul_const] using integral_mono hi hj hdom

end Stein
