-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Reduction
public import Stein.Xray
public import Stein.Goals
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

variable {C c₀ p δ κ : ℝ} {k n : ℕ} {m : Space n → ℝ}

lemma Configuration.packB (q : Configuration C c₀ k) (hc : 1 < C) :
    (q.B.card : ℝ) ≤ 3 * C^k * q.L :=
  xray_card_le (one_le_pow₀ hc.le) q.posL.le (fun b hb => (q.boxB b hb).2) q.strip

/-- For the scales used here the off-diagonal count already bounds the
number of input packets by the same multiple of the height. -/
lemma Configuration.packA (q : Configuration C c₀ k) (hc : 1 < C) (hh : 2 ≤ C^k) :
    (q.A.card : ℝ) ≤ 3 * C^k := by
  have hk : 1 ≤ k := by
    by_contra! hn
    rw [show k = 0 by omega, pow_zero] at hh
    norm_num at hh
  have htwo : (2:ℝ) ≤ 2 ^ k := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hk
  have hbound := le_of_mul_le_mul_right (q.off_diagonal.trans (q.packB hc)) q.posL
  exact (le_mul_of_one_le_left q.posA.le (by linarith : (1:ℝ) ≤ 2^k - 1)).trans hbound

theorem CFKOZZ.four_le (h : CFKOZZ C c₀) : 4 ≤ C := by
  apply four_le_of_growth h.1
  intro j hj
  obtain ⟨q⟩ := h.2.2 j hj
  exact q.growth (q.packB h.1)

theorem CFKOZZ.range (h : CFKOZZ C c₀) : 0 < alpha C ∧ alpha C ≤ 1/2 :=
  alpha_bounds h.four_le

theorem loss_reduction (hn : 2 ≤ n) (hc : CFKOZZ C c₀) (hp : 1 ≤ p)
    (hκ : 1 ≤ κ) (hd : 0 ≤ δ)
    (h : 2*p*δ < alpha C → PacketFamily m C c₀ p κ δ) :
    Loss m rectMax C p κ δ := by
  by_cases he : 2*p*δ < alpha C
  · exact loss_of_packets hn hc hc.four_le hp hκ hd (h he) fun _ _ q => q.packB hc.1
  · refine ⟨1,1,1,le_rfl,zero_lt_one,le_rfl,fun s hs hb => ?_⟩
    have h' : 1/s ≤ 1 := (div_le_iff₀ (by linarith : 0 < s)).mpr (by linarith)
    exact (he (by linarith)).elim

theorem corollary_of_euclidean (h : EuclideanTheorem) : SteinCorollary := by
  intro C c₀ hc
  obtain ⟨h₀,h₁⟩ := hc.range
  have hp : 0 < 1 - alpha C := by linarith
  refine ⟨h₀,h₁,?_,?_,fun n hn δ hd => ?_⟩
  · rw [← one_div, lt_div_iff₀ hp]
    linarith
  · rw [← one_div, div_le_iff₀ hp]
    linarith
  · exact line_loss hn (h hc n hn δ hd) (zero_lt_one.trans hc.1) (by norm_num)

lemma order_zero_range (h : CFKOZZ C c₀) {s : ℝ} (hs : 1 ≤ s) :
    2*3*0 + (1 - 1/s) < alpha C ↔ s < (1 - alpha C)⁻¹ := by
  have hp : 0 < 1 - alpha C := by linarith [h.range.2]
  have hs' : 0 < s := by linarith
  rw [← one_div, lt_div_iff₀ hp]
  rw [show 2*3*0 + (1 - 1/s) < alpha C ↔ 1 - alpha C < 1/s by constructor <;> intro h' <;> linarith]
  rw [lt_div_iff₀ hs', mul_comm]

lemma order_one_range : 2*3*δ + (1 - 1/(1:ℝ)) < alpha C ↔ δ < alpha C / 6 := by
  norm_num
  constructor <;> intro h <;> linarith

/-- The positive output condition rules out a uniform bound even if the
right-hand integral vanishes on a particular test. -/
theorem Loss.failure {M : Maximal n} (hl : Loss m M C p κ δ)
    (hM : ∀ w : Space n → ℝ, (∀ x, 0 ≤ w x) → ∀ x, 0 ≤ M w x)
    (hp : 1 ≤ p) {s : ℝ} (hs : 1 ≤ s) (hb : 2*p*δ + (1-1/s) < alpha C)
    (K : ℝ) : ∃ (R : ℝ) (f : Space n → ℂ) (w : Space n → ℝ),
      TestPair R f w ∧ K * charge M s f w < output m f w := by
  obtain ⟨R₀,c,j,hR,hc,_,h⟩ := hl
  have he : 0 < gainExponent C p δ s / (2*p) := by
    unfold gainExponent
    apply div_pos <;> linarith
  obtain ⟨R,hr,hk⟩ := ((eventually_ge_atTop R₀).and
    ((tendsto_rpow_atTop he).eventually (eventually_gt_atTop (K/c)))).exists
  obtain ⟨f,w,ht,ho,_,hle⟩ := (h s hs hb).1 R hr
  refine ⟨R,f,w,ht,?_⟩
  have hq : 0 ≤ charge M s f w := integral_nonneg fun x =>
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hM _ (ht.power hs).2.2 x) _)
  rcases hq.eq_or_lt with heq | hpos
  · rwa [← heq, mul_zero]
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right
      (by simpa [mul_comm] using (div_lt_iff₀ hc).mp hk) hpos) hle

end Stein
