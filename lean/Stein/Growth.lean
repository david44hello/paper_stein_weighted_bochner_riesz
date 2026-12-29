-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Energy
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

variable {C c₀ : ℝ} {k : ℕ}

lemma Configuration.posA (q : Configuration C c₀ k) : 0 < (q.A.card : ℝ) := by
  exact_mod_cast q.neA.card_pos

lemma Configuration.posB (q : Configuration C c₀ k) : 0 < (q.B.card : ℝ) := by
  exact_mod_cast q.neB.card_pos

lemma Configuration.posL (q : Configuration C c₀ k) : 0 < q.L := by
  exact zero_lt_one.trans_le q.lower

lemma Configuration.posEnergy (q : Configuration C c₀ k) : 0 < energy q.A q.B := by
  exact lt_of_lt_of_le (mul_pos (by positivity) (mul_pos (mul_pos q.posL q.posA) q.posB)) q.gain

lemma Configuration.off_diagonal (q : Configuration C c₀ k) :
    (2^k - 1 : ℝ) * q.A.card * q.L ≤ q.B.card := by
  apply le_of_mul_le_mul_right _ q.posB
  have hdiag := q.gain.trans (energy_le_diagonal _ _)
  have hlower := mul_le_mul_of_nonneg_right q.lower (mul_pos q.posA q.posB).le
  linarith only [hdiag, hlower]

lemma Configuration.growth (q : Configuration C c₀ k)
    (hpack : (q.B.card : ℝ) ≤ 3 * C^k * q.L) :
    (2 : ℝ) ^ k * (2 ^ k - 1) ≤ 3 * C^k := by
  have ha := q.posA
  have hb := q.posB
  have hl := q.posL
  have hg := q.gain
  have hfirst : (2 : ℝ)^k ≤ q.A.card := by
    apply le_of_mul_le_mul_right _ (mul_pos ha hb)
    calc
      (2 : ℝ)^k * (q.A.card * (q.B.card : ℝ)) ≤ 2^k * (q.L * q.A.card * q.B.card) := by
        gcongr
        exact le_mul_of_one_le_left ha.le q.lower
      _ ≤ _ := hg.trans ((energy_le_square _ _).trans_eq (by ring))
  have hsecond := q.off_diagonal
  have hk' : 0 ≤ (2:ℝ)^k - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  calc
    (2:ℝ)^k * (2^k - 1) ≤ (q.A.card:ℝ) * (2^k - 1) := mul_le_mul_of_nonneg_right hfirst hk'
    _ = (2^k - 1) * (q.A.card : ℝ) := mul_comm _ _
    _ ≤ 3 * C^k := le_of_mul_le_mul_right (hsecond.trans hpack) hl

theorem four_le_of_growth (hC : 1 < C)
    (hg : ∀ j : ℕ, 1 ≤ j → (2:ℝ)^(2^j : ℕ) * (2^(2^j : ℕ) - 1) ≤ 3 * C^(2^j : ℕ)) :
    4 ≤ C := by
  by_contra! h
  have hpos : 0 < C := zero_lt_one.trans hC
  have hr : 1 < 4 / C := (one_lt_div hpos).mpr h
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (6:ℝ) hr
  let k : ℕ := 2^(i+1)
  have hik : i ≤ k := (Nat.lt_two_pow_self (n := i+1)).le.trans' (by omega)
  have hlarge := hi.trans_le (pow_le_pow_right₀ hr.le hik)
  rw [div_pow, lt_div_iff₀ (pow_pos hpos _)] at hlarge
  have hsmall : (2:ℝ)^k * (2^k - 1) ≤ 3 * C^k := hg (i+1) (by omega)
  have ht : (2:ℝ) ≤ 2^k := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ k by
      unfold k
      exact Nat.one_le_pow _ _ (by decide))
  have heq : (4:ℝ)^k = 2^k * (2:ℝ)^k := by rw [← mul_pow]; norm_num
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show (0:ℝ) ≤ 2^k by positivity)]

theorem alpha_bounds (hc : 4 ≤ C) : 0 < alpha C ∧ alpha C ≤ 1/2 := by
  have hl := Real.log_pos (show 1 < C by linarith)
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have h4 := Real.log_le_log (by norm_num) hc
  rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at h4
  exact ⟨div_pos h2 hl, (div_le_iff₀ hl).mpr (by linarith)⟩

lemma scale_rpow (hC : 1 < C) (k : ℕ) (t : ℝ) :
    (C ^ k) ^ (t / Real.log C) = Real.exp (t * k) := by
  have hc := zero_lt_one.trans hC
  rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
  congr 1
  have hl := (Real.log_pos hC).ne'
  field_simp

lemma scale_alpha (hC : 1 < C) (k : ℕ) :
    (C ^ k) ^ alpha C = (2:ℝ) ^ k := by
  rw [alpha, scale_rpow hC, mul_comm, Real.exp_natCast_mul, Real.exp_log (by norm_num)]

end Stein
