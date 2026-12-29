-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.RightSide
public import Stein.Growth
public import Stein.Interpolation
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

variable {n k : ℕ} {C c₀ p κ δ s H D : ℝ} {m : Space n → ℝ}

/-- Estimates at one arithmetic scale, before applying a maximal operator.
V is a positive common factor in the two integral bounds. T bounds separation from below. -/
def PacketEstimates (m : Space n → ℝ) (p κ δ D : ℝ)
    (q : Configuration C c₀ k) : Prop :=
  ∃ (f : Space n → ℂ) (w : Space n → ℝ) (T V : ℝ),
    0 < T ∧ 0 < V ∧ TestPair (κ * (C^k)^p) f w ∧
    (∀ x, f x ≠ 0 → ∀ y, w y ≠ 0 → T ≤ ‖y-x‖) ∧
    (∀ y, w y ≤ (q.B.card : ℝ)^2) ∧ XBound w (D*T*q.L*q.B.card) ∧
    (∫ x, ‖f x‖ ^ 2) ≤ D * q.A.card * V ∧
    (C^k)^(-2*p*δ) * energy q.A q.B * V ≤ D * output m f w

def PacketFamily (m : Space n → ℝ) (C c₀ p κ δ : ℝ) : Prop :=
  ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ j : ℕ in atTop, ∀ q : Configuration C c₀ (2^j),
    PacketEstimates m p κ δ D q

private lemma charge_gain {A B L V E cost out K a : ℝ} (hH : 0 < H)
    (hD : 0 < D) (hK : 0 < K) (hV : 0 < V)
    (hE : H ^ a * (L * A * B) ≤ E)
    (hcost : cost ≤ D * A * V * (K * L * B * H ^ (1 - 1/s)))
    (hout : H ^ (-2*p*δ) * E * V ≤ D * out) :
    (D^2 * K)⁻¹ * H ^ (a - 2*p*δ - (1-1/s)) * cost ≤ out := by
  have heq : H ^ (a - 2*p*δ - (1-1/s)) * H ^ (1-1/s) =
      H ^ (-2*p*δ) * H ^ a := by
    rw [← Real.rpow_add hH, ← Real.rpow_add hH]
    ring_nf
  calc
    _ ≤ (D^2 * K)⁻¹ * H ^ (a - 2*p*δ - (1-1/s)) *
        (D * A * V * (K * L * B * H ^ (1 - 1/s))) :=
      mul_le_mul_of_nonneg_left hcost (by positivity)
    _ = (H ^ (-2*p*δ) * (H ^ a * (L*A*B)) * V) / D := by
      field_simp
      rw [show (-2*p*δ) = -(2*p*δ) by ring] at heq
      linear_combination A*L*B*heq
    _ ≤ (H ^ (-2*p*δ) * E * V) / D := by gcongr
    _ ≤ out := (div_le_iff₀ hD).mpr (by simpa [mul_comm] using hout)

lemma PacketEstimates.witness {q : Configuration C c₀ k}
    (h : PacketEstimates m p κ δ D q) (hn : 2 ≤ n) (hC : 1 < C)
    (hD : 1 ≤ D) (hs : 1 ≤ s)
    (hcard : (q.B.card : ℝ) ≤ 3 * C^k * q.L) :
    Witness m rectMax s (κ * (C^k)^p)
      ((D^2 * boxCost n D)⁻¹ * (C^k) ^ gainExponent C p δ s) := by
  obtain ⟨f,w,T,V,hT,hV,ht,hd,hb,hx,hm,ho⟩ := h
  have hH := one_le_pow₀ (n := k) hC.le
  have hH' := zero_lt_one.trans_le hH
  have hp := zero_lt_one.trans_le hD
  have hK : 0 < boxCost n D := by unfold boxCost; positivity
  have hl := q.posL
  have hB := q.posB
  obtain ⟨hi,hc⟩ := input_bound hn ht hs q.posB q.lower hH hD hT hcard hx hb hd
  have hg := q.gain
  rw [← scale_alpha hC] at hg
  refine ⟨f,w,ht,?_,hi,charge_gain hH' hp hK hV hg
    (hc.trans (mul_le_mul_of_nonneg_right hm (by positivity))) ho⟩
  exact pos_of_mul_pos_right ((mul_pos (mul_pos
    (Real.rpow_pos_of_pos hH' _) q.posEnergy) hV).trans_le ho) hp.le

lemma gain_range (hC : 4 ≤ C) (hp : 1 ≤ p) (hd : 0 ≤ δ)
    (hs : 1 ≤ s) (hb : 2*p*δ + (1 - 1/s) < alpha C) :
    0 < gainExponent C p δ s ∧ gainExponent C p δ s ≤ 1 := by
  have h : 1 / s ≤ 1 := (div_le_iff₀ (by linarith : 0 < s)).mpr (by linarith)
  unfold gainExponent
  constructor
  · linarith
  · nlinarith [(alpha_bounds hC).2]

lemma loss_of_packets (hn : 2 ≤ n) (hc : CFKOZZ C c₀) (hC : 4 ≤ C)
    (hp : 1 ≤ p) (hκ : 1 ≤ κ) (hd : 0 ≤ δ) (h : PacketFamily m C c₀ p κ δ)
    (hpack : ∀ j : ℕ, 1 ≤ j → ∀ q : Configuration C c₀ (2^j),
      (q.B.card : ℝ) ≤ 3 * C^(2^j : ℕ) * q.L) :
    Loss m rectMax C p κ δ := by
  obtain ⟨D,hD,hj⟩ := h
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.1 (hj.and (eventually_ge_atTop 1))
  let c := (D^2 * boxCost n D)⁻¹
  have hDp := zero_lt_one.trans_le hD
  have hκp := zero_lt_one.trans_le hκ
  have hc' : 0 < c := by unfold c boxCost; positivity
  have h1 : 1 ≤ radius C p κ j₀ :=
    one_le_mul_of_one_le_of_one_le hκ (Real.one_le_rpow (one_le_pow₀ hc.1.le) (by linarith))
  refine ⟨radius C p κ j₀, c / κ, j₀, h1, div_pos hc' hκp,
    (hj₀ j₀ le_rfl).2, fun s hs hb => ?_⟩
  obtain ⟨hb₀,hb₁⟩ := gain_range hC hp hd hs hb
  have at_radius (j : ℕ) (hj : j₀ ≤ j) {R t : ℝ} (ht : 1 ≤ t)
      (hl : radius C p κ j ≤ R) (hu : R ≤ κ * (C^(2^j : ℕ))^t) :
      Witness m rectMax s R (c / κ * R ^ (gainExponent C p δ s / t)) := by
    obtain ⟨hpacket,hj'⟩ := hj₀ j hj
    obtain ⟨q⟩ := hc.2.2 j hj'
    have hh : 1 ≤ C^(2^j : ℕ) := one_le_pow₀ hc.1.le
    have hr : 0 < R := lt_of_lt_of_le
      (mul_pos hκp (Real.rpow_pos_of_pos (zero_lt_one.trans_le hh) _)) hl
    have hscale := scale_power hh ht hκ hr hu hb₀ hb₁
    refine ((hpacket q).witness hn hc.1 hD hs (hpack j hj' q)).weaken hl ?_
      (fun _ hw => rectMax_nonneg hw) hs
    exact (mul_le_mul_of_nonneg_left hscale (div_pos hc' hκp).le).trans_eq
      (by dsimp [c]; field_simp)
  constructor
  · intro R hR
    obtain ⟨j,hj,hl,hu⟩ := scale_bracket hc.1 hp hκ j₀ hR
    exact at_radius j hj (by linarith) hl hu.le
  · exact fun j hj => at_radius j hj hp le_rfl le_rfl

end Stein
