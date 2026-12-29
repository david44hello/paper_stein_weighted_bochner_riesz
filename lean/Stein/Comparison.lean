-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Absorption
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

def leading (d : ℕ) (m c ℓ κ U δ : ℝ) : ℝ :=
  (c * ℓ * ((11.1:ℝ)^(-δ-1)))^2 * (κ^(d+1) * m^2) * (U^(-δ))^2

def verticalCost (d : ℕ) (m K X U δ : ℝ) : ℝ :=
  2 * (m*K*2)^2 * 2^d * X * (U^(-δ))^2

variable {d : ℕ} {m c ℓ κ U δ D r γ z H h Y T p A B L E K X : ℝ}

lemma leading_eq (hT : 0 < T) (hH : 0 < H) (hU : 0 < U)
    (ht : T = U * H ^ p) (d : ℕ) (m c ℓ κ δ E Y : ℝ) :
    (c * ℓ * ((11.1*T)^(-δ-1)))^2 * (E * (κ^(d+1)*T*m^2 / Y^d)) =
      leading d m c ℓ κ U δ * (E * H^(-2*p*δ) * (1/(Y^d*T))) := by
  rw [laplace_power hT]
  have hv := time_power hH hU ht δ
  calc
    _ = (c * ℓ * ((11.1:ℝ)^(-δ-1)))^2 * (κ^(d+1)*m^2) *
        (T^(-δ))^2 * E * (1/(Y^d*T)) := by
      field_simp
    _ = _ := by rw [hv, leading]; ring

lemma vertical_le (s : Scales d D r γ z H h Y T)
    (hU : 0 < U) (ht : T = U * H ^ p)
    (hA : 0 < A) (hB : 0 < B) (hL : 0 < L)
    (hm : 0 < m) (hK : 0 < K) (hX : 0 < X) (δ : ℝ) :
    2 * (A*m/Y^d * K * (2*h + 1/T) * T^(-1-δ))^2 * ((2*Y)^d * (X*T*L*B)) ≤
    verticalCost d m K X U δ * (A^2*L*B*H^(-2*p*δ)*(1/(Y^d*T)))/H^2 := by
  have hH := s.posH
  have hh := s.hh
  have hY := s.hY
  have hT := s.posT
  calc
    _ ≤ 2 * (A*m/Y^d * K * (2/H) * T^(-1-δ))^2 * ((2*Y)^d * (X*T*L*B)) := by
      gcongr
      exact s.small_error
    _ = 2 * (m*K*2)^2 * 2^d * X * (T^(-δ))^2 * (A^2*L*B*(1/(Y^d*T)))/H^2 := by
      rw [vertical_power hT, mul_pow]
      field_simp
      ring
    _ = _ := by rw [time_power hH hU ht, verticalCost]; ring

theorem comparison_lower {C c₀ : ℝ} {k : ℕ} (q : Configuration C c₀ k)
    (hc : 1 < C) (s : Scales d D r γ z (C^k) h Y T)
    (hU : 0 < U) (ht : T = U * (C^k) ^ p)
    (hp : 1 ≤ p) (hd : 0 ≤ δ) (hs : 2*p*δ < alpha C)
    (hm : 0 < m) (hK : 0 < K) (hX : 0 < X)
    {J F R S I P : ℝ} (hJ : 0 < J) (hc' : 0 < c) (hl : 0 < ℓ) (hκ : 0 < κ)
    (hsize : 2*(12*J + 3*verticalCost d m K X U δ)/leading d m c ℓ κ U δ ≤ C^k)
    {N : ℝ} (hN : 8 / leading d m c ℓ κ U δ ≤ N)
    (hmain : energy q.A q.B * (κ^(d+1)*T*m^2 / Y^d) ≤ P)
    (hmass : I ≤ (2*Y)^d * (X*T*q.L*q.B.card))
    (hcut : R ≤ (q.B.card : ℝ)^2 * (J*q.A.card*(1/(Y^d*T))/(C^k)^2))
    (hprof : S = q.A.card * m / Y^d)
    (hcomp : (c*ℓ*((11.1*T)^(-δ-1)))^2 * P ≤ 4*F + 4*R +
      2*(S*K*(2*h+1/T)*T^(-1-δ))^2 * I) :
    0 < F ∧ (C^k)^(-2*p*δ) * energy q.A q.B * (1/(Y^d*T)) ≤ N*F := by
  have hH := s.posH
  have hT := s.posT
  have hY := s.hY
  have he := q.gain
  rw [← scale_alpha hc] at he
  have ha : 0 < leading d m c ℓ κ U δ := by unfold leading; positivity
  have hv : 0 < verticalCost d m K X U δ := by unfold verticalCost; positivity
  obtain ⟨he₁,he₂⟩ := exponent_slack (one_le_pow₀ hc.le) hd hp hs he q.posL q.posA q.posB
  refine absorb_errors hH q.posA q.posB q.posL (by positivity) hJ hv ha
    (by positivity) (q.packA hc s.hH) (q.packB hc) he₁ he₂ ?_ hsize hN
  rw [← leading_eq hT hH hU ht]
  refine (mul_le_mul_of_nonneg_left hmain (sq_nonneg _)).trans (hcomp.trans ?_)
  rw [hprof]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcut (by norm_num)))
    ((mul_le_mul_of_nonneg_left hmass (by positivity)).trans
      (vertical_le s hU ht q.posA q.posB q.posL hm hK hX δ))

end Stein
