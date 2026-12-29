-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Stein.Definitions
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology FourierTransform
namespace Stein

private lemma collision_data {A : Finset ℝ} {B : Finset (ℝ × ℝ)}
    {t : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (ht : t ∈ collisions A B) :
    t.1 ∈ pairs A B ∧ t.2 ∈ pairs A B ∧
      parabolaSum t.1 = parabolaSum t.2 := by
  obtain ⟨hm, he⟩ := Finset.mem_filter.mp ht
  obtain ⟨hl, hr⟩ := Finset.mem_product.mp hm
  exact ⟨hl, hr, he⟩

private lemma parabolaSum_unique_of_fst {p q : ℝ × ℝ × ℝ}
    (h : parabolaSum p = parabolaSum q) (ha : p.1 = q.1) :
    p = q := by
  have hx : p.1 + p.2.1 = q.1 + q.2.1 := congrArg Prod.fst h
  have hy : p.1 ^ 2 + p.2.2 = q.1 ^ 2 + q.2.2 := congrArg Prod.snd h
  rw [ha] at hx hy
  exact Prod.ext ha (Prod.ext (add_left_cancel hx) (add_left_cancel hy))

private lemma parabolaSum_unique_of_snd {p q : ℝ × ℝ × ℝ}
    (h : parabolaSum p = parabolaSum q) (hz : p.2 = q.2) :
    p = q := by
  have hx : p.1 + p.2.1 = q.1 + q.2.1 := congrArg Prod.fst h
  rw [hz] at hx
  exact Prod.ext (add_right_cancel hx) hz

private lemma off_diagonal_unique {a b c d : ℝ} {z w : ℝ × ℝ}
    (hne : z ≠ w)
    (h : parabolaSum (a, z) = parabolaSum (b, w))
    (h' : parabolaSum (c, z) = parabolaSum (d, w)) :
    a = c ∧ b = d := by
  have hx : a + z.1 = b + w.1 := congrArg Prod.fst h
  have hy : a ^ 2 + z.2 = b ^ 2 + w.2 := congrArg Prod.snd h
  have hx' : c + z.1 = d + w.1 := congrArg Prod.fst h'
  have hy' : c ^ 2 + z.2 = d ^ 2 + w.2 := congrArg Prod.snd h'
  have hzw : z.1 ≠ w.1 := by
    intro he
    have hab : a = b := by linarith only [hx, he]
    apply hne
    refine Prod.ext he ?_
    rw [hab] at hy
    exact add_left_cancel hy
  have hab : a - b ≠ 0 := by
    intro he
    apply hzw
    linarith only [hx, he]
  have hdiff : a - b = c - d := by
    linarith only [hx, hx']
  have hsum : a + b = c + d := by
    apply mul_left_cancel₀ hab
    calc
      (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
      _ = c ^ 2 - d ^ 2 := by linarith only [hy, hy']
      _ = (c - d) * (c + d) := by ring
      _ = (a - b) * (c + d) := by rw [hdiff]
  constructor <;> linarith only [hdiff, hsum]

theorem energy_le_square (A : Finset ℝ) (B : Finset (ℝ × ℝ)) :
    energy A B ≤ (A.card : ℝ) ^ 2 * B.card := by
  have hcard : (collisions A B).card ≤ (pairs A B ×ˢ A).card := by
    refine Finset.card_le_card_of_injOn (fun t => (t.1, t.2.1)) ?_ ?_
    · intro t ht
      change t ∈ collisions A B at ht
      obtain ⟨hl, hr, _⟩ := collision_data ht
      unfold pairs at hr
      exact Finset.mem_product.mpr ⟨hl, (Finset.mem_product.mp hr).1⟩
    · intro t ht u hu he
      change t ∈ collisions A B at ht
      change u ∈ collisions A B at hu
      change (t.1, t.2.1) = (u.1, u.2.1) at he
      obtain ⟨hl, hr⟩ := Prod.mk.inj he
      refine Prod.ext hl (parabolaSum_unique_of_fst ?_ hr)
      calc
        parabolaSum t.2 = parabolaSum t.1 := (collision_data ht).2.2.symm
        _ = parabolaSum u.1 := congrArg parabolaSum hl
        _ = parabolaSum u.2 := (collision_data hu).2.2
  calc
    energy A B ≤ ((pairs A B ×ˢ A).card : ℝ) := by
      unfold energy
      exact_mod_cast hcard
    _ = (A.card : ℝ) ^ 2 * B.card := by
      simp only [pairs, Finset.card_product, Nat.cast_mul]
      ring

theorem energy_le_diagonal (A : Finset ℝ) (B : Finset (ℝ × ℝ)) :
    energy A B ≤ (A.card : ℝ) * B.card + (B.card : ℝ) ^ 2 := by
  classical
  let D : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → Prop :=
    fun t => t.1.2 = t.2.2
  have hd : ((collisions A B).filter D).card ≤ (pairs A B).card := by
    refine Finset.card_le_card_of_injOn (fun t => t.1) ?_ ?_
    · intro t ht
      change t ∈ (collisions A B).filter D at ht
      exact (collision_data (Finset.mem_filter.mp ht).1).1
    · intro t ht u hu he
      change t ∈ (collisions A B).filter D at ht
      change u ∈ (collisions A B).filter D at hu
      change t.1 = u.1 at he
      obtain ⟨htc, hdt⟩ := Finset.mem_filter.mp ht
      obtain ⟨huc, hdu⟩ := Finset.mem_filter.mp hu
      have et : t.1 = t.2 :=
        parabolaSum_unique_of_snd (collision_data htc).2.2 hdt
      have eu : u.1 = u.2 :=
        parabolaSum_unique_of_snd (collision_data huc).2.2 hdu
      exact Prod.ext he (et.symm.trans (he.trans eu))
  have hoff : ((collisions A B).filter (fun t => ¬ D t)).card ≤
      (B ×ˢ B).card := by
    refine Finset.card_le_card_of_injOn (fun t => (t.1.2, t.2.2)) ?_ ?_
    · intro t ht
      change t ∈ (collisions A B).filter (fun t => ¬ D t) at ht
      obtain ⟨hl, hr, _⟩ := collision_data (Finset.mem_filter.mp ht).1
      unfold pairs at hl hr
      exact Finset.mem_product.mpr
        ⟨(Finset.mem_product.mp hl).2, (Finset.mem_product.mp hr).2⟩
    · rintro ⟨⟨a, z⟩, ⟨b, w⟩⟩ ht ⟨⟨c, v⟩, ⟨d, u⟩⟩ hu he
      change (z, w) = (v, u) at he
      obtain ⟨hv, hu'⟩ := Prod.mk.inj he
      subst v
      subst u
      change ((a, z), (b, w)) ∈
        (collisions A B).filter (fun t => ¬ D t) at ht
      change ((c, z), (d, w)) ∈
        (collisions A B).filter (fun t => ¬ D t) at hu
      obtain ⟨htc, hne⟩ := Finset.mem_filter.mp ht
      obtain ⟨huc, _⟩ := Finset.mem_filter.mp hu
      change z ≠ w at hne
      have h : parabolaSum (a, z) = parabolaSum (b, w) :=
        (collision_data htc).2.2
      have h' : parabolaSum (c, z) = parabolaSum (d, w) :=
        (collision_data huc).2.2
      obtain ⟨hac, hbd⟩ := off_diagonal_unique hne h h'
      subst c
      subst d
      rfl
  have hcard := Nat.add_le_add hd hoff
  rw [Finset.card_filter_add_card_filter_not] at hcard
  simp only [pairs, Finset.card_product] at hcard
  unfold energy
  rw [sq]
  exact_mod_cast hcard

end Stein
