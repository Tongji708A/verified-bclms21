import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Tactic.Ring

/-! BCLMS21 soundness extractor: an unblinded fold leaks the witness, while three
unit-separated challenges force a quadratic relation to vanish. -/

namespace VerifiedBCLMS21.BCLMS21SoundnessExtractor

variable {R : Type} [CommRing R]

/-- Left multiplication by a two-sided inverse cancels the unit factor. -/
theorem inv_mul_cancel_left (a inv x : R) (h : a * inv = 1) : inv * (a * x) = x := by
  rw [← mul_assoc, mul_comm inv a, h, one_mul]

/-- An accumulator `z_pub_init + r · z_secret` with unit `r` exposes `z_secret`.
Masking by a fresh `z_rand` is an additive one-time pad, hence bijective. -/
theorem unblinded_fold_leaks_witness (z_acc z_pub_init z_secret r r_inv : R)
    (hacc : z_acc = z_pub_init + r * z_secret) (hu : r * r_inv = 1) :
    r_inv * (z_acc - z_pub_init) = z_secret ∧
      Function.Bijective (fun z_rand : R => z_rand + r * z_secret) := by
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · rw [hacc, add_sub_cancel_left]
    exact inv_mul_cancel_left r r_inv z_secret hu
  · intro a b hab
    exact add_right_cancel hab
  · intro y
    exact ⟨y - r * z_secret, by ring⟩

/-- Three quadratic evaluations at pairwise unit-separated challenges vanish
only when every coefficient is zero (Vandermonde extraction). -/
theorem bclms21_three_challenge_extractor (d0 d1 d2 r0 r1 r2 u01 u02 u12 : R)
    (h0 : d0 + r0 * d1 + r0 ^ 2 * d2 = 0)
    (h1 : d0 + r1 * d1 + r1 ^ 2 * d2 = 0)
    (h2 : d0 + r2 * d1 + r2 ^ 2 * d2 = 0)
    (hu01 : (r0 - r1) * u01 = 1) (hu02 : (r0 - r2) * u02 = 1)
    (hu12 : (r1 - r2) * u12 = 1) : d0 = 0 ∧ d1 = 0 ∧ d2 = 0 := by
  have e10 : (r1 - r0) * (d1 + (r0 + r1) * d2) = 0 := by
    have hpoly : (r1 - r0) * (d1 + (r0 + r1) * d2) =
        (d0 + r1 * d1 + r1 ^ 2 * d2) - (d0 + r0 * d1 + r0 ^ 2 * d2) := by ring
    rw [hpoly, h1, h0, sub_zero]
  have e20 : (r2 - r0) * (d1 + (r0 + r2) * d2) = 0 := by
    have hpoly : (r2 - r0) * (d1 + (r0 + r2) * d2) =
        (d0 + r2 * d1 + r2 ^ 2 * d2) - (d0 + r0 * d1 + r0 ^ 2 * d2) := by ring
    rw [hpoly, h2, h0, sub_zero]
  have inv10 : (r1 - r0) * (-u01) = 1 := by
    have hsign : (r1 - r0) * (-u01) = (r0 - r1) * u01 := by ring
    rw [hsign, hu01]
  have inv20 : (r2 - r0) * (-u02) = 1 := by
    have hsign : (r2 - r0) * (-u02) = (r0 - r2) * u02 := by ring
    rw [hsign, hu02]
  have s10 : d1 + (r0 + r1) * d2 = 0 := by
    have hmul : (-u01) * ((r1 - r0) * (d1 + (r0 + r1) * d2)) =
        d1 + (r0 + r1) * d2 := by
      rw [← mul_assoc, mul_comm (-u01) (r1 - r0), inv10, one_mul]
    rw [e10, mul_zero] at hmul
    exact hmul.symm
  have s20 : d1 + (r0 + r2) * d2 = 0 := by
    have hmul : (-u02) * ((r2 - r0) * (d1 + (r0 + r2) * d2)) =
        d1 + (r0 + r2) * d2 := by
      rw [← mul_assoc, mul_comm (-u02) (r2 - r0), inv20, one_mul]
    rw [e20, mul_zero] at hmul
    exact hmul.symm
  have hd2raw : (r1 - r2) * d2 = 0 := by
    have hsub : (d1 + (r0 + r1) * d2) - (d1 + (r0 + r2) * d2) = (r1 - r2) * d2 := by ring
    rw [s10, s20, sub_self] at hsub
    exact hsub.symm
  have hz2 : d2 = 0 := by
    have hmul : u12 * ((r1 - r2) * d2) = d2 := by
      rw [← mul_assoc, mul_comm u12 (r1 - r2), hu12, one_mul]
    rw [hd2raw, mul_zero] at hmul
    exact hmul.symm
  have hz1 : d1 = 0 := by
    rw [hz2, mul_zero, add_zero] at s10
    exact s10
  have hz0 : d0 = 0 := by
    rw [hz1, hz2, mul_zero, mul_zero, add_zero, add_zero] at h0
    exact h0
  exact ⟨hz0, hz1, hz2⟩

/-- Two blinded openings at unit-separated challenges recover both witness scalars. -/
theorem bclms21_witness_two_point_recover (w_a w_b z1 z2 r1 r2 inv : R)
    (ha : w_a = z1 + r1 * z2) (hb : w_b = z1 + r2 * z2) (hu : (r1 - r2) * inv = 1) :
    z2 = inv * (w_a - w_b) ∧ z1 = w_a - r1 * z2 := by
  have hdiff : w_a - w_b = (r1 - r2) * z2 := by
    rw [ha, hb]; ring
  have hz2 : z2 = inv * (w_a - w_b) := by
    have hmul : inv * ((r1 - r2) * z2) = z2 := by
      rw [← mul_assoc, mul_comm inv (r1 - r2), hu, one_mul]
    rw [← hdiff] at hmul
    exact hmul.symm
  refine ⟨hz2, ?_⟩
  rw [ha]; ring

/-- On `ℤ × ℤ` a non-unit challenge gap leaves a nonzero quadratic in the kernel. -/
theorem bclms21_nonunit_obstruction :
    let r0 : ℤ × ℤ := (0, 0)
    let r1 : ℤ × ℤ := (1, 0)
    let r2 : ℤ × ℤ := (2, 0)
    let d0 : ℤ × ℤ := (0, 0)
    let d1 : ℤ × ℤ := (0, 0)
    let d2 : ℤ × ℤ := (0, 1)
    d0 + r0 * d1 + r0 ^ 2 * d2 = 0 ∧
      d0 + r1 * d1 + r1 ^ 2 * d2 = 0 ∧
        d0 + r2 * d1 + r2 ^ 2 * d2 = 0 ∧
          d2 ≠ 0 ∧ ¬ ∃ u : ℤ × ℤ, (r0 - r1) * u = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [pow_two]
  · simp [pow_two]
  · simp [pow_two]
  · decide
  · intro hex
    rcases hex with ⟨u, hu⟩
    have hpair : ((0, 0) : ℤ × ℤ) - (1, 0) = (-1, 0) := by decide
    rw [hpair] at hu
    have hsnd := congrArg Prod.snd hu
    simp at hsnd

end VerifiedBCLMS21.BCLMS21SoundnessExtractor
