import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Slack Hadamard error (BCLMS21)

Relaxed row slack is `a * b - u * c`. The fold in challenge `r` is
quadratic; its linear coefficient is `crossRow`, which keeps both slacks.
Hardcoding the second slack as `1` fails a tree merge with `u2 ≠ 1`.
-/

namespace VerifiedBCLMS21.SlackHadamardError

variable {R : Type} [CommRing R]

/-- Hadamard slack of one relaxed row: `a * b - u * c`. -/
def slackRow (a b c u : R) : R :=
  a * b - u * c

/-- Cross term of two relaxed rows. Both slacks `u1` and `u2` appear. -/
def crossRow (a1 b1 c1 u1 a2 b2 c2 u2 : R) : R :=
  a1 * b2 + a2 * b1 - u1 * c2 - u2 * c1

/-- Fresh-step cross term that hardcodes the second slack as `1`. -/
def naiveFreshCross (a1 b1 c1 u1 a2 b2 c2 : R) : R :=
  a1 * b2 + a2 * b1 - u1 * c2 - c1

/-- Folding two rows expands into slack, cross term, and squared slack. -/
theorem bclms21_general_fold_identity
    (a1 b1 c1 u1 a2 b2 c2 u2 r : R) :
    slackRow (a1 + r * a2) (b1 + r * b2) (c1 + r * c2) (u1 + r * u2) =
      slackRow a1 b1 c1 u1 +
        r * crossRow a1 b1 c1 u1 a2 b2 c2 u2 +
        r ^ 2 * slackRow a2 b2 c2 u2 := by
  unfold slackRow crossRow
  ring

/-- Folded slack is `e1 + r * T + r ^ 2 * e2` when `T` is `crossRow`. -/
theorem bclms21_fold_completeness
    (a1 b1 c1 u1 e1 a2 b2 c2 u2 e2 r T : R)
    (h1 : slackRow a1 b1 c1 u1 = e1)
    (h2 : slackRow a2 b2 c2 u2 = e2)
    (hT : T = crossRow a1 b1 c1 u1 a2 b2 c2 u2) :
    slackRow (a1 + r * a2) (b1 + r * b2) (c1 + r * c2) (u1 + r * u2) =
      e1 + r * T + r ^ 2 * e2 := by
  rw [bclms21_general_fold_identity, h1, h2, hT]

/-- Swapping the two rows does not change the cross term. -/
theorem crossRow_swap (a1 b1 c1 u1 a2 b2 c2 u2 : R) :
    crossRow a1 b1 c1 u1 a2 b2 c2 u2 =
      crossRow a2 b2 c2 u2 a1 b1 c1 u1 := by
  unfold crossRow
  ring

/-- The hardcoded formula exceeds `crossRow` by `(u2 - 1) * c1`. -/
theorem naive_cross_gap (a1 b1 c1 u1 a2 b2 c2 u2 : R) :
    naiveFreshCross a1 b1 c1 u1 a2 b2 c2 -
        crossRow a1 b1 c1 u1 a2 b2 c2 u2 =
      (u2 - 1) * c1 := by
  unfold naiveFreshCross crossRow
  ring

/-- On a fresh second row (`u2 = 1`) the hardcoded cross term is exact. -/
theorem naive_agrees_when_u2_one (a1 b1 c1 u1 a2 b2 c2 : R) :
    naiveFreshCross a1 b1 c1 u1 a2 b2 c2 =
      crossRow a1 b1 c1 u1 a2 b2 c2 (1 : R) := by
  unfold naiveFreshCross crossRow
  ring

/-- The fresh-step cross term overshoots a general fold by `r * (u2 - 1) * c1`. -/
theorem tree_merge_naive_drift
    (a1 b1 c1 u1 e1 a2 b2 c2 u2 e2 r : R)
    (h1 : slackRow a1 b1 c1 u1 = e1)
    (h2 : slackRow a2 b2 c2 u2 = e2) :
    (e1 + r * naiveFreshCross a1 b1 c1 u1 a2 b2 c2 + r ^ 2 * e2) -
        slackRow (a1 + r * a2) (b1 + r * b2) (c1 + r * c2) (u1 + r * u2) =
      r * ((u2 - 1) * c1) := by
  have hfold :=
    bclms21_fold_completeness a1 b1 c1 u1 e1 a2 b2 c2 u2 e2 r
      (crossRow a1 b1 c1 u1 a2 b2 c2 u2) h1 h2 rfl
  calc
    (e1 + r * naiveFreshCross a1 b1 c1 u1 a2 b2 c2 + r ^ 2 * e2) -
        slackRow (a1 + r * a2) (b1 + r * b2) (c1 + r * c2) (u1 + r * u2) =
      (e1 + r * naiveFreshCross a1 b1 c1 u1 a2 b2 c2 + r ^ 2 * e2) -
        (e1 + r * crossRow a1 b1 c1 u1 a2 b2 c2 u2 + r ^ 2 * e2) := by
      rw [hfold]
    _ = r * (naiveFreshCross a1 b1 c1 u1 a2 b2 c2 -
        crossRow a1 b1 c1 u1 a2 b2 c2 u2) := by
      ring
    _ = r * ((u2 - 1) * c1) := by
      rw [naive_cross_gap]

/-- Integers with `u2 = 2 ≠ 1`: naive cross and `crossRow` differ by `(u2 - 1) * c1 ≠ 0`. -/
theorem hardcoded_u2_one_bug_witness :
    ∃ a1 b1 c1 u1 a2 b2 c2 u2 : ℤ,
      u2 = 2 ∧ u2 ≠ 1 ∧
        naiveFreshCross a1 b1 c1 u1 a2 b2 c2 -
            crossRow a1 b1 c1 u1 a2 b2 c2 u2 =
          (u2 - 1) * c1 ∧
        (u2 - 1) * c1 ≠ 0 := by
  refine ⟨3, 5, 7, 4, 11, 13, 17, 2, ?_⟩
  decide

/-- A satisfied fresh row (`a * b = c` and `u = 1`) has slack zero. -/
theorem fresh_unrelaxed_zero_error (a b c u : R)
    (hab : a * b = c) (hu : u = 1) :
    slackRow a b c u = 0 := by
  unfold slackRow
  rw [hab, hu]
  ring

/-- Two satisfied fresh rows fold to `r` times their cross term. -/
theorem fresh_pair_fold (a1 b1 c1 a2 b2 c2 r : R)
    (h1 : a1 * b1 = c1) (h2 : a2 * b2 = c2) :
    slackRow (a1 + r * a2) (b1 + r * b2) (c1 + r * c2) ((1 : R) + r * 1) =
      r * crossRow a1 b1 c1 1 a2 b2 c2 1 := by
  rw [bclms21_fold_completeness a1 b1 c1 (1 : R) 0 a2 b2 c2 (1 : R) 0 r
      (crossRow a1 b1 c1 1 a2 b2 c2 1)
      (fresh_unrelaxed_zero_error a1 b1 c1 1 h1 rfl)
      (fresh_unrelaxed_zero_error a2 b2 c2 1 h2 rfl) rfl]
  ring

end VerifiedBCLMS21.SlackHadamardError
