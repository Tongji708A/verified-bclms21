import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

open Finset BigOperators

namespace VerifiedBCLMS21.LinearVerifierCircuit

/-!
# Constant-degree step verifier (BCLMS21)

The in-circuit verifier stores one public accumulator `(C_z, u, C_E)`.
A step folds the error commitment by the quadratic
`comE1 + r * comT + r ^ 2 * comE2`. Several linear openings fold by powers of `r`.
-/

variable {R : Type} [CommRing R]

/-- Public accumulator read by the constant-degree step circuit. -/
structure Acc (R : Type) where
  C_z : R
  u : R
  C_E : R

/-- Linear fold of two accumulators at challenge `r`. -/
def foldAcc (a b : Acc R) (r : R) : Acc R where
  C_z := a.C_z + r * b.C_z
  u := a.u + r * b.u
  C_E := a.C_E + r * b.C_E

/-- Quadratic update of an error commitment. -/
def quadError (comE1 comT comE2 r : R) : R :=
  comE1 + r * comT + r ^ 2 * comE2

/-- Same quadratic combination on the opened error scalars. -/
def quadWitness (e1 T e2 r : R) : R :=
  e1 + r * T + r ^ 2 * e2

/-- A committed quadratic update is the commitment to the folded error. -/
theorem error_com_quadratic_update
    (G e1 T e2 comE1 comT comE2 r : R)
    (h1 : comE1 = G * e1) (hT : comT = G * T) (h2 : comE2 = G * e2) :
    quadError comE1 comT comE2 r = G * quadWitness e1 T e2 r := by
  unfold quadError quadWitness
  rw [h1, hT, h2]
  ring

/-- A scalar factors out of a finite sum. -/
theorem k_fold_scalar_sum {k : ℕ} (s : Finset (Fin k)) (f : Fin k → R) (a : R) :
    a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i := by
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, mul_add, ih]

/-- Folding `k` linear commitments `G * w j` by powers of `r` stays linear. -/
theorem multi_accumulator_k_fold_linear
    (k : ℕ) (G r : R) (w : Fin k → R) :
    ∑ j : Fin k, (r ^ j.val) * (G * w j) =
      G * ∑ j : Fin k, (r ^ j.val) * w j := by
  have hterm : ∀ j : Fin k, (r ^ j.val) * (G * w j) = G * ((r ^ j.val) * w j) := by
    intro j
    ring
  simp_rw [hterm]
  exact (k_fold_scalar_sum Finset.univ (fun j => (r ^ j.val) * w j) G).symm

/-- Two sequential folds land in one `(C_z, u, C_E)` state, with a linear error opening. -/
theorem two_step_ivc_associative_error
    (a b c : Acc R) (r s G e1 e2 e3 : R)
    (h1 : a.C_E = G * e1) (h2 : b.C_E = G * e2) (h3 : c.C_E = G * e3) :
    let out := foldAcc (foldAcc a b r) c s
    out.C_z = a.C_z + r * b.C_z + s * c.C_z ∧
      out.u = a.u + r * b.u + s * c.u ∧
      out.C_E = G * (e1 + r * e2 + s * e3) := by
  unfold foldAcc
  rw [h1, h2, h3]
  refine ⟨?_, ?_, ?_⟩
  · ring
  · ring
  · ring

/-- Folding the zero padding `(0, 0, 0, 0, 0)` at `r = 0` adds no error. -/
theorem zero_instance_neutral_fold (base : Acc R) :
    let pad : R × R × R × R × R := (0, 0, 0, 0, 0)
    let cz := pad.1
    let u := pad.2.1
    let cE := pad.2.2.1
    let comT := pad.2.2.2.1
    let e2 := pad.2.2.2.2
    base.C_z + (0 : R) * cz = base.C_z ∧
      base.u + (0 : R) * u = base.u ∧
      base.C_E + cE + (0 : R) * comT + (0 : R) ^ 2 * e2 = base.C_E := by
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · ring
  · ring
  · ring

end VerifiedBCLMS21.LinearVerifierCircuit
