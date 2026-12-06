import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

open Finset BigOperators

namespace VerifiedBCLMS21.SplitAccumulatorPair

/-! Split accumulator (BCLMS21): public `(C_z, u, C_E)`, private `(z, E)`, `com G w = ∑ i, G i * w i`. -/

variable {R : Type} [CommRing R] {n : ℕ}

/-- Linear commitment of a length-`n` vector against generators `G`. -/
def com (G w : Fin n → R) : R :=
  ∑ i : Fin n, G i * w i

/-- In-circuit verifier input: three scalars `(C_z, u, C_E)`. -/
structure SplitInstance (R : Type) where
  C_z : R
  u : R
  C_E : R

/-- Prover witness: the opened vector `z` and the slack vector `E`. -/
structure SplitWitness (R : Type) (n : ℕ) where
  z : Fin n → R
  E : Fin n → R

/-- A split accumulator pairs the public triple with the private pair. -/
structure SplitAccumulator (R : Type) (n : ℕ) where
  qx : SplitInstance R
  qw : SplitWitness R n

/-- Number of scalars the in-circuit verifier reads. -/
def publicSize : ℕ := 3

/-- Number of scalars in the opened witness `(z, E)`. -/
def witnessSize (n : ℕ) : ℕ := 2 * n

/-- Both commitments open the corresponding witness vectors. -/
def commits (G : Fin n → R) (qx : SplitInstance R) (qw : SplitWitness R n) : Prop :=
  qx.C_z = com G qw.z ∧ qx.C_E = com G qw.E

/-- Random linear combination of two committed vectors. -/
def foldVec (z1 z2 : Fin n → R) (r : R) : Fin n → R :=
  fun i => z1 i + r * z2 i

/-- Random linear combination of two scalars (slack or commitment). -/
def foldSlack (u1 u2 r : R) : R :=
  u1 + r * u2

/-- Fold two public instances at challenge `r`. -/
def foldInstance (qx1 qx2 : SplitInstance R) (r : R) : SplitInstance R where
  C_z := foldSlack qx1.C_z qx2.C_z r
  u := foldSlack qx1.u qx2.u r
  C_E := foldSlack qx1.C_E qx2.C_E r

/-- Fold two witnesses at the same challenge. -/
def foldWitness (qw1 qw2 : SplitWitness R n) (r : R) : SplitWitness R n where
  z := foldVec qw1.z qw2.z r
  E := foldVec qw1.E qw2.E r

/-- A scalar factors out of a finite sum. -/
theorem split_scalar_sum (s : Finset (Fin n)) (f : Fin n → R) (a : R) :
    a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i := by
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, mul_add, ih]

/-- The commitment map is linear in the opened vector. -/
theorem split_com_linear_fold (G z1 z2 : Fin n → R) (r : R) :
    com G (fun i => z1 i + r * z2 i) = com G z1 + r * com G z2 := by
  unfold com
  have hmul : ∀ i : Fin n, G i * (z1 i + r * z2 i) = G i * z1 i + r * (G i * z2 i) := by
    intro i
    ring
  simp_rw [hmul]
  rw [Finset.sum_add_distrib, ← split_scalar_sum]

/-- For `n ≥ 4` the public triple is strictly shorter than the witness `(z, E)`. -/
theorem split_public_size_constant (n : ℕ) (hn : 4 ≤ n) :
    publicSize < witnessSize n := by
  dsimp [publicSize, witnessSize]
  omega

/-- Opening checks survive the same linear fold used by the prover. -/
theorem split_decider_com_sound
    (G z1 z2 : Fin n → R) (C_z1 C_z2 r : R)
    (h1 : C_z1 = com G z1) (h2 : C_z2 = com G z2) :
    C_z1 + r * C_z2 = com G (fun i => z1 i + r * z2 i) := by
  rw [h1, h2, split_com_linear_fold]

/-- At challenge `0` the slack fold is the first slack; two fresh unit slacks fold to `1 + r`. -/
theorem split_slack_fold (u1 u2 r : R) (hr : r = 0) :
    foldSlack u1 u2 r = u1 ∧ foldSlack (1 : R) (1 : R) r = 1 + r := by
  constructor
  · unfold foldSlack
    rw [hr]
    ring
  · unfold foldSlack
    ring

/-- Folding preserves both commitment openings of a split accumulator. -/
theorem split_fold_commits
    (G : Fin n → R) (qx1 qx2 : SplitInstance R) (qw1 qw2 : SplitWitness R n) (r : R)
    (h1 : commits G qx1 qw1) (h2 : commits G qx2 qw2) :
    commits G (foldInstance qx1 qx2 r) (foldWitness qw1 qw2 r) := by
  rcases h1 with ⟨hz1, hE1⟩
  rcases h2 with ⟨hz2, hE2⟩
  unfold commits foldInstance foldWitness foldSlack foldVec
  refine ⟨?_, ?_⟩
  · exact split_decider_com_sound G qw1.z qw2.z qx1.C_z qx2.C_z r hz1 hz2
  · exact split_decider_com_sound G qw1.E qw2.E qx1.C_E qx2.C_E r hE1 hE2

end VerifiedBCLMS21.SplitAccumulatorPair
