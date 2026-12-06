# Verified BCLMS21 Split Accumulation (PCD Without SNARKs) in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-bclms21/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-bclms21/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Proof-Carrying Data without Succinct Arguments* by Benedikt Bünz, Alessandro Chiesa, William Lin, Pratyush Mishra, and Nicholas Spooner (CRYPTO 2021, LNCS 12825, pp. 681–710 / [IACR ePrint 2020/1618](https://eprint.iacr.org/2020/1618)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **BCLMS21** (25 machine-checked declarations across 4 modules, kernel trust level 0):

- **Split `(qx, qw)` Accumulator Algebra (`SplitAccumulatorPair.lean`)**: Formalizes BCLMS21's core paradigm separating succinct public accumulator `acc.x` (checked in-circuit) from linear-size witness `acc.w` (checked only once by the final decider).
- **Slack-Vector R1CS Folding (`SlackHadamardError.lean`)**: Proves `(A(z_1 + r z_2)) ∘ (B(z_1 + r z_2)) - (u_1 + r u_2)(C(z_1 + r z_2)) = E_1 + r E_{12} + r^2 E_2`!
- **SNARK-Free `O(1)` Step Verifier (`LinearVerifierCircuit.lean`)**: Proves homomorphic commitment folding `C_z' = C_{z,1} + r C_{z,2}` and `C_E' = C_{E,1} + r C_T + r^2 C_{E,2}`.
- **Zero-Knowledge & 3-Challenge Extractors (`BCLMS21SoundnessExtractor.lean`)**: Exhibits witness leakage if randomizer accumulator `acc_rand` is omitted, and proves division-free 3-challenge extraction.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Splitting R1CS instances into `(acc_X, acc_W)` instance-witness accumulators avoiding full SNARK verification | `split_scalar_sum`, `split_com_linear_fold`, `split_public_size_constant`, `split_decider_com_sound`, `split_slack_fold`, `split_fold_commits` | [`SplitAccumulatorPair.lean`](VerifiedBCLMS21/SplitAccumulatorPair.lean) |
| BCLMS21's slack-shifted R1CS `(A z) ∘ (B z) = u · (C z) + E` (the direct precursor to Nova's Relaxed R1CS!) | `bclms21_general_fold_identity`, `bclms21_fold_completeness`, `crossRow_swap`, `naive_cross_gap`, `naive_agrees_when_u2_one`, `tree_merge_naive_drift`, `hardcoded_u2_one_bug_witness`, `fresh_unrelaxed_zero_error`, `fresh_pair_fold` | [`SlackHadamardError.lean`](VerifiedBCLMS21/SlackHadamardError.lean) |
| Constant-degree linear combination step verifier requiring only `O(1)` scalar multiplications in-circuit | `error_com_quadratic_update`, `k_fold_scalar_sum`, `multi_accumulator_k_fold_linear`, `two_step_ivc_associative_error`, `zero_instance_neutral_fold` | [`LinearVerifierCircuit.lean`](VerifiedBCLMS21/LinearVerifierCircuit.lean) |
| 3-challenge quadratic cross-term `E_{12}` extraction and unblinded witness-leak counterexample | `inv_mul_cancel_left`, `unblinded_fold_leaks_witness`, `bclms21_three_challenge_extractor`, `bclms21_witness_two_point_recover`, `bclms21_nonunit_obstruction` | [`BCLMS21SoundnessExtractor.lean`](VerifiedBCLMS21/BCLMS21SoundnessExtractor.lean) |

Total machine-checked declarations audited: **25** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Cross-Term Sign Discrepancy When Folding Unnormalized (`u ≠ 1`) Incoming Claims ([`SlackHadamardError.lean`](VerifiedBCLMS21/SlackHadamardError.lean))**:
   - **Open Problem During Verification**: Folding two *already-accumulated* instances `(u_1, u_2)` produces cross-term `A z_1 ∘ B z_2 + A z_2 ∘ B z_1 - u_1 C z_2 - u_2 C z_1`, whereas naive implementations copying fresh-instance formulas hardcode `u_2 = 1` and fail multi-tree PCD merges!
   - **Our Solution**: We formalize the fully general `(u_1, u_2)` bilinear cross-term identity and verify specialization to `u_2 = 1`.
2. **Witness Leakage Under Deterministic Zero-Error Folding ([`BCLMS21SoundnessExtractor.lean`](VerifiedBCLMS21/BCLMS21SoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Because the final decider receives `acc.w = z_1 + r z_2` in the clear, omitting a random blinding instance `(z_0, E_0)` directly exposes a linear combination of private step witnesses!
   - **Our Solution**: We prove both the unmasked linear-leakage witness and exact one-time-pad hiding when folding a randomizer instance.

## Scope

This repository mechanizes split `(acc.x, acc.w)` accumulation, general `(u_1, u_2)` R1CS cross-term folding, homomorphic commitment updates, and 3-challenge/ZK properties of BCLMS21. Cycle-of-curves Pedersen binding remains external.

## Axiom Audit

[`VerifiedBCLMS21/Audit/Axioms.lean`](VerifiedBCLMS21/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedBCLMS21/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_bclms21,
  author       = {Xu, Hao},
  title        = {{Verified BCLMS21}: A {Lean~4} Formalization of {R1CS} Split Accumulation, Cross-Term Slack Absorption, and {SNARK}-Free {PCD}},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-bclms21}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Proof-Carrying Data without Succinct Arguments* by Benedikt Bünz, Alessandro Chiesa, William Lin, Pratyush Mishra, and Nicholas Spooner (CRYPTO 2021, LNCS 12825, pp. 681–710 / [IACR ePrint 2020/1618](https://eprint.iacr.org/2020/1618)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
