# Verification status

For the symmetric-difference rule seeded by 1 and 2, the paper proves recurrence of every odd prime choice, coverage of all positive integers with an odd prime divisor, and natural density one. Complete coverage is equivalent to actual special adjacencies in infinitely many prime epochs. This implies a necessary condition involving the union of Mersenne and Fermat primes. The permutation conjecture remains open. The OEIS Mathematica example uses a different prime-selection rule.

**Paper.** The previous independent AI review examined the central paper arguments and carried out additional finite tests. Human peer review remains open.

**Historical kernel evidence.** PrimeGreedy treats prime arrival, ordering and coverage under IsRun. EpochLocal proves local arithmetic. Recurrence and Events include conditional implications from repeated choices or unbounded actual triggers. The old Trigger omits epoch membership; the converse is outside its scope. Selected historical axiom output is preserved in audit/logs. The seven phase-four declarations across both projects reported only propext, Classical.choice and Quot.sound.

**Phase five.** The preserved rebuild stopped during the import of Mathlib.Data.Nat.Prime.Basic because a private cache artifact was unavailable. No successful clean build or axiom audit of the phase-five drafts was found. Files in lean/drafts are work in progress and excluded from the verified-source replay. There is no recorded mathematical counterexample from this attempt.

**Reproduction.** With Lean 4.33.1 and a cached Mathlib v4.33.1 checkout, set MATHLIB_DIR to its directory and run `bash lean/verify.sh` from the project root. The script checks the exact Mathlib commit. To repeat bounded experiments with Python 3.9+, run `python3 experiments/prime_test.py` or `python3 experiments/experiments.py`. The historical outputs are evidence for finite instances. No fresh global Lean check was performed during packaging.

**Packaging check.** A direct Lean 4.33.1 replay of EpochPropagation.lean exited 1. Error recovery printed sorryAx for affected declarations. These are failed checks and excluded from the verified results. See [diagnostics](audit/logs/release-check-EpochPropagation.log).

[Independent AI review scope](audit/ReviewScope.md)
