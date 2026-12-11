[![](logo.svg)](https://axiommath.ai/)

# Explicit Positive-Density Collatz Convergence in Logarithmic Time

This is a Lean formalization of an explicit positive-density theorem for Collatz convergence in logarithmic time, refining [Lech Mazur's Theorem 1.1](https://x.com/LechMazur/status/2096464472973975782).

## Main Results

On branch `improve-tower-e146`, we prove the sharpened `E_tow = 146` bounds (strictly dominating the upstream `E_tow = 163` density constant, proved via `collatzDensity_lt_e146`) and derive the untouched upstream `Challenge/Basic.lean` bounds (`E_tow = 163`) directly by monotonicity:

* For every `N`, at least `⌊N/2^2^2^146⌋` (hence `⌊N/2^2^2^163⌋`) of the `n < N` reach `1` within `⌊10.46 log n⌋` Collatz steps.
* For every `N`, at least `⌊N/2^2^2^146⌋` (hence `⌊N/2^2^2^163⌋`) of the `n < N` are odd and reach `1` within `⌊10.46 log n⌋` Collatz steps and within `⌊3.4881 log n⌋` accelerated Collatz steps.
* For every `s` coprime to `6` and every `N`, at least `⌊N/(s^(25/11) · 2^2^2^146)⌋` (hence `⌊N/(s^(25/11) · 2^2^2^163)⌋`) of the `n < N` are odd and reach `s` within `⌊10.46 log(n/s)⌋` Collatz steps and within `⌊3.4881 log(n/s)⌋` accelerated Collatz steps.
* For every `t` not divisible by `3` and every `N`, at least `⌊N/(t^(25/11) · 2^2^2^146)⌋` (hence `⌊N/(t^(25/11) · 2^2^2^163)⌋`) of the `n < N` are odd and reach `t` within `⌊10.46 log(n/t)⌋` Collatz steps and reach the odd part of `t` within `⌊3.4881 log(n/t)⌋` accelerated Collatz steps.

See [§Formal Challenge](#formal-challenge) for formal certificates.

## Dependencies

This depends on [Mathlib](https://github.com/leanprover-community/mathlib4).

## Formal Challenge

The original human-written formal challenge file at [Challenge/Basic.lean](Challenge/Basic.lean) (`E_tow = 163`) is kept untouched relative to upstream. A companion standalone challenge file at [Challenge/E146.lean](Challenge/E146.lean) (`E_tow = 146` + strict dominance `collatzDensity_lt_e146`) certifies the sharpened bounds. Both files depend only on Mathlib and contain the formal statements with `sorry` as placeholders.

This repository is verified against both formal challenges with Lean `comparator` on a Linux machine (ensure `bwrap` and the Lean toolchain `bin/` directory containing `nanoda_bin` are on `PATH`):
```bash
lake comparator --config=Comparator/comparator.json
lake comparator --config=Comparator/comparator_e146.json
```

Both configurations have been locally verified with `comparator` (`enable_nanoda: true`).
