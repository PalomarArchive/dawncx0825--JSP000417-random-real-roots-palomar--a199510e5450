# Erdős 521. Real roots of random Littlewood polynomials

For the truncations of an infinite sequence of independent fair signs, the distinct real root count divided by log n need not converge almost surely to 2/π.

The proof follows Ming-Chih Kao’s sign-walk method. An event of positive probability with recurrent small root counts refutes the almost-sure claim. The compared theorem counts distinct real roots.

## Verification

[Question.lean](Question.lean) states the comparison target using only Mathlib. The statement has a deliberate proof hole. [Answer.lean](Answer.lean) proves `StatementReview.solve521` via [Solution.lean](Solution.lean). The proof uses definitions from [Challenge.lean](Challenge.lean) and never imports Question. The [Comparator configuration](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`.

With Lean 4.35.0 and the committed Lake manifest, run

```sh
lake exe cache get
lake build Question Answer
lake env lean Answer.lean
```

## Sources and credit

- [Erdős problem 521](https://www.erdosproblems.com/521) and [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/521.lean). Statement material is adapted from The Formal Conjectures Authors under [Apache 2.0](LICENSE). We changed the module interfaces and restated the target for comparison.
- [Erdős 521, a sign-walk argument for real roots](https://github.com/koolkao/left-to-solve-palomar/tree/e8fd8a0999524717fdd3c7d9e06783f2b0261d6a/palomar/erdos-521-real-roots) by Ming-Chih Kao.
- [Related Lean development](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000036). Earlier Lean treatment of the same result. This rewrite uses a four-sign buffer, a four-site recurrence and a convolution criterion.

Xiru An directed the project. OpenAI Codex developed the rewritten Lean proofs, adapted the module interfaces and prepared the verification files. This repository contains a separate Lean implementation of a known mathematical argument. All claims about verification refer to the exact commit checked. See [formalization.yaml](formalization.yaml) for the provenance of the result.
