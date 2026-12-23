# Scope for this paper

These are the authors' instructions for validating `paper/main.tex`. They complement `PROMPT.md` and
take precedence over it where the two conflict.

## What is formalized

- **Section 2** (An illustrated overview of the proof, `sec:overview`) is exposition and is not
  formalized. It has no numbered results, and its figures are not test cases. Check instead that it
  claims nothing the rest of the paper does not establish. List each mathematical claim it makes,
  and name the claim of the other sections that establishes it. A claim with no counterpart, or one
  that differs from its counterpart (in a constant, a bound or a hypothesis), is a finding. The report
  gives this list in a section of its own.
- **The introduction** is formalized like the rest of the paper. Its theorems (`thm:grid-main`,
  `thm:intro-stage1`, `thm:intro-stage2`, `thm:intro-stage3`) are claims, proved where the paper
  proves them or from the later results that they restate.
- **Section 15** (Algorithmic consequences) is formalized like the rest of the paper. Its
  running-time bounds (`thm:long-cycle-algorithm`, and the cited `prop:clms-width-test` and
  `prop:jrst-linkage`) follow section 7 of `PROMPT.md`.
- LaTeX comments in `main.tex` are not part of the paper. An example is the commented-out box at the
  end of the introduction.
- Statements about the literature, such as who proved what and where, are not formalized. Check them
  against the sources where a copy is available. A reference to the wrong statement of a cited work,
  when the intended one is clear, is a reading. An attribution that the source does not support is
  a finding.

## Computational tests

The main bound has degree 20 031 568, and most results only apply above polynomial thresholds that
no computed instance comes close to. Do not test a statement at or near its threshold, and do not
expand or evaluate the bound polynomials. Spend the testing on the following.

1. Parameter arithmetic: every closed form, constant, exponent, degree and leading coefficient, and
   every inequality between parameters (the "Verification" subsections, `lem:prep-size`,
   `rem:closing-size`, `lem:anchored-grid`, `lem:pk-degree`, the reserves of Stage 2). Work
   symbolically on exponents, degrees and leading coefficients, and check inequalities over their
   whole stated range, not only at sample points. These facts are claims, so they are also proved in
   Lean.
2. Bounded combinatorics: claims that already make sense on small cases. Examples are the pairing
   tables, permutation patterns and short words of Stage 3 (`sec:s3-pairing` to `sec:s3-proper`),
   the minimal linkages, residual digraph and chain of cuts (`sec:time`), and the definitions
   (directed treewidth, havens, butterfly minors, the cylindrical grid, well-linked sets) on small
   digraphs and on the figures outside Section 2, including the edge cases $k=2$, $w=1$ and $\ell=2$.
3. Cited results: their formal statements on small digraphs, where they make sense there.
