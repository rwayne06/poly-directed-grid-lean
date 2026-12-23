# Lean validation of "Toward a human-friendly proof of a polynomial bound for the Directed Grid Theorem"

This repository validates the paper *Toward a human-friendly proof of a polynomial bound for the
Directed Grid Theorem* by Victor Campos, Allen Ibiapina, Raul Lopes, Rodrigo Nogueira and Ignasi Sau
in Lean 4 with Mathlib. Every claim of the paper outside its illustrated overview, except for
running-time bounds, is stated in Lean, and each one is proved in Lean along the paper's own argument.
The proofs assume 24 results from other papers and books, and nothing else. Only AI has checked that the
Lean statements say what the paper says.

- **The paper:** [`paper/main.pdf`](paper/main.pdf) is the version validated here, and the validation
  applies only to it. It is the version tagged
  [`lean-v1`](https://github.com/victoitor/poly-directed-grid-theorem/tree/lean-v1) in the main repository
  of the paper, and the tag `lean-v1` of this repository marks the Lean proofs for it. The current version
  in the main repository and the one on [arXiv](https://arxiv.org/abs/2611.34710) may differ from it. The
  arXiv version will only be updated after major changes to the text.
- **The report:** [`report/report.pdf`](report/report.pdf) puts each Lean statement beside the paper's
  wording. GitHub may not display it because of its length (1283 pages), so download it instead.
- **The project:** [poly-directed-grid-theorem](https://github.com/victoitor/poly-directed-grid-theorem)
  is the main page of the paper.


## The main theorem

```lean
def thm_grid_main : Prop :=
  ∃ f : ℕ → ℕ, (∃ C : ℕ, ∀ k : ℕ, 2 ≤ k → f k ≤ C * k ^ 20031568) ∧
    ∀ k : ℕ, 2 ≤ k → ∀ (V : Type) [DecidableEq V] (D : Digraph V),
      (f k : ℤ) ≤ dtw D → IsButterflyMinor (cylGrid k) D
```

This is `Paper.Statements.thm_grid_main`, in
[`lean/Paper/Statements/Intro.lean`](lean/Paper/Statements/Intro.lean). The theorem
`Paper.Main.thm_grid_main`, in [`lean/Paper/Main.lean`](lean/Paper/Main.lean), proves it from 15 of the
cited results.


## Validating the paper, not only its result

To validate the *result* of a paper, it is enough to formalize its main theorems and prove them by any
route. We wanted to validate the *paper*, that is, everything it claims and the way it argues. This
needs three things.

- Every claim of the paper has a Lean counterpart. This includes the numbered results, the claims made
  in the text with a short justification, the steps of the proofs, the well-definedness of the
  definitions, and the arithmetic of the parameters. There are 1228 claims in total.
- Each Lean statement says what the paper says. Lean cannot check this, so AI reviewers compared
  each statement with the paper. The authors have not checked the statements themselves.
- Each Lean proof follows the paper's proof. It assumes the claims that the paper's proof uses, and the
  report explains every difference.


## How the Lean follows the paper

Each claim `X` of the paper is a proposition `Paper.Statements.X`, and its proof is a theorem

```lean
theorem Paper.Proofs.X (h₁ : Paper.Statements.Y₁) … (hₖ : Paper.Cited.Z) : Paper.Statements.X
```

whose hypotheses are the claims that the paper's proof of `X` uses, and whose body uses no other proof.
The hypotheses of the proofs are therefore the paper's dependency graph, written out in Lean. The
steps of a long proof are claims of their own, so the Lean proof goes through the paper's steps. The
theorems `Paper.Main.X` compose all the proofs. They show that every claim follows from the cited
results alone, without circularity.

`lean/scripts/audit.sh` checks this mechanically. It checks the shape of every proof, that no proof
uses another, and that nothing depends on an axiom besides `propext`, `Classical.choice` and
`Quot.sound`. So there is no `sorry` and no `native_decide`. It also replays every declaration in
Lean's kernel and prints the dependency graph.


## What you need to trust

- **Lean's kernel**, and Mathlib's definitions where the formalization uses them.
- **The statements:** that the Lean definitions and statements say what the paper says. Section 3 of
  the report puts each one beside the paper's wording, and section 2 lists how the conventions that the
  paper leaves implicit were read. So far, only AI has made this comparison.
- **The cited results** that are not proved in Lean. They are not axioms. Each is a proposition
  `Paper.Cited.Z` that enters as a hypothesis of the theorems that depend on it. It is never stated more
  strongly than in its source, and its docstring quotes the source. Section 5 of the report compares
  each one with its source.

`Paper.Cited` contains 28 statements. Of these, 24 are assumptions. The other four are not: one is
proved in Lean, and three are there only for comparison. The main theorem depends on these 15, named by
the keys of `paper/main.bib`:

| Source | Statement |
|---|---|
| AlonSpencer08 | Corollary 5.1.2 |
| BangJensenG02 | Proposition 1.4.3, Section 1.5, Theorem 8.4.1 |
| BoydVandenberghe04 | Section 5.2.3 |
| CLMS22 | Theorems 2.17 and 2.23 |
| Diestel17 | Theorem 1.4.3, Proposition 5.2.2 |
| ErdosSzekeres35 | Equation (8) |
| HKMM26a | Lemma 8.4 |
| ReedRST96 | (4.6) |
| RW12 | Lemma 4.2 |
| Schrijver03 | Theorem 9.1, Corollary 9.12a |


## What is not formalized

- **Section 2** of the paper, the illustrated overview, is exposition. The report lists each of its
  mathematical claims with the result of the paper that establishes it (section 6).
- **The running-time bounds of Section 15.** Lean has no standard model of computation. The rest of that
  section is formalized: the output of the algorithm, why it is correct, its step counts and the
  arithmetic of its exponents. The cost of each step was reviewed separately (section 7 of the report).
- **Statements about the literature**, such as who proved what. They were checked against the sources
  where a copy was available.


## How it was done

The work was carried out by an AI agent. [`PROMPT.md`](PROMPT.md) is the task as we gave it at the start,
and [`SCOPE.md`](SCOPE.md) holds our instructions specific to this paper. Both are published unchanged.

The agent could open only a short list of websites, such as arXiv, zbMATH and the Mathlib documentation,
but it could also use web search. It was told not to look for this paper or for any formalization of it.

1. The definitions and statements were written first, and the readings of implicit conventions were
   fixed from the paper's text.
2. Independent reviewers, also AI agents, compared every statement with the paper before any proof
   existed.
3. Explicit instances showed that the hypotheses of the statements can be satisfied, so that no
   statement holds vacuously. The report explains the few cases where this is only partial.
4. The statements were frozen. Every later change is listed with its reason in section 10 of the
   report.
5. Claims that make sense on small cases were tested by computation (`tools/`, `report/tests/`).
6. The proofs were written following the paper.
7. Independent reviewers then attacked the result. They looked at the statements, the definitions, the
   cited results, the dependencies of the proofs, the edge cases, the readings and the running times.
8. The audit passed on the final state.

**Revisions of the paper.** An earlier validation, not published here, had already led us to correct the
arXiv version. The main change was to the running time of an algorithm in Section 15. This validation
started from the corrected paper. It found further points, and we revised the paper twice while it was
running. The most important one was a remark in the introduction on a question of Hatzel, Kreutzer,
Garlet Milani and Muzi, which was false as we had stated it. None of the points affected the main theorem.
After the second revision, four minor points were left. We decided that they were not defects, and they
were withdrawn. The report describes all of these points, including one on which a reviewer disagreed
(sections 1 and 9).


## Checking it yourself

With [elan](https://github.com/leanprover/elan) installed:

```
cd lean
lake exe cache get    # Mathlib's prebuilt files, several GB
scripts/audit.sh      # build, audit and kernel replay
```

The kernel replay needs about 10 GB of memory. The audit ends with `audit: passed`, and
[`report/logs/audit-revision2.log`](report/logs/audit-revision2.log) is its output on this version.

To see the axioms and the assumptions of the main theorem after the build:

```
printf 'import Paper\n#print axioms Paper.Main.thm_grid_main\n#check @Paper.Main.thm_grid_main\n' > /tmp/check.lean
lake env lean /tmp/check.lean
```


## Contents

| Path | Contents |
|---|---|
| `paper/` | the paper, in the version validated here |
| `lean/` | the Lean project (Lean 4.36.0, Mathlib v4.36.0) |
| `report/` | the validation report, the outputs of the tests and the audit log |
| `tools/` | the scripts of the computational tests and of the report |
| `PROMPT.md`, `SCOPE.md` | the task, and our instructions for this paper |

This repository contains only the final state. Before publication, local file paths were removed from
the comments in the Lean files and from the report. No Lean code changed, and the audit was run again.

The report also names git commits, the tags `frozen` and `frozen-r0`, and audit logs of earlier states.
They belong to the working copy and are not published, so the two scripts that compare the frozen files
(`tools/report/gen_frozen_changes.py` and `gen_frozen_diff.py`) do not run here. The report reproduces the
changes that they compare in its sections 10 and 11.


## Comments

Comments are welcome. For the formalization, open an issue here. For the paper, open one in
[poly-directed-grid-theorem](https://github.com/victoitor/poly-directed-grid-theorem), or contact any of
the authors.
