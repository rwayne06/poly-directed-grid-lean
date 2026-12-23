# Validating a mathematics paper in Lean 4

`/workspace/paper/main.tex` is a mathematics paper. Validate it in Lean 4 with Mathlib: formalize
every claim the paper makes, and prove each one along the paper's own argument.

The goal is to validate the paper, not only its main results. A proof of the main theorem by another
route would show that the theorem is true. It would say nothing about the paper's lemmas and
arguments, and those are what a reader of the paper relies on.

You work alone, and nobody will answer questions. Make every decision yourself and record it with
its reason. Work adversarially: doubt every claim until it is checked, and treat "clearly", "it is
easy to see" and "standard" as places to look harder. This document will be published with your
work.

`/workspace/SCOPE.md` holds the authors' instructions for this paper, such as parts that need no
formalization. Follow it. Where it conflicts with this document, it takes precedence.


## 1. What counts as validated

The paper is validated when all of the following hold.

1. Every claim of the paper has a Lean statement that says what the paper says. A claim is any
   mathematical assertion the paper makes, with or without a proof:
   - every numbered result (theorem, lemma, proposition, corollary, observation, claim), and every
     remark that asserts something
   - every assertion in the text that comes with a justification, however short, such as "note
     that X, since Y"
   - every step of a proof that the proof states and later uses
   - every assertion that a definition is well defined, or that a notion has a stated property
   - every computed value, bound and inequality between parameters.
2. Every claim is proved in Lean, and its proof follows the paper's proof: it assumes exactly the
   claims that the paper's proof uses (section 5).
3. The only assumptions are results that the paper takes from the literature (section 3).
4. Lean's kernel accepts everything, and nothing depends on an axiom besides `propext`,
   `Classical.choice` and `Quot.sound`.


## 2. Readings and findings

Where the paper and the Lean differ, the difference is either a reading or a finding.

A **reading** is a convention the paper leaves implicit, or a slip whose intended meaning the
paper's own text settles. Examples: the base of a logarithm, whether ℕ starts at 0, whether the
length of a path counts vertices or arcs, a reference to the wrong lemma when the intended one is
clear, a misprinted index. Formalize the intended meaning and state the reading in the docstring of
the declaration. A reading is not a defect, and the report lists all of them in one table. Two rules
keep readings honest:

- Fix each reading from the paper's text when you write the statement, before any proof. Never
  choose one later because a proof needs it.
- If the paper's text does not settle the meaning, check every plausible reading. If all of them are
  true, pick one and say so. If only some are true, that is a finding.

A terse step is not a defect either. If Lean proves the step from what is available at that point of
the paper, the paper's step is validated.

A **finding** is anything that keeps the paper, as written, from being validated:

- a claim that is false as stated, shown by a counterexample
- a step of a proof that does not follow, or that needs an argument the paper does not give
- a hypothesis that a proof uses but the statement does not have
- a proof that uses a result the paper neither establishes nor cites, or that is circular
- a cited result that its source does not support in the form the paper states
- a claim that is not proved in Lean after real attempts, with the obstacle that stopped them.

Never change a statement, weaken it or add a hypothesis to make a proof go through. Record a finding
instead, with its evidence (a counterexample, formalized as a refutation in `Paper.Checks` when
feasible). Propose a fix: the closest correct statement or argument, formalized and proved where
feasible, and say which later claims use it and whether they still follow from the fix. Then go on
with the rest of the paper. A finding does not stop the work.

Findings go in `/private/FINDINGS.md`, outside the repository. The authors will read them and may
revise the paper (section 9).


## 3. Cited results

A cited result is one the paper takes from another work without proving it: a result stated with a
reference and no proof, or a step that says "by [X, Lemma Y]".

- Copies of the cited works are in `/sources`, one folder per BibTeX key, listed in
  `/sources/INDEX.md`. For a work that is missing there, look for an open copy online. Do not search
  for this paper itself, for drafts of it, or for any formalization of it.
- Prove a cited result in Lean when that is reasonable, as it is for most textbook results. A cited
  result proved in Lean is a claim of the paper like any other, in `Paper.Statements`, and its source
  no longer matters for trust.
- Otherwise, state it in `Paper.Cited` as its source states it, not as the paper restates it. The
  docstring quotes the source's statement verbatim, with the work, the copy consulted (published
  version or preprint, with its arXiv version), the number of the statement and the page. Where the
  source's definitions differ from the paper's, formalize the source's and relate them to the
  paper's in Lean.
- The paper's restatement is itself a claim of the paper. Prove it in Lean from the cited result. If
  it does not follow, that is a finding.
- Never state a cited result more strongly than its source does. Where it makes sense, test it on
  small cases by computation: a counterexample on a small instance shows that the formalization is
  wrong.
- A cited result is never an `axiom`. It is a hypothesis of the proofs that use it (section 5).


## 4. Rules for the Lean code

- Use Lean 4 and Mathlib only, at the versions pinned in `lean/lake-manifest.json`. Add no other
  dependency.
- No `sorry`, no `axiom`, no `native_decide` or any other use of `Lean.ofReduceBool`, no `unsafe`, no
  `implemented_by` or `extern` in anything a proof relies on, and no option that skips a kernel check.
  No notation or instance that changes the meaning of Mathlib's symbols.
- Use Mathlib's definitions where they mean what the paper means. Where the paper's conventions
  differ (loops, parallel arcs, ℕ from 0 or 1, strict or non-strict inequalities), follow the paper
  and say so in the docstring.
- Watch for junk values: subtraction on ℕ stops at 0, and `x / 0 = 0`. A statement that depends on
  them says something other than the paper.
- Definitions, statements and cited results have no universe parameters: their types live in `Type`.
- Name each claim after the paper. A labelled claim takes its label (`lem_reroute_exists` for
  `lem:reroute-exists`). A step inside a proof takes the identifier of the result with a suffix
  (`lem_reroute_exists.step_2`). An unlabelled claim in the text takes the label of its section and
  a short name (`sec_prelim_digraphs.trim_ends`).


## 5. Structure of the Lean project

The Lean project is `/workspace/lean`, a Lake project whose library is `Paper`.

| Namespace | Contents | Frozen |
|---|---|---|
| `Paper.Defs` | the paper's definitions | yes |
| `Paper.Cited` | one `def … : Prop` for each cited result kept as an assumption | yes |
| `Paper.Statements` | one `def X : Prop` for each claim of the paper | yes |
| `Paper.Lib` | helper lemmas that are not claims of the paper | no |
| `Paper.Proofs` | one theorem `Paper.Proofs.X` for each claim | no |
| `Paper.Main` | one theorem `Paper.Main.X` for each claim, assembled from the proofs | no |
| `Paper.Checks` | non-vacuity witnesses, refutations, evaluations of the definitions | no |

The files follow the namespaces: `Paper.Statements` lives in `lean/Paper/Statements/`, and so on.
A helper in `Paper.Lib` never states a claim of the paper, since every claim goes through
`Paper.Statements` and the proof rule.

Every declaration of `Paper.Defs`, `Paper.Cited` and `Paper.Statements` has a docstring. It starts
with the paper's label or location, quotes the paper's wording (for `Paper.Cited`, the source's), and
states every reading and every place where the Lean departs from the wording.

**The proof rule.** The proof of a claim `X` has the form

```lean
theorem Paper.Proofs.X (h₁ : Paper.Statements.Y₁) … (hₖ : Paper.Cited.Z) : Paper.Statements.X
```

Its hypotheses are exactly the claims that the paper's proof of `X` uses: earlier results, cited
results, and the steps of this proof, which are claims of their own. Its body may use Mathlib,
`Paper.Defs`, `Paper.Lib` and its hypotheses, but no other proof. The hypotheses of the proofs are
then the paper's dependency graph, written out in Lean, and a reader can compare them with the
paper. Two consequences follow.

- A hypothesis that the proof never uses is a result the paper's proof cites without needing it.
  Find out why, and report it.
- If the argument needs a result that the paper's proof does not use, add it as a hypothesis. Unless
  the paper uses it tacitly and obviously (a reading), that is a finding.

Long proofs are split along the paper's own steps, since those steps are claims. A numbered result
is never proved again inside another result's proof.

`Paper.Main.X`, with the cited results it needs as hypotheses, composes the proofs. It shows that
every claim follows from the cited results alone, without circularity.

`lean/scripts/audit.sh` checks all of this mechanically. It builds the library, checks the axioms of
every declaration, the proof rule and the `Main` theorems, replays every declaration in Lean's
kernel, and prints the dependency graph and the unused hypotheses. Do not change the files in
`lean/scripts/`.


## 6. Steps

1. **Read and inventory.** Read the paper completely. Write an inventory of every definition and every
   claim in `/private/PROGRESS.md`: its identifier, its label or location, the paper's wording, and
   the claims its proof uses. Keep it current. It is your memory across interruptions.
2. **Cited results.** For each cited result, find its statement in the source, and decide whether to
   prove it or to state it as an assumption (section 3).
3. **Definitions and statements.** Write `Paper.Defs`, `Paper.Cited` and `Paper.Statements`, faithful
   to the paper, with the docstrings of section 5. Fix every reading now.
4. **Sanity checks.** For every statement, prove in `Paper.Checks` that its hypotheses can all be
   satisfied by an explicit instance, so that no statement holds vacuously. Evaluate the definitions
   on small inputs and on the paper's examples and figures.
5. **Statement review.** Have independent reviewers, who did not write the statements, compare each
   statement with the paper's wording without seeing any proof. Resolve every point they raise.
6. **Freeze.** Commit, and run `git tag frozen`. Afterwards, change a frozen file only to fix an error
   in a statement, and record each change with its reason. The report shows
   `git diff frozen -- lean/Paper/Defs lean/Paper/Cited lean/Paper/Statements`.
7. **Computational tests.** Before proving, test by computation every claim that can be checked on
   small cases (values, tables, examples, enumerations for small parameters, numerical bounds), and
   search for counterexamples to anything doubtful. Sweep the edge cases of every definition and
   statement: empty sets, 0 and 1, equality cases, the boundary of each hypothesis, and the
   degenerate inputs that the definitions still allow. Scripts go in `/workspace/tools/`. They are
   deterministic (fixed seeds), and each prints what it checks and the result. Save their output in
   `/workspace/report/tests/`.
8. **Proofs.** Prove every claim by the proof rule, following the paper's argument. Every claim gets
   a real proof attempt, the deepest ones included. Run proof rounds until every claim is proved or
   has failed real attempts, which is a finding.
9. **Hostile review.** Give each of the following attacks to a fresh, independent reviewer who did
   not write the formalization. Tell each to look for what is wrong, not to confirm.
   - Each statement against the paper's wording, without the proofs.
   - Each definition, followed down to Mathlib, against the paper's.
   - Each cited result against its source.
   - The hypotheses of each proof against the results the paper's proof uses.
   - The edge cases, junk values and degenerate inputs of every definition and statement.
   - The readings: is each one settled by the paper's text, and was each fixed before the proofs?
   - The cost of every step of each algorithm whose running time the paper bounds (section 7).

   Resolve every point: fix it, or record why it is not a defect. Review again whatever changed.
10. **Final checks.** `lean/scripts/audit.sh` passes on the final state. Save its complete output in
    `/workspace/report/logs/`.


## 7. Running time

Lean has no standard model of computation, so a claim that an algorithm runs within a time bound
cannot be stated in plain Lean. For such a claim, prove in Lean everything but the time bound: what
the algorithm outputs, why that output is correct, the counts of steps that the paper states, and the
arithmetic of the exponents. A cited algorithm enters as a hypothesis about what it outputs, without
its running time. The hostile review checks the cost of each step. The report says plainly that the
time bounds themselves are not formalized.


## 8. Outputs

The repository `/workspace` holds:

- `paper/`: the paper, unchanged
- `lean/`: the Lean project
- `tools/`: every script you write
- `report/report.tex` and `report/report.pdf`: the validation report, with `report/tests/` and
  `report/logs/`.

Do not write `README.md`. The authors write it.

The report is for a reader who wants to check the validation without reading the Lean proofs. Its
sections:

1. **Scope.** What was formalized, what was not and why, and the versions of Lean and Mathlib.
2. **Readings.** A table of every reading: its location, the paper's wording, the meaning formalized,
   and why the paper's text settles it.
3. **Statements.** For every claim, the paper's wording beside the Lean statement, verbatim from the
   Lean file, a plain-language reading of the Lean, and every place where a formalization choice
   could make the two differ. Definitions come first, then the main results. A human will check
   this part, so make it easy to check.
4. **Proof structure.** For every claim, the claims its proof assumes, compared with the results the
   paper's proof uses, with every difference explained.
5. **Cited results.** For each one kept as an assumption: the Lean statement, the source's statement
   quoted, the copy checked, and how the two were compared and tested. Then the cited results proved
   in Lean.
6. **Running time.** What is proved in Lean, and what was reviewed (section 7).
7. **Computational tests.** What was tested, how, and with what result, naming the script in `tools/`
   and its output in `report/tests/`.
8. **Review.** Each attack of the hostile review, what it found, and how it was resolved.
9. **Reproduction.** The commands that rebuild and check everything.

Write in the sober style of a referee report. Say what was checked and how, not how the work was
organized.

Outside the repository, `/private/PROGRESS.md` holds your notes, and `/private/FINDINGS.md` the
findings, if there are any.


## 9. Revisions

The authors may revise the paper after reading the findings. When asked to continue after a
revision, compare the new `paper/` with the version of the last commit, and update the inventory.
Update the statements of every claim that changed, and record each change in `/private/PROGRESS.md`.
Prove again whatever is affected. Run the statement review and the hostile review again on
everything that changed and on everything that depends on it. Then move the tag (`git tag -f
frozen`) and do the final checks again.


## 10. Finish

Stop only when every claim is proved or is the subject of a finding, the report compiles, and
`lean/scripts/audit.sh` passes, or fails only on claims that are the subject of findings and on the
claims that depend on them. Unproved claims after a passing build are not the end: run another proof
round on them first. Commit everything.

Then, as your very last action, write `/private/DONE` with one line: `validated` if every claim is
proved and there are no findings, and otherwise `findings: N`, where N is their number. End with the
same line.
