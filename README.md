# Pairing information in shared-witness queries

Two cast lists may share a first name and a surname without sharing a person. How many extra bits must a system keep to distinguish that case from a real match?

[Research note](paper.pdf) · [LaTeX source](paper.tex) · [Build the PDF](BUILD.md) · [Lean proofs](Pairing.lean) · [Verification map and prior work](Verification.md) · [Measured runs](results/)

Classical group tests suffice when the decoder knows nothing about the two attribute counts. Here we give it **both complete histograms for free**. We derive a converse by switching one rectangle against a shared background, plus a separate extraction for matchings, where filling an entire rectangle is illegal.

- On polynomial grids with at least s labels per side, arbitrary simple lists of size at most s, and e adversarial errors per list, a common binary OR bank needs order s² + se bits. An unrestricted encoder needs order s log s + e. Both statements require legal singleton probes and correctness on every promised pair.
- For matchings a bank chosen from the histograms needs order s log s + se. The OR restriction on the observation, the query family, and the quantifiers matter.
- In a development experiment with 2,378 film IDs, a direct 14-identifier head got 4,236 of 4,305 positive pairs and had no false positives on 4,326 disjoint pairs. No vocabulary scan was required. A complete fact table was smaller and perfect. Text transfer and false positives varied substantially with prompt and corpus. Numerical scores here are empirical and carry no bit guarantee.

## Preprint update

Version 1.0.1 uses the official JMLR preprint layout. It preserves the statements, proofs, measurements, caveats and Lean coverage of [v1.0.0](https://github.com/Myles-Li/shared-witness-or-codes/releases/tag/v1.0.0). The paper now includes a linked bibliography. The layout carries no implication of submission or acceptance.

## Reproduce

Use a fresh extraction. Run the following from the package root with standard CPython 3.13.7. Keep assertions enabled. The first command needs no downloads or third-party packages.

```sh
python -B check.py
```

This verifies SHA-256, reruns the finite enumerator and summarizes the frozen logs. The theorem-name checks validate the supplied log only. With a Lean 4.36.0 mathlib checkout at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its matching build artifacts, use the command below from the mathlib workspace, replacing the file path.

```sh
lake env lean -j1 /absolute/path/to/Pairing.lean
```

Equivalently use `lean -j1 Pairing.lean` with the matching LEAN_PATH. No source edits or private imports are required. See [the 30 axiom reports](results/lean.txt).

For a CPU retraining run, use NumPy 2.3.2 and PyTorch 2.8.0+cpu (the CPU wheel from PyTorch). The argument is a **new** directory. This fetches public metadata over HTTPS, checks versioned inputs, trains every reported head and compares JSON records after dropping timing fields. It does not fetch model weights. A different numerical library or machine can change floating-point scores. Inspect any mismatch before relying on it. Reference host was Windows x64 with one numerical thread. Allow several minutes and a few GB of RAM.

```sh
python -B check.py new-run
```

To run just one part, first create a writable data directory, then use these commands from this directory. The ACL run consumes the film calibration choices. The later controls use fixed settings. The hard pilot uses all sampled pairs before the pool split.

```sh
python -B bench.py movies data > movies.jsonl
python -B bench.py acl data movies.jsonl > acl.jsonl
python -B controls.py data > controls.jsonl
python -B strong.py data > strong.jsonl
python -B hard.py data > hard.jsonl
python -B failures.py data
```

To rebuild the [11-page PDF](paper.pdf), follow the [LaTeX build instructions](BUILD.md). They specify the official style revision, its SHA-256, the timestamp and a command for obtaining the style. The original [Typst source](paper.typ) remains available at its previous path for readers of v1.0.0. It belongs with the [v1.0.0 build script](https://github.com/Myles-Li/shared-witness-or-codes/blob/v1.0.0/build.py). The current build uses [paper.tex](paper.tex).

## Read the measurements

The target is the intersection of two recorded sets of strings. A missing fact in an open world must remain unknown. All record facts are in training. Only their combinations are held out. Negatives are deliberately hard and both rosters share at least one first word. In results, `ok` is exact name accuracy as a count on unique-positive queries, `wrong` counts accepted incorrect names on those queries, and `fp` counts any name returned on disjoint queries. The denominators are `npos` and `nneg`. `top` ignores rejection. Failures give zero-based record IDs, truth and prediction before rejection, with -1 for empty. The order is rejection, wrong name, false positive. Null indicates no such example. `empty` as a threshold encodes negative infinity. Curve rows use test negatives and are diagnostic only.

The labels `acl` and `acl23` refer to 2024 and 2023. `alpha` uses lexical order. `two` predicts the two most frequent identities in each list. `unit` gives uncached single-query time including title feature extraction where applicable. Reported sizes cover packed arrays and dictionaries, excluding runtime object overhead. See the note for training costs, calibration, memory and failure analysis.

## Reuse and provenance

Cite *Pairing information in shared-witness queries*, [version 1.0.1](https://github.com/Myles-Li/shared-witness-or-codes/releases/tag/v1.0.1). Retain existing notices and identify changes. The study and initial screening arose from the AI4Math project. Codex assisted with research, software, proofs and writing. No external review is implied.

- [MIT](LICENSE) covers the research scripts, [Pairing.lean](Pairing.lean) and the code examples in this README. The AI4Math build helpers [build.py](build.py) and [check_pdf.py](check_pdf.py) and the blank LaTeX starter are covered by the separate [MIT notice](STYLE-LICENSE). Keep the applicable notices when redistributing the code.
- [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) covers the original prose, article source, paper, tables and original compilation of numerical results to the extent copyright applies. SHA256SUMS is a file-integrity record. Embedded fonts and dependency output keep their own terms.
- The official JMLR style, third-party datasets, pretrained weights and mathlib sources are excluded. Input data and dependencies retain their own terms. See [source and rights notes](Verification.md).
