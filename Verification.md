# What was checked

## Formal scope

[Pairing.lean](Pairing.lean) runs as one source with mathlib. The [log](results/lean.txt) reports 30 declarations, with only propext, Classical.choice and Quot.sound in their combined dependencies. The reported run was ordinary Lean elaboration and kernel checking from source, not a separate external verifier. The code uses finite sets of one positions. The finite statements avoid real logarithms.

| Note | Lean entry points | Boundary |
|---|---|---|
| Proposition 1 | midpoint, recovery, fixed_iff, both | Readable gives membership for every singleton. A two-party answer rule supplies this by fixing each clean singleton message. The conversion from the question to that oracle is in the text. The converse gives the whole intersection predicate even with independent corruptions. |
| Corollary 2 | fibres, noiseless, permutations, reorder, stubs, counted | Feasibility is a distance code on every fibre. The full permutation family has exactly the factorial condition. The upper bound uses indexed occurrences and extensionality by pair membership. Repeated values are permitted. Indexing each finite roster of a given size is the paper's choice of representation. |
| Coding bound | volume, greedy, adaptive | Binary packing for any finite message type of cardinality at most 2^H with 4(H+2e+1) coordinates. Optimizing that constant is unnecessary. |
| Theorem 3 and Corollary 4 | grid, part_size, common, tiled, peel, noise, tiled_cost, sufficient | The finite lower bound starts from cap, equivalent to singleton readability by fixed_iff. It uses an arbitrary finite family of cell-disjoint tiles, 4k+2 ≤ s, and at least k+1 tiles for the noise term. grid takes embeddings of pairs of labels. |
| Theorem 5 | overlap, polynomial | Constructs the repeated evaluation columns over a prime field, with q bounded by Bertrand's postulate. Multiplicity t supplies at least st private marks. Apply sufficient with t rounded up from (2e+1)/s. |
| Theorem 6 | thin, orient, pattern_ok, matching | Exact disjoint-block construction on paired Boolean labels. The restriction from a larger alphabet uses relabelling. Both the matching condition and sizes are proved. The denominator is 2k+2. |
| Proposition 7 | sensitivity, cube_upper, row_tags | Sensitivity counts an OR of binary choices on the whole cube. In Lean the lit endpoints that lose a given bit inject into the remaining states by flipping any chosen coordinate capable of lighting the bit. The cube_upper construction attains the bound on this subfamily. A constant contribution can be included in both choices of the first block for a nonempty cube. Row concatenation takes any separated symbol code. Ranking active labels, padding inactive rows and the transfer between matchings and the cube are in the text. |

The conversion to asymptotic notation, the distributional discussion, solver enumeration, training code, cost arithmetic and empirical results are outside the Lean statements. There is no claim of full mechanization of the article. The matching lower bound for growing alphabets uses the same counting argument on the extracted family with z = e+1, not 2e+1. The fixed bank bound for arbitrary sets must not be applied to matchings on a square grid with s labels per axis.

## Independent checks

- Reconstruct a conflict graph directly from binary incidence matrices, without tiles. Two different masks in one fibre need distinct answers to a singleton. The exhaustive search in [finite.py](finite.py) enumerates tests and allows duplicate rows. Identical separation patterns are merged. The minimum returned multiset is checked against received words after explicit flips. It also checks factorial fibre sizes up to four, OR boundaries up to five orientations, and 4,096 two-block alphabets of three bits. The non-promised full-probe example on two labels is a regression test.
- Recompute the sample by two routes. [bench.py](bench.py) tests all record pairs directly. [failures.py](failures.py) constructs postings from source bytes, computes record-pair multiplicities, checks the ordered question digest, and counts how many correct identities survive truncation. The 69 misses at width 14 are exactly the discarded witnesses. Array indices in [failures.json](results/failures.json) locate one such case. The first rank is one.
- Hard-threshold results in [hard.py](hard.py) use all 12,000 sampled questions per class, before splitting. They cannot be pooled with the subsets used in Table 1. The hard trial uses logit > 0 per bucket, then requires seven or eight hits and a unique intersecting name for a positive. Any nonempty intersection on a negative counts as an error.
- The movie comparisons give every main readout two fit recipes and two temperatures. Recommendations based on the additional softmax and fourteen-slot tests are exploratory. The held-out unit is a pair. Neither identities nor individual records were hidden during training. The 2023 author study checks a frozen intervention in a different volume. It shares a source and can share names with 2024.
- For the hash-free controls see [controls.py](controls.py). A fixed query is evaluated across two separately trained worlds. The split targets and logits are identical across those worlds, and the joint targets change. This rules out frequency, random bucket collisions and threshold adjustment as necessary causes of this particular ambiguity. All three may affect the size of natural-data differences.

## Sources and scope of reuse

The article links to the research literature. This implementation is an independent task-specific experiment. It does not include upstream software, the original selection archive, bibliographic text, cast lists, or pretrained models. Compare the following reference implementations.

| Upstream | Point of comparison |
|---|---|
| [EmQL](https://github.com/google-research/language/blob/master/language/emql/module.py) | intersection_op combines embeddings and sketches. |
| [MACH](https://github.com/Tharun24/MACH/blob/master/src/evaluate.py) | Reconstructs class scores from bucket scores. |
| [CQD](https://github.com/uclnlp/cqd/blob/main/kbc/models.py) and [CKGC](https://github.com/changyi7231/CKGC/blob/main/model.py) | Composing link scores and product intersection are prior operations. |
| [QUEST](https://github.com/google-research/language/blob/master/language/quest/eval/run_eval.py) | Set overlap against relevance labels differs from the unique-or-empty test here. |

Data are fetched only by the optional retraining commands. See [Wikipedia Movie Data](https://github.com/servant-42/wikipedia-movie-data/tree/cef043a7263498604cd4b26feb84af059a950391), movies.json, Git blob 1267ee2760bd7c23ac804965e1b2e89608c9c475, and [ACL Anthology metadata](https://github.com/acl-org/acl-anthology/tree/61a1c093e33d5dd5b8aab1bf02ee8ef1f6189b42/data/xml), 2024.acl.xml and 2023.acl.xml. Exact SHA-256 values are in bench.py. Respect source terms including any rights in Wikipedia-derived content and third-party publications. A repository software licence does not resolve all rights in its metadata. The local result files contain aggregate measurements, numeric sample references and program outputs. Where rights do not belong to the project no licence is offered for those portions. Lean, mathlib, Python, NumPy, PyTorch, Typst, ReportLab, pypdf and their fonts are independent dependencies. No endorsement by data providers or upstream authors is implied.
