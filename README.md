# Aaron Julien’s formal math portfolio of AI-assisted proofs

This repository archives my Lean 4 contributions to [Google DeepMind’s Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) and [pequalnp-proofs](https://github.com/open-goat/pequalnp-proofs). Each entry links to the pull request, its exact submitted Lean source, and a patch that can be applied to the upstream revision used for that contribution.

## Contributions

Upstream PR statuses and reviews were checked on 14 December 2026. “Open — reviewer-approved” indicates an open PR with an approving GitHub review; it does not indicate a merge.

| Problem | Contribution | Upstream PR | Source | Technical report |
| --- | --- | --- | --- | --- |
| L-meta-5873 | Vertex-cover extension reduced to two budget cases | [#23313](https://github.com/open-goat/pequalnp-proofs/pull/23313) · Merged | [Patch](contributions/pequalnp-23313.patch) · [Lean source](https://github.com/open-goat/pequalnp-proofs/blob/69b33050bfb8ce3bed119f828a046d789a0e473a/lean/PEqualNP/Outside/R_meta_5873_42.lean) | [<img src="Technical%20Reports/previews/23313-l-meta-5873-vertex-cover-reduction.png" width="100" alt="First page of the L-meta-5873 technical report">](Technical%20Reports/23313-l-meta-5873-vertex-cover-reduction.pdf)<br>[Open PDF](Technical%20Reports/23313-l-meta-5873-vertex-cover-reduction.pdf) |
| Union-closed sets constant | Proof of the $1/2$ upper bound | [#8534](https://github.com/google-deepmind/formal-conjectures/pull/8534) · Open — reviewer-approved | [Patch](contributions/8534.patch) · [Lean source](https://github.com/nan0techn0/formal-conjectures/blob/71d50e98e7d4d5b45d0e71ed43ec8f53933f6488/FormalConjectures/OptimizationConstants/6a.lean) | [<img src="Technical%20Reports/previews/8534-union-closed-upper-bound.png" width="100" alt="First page of report 8534">](Technical%20Reports/8534-union-closed-upper-bound.pdf)<br>[Open PDF](Technical%20Reports/8534-union-closed-upper-bound.pdf) |
| Erdős problem 494 | Product counterexample | [#8533](https://github.com/google-deepmind/formal-conjectures/pull/8533) · Open — reviewer-approved | [Patch](contributions/8533.patch) · [Lean source](https://github.com/nan0techn0/formal-conjectures/blob/bb552705ebdb4f2bd2a7f3f9aae5c9d08e66f288/FormalConjectures/ErdosProblems/494.lean) | [<img src="Technical%20Reports/previews/8533-erdos-494-product-counterexample.png" width="100" alt="First page of report 8533">](Technical%20Reports/8533-erdos-494-product-counterexample.pdf)<br>[Open PDF](Technical%20Reports/8533-erdos-494-product-counterexample.pdf) |
| OEIS A217703 | Lean disproof of the sign conjecture, part (ii) | [#8531](https://github.com/google-deepmind/formal-conjectures/pull/8531) · Open — reviewer-approved | [Patch](contributions/8531.patch) · [Lean proof](proofs/A217703Proof.lean) | [<img src="Technical%20Reports/previews/8531-a217703-sign-counterexample.png" width="100" alt="First page of report 8531">](Technical%20Reports/8531-a217703-sign-counterexample.pdf)<br>[Open PDF](Technical%20Reports/8531-a217703-sign-counterexample.pdf) |
| Bala’s fourth conjecture | Half-block reduction | [#8450](https://github.com/google-deepmind/formal-conjectures/pull/8450) · Open — reviewer-approved | [Patch](contributions/8450.patch) · [Lean source](https://github.com/nan0techn0/formal-conjectures/blob/b11583c2e19c381ba98584d9dd03fef04f7988a4/FormalConjectures/OEIS/79727.lean) | [<img src="Technical%20Reports/previews/8450-bala-half-block-reduction.png" width="100" alt="First page of report 8450">](Technical%20Reports/8450-bala-half-block-reduction.pdf)<br>[Open PDF](Technical%20Reports/8450-bala-half-block-reduction.pdf) |
| Erdős problem 358 | Formalization of a known identity | [#8442](https://github.com/google-deepmind/formal-conjectures/pull/8442) · Open — reviewer-approved | [Patch](contributions/8442.patch) · [Lean source](https://github.com/nan0techn0/formal-conjectures/blob/b5d17ed5a43926ce019270866d8724a8e2433fdd/FormalConjectures/ErdosProblems/358.lean) | [<img src="Technical%20Reports/previews/8442-erdos-358-odd-divisors.png" width="100" alt="First page of report 8442">](Technical%20Reports/8442-erdos-358-odd-divisors.pdf)<br>[Open PDF](Technical%20Reports/8442-erdos-358-odd-divisors.pdf) |
| Erdős problem 554 | One-colour case | [#8439](https://github.com/google-deepmind/formal-conjectures/pull/8439) · Merged | [Patch](contributions/8439.patch) · [Lean source](https://github.com/nan0techn0/formal-conjectures/blob/a95dcf2af939ed382fbd39455b9cded14a4c8848/FormalConjectures/ErdosProblems/554.lean) | [<img src="Technical%20Reports/previews/8439-erdos-554-one-colour.png" width="100" alt="First page of report 8439">](Technical%20Reports/8439-erdos-554-one-colour.pdf)<br>[Open PDF](Technical%20Reports/8439-erdos-554-one-colour.pdf) |
| Petersen graph | Girth test | [#8444](https://github.com/google-deepmind/formal-conjectures/pull/8444) · Merged | [Patch](contributions/8444.patch) · [Lean source](https://github.com/nan0techn0/formal-conjectures/blob/33144c15793742d682fb79ef60e730f17f4ed28a/FormalConjectures/WrittenOnTheWallII/Test.lean) | [<img src="Technical%20Reports/previews/8444-petersen-girth.png" width="100" alt="First page of report 8444">](Technical%20Reports/8444-petersen-girth.pdf)<br>[Open PDF](Technical%20Reports/8444-petersen-girth.pdf) |
| Six-cycle graph | Girth test | [#8443](https://github.com/google-deepmind/formal-conjectures/pull/8443) · Merged | [Patch](contributions/8443.patch) · [Lean source](https://github.com/nan0techn0/formal-conjectures/blob/f3cecd7da1593617216104d3c9b33ae2c816d698/FormalConjectures/WrittenOnTheWallII/Test.lean) | [<img src="Technical%20Reports/previews/8443-six-cycle-girth.png" width="100" alt="First page of report 8443">](Technical%20Reports/8443-six-cycle-girth.pdf)<br>[Open PDF](Technical%20Reports/8443-six-cycle-girth.pdf) |
| Monochromatic quantum graphs | Real-to-complex reduction | [#8374](https://github.com/google-deepmind/formal-conjectures/pull/8374) · Closed (see desc) | [Patch](contributions/8374.patch) · [Lean source](https://github.com/nan0techn0/formal-conjectures/blob/a7bdad02e184a7e06d1d711651baf93165a5bb8e/FormalConjectures/Paper/MonochromaticQuantumGraph.lean) | [<img src="Technical%20Reports/previews/8374-quantum-graph-reduction.png" width="100" alt="First page of report 8374">](Technical%20Reports/8374-quantum-graph-reduction.pdf)<br>[Open PDF](Technical%20Reports/8374-quantum-graph-reduction.pdf) |

## What the proofs cover

### L-meta-5873

`PEqualNP.Outside.R_meta_5873_42` uses kernel-checked finite computation to extend a minimum vertex cover of the edge-deleted graph to a vertex cover of the original 11-vertex graph. The theorem leaves two cases as hypotheses for the extension budget $q = B - |U|$. The first has $q \le 3$, tightened to $q \le 2$ when $|U| = 4$. The second has $|U| \ge 8$ and $4 \le q \le 6$, tightened to $q = 4$ when $|U| \le 11$ and $q \le 5$ when $|U| \le 15$.

The merged PR reports a clean Lean build with no `sorry` or custom axioms. Build target `PEqualNP.Outside.R_meta_5873_42`. Upstream base `3a5e62f4a793ff98401006be4a0b202394d393f4`.

### Union-closed sets constant

`Constant6a.c6a_upper_bound` proves the known upper bound $1/2$. The family consisting of the empty set and the singleton $\{0\}$ is union-closed, and each element belongs to at most one of its two members.

Build target `FormalConjectures.OptimizationConstants.«6a»`. Upstream base `f606af160664c5a10952e9a957b100a1cd45bbeb`.

### Erdős problem 494

`Erdos494.erdos_494.variants.product` formalizes Steinerberger's counterexample. Two distinct four-element sets of nonzero complex numbers have the same multiset of three-element products. The PR credits Antigravity (Gemini 4 Carbon) for drafting the Lean proof and running its verification checks.

Build target `FormalConjectures.ErdosProblems.«494»`. Upstream base `f606af160664c5a10952e9a957b100a1cd45bbeb`.

### OEIS A217703

`OeisA217703.SignCertificate.conjecture_2_verified` disproves the proposed sign pattern by showing that the term at index 81935 is positive. The kernel checks 82 blocks of integer interval calculations.

Build target `FormalConjectures.OEIS.«217703»`. Upstream base `f606af160664c5a10952e9a957b100a1cd45bbeb`. From that Formal Conjectures checkout, build the target and run:

```sh
lake env lean -DwarningAsError=true ../formal-math-portfolio/proofs/A217703Proof.lean
```

The final theorem's axioms are `propext`, `Classical.choice`, and `Quot.sound`.

### Bala’s fourth conjecture

`OeisA79727.conjecture4_of_half_blocks` proves that the squarefree divisibility conjecture follows from divisibility of each eligible prime’s half-block sum by its square. Lucas’s theorem handles the omitted tails. The uniform half-block congruence remains unproved in Lean.

Build target `FormalConjectures.OEIS.«79727»`. Upstream base `f606af160664c5a10952e9a957b100a1cd45bbeb`.

### Erdős problem 358

`Erdos358.f_id` counts representations of a positive integer as a sum of consecutive positive integers by its odd divisors. The Lean statement also covers zero. The bijection uses the interval length and endpoint sum.

Build target `FormalConjectures.ErdosProblems.«358»`. Upstream base `f606af160664c5a10952e9a957b100a1cd45bbeb`.

### Erdős problem 554

The one-colour Ramsey number of the five-cycle is five. The proof uses the complete colour class and the required number of vertices.

Build target `FormalConjectures.ErdosProblems.«554»`. Upstream base `f606af160664c5a10952e9a957b100a1cd45bbeb`.

### Petersen graph

An explicit five-cycle gives the upper bound. Kernel-checked finite decisions exclude triangles and four-cycles.

Build target `FormalConjectures.WrittenOnTheWallII.Test`. Upstream base `f606af160664c5a10952e9a957b100a1cd45bbeb`.

### Six-cycle graph

A six-cycle gives the upper bound. Bipartiteness excludes odd cycles, and a kernel-checked finite decision excludes four-cycles.

Build target `FormalConjectures.WrittenOnTheWallII.Test`. Upstream base `f606af160664c5a10952e9a957b100a1cd45bbeb`.

### Monochromatic quantum graphs

The proposed proof rules out real solutions with six vertices and three colours by embedding their weights in the complex numbers and applying the complex result. Upstream closed this PR in favor of [#8283](https://github.com/google-deepmind/formal-conjectures/pull/8283). This entry archives the submitted version.

Build target `FormalConjectures.Paper.MonochromaticQuantumGraph`. Upstream base `ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8`.

The open PRs record scoped Lean builds and axiom checks. Each checked declaration uses only `propext`, `Classical.choice`, and `Quot.sound`. The closed quantum graph PR is included as a historical submission. The linked PRs disclose the AI assistance used for each contribution.

## Reproduce a contribution

From a clean checkout of Formal Conjectures, check out the entry’s pinned upstream base. Apply its patch and build the listed module. For example, for Bala’s reduction, with the two repositories cloned side by side:

```sh
git checkout --detach f606af160664c5a10952e9a957b100a1cd45bbeb
git apply ../formal-math-portfolio/contributions/8450.patch
lake exe cache get
lake --wfail build 'FormalConjectures.OEIS.«79727»'
```

In a Lean file importing that module, run `#print axioms OeisA79727.conjecture4_of_half_blocks` to inspect the dependencies of the reduction. Use a separate clean checkout or worktree for each patch.

For L-meta-5873, start in a clean `pequalnp-proofs` checkout with the repositories cloned side by side.

```sh
git checkout --detach 3a5e62f4a793ff98401006be4a0b202394d393f4
git apply ../formal-math-portfolio/contributions/pequalnp-23313.patch
cd lean
lake exe cache get
lake build PEqualNP.Outside.R_meta_5873_42
```

## License and attribution

The archived patches retain the upstream repositories’ [Apache 2.0 license](LICENSE) and upstream copyright notices. The linked problem sources and existing results are credited in the original Lean modules and pull requests.
