# The 25-Team Proof

**24 teams can cover 363 of the 364 trios. No lineup of 24 can cover the last one too.**

Take 14 people and form teams of six. You want every trio to share at least one team. How many teams do you need? **Exactly 25.** This is the covering number `C(14,6,3)`.

[See the 24-team near miss](NEAR-MISS-24.txt) · [See the 25 teams that work](WITNESS-25.txt) · [Read the Lean theorem](ExactCovering14.lean)

In the near miss, the only uncovered trio is people 1, 4, and 10. AI helped develop the argument that there is no way to rearrange 24 teams to cover all 364 trios. The proof is checked in Lean 4. See below for what the checker trusts and how to reproduce the result.

The upper bound of 25 was already known. Gordon, Kuperberg, and Patashnik reported it in 1995, citing a 1983 lotto table. The contribution here is the lower bound: an end-to-end Lean proof ruling out every covering with at most 24 teams. The [archived La Jolla Covering Repository](https://zenodo.org/records/19735294) listed the interval 24–25.

## The theorem and how to verify it

The entry point is `Covering.covering_number_14_6_3` in `ExactCovering14.lean`. Its first conjunct gives a legal covering with 25 blocks. Its second conjunct proves that every legal covering has at least 25 blocks. The statement allows repeated blocks; the lower-bound proof removes repetitions first. The finite universe is explicitly labeled by coordinates 0 through 13. A natural number less than 2^14 represents a subset by its bits. `Legal` requires each such subset to have six elements, and `Covers` uses all 364 masks of weight three.

Use Lean 4.19.0, pinned in `lean-toolchain`. With Elan installed, run:

```sh
./check.sh
```

`JOBS=2 ./check.sh` reduces the number of audit targets per batch. Each batch uses a single Lake invocation so shared build outputs don’t race. A clean build can take several minutes or longer, depending on the machine.

On macOS, if the pinned toolchain’s bundled linker produces a loader error about `__DATA_CONST` or `SG_READ_ONLY`, use a fresh build directory and run `./check-macos.sh` with Apple’s Command Line Tools installed. This keeps Lean pinned to 4.19.0 and uses Apple’s clang and linker only for native compilation.

Verified on Linux and on an Apple-silicon Mac with Lean 4.19.0. On the Mac, all 81 audit batches were rebuilt from source using Apple’s linker, and an independent import confirmed the axiom list below. The updated batch runner also passed against that build.

No external Lean libraries, third-party graph-isomorphism software, floating-point solver, or external certificate generator are needed to replay the Lean verification.

The final import-only audit should report:

```text
'Covering.covering_number_14_6_3' depends on axioms:
[propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
```

There is no `sorryAx` or project-defined axiom. The finite checks use `native_decide`, which relies on Lean’s native compiler and evaluator (`Lean.ofReduceBool` in this toolchain). This is not a kernel-only numerical replay. Lean checks the search, the certificate data, and the argument that every hypothetical counterexample reaches one of the checked cases. No external program that generated the certificate data is trusted for the theorem.

## Why 24 is impossible

The useful move is to look at **the teams containing one person**, rather than search all possible collections of 24 teams. Every person must appear on at least 10 teams. But 24 teams have only 144 places, so at least one person appears on exactly 10 teams, and at most four appear on more than 10.

For that person, each of their 13 possible teammates must appear with them at least three times: the other 12 people have to fit into the four remaining places per team. The ten teams give exactly 50 teammate appearances, so at least two of those pairs occur exactly three times. For either pair, its three teams must split the other 12 people into three disjoint groups of four. That forced structure reduces the first person's possible team arrangements to **30 types**, after renaming people.

From there, a second and third person with exactly 10 appearances fix more teams. The remaining search excludes all **5,702 distinct labeled end cases**. The hard part in Lean was not asking it to run that search. It was proving that all the reductions, relabelings, and pruning rules preserve every possible counterexample.

### Technical outline

1. Every point of a hypothetical 24-block covering lies in at least ten blocks. The point-link argument reduces this to excluding nine five-element blocks covering all pairs of a 13-point set. A small dual-incidence enumeration excludes those nine blocks.
2. Some point has degree ten, and two of its incident pairs have degree three. Their five distinct blocks reduce, after relabeling, to three starting shapes. Exhausting the remaining five blocks gives 30 point-link types.
3. At most four points have degree above ten. One of five selected neighbors of the first tight point must therefore also be tight. The proof enumerates all embeddings of its point link, accounting for the rows already fixed by the first point link.
4. Compatibility with a third tight point is tested by ordered row-incidence signatures, with the two earlier anchors distinguished. The degree budget rules out most states and forces a tight third point among a checked set of candidates in the other states.
5. The last exact search branches on uncovered triples and checks necessary degree budgets. It excludes completion at every reachable terminal case.

The included certificate tables are finite data, not extra mathematical assumptions. The checked enumeration allows us to skip labels and duplicate cases only when the corresponding relabeling is verified.

## Source and consequences

D. Gordon, G. Kuperberg, and O. Patashnik, [*New constructions for covering designs*, Table I, p. 276](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Kuperberg/Kuperberg5.pdf#page=8) (1995), records `C(14,6,3) ≤ 25`, not optimality. [Reference 17 on p. 283](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Kuperberg/Kuperberg5.pdf#page=15) credits *Tables for Lotto systems*, *Medicine and sports*, Sofia, 1983, via D. T. Todorov. Here [WITNESS-25.txt](WITNESS-25.txt) is the 25-block list transcribed from a [La Jolla Repository mirror](https://www.multipasko.pl/sprawdzanie-systemow-lotto/15-6-z-14-25-zakladow/); Lean verifies it directly. For the archived covering-design data, see the [La Jolla Covering Repository](https://zenodo.org/records/19735294) and its [CC BY 4.0 license](https://creativecommons.org/licenses/by/4.0/). The witness is reformatted as one team per line. We have not checked whether that list is identical to the one in the 1983 source.

The standard point-link incidence inequality gives `C(15,7,4) ≥ ceil(15 × 25 / 7) = 54` and then `C(16,8,5) ≥ ceil(16 × 54 / 8) = 108`. Combined with a [known 114-block construction](https://cairn-commons.com/claims/C-13), this gives **108 ≤ C(16,8,5) ≤ 114** for the [related exact-value problem](https://theoremdb.org/statements/P2562/). These are corollaries by counting, not additional exact values or part of the Lean theorem. This repository does not claim peer review or assert priority over all unpublished work.
