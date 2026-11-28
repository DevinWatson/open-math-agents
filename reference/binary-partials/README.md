# Checked partial results for four open problems

These files prove the statements below. The four full catalogue questions remain open in this work.

| Problem | File | Scope |
| --- | --- | --- |
| OEIS A178307 | FirstEvil.lean | For each m ≥ 2 an odd base that is not a power of two has its first even-popcount power at exactly m. Uses the finite pattern construction from [A230497](https://github.com/lefttosolve2/open-math-agents/pull/41900). |
| OEIS A178307 | Reduction.lean | The full conjecture is equivalent to the existence of an even-popcount power in each positive-multiple subsequence of each odd base greater than one. |
| OEIS A344146 | Lifting.lean | Irreducible binary pentanomials exist in degrees 4·5^k, 5·31^k and 7·127^k for every natural k. |
| OEIS A344146 | TwoPower.lean | For degree 2^k with k ≥ 4, a binary pentanomial fixed by the substitution X ↦ X + 1 is reducible. The same holds if its reciprocal is fixed by this substitution. |
| arXiv 2304.14167 | SICore.lean, SICert14.lean | An integer Fourier certificate proves the conjectured one-quarter bound for every n ≤ 14. The checker also proves that an accepted certificate at any specified n gives the corresponding bound. |
| Green 53 | G53Partial.lean | The two-color case and two known results about three parts or three translates. The three-part conclusion concerns the union of three sumsets. |
| Green 53 | G53Automaton.lean | For any fixed deterministic finite automaton reading fixed-width binary blocks, its colorings in all block lengths satisfy Green’s conclusion. One color class has a sumset containing a linear subspace of bounded codimension. The bound may depend on the automaton and block width. |

Run the Lean proofs with Python 3 and a built [formal-conjectures checkout at the pinned revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). The n = 14 certificate used about 8 GiB of private memory in the original replay.

    python replay.py /path/to/formal-conjectures

The finite A344146 witness table covers all 1,997 degrees from 4 to 2,000. From this directory, run the separate exact polynomial check.

    python replay_pentanomials.py
