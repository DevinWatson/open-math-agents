# Rule 493 at every dyadic stage

This directory proves Lars Blomberg’s formula in [OEIS A272544](https://oeis.org/A272544) for every integer index of at least six. The theorem `OMA.solution` has exactly the type of `OMA.S_oeis_a272544.main` from the catalogue on this branch. The kernel audit on Lean 4.33.1 reported `propext`, `Classical.choice` and `Quot.sound`.

The 1,808-symbol certificate describes centered quadtree windows. Lean checks every transition in the finite tables and proves that the windows represent the automaton at all scales. Their padded populations start at 15227, 61099, 244627 and 978427 and satisfy a fourth-order recurrence. The final proof identifies and removes the extra row and column of the padded square and derives the catalogue formula.

To replay, build the dependencies in the pinned formal-conjectures checkout at revision `9097e2f90e66`, then run the command below. On Windows a short drive path to that checkout avoids long-path issues. The catalogue declares its open question with a placeholder. The final axiom audit checks the submitted proof independently of that placeholder.

```sh
python replay.py /path/to/formal-conjectures
```

The proof uses the original finite tables. A compact single-file version is being checked for prize submission.
