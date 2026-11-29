# Erdős Problem 1148

Every sufficiently large integer $n$ can be written as $n=x^2+y^2-z^2$ for integers $x,y,z$ with $x^2,y^2,z^2\le n$. The proof gives no explicit threshold.

Read the Chinese paper [as a PDF](output/pdf/paper.pdf), [in Markdown](paper.md), or [in LaTeX](paper.tex). The [formal statement](Erdos1148.lean) defines the three bounds using their maximum. The final theorem is [`Erdos1148.erdos1148`](Erdos1148Proof.lean).

## Check the Lean proof

Install elan, Git and Python 3. From the repository root, run the following commands in a POSIX shell. The project pins Lean 4.33.0 in `lean-toolchain` and mathlib and its dependencies in `lake-manifest.json`.

```sh
lake exe cache get $(awk '/^import Mathlib\./ {print $2}' Erdos1148*.lean | sort -u)
LEAN_BIN="$(elan which lean)" lake env python3 check_lean.py
```

The first command fetches the compiled libraries used by this proof. Once the dependencies are installed, the second command works offline. It compiles all seven project modules with warnings treated as errors, checks the final theorem’s axiom dependencies, and runs `leanchecker` on each module. The [verification transcript](lean-check.txt) includes the source hashes and the axiom list.

## Build the paper

With XeLaTeX, the ctex package and Fandol fonts installed, run `xelatex -halt-on-error paper.tex` twice from the repository root to generate `paper.pdf`. The scripts [window_scan.py](window_scan.py) and [cf_scan.py](cf_scan.py) reproduce the finite enumerations described in the paper.
