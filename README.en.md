# Covering the Edges of an Induced Grid Graph with Boundaries of Side-Two Squares

Research preprint by Mingxuan Wu and Yijun Pan. [Read the paper](main.pdf) or inspect the [LaTeX source](main.tex). The final paragraph of Section 6 extends the hardness result to repeated placements. The machine-checked result uses distinct placements.

## Reproducing the Lean checks

Use Lean 4.19.0, including its bundled Std library. From the unpacked directory, set LEAN_PATH to the current directory. In PowerShell run `$env:LEAN_PATH=(Get-Location).Path`. In a POSIX shell run `export LEAN_PATH="$PWD"`. Run these commands in order and check the exit status of each.

```
lean -o SquareCover.olean SquareCover.lean
lean -o Certificate.olean Certificate.lean
lean -o DrawingInput.olean DrawingInput.lean
lean -o ComparisonModel.olean ComparisonModel.lean
```

The first module is the original geometric proof. The second adds the executable certificate checker, correctness, output bounds and the legal-square guarantee. The third constructs the required routing data from labeled orthogonal traces. The fourth defines a verifier with a count of element comparisons, proves agreement with the checker and bounds that count for witnesses of length at most the number of edge records. Each module prints its declaration dependency audit when checked.

The drawing is a hypothesis of the Lean reduction. The manuscript cites Uehara for hardness of the source problem and Biedl and Kant for finding a suitable drawing. Binary parsing and machine-level implementation costs are analyzed in the manuscript. The formal comparison bound counts calls to equality on a point or an edge.

## Reproducing the manuscript

Run `pdflatex -interaction=nonstopmode -halt-on-error main.tex` twice from this directory, or again if LaTeX requests another pass. Install the standard LaTeX lineno package and keep both figure files beside main.tex.
