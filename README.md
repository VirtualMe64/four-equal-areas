# four-equal-areas

How small can the sum of the four perimeters be when a unit square is partitioned into four regions of equal area? Shared edges count twice. The proposed answer is

$$4+2\sqrt{2}+4\sqrt{\frac{\pi}{12}-\frac{\sqrt{3}-1}{4}} = 7.951185769563\ldots$$

![The square grid compared with the four-arc partition](docs/Square-Partitions.png)

[Read the five-page proof draft](docs/Four-Equal-Areas.pdf) · [Lean problem statement](FourEqualAreas/Problem.lean) · [LaTeX source](docs/four.tex)

**Status**  The PDF presents a proposed proof awaiting independent review. The Lean formalization is partial. The proposition `FourEqualAreas.Conjecture` states that the displayed value is the least attainable perimeter sum. Its proof remains open in this project.

## Check the Lean development

Install [elan](https://github.com/leanprover/elan), then run the following from the project root. Lean and mathlib are pinned to v4.24.0.

```sh
lake exe cache get
lake build
```

- [Problem.lean](FourEqualAreas/Problem.lean) defines admissible partitions, De Giorgi perimeter on the whole plane and the minimization problem. It proves invariance of perimeter under changes on a null set and splits the conjecture into a lower bound and attainment.
- [Constants.lean](FourEqualAreas/Constants.lean) verifies the arc integral, length formulas, positivity of the central gap and the numerical interval for the target.

## Rebuild the paper

Run the following with a standard TeX Live installation. The vector diagrams are included in the repository.

```sh
cd docs
pdflatex -halt-on-error -jobname=Four-Equal-Areas four.tex
pdflatex -halt-on-error -jobname=Four-Equal-Areas four.tex
```

The construction appears in [Cox and Flikkema (2010)](https://doi.org/10.37236/317), Figure 1 and Table 1. Their square has side length two and their convention counts each internal interface once.
