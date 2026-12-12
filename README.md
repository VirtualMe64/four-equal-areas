# four-equal-areas

How small can the sum of the four perimeters be when a unit square is partitioned into four regions of equal area? Shared edges count twice. The proposed answer is

$$4+2\sqrt{2}+4\sqrt{\frac{\pi}{12}-\frac{\sqrt{3}-1}{4}} = 7.951185769563\ldots$$

![The square grid compared with the four-arc partition](docs/Square-Partitions.png)

[Read the five-page proof draft](docs/Four-Equal-Areas.pdf) · [Lean problem statement](FourEqualAreas/Problem.lean) · [LaTeX source](docs/four.tex)

**Status**  The PDF presents a proposed proof awaiting independent review. The Lean formalization is partial. The proposition `FourEqualAreas.Conjecture` states that the displayed value is the least attainable perimeter sum. Its proof remains open in this project.

Lean proves [`candidate_admissible`](FourEqualAreas/Area.lean) unconditionally. The explicit four cells are measurable, contained in the square, disjoint, cover it, and each have Lebesgue area exactly $1/4$. The remaining goals include connecting the arc lengths to De Giorgi perimeter and establishing the universal lower bound.

## Check the Lean development

Install [elan](https://github.com/leanprover/elan), then run the following from the project root. Lean and mathlib are pinned to v4.24.0.

```sh
lake exe cache get
lake build
```

- [Problem.lean](FourEqualAreas/Problem.lean) defines admissible partitions, De Giorgi perimeter on the whole plane and the minimization problem. It proves invariance of perimeter under changes on a null set and splits the conjecture into a lower bound and attainment.
- [Constants.lean](FourEqualAreas/Constants.lean) verifies the arc integral, length formulas, positivity of the central gap and the numerical interval for the target.
- [Candidate.lean](FourEqualAreas/Candidate.lean) defines the four cells by two pairs of disk inequalities and a diagonal cut, and verifies exact coverage and disjointness.
- [Arc.lean](FourEqualAreas/Arc.lean) identifies the vertical sections of half a cap and integrates their lengths using a sine substitution.
- [Area.lean](FourEqualAreas/Area.lean) proves the four area equalities by Fubini, symmetry and additivity.

## Rebuild the paper

Run the following with a standard TeX Live installation. The vector diagrams are included in the repository.

```sh
cd docs
pdflatex -halt-on-error -jobname=Four-Equal-Areas four.tex
pdflatex -halt-on-error -jobname=Four-Equal-Areas four.tex
```

The construction appears in [Cox and Flikkema (2010)](https://doi.org/10.37236/317), Figure 1 and Table 1. Their square has side length two and their convention counts each internal interface once.
