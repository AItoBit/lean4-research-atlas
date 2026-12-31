# Lean 4 Research Atlas

[English guide](Atlas.pdf) · Pilot with eight elementary modules. The 8,000,000-line goal remains open.

Run `lake build` with Lean 4.19.0. Rebuild the PDF with `python guide.py` using ReportLab and DejaVu Sans Mono on Linux.

- [Formal verification](Atlas/Formalization.lean) · `research/formalization`
- [Search and discovery](Atlas/Discovery.lean) · `research/discovery`
- [Discrete geometry](Atlas/Packing.lean) · `research/packing`
- [Discrete conservation laws](Atlas/Fluids.lean) · `research/fluids`
- [Prime gaps](Atlas/Primes.lean) · `research/primes`
- [Intertwining operators](Atlas/Langlands.lean) · `research/langlands`
- [Rational approximation](Atlas/Approximation.lean) · `research/approximation`
- [Extremal graph theory](Atlas/Extremal.lean) · `research/extremal`


## Research map

The middle column records checked results. The last column lists work remaining in this repository. These tasks are not claims of mathematical novelty.

| Area | Verified starting point | Next question |
|---|---|---|
| Logic | Formula.correct reduces conjunction to a list test | Can repeated atoms be removed without changing evaluation? |
| Search | A returned witness maximizes the score among feasible candidates | Can a streaming search preserve the same tie rule? |
| Geometry | The four corners are uniquely optimal up to order | Can the integrality restriction be removed? |
| Conservation | Flux differences telescope along a chain | Which terms survive on a rectangular grid? |
| Primes | Divisor certificates characterize consecutive primes | Can trial division stop at the square root? |
| Operators | Commutation descends through a surjective intertwiner | Can the conclusion be restricted to the image without surjectivity? |
| Approximation | The strict error test is symmetric | Does increasing positive precision preserve rejection? |
| Graphs | Balanced parts uniquely maximize the product up to order | Can we bound all triangle-free graphs? |

### A first joint project — certified packing search

For a square of side four and unit radius, the integer coordinates lie in {1,2,3}. Choose an inner corner. On each axis isolate its coordinate and group the other two. Each resulting box has squared diameter at most two, so no box holds two centers. With four centers, every box must be occupied. The singleton box forces the chosen corner. Applying this to each corner proves uniqueness up to permutation.

[The joint theorem](Atlas.lean) proves that the selector returns four centers exactly when its input contains a permutation of the corners. The result requires no assumption that the generator exhausts the grid.

### Reproduce the baseline

The eight modules and Atlas.lean contain 498 nonblank lines and 51 theorem declarations including private lemmas.

```sh
lake build
grep -h . Atlas/*.lean Atlas.lean | wc -l
grep -hE '^(private )?theorem ' Atlas/*.lean Atlas.lean | wc -l
```
