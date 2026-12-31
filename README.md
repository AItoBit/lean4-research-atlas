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
| Search | A nonempty list attains its maximum | Can a search return a maximizing witness with its score? |
| Geometry | Packing.optimum_four proves the exact integer-grid maximum | Is the optimal four-center configuration unique up to ordering? |
| Conservation | Flux differences telescope along a chain | Which terms survive on a rectangular grid? |
| Primes | A finite gap checker accepts and rejects examples | Can a composite witness certify every skipped integer? |
| Operators | Commutation descends through a surjective intertwiner | Can the conclusion be restricted to the image without surjectivity? |
| Approximation | The strict error test is symmetric | Does increasing positive precision preserve rejection? |
| Graphs | Cut graphs have no triangles and balancing increases the product | Can repeated balancing certify the maximum product for fixed order? |

### A first joint project — certified packing search

Take integer centers in a square of side four and radius one. The margin condition leaves nine candidate centers. The four corners of the inner square give a feasible configuration by [Packing.four](Atlas/Packing.lean). A fifth center would refute optimality.

**Verified upper bound.** Split each coordinate into {1,2} and {3}. This gives four boxes. Within a box each coordinate difference has magnitude at most one, so squared distance is at most two. Separation requires at least four. Thus each box holds at most one center. The argument applies to the integer grid only. See Packing.distinct_boxes, Packing.capacity and Packing.optimum_four.

**Verified search rule.** By induction on the list, check_iff identifies acceptance with positive radius, all margins and pairwise separation. The empty list still requires positive radius. Each condition passes to an order-preserving sublist by subset_valid. Consequently prune rules out every extension containing a rejected sublist. This does not establish that a search enumerates all candidates. For fixed centers and radius, larger_square preserves acceptance when the side grows.

**Connections.** Search can maximize the lengths of accepted lists once enumeration is proved complete. Geometry supplies the rejection rule. Graph theory supplies another formulation by connecting conflicting centers and seeking an independent set.

### Reproduce the baseline

The eight modules and Atlas.lean contain 230 nonblank lines and 27 theorem declarations including private lemmas.

```sh
lake build
grep -h . Atlas/*.lean Atlas.lean | wc -l
grep -hE '^(private )?theorem ' Atlas/*.lean | wc -l
```
