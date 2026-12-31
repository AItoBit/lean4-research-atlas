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
| Logic | Entailment of conjunctions reduces to one valuation | Which results extend to disjunction? |
| Search | A returned witness maximizes the score among feasible candidates | Can a streaming search preserve the same tie rule? |
| Geometry | Least period and all valid additions for a second class | What if both classes may grow? |
| Conservation | Rectangular divergence and accumulated flux determine mass change | How do source terms change the budget? |
| Primes | Certified rollback and exact suffix replay | Can we preserve both halves of a split log? |
| Operators | Word identities descend on the image and reflect along injections | Can we handle linear combinations of words? |
| Approximation | Precision bq detects exact equality for positive denominators b and q | What is the cutoff for unequal fractions? |
| Graphs | Exact first and second centered moments of the edit cost | Determine how triangles affect the third moment. |

### A first joint project — certified packing search

For a square of side four and unit radius, the integer coordinates lie in {1,2,3}. Choose an inner corner. On each axis isolate its coordinate and group the other two. Each resulting box has squared diameter at most two, so no box holds two centers. With four centers, every box must be occupied. The singleton box forces the chosen corner. Applying this to each corner proves uniqueness up to permutation.

[The joint theorem](Atlas.lean) proves that the selector returns four centers exactly when its input contains a permutation of the corners. The result requires no assumption that the generator exhausts the grid.

### Sharp bound and stability

[Extremal.lean](Atlas/Extremal.lean) counts each unordered edge once on a list of distinct vertices. Use a symmetric Boolean adjacency function and a triangle-free vertex list. The theorem mantel bounds the count by floor(n²/4), and sharp_mantel realizes equality on the first n natural numbers. The proof of stability_partition puts the neighbors of a maximum-degree vertex on one side. Each edge inside the other side is charged twice, so there are at most k such edges if the graph is within k of the bound.

For the same partition, write I for the internal edge count, M for the missing crossing edges and P for the product of the part sizes. If the graph has m edges, then m + M = P + I. Since P is at most the Mantel bound, M is at most k + I. Deleting I edges and adding M therefore costs at most 3k. The target is a complete bipartite graph, with no balance requirement for positive k.

At zero deficit, mantel_equality characterizes the maximizers exactly as balanced complete bipartite graphs. To see why the coefficient three cannot be lowered, pentagon_optimum proves that the five-cycle has distance three from the nearest complete bipartite graph. Its deficit is one. The kernel checks all 32 Boolean assignments on five vertices.

### Trial division and Euclid's argument

[Primes.lean](Atlas/Primes.lean) proves that fastPrime agrees with the original exhaustive test for every natural number. The stopping condition is strict. At 9409 the search must still test 97. The theorem factorization covers every positive input, including 1 with its empty product. It proves primality, sorted order and reconstruction. The theorem arbitrarily_large uses a prime divisor of one plus the product of the positive integers up to the requested bound.

### Uniqueness and prime exponents

Euclid's lemma follows from gcd(p,a) being either p or 1. In the second case, if p divides ab then it divides gcd(pb,ab) = b. Thus a prime dividing a product of primes occurs in the list. Removing one occurrence and cancelling gives product_unique up to permutation, then factors_unique for sorted lists.

For positive n, power_dvd_iff identifies the multiplicity of p as the largest k with p^k dividing n. In the equation a² = p b² with b positive, the left multiplicity is even and the right one odd. The theorem no_rational_square_root rules this out directly over natural numbers.

### Divisibility and rational roots

For positive inputs the exponent of each prime in the gcd is the smaller of the two exponents. The lcm takes the larger. The theorem zero_boundary shows why this representation fails at zero. The empty factor list assigned to zero gives it the same counts as one.

For every positive k, pow_dvd_reflect proves that a^k divides b^k exactly when a divides b, including zero cases. If a^k = n b^k with b positive, integral_root gives a natural t with a = bt and n = t^k. For positive fractions, reduce_fraction constructs a coprime representative and reduced_unique proves uniqueness.

### Perfect powers by two methods

For positive k, perfect_power_iff says that n is a kth power exactly when k divides each prime exponent. The sufficiency proof strips a kth power of a prime and recurses on a smaller quotient. The independent algorithm exactRoot bisects an interval until it brackets the floor root, then checks equality. The theorem root_algorithms_agree proves the two answers coincide.

For n greater than one, maximalOrder_spec identifies the greatest admissible k as the gcd of the prime exponents. The resulting base cannot itself be a higher power by primitive_base. For 4096 the maximal order is 12, whereas the cube root is 16. Zero and one allow every positive order, so the computed gcd of the empty list is zero and does not represent a maximum. The root specifications exclude exponent zero.

### Maximal powers without factoring the input

For n above one, decompose tests exponents downwards from floor(log2 n). A base at least two rules out any larger exponent. The theorem decomposition_spec proves that the pair returned gives the maximal order and its unique base. For 46656 the answer is (6, 6). For zero and one it returns none. The theorem maximalOrder_pow proves that raising n to the kth power multiplies its maximal order by k for positive k.

To decide whether a number above one has order one, primitiveCheck tests just prime exponents within the same bound. Every larger order has a prime divisor, which itself gives a valid root order.

### Bisection cost

Trace counts comparisons of the midpoint power against the input. The original interval from 0 to n+1 takes between floor(log2(n+1)) and floor(log2(n))+1 comparisons for positive n. For positive root order k, shortRoot uses width 2^b with b = floor(log2(n)/k)+1. This is the least dyadic upper endpoint that works for positive n. The theorem short_cost certifies exactly b comparisons. This model excludes exponentiation cost, interval checks and the final equality test.

The descending exponent search now calls shortExact. Its output agrees with exactRoot for every positive order. On the 100th root of 3^100 the new interval requires two comparisons versus at least 158 on the original interval. This example concerns a single root test.

### Total search cost

For n above one let L = floor(log2 n) and let m be its maximal power order. The scan tests L+1-m exponents, from L down to m inclusive. Its exact number of comparisons is the sum of floor(L/j)+2 over those indices j. One comparison per index is the final equality check. The rest are midpoint power comparisons. ScanTrace records both, and trace_agrees connects each valid trace to the executable output and cost.

Theorem total_comparisons bounds this sum by L times (floor(log2 L)+5) using doubling blocks. This excludes the cost of arithmetic, branching and evaluating the cost counters. For 4096 the search succeeds on the first attempt with three comparisons. For 4097 it needs 12 attempts and 59 comparisons. The full search on 3^100 costs 177 comparisons, including 59 final equality tests.

### Repeated prime roots

The executable primeDecompose agrees with decompose for every natural input. For n above one, all_paths characterizes all completed prime-root extractions. The terminal base is unique and the sequence of indices can be any permutation of the prime factors of the maximal order. For example, 6^60 admits the orders [2, 2, 3, 5] and [5, 3, 2, 2]. Both end at 6.

The number of successful extractions is at most floor(log2(floor(log2 n))). This counts successful steps only. The algorithm also tries candidate indices that do not yield exact roots. The input 4097, for example, has an empty successful chain.

### Reusing rejected indices

If n = r^k and r = x^p then n = (x^k)^p. Thus a failed test for a positive order p remains a failure after extracting any exact root. The forward scan starts at two. It increments the candidate on a miss and keeps it unchanged on a hit, since the same prime may divide the order repeatedly. The theorem forward_canonical identifies the successful indices with the sorted prime factors of the maximal order. For 7^125 the result is (7, [5, 5, 5]).

For n above one and L = floor(log2 n), forward_limit bounds the number of candidate probes by L - 1 + floor(log2 L). A probe includes a primality check and, for prime candidates, an exact root test. The bound counts probes rather than individual arithmetic operations.

### Sharp forward bound

The stronger theorem forward_linear gives at most L - 1 probes starting at two. Each failed probe raises the candidate by one. Each hit reduces the floor logarithm by at least one. Both decrease the same remaining budget. A probe counts a candidate examination, including composite candidates. It is not a unit of elapsed time.

For an input above one, let r be the final base, s the number of successful extractions and P the largest extracted prime (zero for an empty list). The exact count is s + max(floor(log2 r) + 1, P) - 2. For 4096 this gives four probes, while 4098 needs eleven. The theorem sharp_forward_bound supplies an input attaining L - 1 for every positive L. Use 2 for L = 1 and 2^L + 2 otherwise.

### Which probes test roots?

For inputs above one, let T be terminalIndex and s be the length of the extraction chain. The theorem weight_identity counts each failed index from 2 through T-1 once and adds a contribution per successful extraction. Choosing weight one on primes and zero elsewhere gives root_test_count: exactly s plus the number of primes strictly below T. The remaining probes only check primality. For 4098, five of eleven candidates require root tests. For 4096 all four do. These counts describe the search logic, not the cost of arithmetic inside a root test.

### Sharing prime indices across a batch

The constructor primeSchedule filters the candidate range once. The scheduled scan then visits only prime indices, retrying an index after success. Theorem scheduled_agrees requires enough candidates and a separate recursion budget. A short list can be incorrect even with plenty of recursion budget. The theorem insufficient_plan shows that batch 1 [4] misses the square decomposition.

The function autoBatch obtains the input maximum using Discovery.best and shares its schedule across the batch. The theorem autoBatch_correct proves agreement with mapping decompose over any finite list, including empty inputs, duplicates, zero and one. The append law allows a batch to be split without changing its ordered results. No runtime speedup is assumed.

### A verified sieve

The invariant Candidates requires a strictly increasing list within bounds that contains every proper factor above one of each entry. Its head must be prime. Removing the head and all multiples preserves the invariant. The stopping condition is strict: at upper bound 49 the candidate 7 still needs to remove 49. The theorem sieve_correct proves agreement with filtering the candidates for primality.

The function sievedPlan len covers the interval from 2 through len + 1. Its output is strictly ordered. The alternative sieveBatch shares the result across a batch. It agrees with autoBatch and with evaluating each input separately. This list implementation uses repeated filtering and makes no runtime guarantee.

### Independent sieve blocks

Each segment covers the half-open interval [start, start + len). A shared base list contains exactly the primes whose squares are at most the global upper bound. Each block removes multiples of p from p squared onward. For example, the block [47, 54) retains 47 and 53 and removes 49.

Theorem partition_invariant proves that any two lists of block lengths with equal sum give identical ordered output, even with empty blocks. Theorem partitionPlan_nodup rules out duplicates. For positive width the chunk generator respects that bound. Width zero requests a single block. The sequential implementation segmentedBatch agrees with individual decomposition on arbitrary lists.

### Selecting primes by rank

Index zero denotes 2. A bounded query skips a block by subtracting its prime count from the remaining index. Theorem selectPrime_some characterizes a successful answer by primality, range and the exact number of smaller primes. Theorem selectPrime_none characterizes an insufficient range.

The executable nthPrime expands a failed search of length m to length 2m+1. A witness from the infinitude of primes bounds the termination measure only. The algorithm recomputes the prefix on each retry. Results are independent of starting length and block width. Index 999 gives 7919. Theorem nthPrime_consecutive connects adjacent outputs to the original gap checker.

### Resuming without rebuilding the candidate prefix

The function resumePrime starts at s at least two with a zero-based index i. Its answer has global index primeBelow s + i. On a miss, the search subtracts the number of primes in [s, 2s) and starts at 2s. Theorem resume_shift allows an arbitrary window length when the window misses. Theorem streaming_correct proves agreement with nthPrime for every index.

For answer p, streaming_cost gives exactly floor(log2 p) windows containing 2^(floor(log2 p)+1) - 2 candidate positions in total. For index 999 the answer is 7919, reached after 12 windows covering 8190 positions. The count excludes generating the base primes, which is repeated for each window. It does not measure runtime.

### Growing the base prime cache

The alternative cachedPrime keeps the primes through floor(sqrt(s)) at the start of a window. Before sieving [s, 2s), it extends that list through floor(sqrt(2s)). For s at least two this endpoint is at most s. The previous base therefore suffices to sieve just the new candidate positions. Theorem extendBase_correct proves exact list equality, including order. The cache stores a proof of this invariant alongside its data.

Theorem cachedPrime_correct identifies the result with nthPrime at every index. Appending a list can still copy its prefix, so this is a correctness result without a wall-clock speed claim.

### Auxiliary candidate counts

Starting at s above one, r cache expansions cover exactly the integers above floor(sqrt(s)) through floor(sqrt(s times 2^r)). Theorem phases_disjoint proves that any two consecutive phases have no shared positions. Theorem additions_filter identifies the appended primes, and cache_reconstructed recovers the complete final list.

At index 999 the 12 windows examine 89 auxiliary candidates and keep 24 primes. Rebuilding each base separately would examine 289 positions. Theorem cache_savings accounts for the difference of 200 reused positions. The comparison excludes the main windows, arithmetic operations and list copying.

### Persistent prime blocks

The alternative layeredPrime prepends each nonempty extension as one block. The existing list becomes the tail of the new list. Empty extensions leave the list unchanged. The search reads blocks without flattening them. A separate materialization function specifies their contents in the proof. Theorem layeredPrime_correct proves agreement with nthPrime on every input.

Theorem layer_permutation proves that changing block order preserves the survivor list. Theorem repeated_layer handles a duplicate block, and newestFirst_eq verifies an alternative traversal. These claims concern the functional representation and output. Physical allocation and elapsed time have not been measured.

### Independent filter results

Each block can filter the original candidate list independently. Theorem intersect_correct proves that retaining candidates found in every result gives the sequential sieve output, preserving order and multiplicity. Alternatively, each block computes an aligned Boolean mask. Pointwise AND is associative, commutative and idempotent. Theorem masked_intersection connects both implementations.

The checked reducer rejects any mask with a mismatched length. Theorem checked_cache_segment requires the returned masks to be a permutation of the expected outputs for the same candidates. Length checks alone cannot detect missing jobs or incorrect bits. The implementation establishes functional correctness without launching parallel workers.

### Checking returned jobs

Each MaskResult carries a batch ID, block index and bit list. Theorem tagged_accepts characterizes the lightweight checks. Indices must be a permutation of the expected range, batch IDs must match and every mask must have one bit per candidate. Correct outputs may arrive in any order. Distinct batches should use distinct IDs.

Theorem wrong_bit_example shows that a correctly tagged single bit can wrongly retain 4 when sieving with 2. The strict reducer recomputes all expected results and checks the full permutation, including bits. Theorem strict_segment guarantees that any accepted output for a valid cache segment is exactly the prime schedule. This costs a second computation of the masks.

### Divisor witnesses for rejected candidates

The alternative certifiedFilter consumes one optional divisor per candidate. A supplied divisor must belong to the block, divide the candidate and have square at most the candidate. A missing divisor asserts survival and requires checking the block. The verifier rejects rows with missing or extra entries. Theorem certified_segment identifies accepted results with the true prime schedule for a valid interval.

With m candidates, b block primes and s survivors, row_exact_cost gives s times b plus m minus s strike tests. Theorem row_budget compares this to a fresh first-hit search. For 2 through 1000 the 11 base primes leave 168 survivors, requiring 2679 strike tests versus 3440. This count excludes divisor membership checks, certificate production, allocation and arithmetic costs. It is not a timing result.

### Indexed rejection certificates

The indexedFilter interface uses keep or drop i for each candidate. The index is zero-based. In the table [2,3,5], drop 2 selects 5 and certifies the removal of 30. Index 3 is out of bounds. A keep claim still requires a full check. Theorems bad_index and indexed_wrong_length cover malformed inputs.

A drop claim uses a checked array lookup instead of a list membership scan. Theorem index_agreement proves that both verifiers return the same list whenever both accept against the same block. Preparing the table and locating witnesses still have costs. No timing improvement is claimed.

### Sharing and extending indexed tables

The sharedFilter interface returns a complete ordered list of results only when every row passes. One invalid row rejects the entire batch. Theorem shared_flatten relates concatenated outputs to a single sieve pass on all candidates. Empty rows are permitted.

Appending entries preserves existing drop indices. Theorem claims_extension characterizes when a previously accepted row stays valid. Every survivor must also pass the added divisors. A sufficient condition for an entire batch is that each new divisor has square above every candidate. For example, a keep claim for 9 passes against [2] but fails against [2,3]. Acceptance is relative to the table supplied.

### First failure diagnostics

The function diagnoseBatch reports the first error as a zero-based row, a zero-based position and a fault type. Missing means that a candidate has no claim. Extra means there is a claim beyond the candidate list. Invalid means the supplied claim fails its check. For an extra claim, the position equals the candidate count.

Theorem batch_first proves that the reported fault exists, earlier positions in that row have no fault and every earlier row passes. Theorem batch_failure gives equivalence with rejection by sharedFilter. The diagnostic stops at the first fault and makes no claim about later entries.

### Resuming after a correction

The executable saveProgress diagnoses the batch and saves the complete rows before the first error. On a clean batch it saves every row. It reconstructs their filtered outputs from the verified bits. The checkpoint type ties the result to the original table and prefix. The function continueWith accepts a replacement suffix starting at the first failed row.

Theorem saved_repair proves equivalence to a complete check of the corrected batch when the earlier rows are unchanged. Theorem corrected_diagnostic offsets any later error by the saved row count. The failing row itself is checked again. This is an in-memory implementation and does not persist the checkpoint across processes.

### Repairing a partial row

Given an error at zero-based position i, saveRow retains the first i verified candidates, their claims and their filtered output. Theorem repaired_row proves equality with full verification when the candidate and claim prefixes are unchanged and the same divisor table is used. The caller supplies the new suffix. The interface does not compare the old and new prefixes automatically.

Theorem repaired_position restores the absolute position of the next diagnostic. Theorem repair_inside_batch combines the partial row with saved complete rows and a replacement tail. Missing, extra and invalid claims all use the same restart rule.

### Successive repairs

The function extendRow joins a saved checkpoint to the verified prefix of a new attempt. Theorem extendRow_eq proves that this is equivalent to checking the concatenated data from the start. The next fault position is the saved input length plus the local offset. An immediate failure leaves the checkpoint unchanged.

The function repairSequence accepts a list of replacement suffixes. Each starts at the current unresolved position. Theorem sequence_verified proves that the concatenation of the accepted parts passes the original verifier and returns the accumulated output. Unresolved data are not included. The caller must track completeness separately. The current representation can copy old prefixes during append.

### Building a repair log

The function logRepairs prepends nonempty verified pieces and skips immediate failures. The function flattenLog restores chronological order by appending each older piece in front of the accumulated suffix. Theorem log_equivalent identifies the resulting checkpoint with repairSequence, including all inputs, claims and outputs.

The traversal model counts entries in left operands of list append across the three lists. With n equal pieces of size s, repeated prefix appends cost s n(n-1)/2 entries. Flattening the log once costs s n entries. For 100 pieces of size five these counts are 24750 and 500. The model excludes verification, log management, allocation and elapsed time.

### Rollback by input position

With table #[2,3], the row [4,5,9] has claims [drop 0, keep, drop 1]. Cutting after two inputs retains output [5]. Cutting after one retains no output. The theorem rollback_spec identifies the entire checkpoint after a cut. rollback_restore proves that replaying the discarded inputs and claims restores the original output. Computing the size still scans the input lists.

### Exact capacity for unit disks on the integer lattice

Packing.unit_optimum proves that a square of nonnegative integer side s holds exactly floor(s/2)² unit disks at maximum when centers are integral and tangencies are allowed. Pair consecutive allowed coordinates starting at 1. Each resulting tile has squared diameter at most two, while two centers need squared distance at least four. Packing.tile_bound also proves that equality fills every tile. Packing.unitGrid attains equality by choosing both coordinates odd. The result does not extend by this argument to unrestricted real centers.

### Uniqueness up to permutation

Packing.rigidity_iff classifies every nonnegative integer side. At even sides, choose any odd grid point and isolate each coordinate in its own singleton bin. Pair the remaining coordinates on either side. Every optimal set fills the singleton tile. Repeating this argument forces the full grid. At odd sides from 3 onward the diagonal shift by (1,1) gives a different optimum. Sides 0 and 1 both have only the empty optimum.

As an independent finite check, enumerating all subsets of the optimal size and rejecting pairs with squared distance below four gives 1, 1, 1, 4, 1, 79 and 1 sets for sides 0 through 6 respectively. These counts are experimental.

### Enumerating odd squares

For side 2n+1, Packing.optima n enumerates one representative per optimal set. Theorems enumerate_unique, optima_complete and optima_canonical exclude repeated lists, missing solutions and distinct permutations of one solution. Rotations and reflections count separately when they change the point set. The kernel checks the counts 4 and 79 for sides 3 and 5. Runtime evaluation gives 3600 and 281571 for sides 7 and 9. Memory grows with the full output.

```lean
import Atlas.Packing
#eval (List.range 5).map fun n => (Packing.optima n).length
```

### Counting with a moving boundary

Packing.sweep_count_eq proves that sweepCount n returns the length of optima n for every n. A tile in row i has first coordinate at most 2i+2. Points with first coordinate at least 2i+4 cannot block this tile or any remaining tile in descending row order. The sweep drops these points and sums continuation counts without building the complete list of solutions. It still explores separate branches that reach the same boundary. No asymptotic runtime improvement is claimed.

```lean
import Atlas.Packing
#eval (List.range 5).map Packing.sweepCount
-- [1, 4, 79, 3600, 281571]
```

### Cached counts

Use memoRun n for side 2n+1. Each layer stores counts for one fixed suffix of tiles. The invariant soundCache ties every entry to its square and suffix. Use emptySweep for a fresh run. Reusing raw caches across different problems can give incorrect results. Theorem memo_count_eq proves equality with enumeration and memo_warm proves that repeating the query leaves the completed cache unchanged.

| Side | Optimal sets | Cached entries |
| --- | ---: | ---: |
| 7 | 3,600 | 375 |
| 9 | 281,571 | 2,746 |
| 11 | 32,572,756 | 16,149 |
| 13 | 5,109,144,543 | 82,816 |

These are runtime evaluations. One local Lean 4.19 interpreter run measured 81 ms with caching versus 7,790 ms for sweepCount at side 9 using IO.monoMsNow. Timings depend on the machine.

```lean
import Atlas.Packing
open Packing
#eval (List.range 7).map fun n =>
  let (v, cache) := memoRun n
  (2*n+1, v, cacheSize cache)
```

### Remaining choices and early pruning

Packing.domains_equivalent proves that equal ordered lists of available points for the remaining tiles give equal continuation counts in descending row order. For example, with only tile (0,0) pending in a side-5 square, either center (3,1) or (3,2) leaves exactly (1,1) and (1,2). Packing.boundary_collision checks this example. The existing memoRun still uses center lists.

Packing.domain_dead proves that a single empty list of options anywhere in the remaining tiles rules out every completion. Packing.pruned_optima verifies the resulting counter for all sizes.

```lean
import Atlas.Packing
open Packing
#eval (List.range 5).map fun n => pruneCount (initialDomains n)
-- [1, 4, 79, 3600, 281571]
```

### Sharing residual counts

Packing.cached_agreement proves that the two caches return equal counts. Packing.series_correct allows a consistent domain table to pass between queries of different sizes. Start with an empty table. Packing.series_append proves that splitting a batch and passing the table forward preserves both outputs and final state.

| Side | Center entries | Domain entries | Center ms | Domain ms |
| --- | ---: | ---: | ---: | ---: |
| 7 | 375 | 105 | 9 | 9 |
| 9 | 2,746 | 499 | 94 | 52 |
| 11 | 16,149 | 1,968 | 660 | 558 |
| 13 | 82,816 | 6,904 | 4,041 | 2,175 |

One local Lean interpreter run with fresh tables per size, measured with IO.monoMsNow. The center timing includes summing layer sizes. The domain algorithm also prunes dead states. Entries have different sizes and these figures do not measure bytes.

```lean
import Atlas.Packing
open Packing
#eval (countSeries [3,4,5,6] ∅).1
#eval (cachedDomains 6).2.size
```

### Recognizing translated queries

Packing.transform_count proves invariance under distance-preserving maps after boundary filtering. Moving centers inside a fixed square can violate its boundary conditions. Here the entire residual problem moves together. Packing.normalize_iff characterizes equality of normalized keys by translation with both list orders preserved. Packing.shifted_repeat proves the second query leaves the table unchanged.

In a side 11 experiment, translating by (100, -100) returned 32,572,756 twice. The ordinary table grew from 1,968 to 3,936 entries. Normalizing the incoming queries kept 1,968 entries. This test measures reuse across queries only. Recursive branches still use the original domain solver.

```lean
import Atlas.Packing
open Packing
#eval [runDomains, normalizedRun].map fun solve =>
  let ds := initialDomains 5
  let a := solve ds ∅
  let b := solve (shiftDomains (100,-100) ds) a.2
  [a.1,b.1,a.2.size,b.2.size]
```

### Eight orientations of one query

Packing.squareKey compares translation-normalized queries under independent axis reflections and coordinate exchange. Theorems squareKey_x, squareKey_y, squareKey_swap and squareKey_shift prove invariance under the generators. Packing.symmetric_correct preserves the number of placements. Rotated placements still count separately. Only incoming queries share a key and the order within each list is preserved.

The eight transformed side 9 queries each returned 281,571. Starting with an empty table per method, translation alone left 3,980 entries and symmetricRun left 499.

```lean
import Atlas.Packing
open Packing
def orientations : List (Point → Point) :=
  [id,flipX,flipY,flipX ∘ flipY,Prod.swap,flipX ∘ Prod.swap,
   flipY ∘ Prod.swap,flipX ∘ flipY ∘ Prod.swap]
def trial (solve : Domains → DomainTable → Nat × DomainTable) (n : Nat) :=
  let ds := initialDomains n
  let r := orientations.foldl (fun (acc : List Nat × DomainTable) f =>
    let (a,t) := solve (transformDomains f ds) acc.2
    (a :: acc.1,t)) ([],∅)
  (r.1,r.2.size)
#eval [normalizedRun,symmetricRun].map fun solve => trial solve 4
```

### Order-independent counting

Packing.swap_domains exchanges two adjacent tile lists using finite sums, distance symmetry and commuting filters. Packing.domain_permutation extends the result to all permutations. Packing.orderKey_count validates sorting both levels while retaining repeated choices. This key is separate from squareKey.

Four queries for side 9 returned 281,571 each. The ordinary table accumulated 1,994 entries and the sorted table accumulated 499. These are entry counts across repeated queries.

```lean
import Atlas.Packing
open Packing
def trialOrder (solve : Domains → DomainTable → Nat × DomainTable) (n : Nat) :=
  let ds := initialDomains n
  let r := [ds,ds.reverse,ds.map List.reverse,ds.reverse.map List.reverse].foldl
    (fun (acc : List Nat × DomainTable) d =>
      let (a,t) := solve d acc.2
      (a :: acc.1,t)) ([],∅)
  (r.1,r.2.size)
#eval [runDomains,orderedRun].map fun solve => trialOrder solve 4
```

### Combining ordering and square symmetry

Packing.combinedKey sorts both levels inside each orientation before translation normalization. Packing.order_shift establishes that sorting commutes with a common translation. Packing.combined_correct verifies the result against the original residual count. The transformation applies at query entry.

Eight orientations times four list orders gave 32 queries for side 9. Each method returned 281,571 on every query. Starting with an empty table per method, the final entry counts were 15,912 for raw queries, 998 for symmetry, 1,996 for sorting and 499 for both. These measurements do not compare memory in bytes or execution time.

```lean
import Atlas.Packing
open Packing
def orientations : List (Point → Point) :=
  [id,flipX,flipY,flipX ∘ flipY,Prod.swap,flipX ∘ Prod.swap,
   flipY ∘ Prod.swap,flipX ∘ flipY ∘ Prod.swap]
def mixed (solve : Domains → DomainTable → Nat × DomainTable) (n : Nat) :=
  let ds := initialDomains n
  let queries := orientations.flatMap fun f =>
    let a := transformDomains f ds
    [a,a.reverse,a.map List.reverse,a.reverse.map List.reverse]
  let r := queries.foldl (fun (acc : List Nat × DomainTable) q =>
    let (a,t) := solve q acc.2
    (a :: acc.1,t)) ([],∅)
  (r.1.length,r.1.all (· == 281571),r.2.size)
#eval [runDomains,symmetricRun,orderedRun,combinedRun].map fun solve => mixed solve 4
```

### When two keys coincide

Packing.QueryEquiv allows reordering the tiles, independently permuting options in each tile, translating all points, reflecting either coordinate and swapping coordinates. Packing.query_iff proves that equality of combined keys characterizes exactly this equivalence. Each input reaches its own representative, so a shared key gives a path between the inputs. Packing.fastSameQuery_spec verifies a Boolean test that first rejects mismatched tile counts.

Equal solution counts alone cannot certify equivalence. Packing.same_count_different_query compares two singleton tiles separated by 2 units with two separated by 3. Both allow exactly one placement. Only the first realizes squared distance 4, and Packing.query_distance proves that every permitted operation preserves the set of squared distances.

### What pair distances miss

Packing.spectrum_perm preserves the multiset of ordered pairs of squared Euclidean and Manhattan distances, including self-pairs. The vectors (5,0) and (3,4) both give 25 for squared distance, but their Manhattan distances are 5 and 7. Packing.euclidean_collision uses this difference to separate two queries.

Even both measurements together lose domain membership. Consider abstract candidate lists on the horizontal axis with minimum separation 2. Choosing one point from each of {0,1} and {4,5} gives four solutions. Regrouping as {0,4} and {1,5} leaves only (0,5) and (4,1). Packing.spectrum_incomplete proves that equal distance records and list lengths do not imply equivalence. These general domains need not arise from the fixed square tiling.

Packing.spectral_exact verifies a rejection filter followed by the full key comparison. With m candidate occurrences the filter constructs m² records. It is optional and has no demonstrated speed advantage.

### Distances within each domain

Packing.local_invariant checks the multiset of within-domain distance records. Packing.profile_budget bounds the number of records by km for m point occurrences and maximum domain size k. This bound excludes sorting costs. Packing.profile_distinguishes separates groupedPairs from splitPairs.

For the next example choose one point per row with pairwise distance at least two.

| Row | tripleA | tripleB |
| --- | --- | --- |
| 1 | (0,0) or (0,1) | (0,0) or (0,1) |
| 2 | (0,2) or (1,0) | (0,2) or (2,1) |
| 3 | (1,1) or (2,1) | (1,0) or (1,1) |

The unique selection in A is (0,0), (0,2), (2,1). In B every point in row 3 conflicts with both points in row 1. Packing.joint_incomplete proves that both global and local profiles agree despite the different counts. These abstract lists need not come from the square tiling. Packing.localCheck_exact retains full comparison after the filter.

### Eliminating unsupported choices

A candidate needs a compatible partner in every other list. Packing.support_head proves that removing unsupported candidates preserves the count. A pass uses earlier deletions as it reviews later lists. Every changing pass strictly reduces the number of point occurrences. Packing.stabilize_count and Packing.stabilize_fixed certify iteration to a fixed point.

One pass on tripleA leaves just (0,0), (0,2) and (2,1). On tripleB the first list has no support in the third, and all lists become empty. The converse fails for three copies of [(0,0),(2,0)]. Each option has a partner in both other lists, but the two partners must coincide. Packing.local_support_insufficient proves this fixed point has zero solutions. Packing.supportedRun therefore finishes with the exact domain solver.

### Bounded lookahead

Packing.viable at depth zero tests for empty lists after one support pass. Each additional level branches on a first-list choice, removes conflicting options from all other lists and repeats the test. Packing.failed_probe certifies zero solutions on rejection. Packing.viable_mono proves that rejection persists at greater depth. Packing.full_probe_iff gives an exact existence decision once depth reaches the number of lists. Packing.probeHead_count proves that filtering first-list choices this way preserves the exact count even at smaller depths.

For three copies of [(0,0),(2,0)] the first rejection occurs at depth one. For four copies of [(0,0),(2,0),(4,0)] it occurs at depth two. The kernel checks both thresholds. These examples concern abstract candidate lists.

### Strict separation at every depth

Packing.seat_threshold gives the exact threshold for n+2 identical lists containing n+1 pairwise separated seats. A probe at depth k passes exactly when k is less than n. Selecting any seat deletes precisely that seat from each remaining list. With at least two seats, each option still has a partner in every other list. Two lists sharing one seat fail immediately.

Packing.depth_strict specializes this argument to k+3 lists on the same k+2 odd lattice positions. For every natural k the probe passes at k, fails at k+1 and the exact count is zero. This concerns the abstract domain solver. The repeated lists need not arise from disjoint tiles in an actual square.

### Local capacity certificates

Packing.capacity_sublist proves a necessary condition for any selected sublist. Label points so compatible choices have distinct labels. If every option in the selected lists belongs to a pool of fewer labels than lists, the entire instance has zero solutions. Both point identity and shifted two-by-two integer blocks satisfy the label condition.

In Packing.crowdedRows three lists share x coordinates 0, 1, 4 and 5, while a fourth offers 8 and 10. All y coordinates are zero. Local support passes and four blocks cover the four lists. The first three lists can only use blocks 0 and 2, proving impossibility. Packing.bypass_table also rejects every depth witness before search when given its seat pool.

Packing.capacityRun_correct verifies the solver for any supplied collection of pools. Missing a useful pool simply leaves the decision to the support and counting stages.

### Automatic shortage detection

Packing.scanCapacity first checks the union of all labels. If that test misses and the total number of lists is within the limit, it constructs all 2^n positional sublists and looks for one with fewer distinct labels than lists. Packing.shortage_iff shows that this search detects an overload exactly when some pool witnesses one for the chosen labeling. Packing.scan_sound certifies the returned sublist.

For crowdedRows, limit 4 finds the three competing lists. Limit 3 skips the exhaustive phase because the input has four lists. A miss does not establish feasibility. Packing.auto_correct verifies the fallback to exact counting. Packing.automatic_depth_witness proves that the global check alone detects every depth witness with identity labels.

### Searching without materializing the power set

Packing.shortageSearch is the streaming reference for the bounded search phase. The preceding global check and size limit are unchanged. Packing.shortageSearch_eq proves the result is identical to the first certificate from findShortage. The depth-first traversal tests the branch omitting the current list first. A successful suffix search therefore skips all alternatives involving earlier lists.

The second output counts tested subsets, including the empty subset. It excludes traversal overhead and the work per test. Packing.twoSeats_search proves a cost of eight tests for any prefix followed by twoSeats. Packing.search_miss_cost proves the worst case of 2^n tests when no pool is overloaded.

```lean
import Atlas.Packing
open Packing
#eval (shortageSearch id (List.replicate 97 [(10,0)] ++ twoSeats)).2
-- 8
#eval (shortageSearch id ((seatLine 12).map (fun p => [p]))).2
-- 4096
```

### Closing safe branches

Packing.branchSearch specifies the pruning rule used after the global check and size limit. If the selected rows already offer at least as many distinct labels as the total of selected and undecided rows, no extension can exhibit a shortage. This only rules out capacity certificates in that branch. It does not imply a feasible placement. Packing.branch_first proves that the first certificate agrees with exhaustive search.

Packing.fullSeats_comparison treats n copies of n separated seats. Both methods return no shortage. The new traversal visits exactly 2n+1 nodes, while the reference tests 2^n subsets. For n = 12 these counts are 25 and 4,096. A node may recompute a label union, so this comparison gives no runtime ratio. The general upper bound remains exponential.

### Incremental label tracking

Packing.scanCapacity uses incrementalSearch in the bounded phase. The selected rows are kept in reverse order until a witness is returned. Each included row updates a duplicate-free list of labels. Skipping a row reuses the list. Packing.incremental_eq proves equality of the entire result with branchSearch, including the first certificate and the visit count. Membership and length calculations still scan the label list.

One local Lean interpreter run on distinct singleton lists measured the following with IO.monoMsNow. The timings are illustrative and the search still has exponential worst-case size.

| Rows | Nodes per method | Recomputed union (ms) | Incremental (ms) |
| --- | ---: | ---: | ---: |
| 10 | 2,047 | 4 | 2 |
| 12 | 8,191 | 25 | 5 |
| 14 | 32,767 | 119 | 20 |

```lean
import Atlas.Packing
open Packing
def timeDelta (n : Nat) : IO Unit := do
  let ds := (seatLine n).map (fun p => [p])
  let start ← IO.monoMsNow
  let a := branchSearch id ds []
  let mid ← IO.monoMsNow
  let b := incrementalSearch id ds
  let stop ← IO.monoMsNow
  IO.println (toString [n,a.2,b.2,mid-start,stop-mid])
#eval [10,12,14].forM timeDelta
```

### Testing a stored size field

Packing.SizedLabels carries a proof that its size matches the list length. Packing.sized_matches_delta proves the two traversals agree for arbitrary initial rows, stored labels and counters. Packing.counted_eq specializes this to the public entry points.

In four alternating local interpreter trials on 16 singleton rows, both methods visited 131,071 nodes. Median times were 63.5 ms for incrementalSearch and 71.1 ms for countedSearch. The latter was faster once. The sample is small and the default remains incrementalSearch. The script prints input size, nodes, baseline nanoseconds and counted nanoseconds.

```lean
import Atlas.Packing
open Packing
@[noinline] def timedSearch (f : Domains → Option Domains × Nat) (ds : Domains) : IO (Nat × (Option Domains × Nat)) := do
  let start ← IO.monoNanosNow
  let a := f ds
  let stop ← IO.monoNanosNow
  return (stop-start,a)
def compareSizes (n : Nat) (rev : Bool) : IO Unit := do
  let ds := (seatLine n).map (fun p => [p])
  let old := incrementalSearch id
  let new := countedSearch id
  let a ← timedSearch (if rev then new else old) ds
  let b ← timedSearch (if rev then old else new) ds
  unless a.2 == b.2 do throw (IO.userError "mismatch")
  IO.println (toString [n,a.2.2,if rev then b.1 else a.1,if rev then a.1 else b.1])
#eval [false,true,false,true].forM (compareSizes 16)
```

### Exact edit costs for neighborhood cuts

In a triangle-free graph choose a vertex v of maximum degree d. Put its neighbors on one side and all other vertices, including v, on the other. Write k for the Mantel deficit, L for the sum of d minus the degree of each vertex outside the neighborhood, and B for floor(n²/4) minus d(n-d).

Extremal.edit_decomposition proves that converting the graph to this complete bipartite graph costs exactly 3k − 2L − 3B edge additions and deletions. The degree sum outside the neighborhood counts internal edges twice. This gives k as the number of internal edges plus L plus B. An unbalanced partition saves at least three edits relative to 3k.

Extremal.neighbor_sharp_iff characterizes equality for this particular cut. The sides must differ by at most one vertex and every nonneighbor must have degree d. Extremal.sharp_requires_balance proves necessity for every maximum-degree vertex if the global optimum is 3k. Sufficiency for the global optimum remains a separate question.

### Global rigidity at positive deficit

Let k = floor(n²/4) − m > 0 for a triangle-free graph with n vertices and m edges. If every complete bipartite target costs at least 3k edits, Extremal.tight_class forces n = 4k+1 and regular degree 2k.

Every lower-degree vertex must be adjacent to every maximum-degree vertex. Fix a maximum-degree vertex v. All its nonneighbors have maximum degree. A lower-degree vertex would put those nonneighbors inside one independent neighborhood. Yet Extremal.tight_inside gives exactly k edges among them. This proves regularity. The degree sum and balance then determine n and the common degree.

Extremal.strict_edit_saving gives a cut costing at most 3k−1 if either necessary condition fails. In particular Extremal.even_edit_saving applies to every even order with positive deficit. The classification below further restricts the possible parameters.

### Classification of positive equality

Extremal.positive_tight_iff proves that a triangle-free graph with positive Mantel deficit k has minimum edit cost 3k exactly when it has five vertices and every degree is two. The targets are complete bipartite graphs on the same vertices, allowing empty parts. Extremal.edit_stability supplies the upper bound.

For necessity, choose an edge among the k edges outside a maximum neighborhood. Its endpoints each have degree 2k. They cannot share a neighbor, so at most 2k of their combined incidences go into the neighborhood. At least 2k remain outside. The k outside edges contribute at most k+1 incidences at these endpoints because only their shared edge counts twice. Thus k = 1.

For sufficiency, any partition into parts of sizes a and b has at most twice the smaller part size in crossing edges. If t edges cross, the cost is 5 + ab − 2t. Checking the six possible part sizes gives at least three. Extremal.beyond_one_saving guarantees a cost at most 3k−1 for k ≥ 2.

### Finding a saving of at least two

Extremal.local_global_iff proves that checking all maximum-degree neighborhood cuts suffices to decide whether the global optimum equals 3k. For each such cut the saving is 2L + 3B. A strictly positive saving must be at least two. Consequently Extremal.two_edit_witness guarantees a maximum-degree vertex giving a cut of cost at most 3k−2 whenever k ≥ 2.

Extremal.findSaving scans vertices in list order. A returned vertex supplies a certified cut by saving_sound. Under symmetry and triangle-freeness, no_saving_iff proves that returning none certifies global equality. The search need not minimize the edit count when it succeeds.

```lean
import Atlas.Extremal
open Extremal
#eval findSaving pentagon five
-- none
#eval findSaving (fun _ _ => false) [0,1,2,3]
-- some 0
```

### Completion by adding edges alone

Extremal.linear_edit_bound applies to a triangle-free graph with n vertices and at least floor(n²/4) − k edges. If n ≥ 2k+4, a complete bipartite graph on the same vertices can be reached by adding at most k edges and deleting none.

Let d be the maximum degree and B the cut loss for a maximum neighborhood. An internal edge forces d + B ≤ k + 1. Its endpoints have disjoint neighborhoods and the total shortfall in their degrees is bounded by the neighborhood loss. Extremal.half_cut_gap gives floor(n/2) ≤ d + B, which rules out an internal edge in the stated range.

Extremal.obstruction_order gives n ≤ 2k+3 for nonbipartite examples. Extremal.pentagon_boundary verifies equality for the five-cycle at k = 1. This rules out lowering the uniform threshold by one. The construction below establishes sharpness for every positive deficit.

### Sharpness for every positive deficit

Extremal.boundary_family constructs a triangle-free obstruction at n = 2k+3 for each k ≥ 1. Begin with a complete bipartite graph whose two parts each have k+1 vertices. Replace one edge by a path of length two through a new vertex. The resulting graph has (k+1)²+1 edges, exactly k below the Mantel bound (k+1)(k+2).

In the formal labeling, vertex 0 is new and 1 and 2 are the endpoints of the replaced edge. Vertices 0, 1, 3+k, 3, 2 in that order form a five-cycle. Alternating sides around this cycle is impossible, so at least one edge must be deleted. In combination with linear_edit_bound, the least uniform order threshold for completion by additions alone is 2k+4 for each positive k.

### Minimum edits after one subdivision

For positive a and b, start with complete bipartite parts of sizes a+1 and b+1. Subdivide one edge. Extremal.cheaper_cost and Extremal.subdivision_optimal give the exact minimum of min(a,b)+2 edits. Keep the old partition and put the new vertex on a larger side. Restore the original edge, delete the new internal edge and add min(a,b) missing edges from the new vertex.

Two distinct complete cuts on the original a+b+2 vertices disagree on at least a+b+1 pairs. The original vertices lack only one edge of the natural cut, so changing their split costs at least a+b edits. This covers all positive parameters except a=b=1, where the five-cycle argument gives three edits directly. For the balanced boundary family, Extremal.boundary_optimum gives k+2 edits at order 2k+3.

### Counting the optimal cuts

Both original parts have size at least two. Cuts are identified by their crossing pairs on the vertex list, so a global exchange of side names gives the same cut.

| Original parts | Optimal cuts | Lean results |
| --- | ---: | --- |
| Unequal | 1 | optimal_unique_iff, cheaper_cost |
| Equal, each at least 3 | 2 | equal_optimal, equal_distinct, equal_two_cuts |
| Both size 2 | 5 | bestFive_count, anchored_injective, bestFive_spec, bestFive_complete |

Extremal.changed_split_lower strengthens the cost of changing the old split to at least a+b+1. If no edit touches the new vertex, its two neighbors are forced onto the opposite side and all other vertices stay with it. This costs a+b+ab on the old vertices. Otherwise the earlier lower bound gains one edit. Only the five-cycle can have an optimal cut changing the old split. Fixing vertex 0 on one side leaves 16 assignments, of which exactly five attain cost three.

### The second distinct edit cost

For original parts a+1 and b+1 with a,b positive, SecondCost requires a witness above the minimum and a lower bound for every strictly more expensive cut. Ties at the minimum are excluded.

| Parameters | Minimum | Second distinct cost | Theorem |
| --- | ---: | ---: | --- |
| a ≠ b | min(a,b)+2 | max(a,b)+2 | unequal_second |
| a = b = k ≥ 2 | k+2 | 3k | balanced_second |
| a = b = 1 | 3 | 5 | small_second |

For unequal parts, move the new vertex to the other side. For equal parts this merely exchanges two optima. Changing the original split instead creates disagreements across a cut of the old vertices. Combining their product bound with the edit count at the new vertex gives the lower bound 3k. Moving one old endpoint and placing the new vertex opposite both endpoints attains it. The five-cycle is checked separately using all 16 anchored assignments.

### Scoring arbitrary subdivisions

Write N = a+b+2 for the original order, d for the number of original vertices switching sides and q for edits incident to the new vertex. Put c = 1 when the old endpoints are separated and 0 otherwise. Extremal.subdivision_formula proves that the edit cost plus one equals d(N−d) + q + 2c. The correction removes the contribution of the original edge before accounting for its absence. Extremal.score_exact certifies the executable formula. Direct enumeration agreed for all 7,200 Boolean assignments across 1 ≤ a,b ≤ 4.

For a=b=k ≥ 2, balanced_runner_iff characterizes cost 3k by two simultaneous tests. Either d=1 or d=N−1, and q+2c=k. Thus exactly one original vertex switches after a possible exchange of the side names. For unequal a,b both at least two, unequal_runner_iff requires keeping the original split and placing the new vertex on the smaller side.

### Exactly two cuts at the second cost

For equal original parts of size k+1 with k ≥ 2, Extremal.runner_classification describes every partition costing 3k. Exchange side names if necessary so that exactly one old vertex switches. Edits at the new vertex cost at least k. The score formula therefore forces the original endpoints onto the same side. Only an endpoint can have switched. The new vertex must lie opposite both endpoints.

Extremal.runner_attains and Extremal.runner_distinct prove that both choices work and give different cuts. Enumerating all assignments with the highest vertex fixed to false gives two for each k from 2 through 6.

```lean
import Atlas.Extremal
open Extremal
#eval (List.range' 2 5).map fun k =>
  ((List.range (2^(2*k+2))).filter fun n =>
    scoreSplit k k (fun i => n.testBit i) == 3*k).length
```

### Second-cost cuts for unequal parts

For unequal positive a,b the second cost is max(a,b)+2. Keeping the original split and placing the new vertex on the smaller side attains this value. A second construction moves the endpoint from the larger part to the smaller part and places the new vertex opposite both endpoints. Its cost is a+b+min(a,b), so it ties exactly when min(a,b)=1.

Extremal.unequal_runner_class proves these are all possibilities. Extremal.runner_types_distinct distinguishes the two cuts by whether the old endpoints are separated. Therefore the second cost is attained by two cuts if the smaller original part has two vertices and by one cut if it has at least three. Side names are ignored. Enumeration confirmed the count on all 20 unequal ordered pairs with 1 ≤ a,b ≤ 5.

```lean
import Atlas.Extremal
open Extremal
def runnerNumber (a b : Nat) :=
  ((List.range (2^(2+a+b))).filter fun n =>
    scoreSplit a b (fun i => n.testBit i) == max a b + 2).length
#eval (List.range' 1 5).all fun a => (List.range' 1 5).all fun b =>
  a == b || runnerNumber a b == (if min a b == 1 then 2 else 1)
```

### The cost of a random cut

For the five-cycle, fixing the first vertex removes the symmetry of swapping sides. The 16 representatives give costs 3, 5 and 7 with multiplicities 5, 6 and 5. Their weighted mean is 80/16 = 5.

For any graph on n distinct vertices, pair the two choices for the first vertex while holding the others fixed. Every incident pair disagrees with the target cut exactly once across those choices. The remaining costs appear twice. Induction gives an average of n(n−1)/4 over all assignments, including constant ones. Lean proves the denominator-free identity in `mean_cost` and the arithmetic conversion in `pair_formula`.

### Why the variance is independent of the graph

Write m for the number of vertex pairs and C for the number of edits. The theorem `variance_cost` sums (2C − m)² over all Boolean assignments and obtains 2ⁿm. Since the mean is m/2, the variance is m/4 = n(n−1)/8. The two sides may be empty individually.

The proof pairs assignments at the first vertex. Their deviations are A+B and A−B, where A comes from the remaining graph and B is a signed row sum. The mixed terms cancel. The same pairing within the row shows that its mean square equals its length. This avoids assuming mutual independence of the edit indicators, which can fail around a triangle.

### Four disks at arbitrary integer scale

For positive integer radius r and integer centers, `scaled_upper` bounds the count by four whenever the side is at most 4r. At equality of side length, `scaled_optimum` constructs four disks and `scaled_unique` forces every optimal list to be a permutation of the scaled corners. The proof works in integer coordinates. The rational extension below formalizes denominator clearing.

For two neighboring centers in one row, let d be their horizontal separation and y their vertical difference. Then 4r² ≤ d² + y² ≤ 2rd + r|y|. Thus twice the horizontal deficit is at most |y|. Summing over both rows and both columns bounds twice the total inward displacement by the displacement itself.

### Rational centers in a square of side four

Measure lengths in disk radii. A center with numerator pair (a,b) and positive denominator d represents (a/d,b/d). For denominators d and e, the exact separation test compares the squared distance between the cross-multiplied numerators with (2de)². The theorem `fraction_check_iff` proves equivalence to running the integer checker on a common grid. The product of all denominators is sufficient but can grow quickly.

The bound `fraction_upper` is attained by `mixed_optimal` with denominators 2, 3, 5 and 7. At capacity, `fraction_rigidity` recovers the four corners up to permutation and proves that multiplying each recovered point by its original denominator returns its numerator. This rules out rounding artifacts. The rejection test uses (1,1) and (8/3,1), whose separation is only 5/3.

### Choosing the grid

The theorem `checkAt_iff` applies to every positive common multiple of the recorded denominators. Theorems `least_covers` and `least_minimal` show that their least common multiple is admissible and minimal among such scales. The Boolean comparison `compact_eq` covers both acceptance and rejection.

For four corners encoded with denominators 6, 10, 15 and 30, the product is 27,000 and the LCM is 30. The factor of 900 measures a reduction in coordinate scale, not a measured runtime speedup. Here every numerator pair is divisible by its denominator, so reducing the input first would even permit a grid of scale 1.

### Minimality among all exact integer grids

For a center (a/n,b/n), set g = gcd(n,a,b). Dividing all three entries by g preserves the center. For example (9/6,12/6) becomes (3/2,4/2). Reducing the two coordinates jointly keeps a single denominator per point.

Why must every exact scale d be a multiple of n/g? If both coordinates land on the integer lattice, n divides da and db. It also divides dn, so it divides gcd(dn,da,db) = dg. Cancelling g gives the claim. Conversely, every multiple of n/g works. The theorem `smallest_exact_grid` combines these local requirements by taking their LCM. No packing feasibility hypothesis is needed. The Boolean identity `reduced_eq` proves that simplification also preserves the checker result for rejected lists.

### Diagnosing a rejected packing without a global grid

The prefix of length five is sufficient. When a list is longer, its first five entries already exceed capacity. For shorter lists the prefix contains the entire input. Four entries would miss a duplicate following the four valid corners. This sharpness concerns a decision made from the prefix alone.

The function `diagnose` checks boundaries and compares pairs directly by cross multiplication. Its search space contains at most ten pairs, regardless of the length of the tail. Each arithmetic operation still depends on the bit lengths of the coordinates. A rejection identifies a sublist, so repeated occurrences are preserved.

The function `minimalDiagnosis` trims a conflicting pair if either singleton already fails the boundary test. Every proper sublist of its result passes. This is minimality under deletion, not a claim that the shortest conflict in the whole input was found. For example, an overlapping pair may occur before a later boundary violation.

### Reporting every minimal conflict

A singleton is a minimal obstruction exactly when its center is outside the permitted square. A pair is minimal exactly when both centers are inside and the squared distance test fails. Larger obstructions always contain a smaller one by the diagnostic theorem. Theorems `all_sound` and `all_complete` characterize membership in the report. The empty report characterizes feasibility by `all_clear`.

For n positions, `forwardPairs` builds n(n−1)/2 ordered-by-position candidates. Each head is paired only with its tail. The distinct-position theorem and the projection lemma distinguish occurrence counts from value equality. Three copies of the same legal center produce three conflicts even though all three output pairs look alike. The enumerator materializes the pair list, so the five-entry diagnostic remains preferable when one witness is enough.

### Repairing a packing with minimum deletions

The function `shortLists` enumerates order-preserving choices of at most four positions. Filtering with the certified diagnostic retains every feasible sublist, since a fifth disk would exceed capacity. The empty list provides a valid fallback. Among the survivors, `repairPacking` selects a longest one, preferring the later candidate on ties. The result preserves input order.

The theorem `removal_optimal` gives a witness for the claimed deletion cost and proves a matching lower bound against every feasible sublist. Repairing twice changes nothing. A central disk added to four corners creates four conflicts, but removing just that disk restores feasibility. The number of conflict reports therefore cannot be used directly as the deletion cost.

### Streaming the optimal repair

The reference list places choices omitting the head before choices retaining it. Its right fold therefore evaluates the include branch first. The streaming implementation follows that order and only replaces an incumbent with a strictly longer valid list. On two incompatible legal centers it keeps the first one.

The theorem `scan_fold` allows any prefix, slot budget and incumbent. An invalid prefix cannot become feasible by extension. A branch whose maximum possible length merely ties the incumbent can also be skipped. The result `streamed_exact` identifies the full ordered output, including ties. Avoiding the materialized candidate list does not eliminate recursion. No wall-clock speedup is assumed.

### Search visits and duplicate centers

The second component of `measuredRepair` counts recursive calls. Every leaf and every pruned node contributes one. The first component still satisfies `streamed_exact`. The bound `visits_candidates` compares the visited tree with the unpruned enumeration: for C candidates the search uses at most 2C − 1 calls.

With n identical centers, starting from a prefix containing one copy costs at most 2n + 1 visits. Including another copy creates an invalid pair and that branch terminates immediately. From an empty prefix, summing the one-copy bounds gives at most n² + n + 1 visits, even with an arbitrary initial incumbent. For eight copies of (1,1) and four slots, Lean evaluates the count to 71 against the bound of 73. The slot check now traverses at most the remaining slot budget instead of measuring the full suffix. These are structural call bounds. Runtime also depends on the sizes of the integer coordinates.

### Compressing runs before repair

The function `packRuns` keeps one record from each consecutive run of equal numerator pairs and denominators. In the include branch a second copy cannot be retained. In the skip branch the same block of candidates is replayed. A replay cannot improve on its own best result and cannot replace an equally long incumbent. Thus `runs_exact` preserves the full ordered output of the search.

For a nonempty constant list, `runs_three_calls` gives exactly three recursive search visits after the linear compression pass. To recover the deletion count for the original list, add the entries removed during compression to the optimal cost on the compressed list. This transformation is for repair only. It would erase conflicts if applied before validity checking.

### Keeping the first occurrence across the entire list

The function `firstCenters` removes later copies even when other entries separate them. Equality compares the numerator pair and denominator. For the include branch, any later selection of the same center violates separation. For the skip branch, move the later occurrence to the front of the remaining selection. The resulting permutation preserves feasibility and length. The earlier include branch has therefore already achieved at least this length, and a tie leaves its incumbent unchanged.

The theorem `first_exact` proves equality of the ordered repairs. The theorem `first_cost` accounts for the removed copies in the original deletion budget. Keeping the last copy instead can change the result from [A,B] to [B,A] on [A,B,A] for two compatible centers. The recursive filter can take quadratic time on distinct records. Its purpose here is to establish correctness before optimizing the implementation.

### Identifying equivalent rational locations

The theorem `reduced_key_iff` equates equality of reduced triples with cross multiplication of both coordinates. Each reduced denominator divides the other for equivalent locations, and cancellation then identifies the two numerator pairs. This equivalence also holds outside the square.

The general search lemma `firstBy_fold` works with any key function on center records whose pointwise application preserves and reflects feasibility of every list. With reduction as the key, `firstLocations` keeps the first original representation. For the input (2/2,2/2), (3/1,3/1), (5/5,5/5), it returns the first two records with denominators 2 and 1. The equality in `locations_exact` compares the actual output lists, including their denominators. Apply this preprocessing to repair only, since removing a duplicate can turn an invalid packing into a valid one.

### When disks have different rewards

The input to `prizeRepair` pairs each rational center with a natural number reward. Zero is allowed. The empty selection is available, so zero-weight entries need not be retained. The capacity bound still limits the candidate search to four positions. Theorems `prize_feasible` and `prize_optimal` certify the selected sublist and compare its total reward with every feasible alternative.

The optimal value is invariant under reordering the input. If a selected record had a more valuable equivalent copy, moving the replacement to the front would preserve feasibility and improve the total. The exchange theorem `prize_heaviest` rules this out. It does not force any particular location to be selected. A disk worth five at the center can displace all four corners worth one each. At a single location, retaining the first record without checking rewards can lose seven units when the two weights are 2 and 9.

### Reducing the weighted input

The relation `RewardCover xs ys` requires each record of xs to have an equivalent location in ys with at least as much reward. Feasible selections cannot repeat a location. Consequently the selected representatives can be put in input order without reusing any record. The theorem `reward_monotone` proves that this replacement cannot decrease the optimum.

The function `topRecords` keeps a maximum-weight representative of each location, retaining the earlier record on ties. The reduced list covers the original and is itself a sublist. The two inequalities yield `top_optimum`. The theorem `top_repair_original` certifies that the reduced solver returns a feasible sublist of the original input attaining its optimal reward. The guarantee concerns the score and feasibility. It does not assert equality of all tie-breaking decisions.

### Sharp reward stability

Allow each record to be replaced at the same rational location with a loss of at most d. When this matching condition holds in both directions, the optimal scores differ by at most 4d. Neither equal list lengths nor a bijection of records is required. Four corners with all weights raised from w to w+d attain the bound. The factor four is therefore best possible for this square.

The proof adds a uniform bonus t to every disk. Each feasible sublist contributes its original score plus its length times t. The optimum is the maximum of these affine functions, whose slopes lie between zero and four. Theorems `bonus_increment` and `bonus_convex` give the discrete increment bound and midpoint inequality. The theorem `bonus_size_mono` compares any optimal choices at two strictly ordered bonuses, even if an endpoint admits multiple winners.

### When maximum cardinality becomes compulsory

Let N be the greatest feasible size and W the largest original reward among choices of size N. A shorter choice of size k with reward R below W needs no bonus to lose. Otherwise its first strictly losing integer bonus is ⌊(R−W)/(N−k)⌋ + 1. Take the maximum of these requirements, using zero if there is no shorter choice.

The theorem `forces_exact` proves that every optimum has size N exactly at or above this threshold. On this interval the optimal score is W + Nd. The threshold is at most the unbonused optimum minus W plus one. For a center worth ten competing against four unit corners, the two options tie at bonus two. The threshold is three. If the empty selection is the only feasible choice, the threshold is zero.

### Reusing the five-row reward table

For each feasible size k, keep the maximum reward R(k). The empty row is always present. Prefixes of a largest feasible selection give witnesses for all intermediate sizes, including those whose best reward is zero. The first row contains the maximum size and its best reward. No table has more than five rows.

After constructing the table, `tableValue` takes the largest R(k) + kd and `tableThreshold` evaluates the strict crossover formula on the same rows. Both results are proved equal to their exhaustive counterparts. For the central disk worth ten and four unit corners, the rows in descending size are (4,4), (3,3), (2,2), (1,10), (0,0). Building the table still materializes feasible choices. Only subsequent score and threshold queries operate on at most five rows.

### Computing the rows without a candidate list

The generic traversal `foldShort` visits exactly the sublists of size at most the slot budget in the order required by a right fold. Its proof identifies the result with a fold over the materialized list for any update function and initial accumulator. With a budget of four, `inspectPrize` rejects infeasible selections and updates the best reward for each feasible size.

The state stores five scores and the largest size reached. Trimming to that size and reversing the rows produces the original table, including ties and zero rewards. Four legal corners of weight zero yield five rows whereas the empty input yields one. This construction removes the candidate list but retains the recursive traversal stack. It does not reduce the number of candidates visited.

### Rejecting incompatible branches early

The traversal `foldCompatible` starts with a valid prefix. Before including a new disk it checks the boundary and compares just that disk with the prefix. If inclusion fails, every extension of the enlarged prefix is invalid because validity passes to sublists. The exclusion branch remains available.

The theorem `compatible_choices` preserves the fold over the feasible list for every update function and initial state. It therefore applies to order-sensitive updates, reward tables and counting. With four corners and a central disk, the sixteen subsets of the corners and the central singleton give exactly seventeen feasible leaves out of thirty-one candidates of size at most four. These are counts of completed selections, not elapsed times or total recursive calls.

### Counting winners by size

The function `countWinners` traverses the feasible selections once and returns five triples (size, best reward, number of winners). It keeps the input positions distinct. If two records encode the same rational point and both earn seven, either one can be a winning singleton. A third copy earning five contributes nothing to that count. Removing duplicates before counting would lose this information.

A count of zero marks an impossible size. For four legal corners with reward zero, all subsets are winners in their size class and the counts are 1, 4, 6, 4, 1. The theorem `count_member` identifies each count with the length of the filtered list of maximizers. The theorem `count_projection` recovers the original reward table by trimming unused slots, forgetting counts and reversing the rows.

### Ties between different sizes

For each attainable size k, all selections gain the same amount kd. Only the original winners at that size can become global winners. The function `bestFromCounts` ignores unattainable rows when computing the score. The function `bonusWinners` sums counts from all rows attaining it. These operations need only the five stored triples. The proof partitions the full list of winners by size and checks the contribution from each class.

Four corners of zero reward have sixteen winners at bonus zero and one at bonus one. For a central disk worth ten and four unit corners, bonuses one, two and three produce one, two and one winners respectively. At the middle bonus a singleton ties a four-disk selection.

### A sharp bound on distinct tie bonuses

Count a bonus once when at least two different selection sizes attain the optimum. Several winning selections of a single size do not count. At a strictly larger bonus every winning size is at least as large as every previous winning size. When the original optimum is positive, the empty set cannot win, so there are at most three increases among sizes one through four. When the original optimum is zero, every positive bonus forces maximum cardinality. The theorem `at_most_three_ties` covers both cases.

For a sharp example, use the four legal corners with weight zero, (2,2) with weight six, (2,1) with weight three and (2,3) with weight two. The best original rewards at sizes one through four are 6, 5, 3 and 0. Bonuses 1, 2 and 3 give tied scores of 7, 9 and 12 respectively. The Lean proof checks the reward table and exhibits both winning sizes at each bonus.

### Prescribing all three ties

Fix any positive integers a < b < c. At the same positions as the sharp example, assign weight a+b+c to (2,2), c to (2,1), b to (2,3) and zero to the corners. The maximum original rewards for sizes one through four are a+b+c, b+c, c and zero. The successive losses are exactly a, b and c. For example, choosing 2, 5 and 11 gives weights 18, 11 and 5 at the three interior or edge centers.

The proof of `prescribed_scores` computes the 26 feasible selections with symbolic weights. The theorem `prescribed_winners` certifies the two adjacent winning sizes at each designated bonus. Monotonicity then rules out any other cross-size ties, including at zero. The final statement `prescribed_ties` is an equivalence for every natural bonus.

### Why six records cannot suffice

Three strictly increasing positive tie bonuses force winning selections of sizes one, two, three and four by monotonicity. At positive bonus a winning selection cannot be contained in a larger feasible one, since adding a disk strictly increases the score. Thus the singleton winner lies outside all three larger selections.

Let Q be the four-disk winner. The pair must contain a record p outside Q. If there are at most six records, the singleton, p and Q exhaust them. The triple must then contain p as well. Write the pair as p and q, with q in Q. Choose a triple member y outside the pair. It belongs to Q, so it is compatible with q, and the triple shows compatibility with p. This extends the winning pair, a contradiction. Combined with the preceding construction, seven is the minimum input length.

### Counting locations instead of records

The reduction `representatives` removes disks outside the square, then keeps a heaviest record at each remaining rational location. The reduced keys are distinct and cover exactly the legal locations of the original input. Each feasible selection can be matched by one of the same size and at least the same weight. In the reverse direction, every reduced selection is a sublist of the original input.

These two comparisons preserve winning sizes at every uniform bonus. The seven-record lower bound therefore applies to the distinct legal locations themselves. The construction for arbitrary positive a < b < c attains equality. Multiplicities need separate treatment. For instance, two weight-seven copies of the same center give two winning singletons before reduction and one after it.

### Counting winners without expanding copies

A block represents consecutive copies of one disk with the same reward. Any feasible selection uses at most one copy. Skipping the block gives one continuation, while choosing a disk from a block of size m gives m ways to realize each compatible continuation. Empty blocks contribute only the skip branch.

In Packing, `block_winners_exact` proves that this count agrees with the length of the list of optimal selections after expansion. For two compatible disks with rewards 3 and 5 and a million copies each, `million_copies` checks that exactly one trillion pairs win at zero bonus. The count distinguishes input positions even when the geometric choices coincide.

### When two compressed inputs agree

For example, (A, 2), (B, 0), (A, 3) reduces to (A, 5). A different reward at the same center makes a different record. The procedure preserves order and never builds the expanded input. The theorem `compact_canonical` proves that comparing the compact lists decides equality of the two expanded sequences. Applying the procedure twice has the same effect as applying it once, and the block count cannot increase. The theorem `compact_winners` transfers this equality to the optimal selection count for every natural bonus.

### Independent chunks and global winners

Suppose one chunk ends with two copies of A and the next begins with three more. Joining the summaries yields five copies in a single run. In Lean, `stitch` folds the left summary into the right without expanding any repetitions. The operation has an empty identity and admits cancellation on either side. Its output has at most as many blocks as the two inputs together.

Theorem `tree_winners` allows chunks to be summarized independently and joined in any binary grouping that preserves their order. Count winners on the merged summary. For two chunks each holding one copy of the same positive-reward disk, each chunk has one local winner, yet the combined input has two optimal singletons. Multiplying the local counts would give the wrong answer.

### When order stops mattering

The compressed sequence can change when the input is reordered. The number of optimal selections stays fixed. Theorem `winners_permutation` requires only a permutation of the expanded records, allowing both changes of order and changes of block boundaries. For example, (A, 2), (B, 1), (A, 3) and (A, 5), (B, 1) have equal winner counts for every natural bonus.

The underlying theorem `block_sum_permutation` works with any valid starting prefix, any remaining capacity and any score unchanged by permuting the selected records. A score that rewards the first selected disk differently from the last falls outside this hypothesis. The proof does not claim that a tie-breaking algorithm returns the same representative.

### Which records can be discarded?

At each rational center, keep every record attaining the local maximum reward. For instance, take two records with rewards 2 and 5 at (1, 1) and another with reward 5 at (2/2, 2/2). The filter removes the 2 and retains both copies of the 5 in their original order. At zero bonus, both singletons win.

The proof of `best_unbeaten` replaces a strictly inferior record by a better one at the same center, preserving feasibility and cardinality. The lemma `short_filter` relates filtering the input to filtering the enumerated selections. Together they give `elite_winners`, equality of ordered lists for every natural bonus, including repeated entries.

### Filtering without expanding the input

At a single center, consider four blocks with (reward, copies) equal to (7, 400000), (99, 0), (6, 900000), (7, 600000). The empty block cannot set a maximum. Removing it and the lower reward leaves two adjacent runs that merge into (7, 1000000). The example `empty_reward_guard` checks the resulting block and the million winning singletons at zero bonus.

The procedure `prepareRuns` compares records against positive-count blocks, then merges consecutive identical survivors. Theorems `prepare_fixed` and `prepare_size` show that a second pass leaves the result unchanged and that the number of blocks cannot grow. For any natural bonus, `prepare_value` and `prepare_winners` establish preservation of the optimum and its multiplicity. Comparing each block with the support may still take quadratically many comparisons in the number of blocks.

### Filtering across partitions

At one center the left partition contains rewards 3 and 7, while the right contains 7 and 9. Local filtering keeps 7 on the left and 9 on the right. The join must compare them again to remove the 7. If the right partition instead contains only a 7, both copies of 7 must survive.

Theorem `elite_cover` supplies a surviving witness for every input record. Consequently, every comparison against an outside record has the same outcome before and after local filtering. Theorem `prepare_partitions` lifts this observation to compressed blocks. By induction on the ordered tree, `RunTree.prune_correct` proves equality of the final block lists for hierarchical and single-pass preparation. Tree depth and partition boundaries can change freely while leaf order stays fixed.

### Two passes over pregrouped records

Assume every nonempty group contains records from one rational center and each center appears in only one group. For rewards [3, 7, 7] and [0, 0] at two centers, the first pass finds maxima 7 and 0. The second keeps both 7s and both zeros. The counter reports 10 reward comparisons for five records, versus 25 candidate pairs in a full square traversal.

Theorem `groupedScan_cost` counts one comparison per maximum update and one per threshold test. This excludes forming and validating groups, list operations and the subsequent search for winners. The square benchmark counts all pairs, including self-pairs, without early exits. It is not a timing measurement. Theorem `groupedScan_winners` preserves the ordered winner list relative to the flattened groups. The example `split_center_failure` shows why a center split across groups can leave a dominated record in the output.

### Starting with unordered records

The function `centerPipeline` accepts arbitrary records. Working from right to left, it inserts each record into the first row whose representative has the same reduced rational center, creating a new row on a miss. Theorems `partition_perm` and `partition_groups` show that the rows contain exactly the original records with their multiplicities and satisfy both hypotheses of the two-pass filter.

For n inputs, `pipeline_counts` bounds center equality tests by n(n−1)/2 and gives exactly 2n reward comparisons. For example, 100 records require at most 4,950 center tests followed by 200 reward comparisons. These counts exclude the arithmetic cost of reducing coordinates and the search for optimal selections. Grouping may reorder the records. Theorems `pipeline_value` and `pipeline_winners` preserve the optimal value and number of winning selections for every natural bonus.

### How duplicates affect grouping cost

Let n count input records and g count occupied center rows. The first visits cost T = g(g−1)/2 equality tests in total. The remaining n−g visits each cost at least one test and at most g. Thus `center_sensitive_cost` places the grouping counter between T + (n−g) and T + (n−g)g. For 100 records at three centers this gives 100 to 294 center comparisons, followed by 200 reward comparisons.

The quadratic grouping bound is attained when all reduced centers are distinct. With one occupied center the exact cost is n−1. For a smaller example, write A and B for different centers. The algorithm reads from the right. On A,A,B,A both repeated visits find the first row and the total is three tests. On B,B,B,A both find the second row and the total is five. The theorem `cost_endpoints` checks both executions.

### Optimal row order with known frequencies

Number the occupied rows starting at one. If row i has frequency fᵢ, its first visit costs i−1 tests and each subsequent visit costs i. Theorem `exact_group_cost` therefore gives a total of Σ i fᵢ − g, where g is the number of rows. For frequencies 1, 4, 2 the cost is 12 tests. Ordering them as 4, 2, 1 lowers that figure to 8.

Each pair of rows contributes the frequency of the later row to the weighted sum beyond its base of one per record. The smallest possible pair contribution is the smaller frequency. Theorem `load_optimal_iff` shows that all these minima occur together exactly when frequencies are nonincreasing. Equal frequencies may exchange positions freely. The sorting operation supplies a benchmark for a fixed collection of rows. Its own work is excluded, and sorting completed rows does not change the comparisons already spent forming them.

### Realizing the minimum on a second pass

To reconstruct rows [A₁, A₂, A₃], [B₁, B₂], [C₁], supply C₁, B₁, B₂, A₁, A₂, A₃. The grouping scan first encounters A, then B, then C. Because each record is prepended to its row, the order inside each row is recovered too. Theorem `replay_exact` handles every collection of nonempty, single-center rows with disjoint centers.

The function `frequencyInput` chooses rows by decreasing size. Theorem `frequency_input_cost` attains the pairwise lower bound for those rows, and `replay_improves` shows that the new grouping pass uses at most the original number of center comparisons. The construction itself first groups and sorts the input. The comparison guarantee applies only to the subsequent grouping pass. The permutation preserves the optimum and the number of winners at every natural bonus.

### Optimality among all input permutations

A permutation can interleave records from different centers. It can also change the order within each row. To compare two such inputs, pick one record and filter each flattened grouping by its reduced center. Both filters recover a complete row with the same multiplicity. The complementary filters leave permuted inputs with one fewer center. Theorem `rows_invariant` uses this induction to preserve both the multiset of row sizes and the pairwise lower bound.

Consequently, `global_frequency_minimum` compares the replay cost with the grouping cost of every input permutation. Theorem `optimal_input_iff` characterizes all minimizers by nonincreasing row sizes in order of discovery from the right. For example, A,B,A and B,A,A both attain the minimum for two copies of A and one of B. A,A,B takes one extra test because it opens the less frequent center first. These statements concern the grouping counter alone.

### Measuring the cost of an ordering

For each pair of rows in discovery order with sizes a then b, charge max(b−a, 0). Theorem `exact_replay_saving` identifies the sum with the exact number of center comparisons saved by an optimal replay. For sizes 1, 4, 2 the charges are 3, 1 and 0, explaining the entire gap from 12 tests to 8.

Theorem `opposite_budget` shows that an order and its reverse together use (g+1)n−2g comparisons for n records in g groups. The reverse order is realized by concatenating the original rows and scanning the result from the right. Theorem `worst_input_iff` characterizes all maximizing inputs by nondecreasing frequencies. Applying the same penalty to the reverse order measures the gap to the maximum. In the example the maximum is 14 tests, two above the original cost.

### Which intermediate costs are possible?

Three copies of A and one of B give only two discovery orders. Opening A first costs three center tests in total. Opening B first costs five. The example `cost_gap` checks that four is missing, and `groupingCosts_exact` transfers this absence to every permutation of the input.

The procedure `groupingCosts` enumerates orders of occupied rows. Its output may repeat a number. Membership answers the existence question. In one direction, replay turns each listed order into an input permutation. In the other, `realize_sizes` matches the row sizes induced by an arbitrary permutation with a rearrangement of the original rows. This search considers g! orders for g occupied centers and is intended for small g.

### Searching by frequency instead of row identity

For remaining row sizes [2, 2, 5], the next size is either 2 or 5. Choosing 2 removes a single copy and leaves [2, 5]. Each branch contributes the same initial mass of 9, so equal loads from the smaller searches can be combined before adding 9. Subtracting the three row openings gives the attainable costs 12, 15 and 18.

Theorems `sparse_costs_exact` and `sparse_costs_nodup` certify membership and uniqueness. Theorem `uniform_sparse` gives a singleton result when all sizes agree. This method does not count the orders producing a cost. With distinct frequencies it can still visit factorially many leaves.

### How many orders produce a given cost?

For centers A, B and C with frequencies 2, 2 and 1, the orders ABC and BAC cost six comparisons. ACB and BCA cost seven. CAB and CBA cost eight. The histogram records (6, 2), (7, 2) and (8, 2). Each order identifies the centers individually even though A and B have equal frequencies.

Theorem `occupied_distinct` establishes that different occupied rows cannot coincide. Theorem `rowOrders_unique` excludes duplicate orders. Theorem `multiplicity_positive` links positive bins to realizable costs, and `histogram_total` gives exactly g! orders for g centers, including one empty order at g = 0. This reference algorithm enumerates labeled orders. It does not count interleavings of raw records or model their probability distribution.

### The average can be an impossible cost

Let B = (g+1)n − 2g for n records and g occupied centers. Reversal permutes the discovery orders and pairs each cost c with B−c. Theorem `histogram_symmetry` gives equal multiplicities for these two bins, including the minimum and maximum. Theorem `uniform_order_mean` expresses the mean B/2 using integer arithmetic by doubling the total cost and comparing it with g! times B.

With three copies of A and one of B, the two discovery orders cost 3 and 5. Their mean is 4, although no order costs 4. A uniform shuffle of the records weights the orders differently. The scan starts at the rightmost record, which is A in three of the four possible placements of B. The resulting average is (3×3 + 1×5)/4 = 3.5. This last calculation is a worked example. The Lean mean theorem assumes uniform discovery orders.

### Two occupied centers under a uniform shuffle

For nonempty groups of sizes m and n, the scan first reads the rightmost record. If it belongs to the first group, the cost is m + 2n − 2 regardless of the remaining order. Otherwise the cost is n + 2m − 2. Theorem `ticket_correct` proves this for every permutation. With two centers, no further random choices affect the cost.

In a uniform shuffle of labeled records, each possible rightmost record has the same number of completions, namely (m+n−1)!. Thus it suffices to weight the first cost by m and the second by n. The first-record calculation now follows from the labeled shuffle enumeration. Theorem `ticket_mass` computes the numerator, and `ticket_gap` proves the difference from the uniform center-order mean after clearing denominators. The reduction is (m−n)² / (2(m+n)), strictly positive for unequal frequencies. Theorem `first_order_mass` proves the factorial weighting for any score determined by the first label. Theorem `shuffle_mass` applies it to the actual grouping cost.

### Labels distinguish identical records

The function `labelFrom` assigns a different index to every input position. Theorems `ticket_orders_exact`, `ticket_orders_unique` and `ticket_orders_count` certify that the enumerator lists all labeled permutations exactly once. The scan receives the reverse of each order because grouping starts at the rightmost record. For three identical records and one other, each of the four possible first labels has six completions. The example `shuffle_example` evaluates all 24 orders and verifies a total of 84 comparisons, hence a mean of 3.5. The enumeration is a small-instance reference. For two centers, the closed formula avoids generating these factorially many orders.

### Which of two centers appears first?

Choose two distinct occupied centers A and B with m and n records. In a uniform labeled shuffle, the chance that A appears before B in scan order is m/(m+n). For example, among the 24 orders of A₁, B₁, A₂ and C₁, exactly 16 discover A before B. The record from C can appear anywhere. This is a relative order probability, not the probability that A is first among all three centers.

Theorem `first_eligible_mass` treats an arbitrary Boolean eligibility test and natural-valued score. If K records qualify and their scores sum to S, multiplying the total first-eligible score over all N! labeled orders by K gives N! times S. The score is zero when no record qualifies. Theorem `pair_race` specializes the test to membership in either center and awards one point for A. Division to obtain a probability requires K positive.

### From pairwise discovery to comparison counts

Read A, B, A, C in scan order. The ranks of the four records are 1, 2, 1 and 3. Their sum is 7. Opening the three occupied centers saves three tests, leaving 4 actual comparisons. Equivalently, A contributes to all four records, B to the records from B and C, and C only to itself.

Theorem `partition_precedence` shows that flattening the grouped rows preserves which of any two centers was discovered first. Theorem `comparison_decomposition` sums those pairwise indicators over every occupied center and every record, counting a center as preceding itself. Subtract the occupied center count to recover the exact comparison counter. This identity holds for individual inputs without a probability assumption.

### Exact mean for any number of centers

For N labeled records at g occupied centers, take one representative A per center. For each record b, let u count all records at A or at the center of b. If the centers coincide, count that center only once. The contribution of (A, b) to the sum over all shuffles is N! times the frequency of A divided by u. The division is exact by the first-eligible counting identity. Sum these terms and subtract g times N! to recover the total. Divide by N! for the mean.

Theorem `shuffleTotal_exact` identifies this computation with the sum of the actual grouping counter over every labeled permutation. The function `shuffleTotal` never constructs the permutation list, although it uses factorial-sized integers. For frequencies 2, 1, 1 the 24 orders cost 112 comparisons in total, so the mean is 14/3. No independence assumption on the pairwise events is needed.

### A formula using only center frequencies

For positive frequencies f₁ through f_g with sum N, the expected number of center comparisons in a uniform labeled shuffle is

$N-g+\sum_{i<j}\frac{2f_i f_j}{f_i+f_j}.$

Each record contributes one self-comparison except when opening its center. For two distinct centers of sizes m and n, discovery of the first before the second contributes n tests with probability m/(m+n). The opposite order contributes m tests with probability n/(m+n). Adding these gives a single term for that pair. For frequencies 2, 1, 1 the mean is 1 + 4/3 + 4/3 + 1 = 14/3.

Theorem `frequencyTotal_exact` certifies the integer total over N! shuffles. The implementation uses the two directed integer contributions inside each pair, with the factorial applied before division. Once frequencies are available it evaluates one term per unordered pair, retaining repeated frequencies for distinct centers. The cost of arithmetic with factorial-sized integers is separate from the pair count.

### Exact means without computing a factorial

For a list of positive frequencies ns, compute D = `profileDen ns` and P = `meanNumerator ns`. The expected grouping cost is P/D. The denominator is the least common multiple of the sums of sizes of pairs of distinct centers. It defaults to one if there are fewer than two centers. Repeated frequencies remain separate entries.

For three centers with 1,000 records each, the calculation returns 11,994,000 / 2,000 = 5,997. The fraction need not be reduced. Theorem `shuffle_mean_fraction` certifies that D is positive and that multiplying P by the number of shuffles gives D times the total cost over all labeled shuffles. Factorials occur in the specification and proof only. The denominator can still grow with the number of distinct pair sums.

### Reducing each pair first

The two directions for frequencies m and n contribute a combined fraction 2mn/(m+n). Divide the denominator by gcd(m+n, 2mn) before combining it with the other denominators. Theorem `reducedDen_dvd` proves that this common denominator divides the earlier one. Theorem `reduced_fraction` certifies the exact mean as `reducedNumerator ns` divided by `reducedDen ns` for positive frequencies.

Three groups of 1,000 records now give 5,997/1. Reducing individual terms need not produce a final fraction in lowest terms. With frequencies 1, 1, 3 the two contributions of 3/2 sum to 3, so the common denominator is 2 even though the full mean is 6.

### The final fraction in lowest terms

Use `exactMean ns` to cancel the greatest common divisor of the accumulated numerator and denominator. For the empty profile this returns 0/1. For frequencies 1, 1, 3 it turns 12/2 into 6/1. For 2, 1, 1 it returns 14/3.

Theorem `mean_representation` characterizes all natural-number solutions to the cross-multiplied mean equation. If the returned pair is (p, q), the solutions are exactly (kp, kq). A positive denominator forces k to be positive. Theorem `mean_minimal` gives the least possible denominator, and `mean_integral` proves that this denominator is one exactly when the shuffle count divides the total comparison cost.

### Replicating every record

Multiply all positive frequencies by the same positive integer k. Each pair contribution scales by k, while the number g of occupied centers stays fixed. If the original mean is M, the new mean is k(M+g)−g. For frequencies 2, 1, 1 the mean is 14/3. Doubling gives 37/3, and tripling gives 20.

Theorem `replicate_denominator` characterizes every multiple of the new denominator. For an original reduced denominator q, the new denominator divides t exactly when q divides tk. Theorem `replication_formula` gives the new denominator explicitly as q/gcd(k,q). Taking t = 1 gives `replicate_integral`. The theorem `least_integral_multiplier` shows that q itself is the smallest positive replication factor giving an integer mean. The result includes the empty profile.

### Holding one frequency fixed

For two positive frequencies m and n, the only potentially fractional term in the mean is 2mn/(m+n). Adding 2m² to its numerator gives 2m(m+n), so the integrality test is equivalent to asking whether m+n divides 2m². Theorem `partner_criterion` connects this test directly to the reduced denominator returned by Lean.

For m = 6, take the positive divisors of 72 greater than 6 and subtract 6. The result is 2, 3, 6, 12, 18, 30 and 66. Theorems `partner_bound` and `largest_partner` show that the maximum is always 2m²−m. If the second frequency starts at n and only that center is replicated, every successful multiplier k satisfies k ≤ ⌊(2m²−m)/n⌋. The function `integralPartners` scans the full bounded range.

### When two classes cancel a denominator

Suppose r centers each have m records and s centers each have n records, with m and n positive. The base term and every within-class contribution are integers. The rs cross-class pairs each contribute 2mn/(m+n). Let q be the denominator of this fraction in lowest terms. Theorem `class_integrality` proves that the overall mean is integral exactly when q divides rs. The stronger `class_denominator_test` characterizes all multiples of the resulting denominator. For nonempty classes, `class_denominator` gives that denominator as q/gcd(rs,q).

For m = 2 and n = 3, each cross-class pair contributes 12/5. With two centers of each kind there are four cross pairs and the denominator stays 5. With five centers of the first kind and one of the second, the five cross pairs contribute 12 in total. The result also covers an empty class, when no fractional cross terms occur.

### How many centers must be added?

Fix positive frequencies m and n and a first class of size r. Write q for the reduced denominator of 2mn/(m+n). The least positive size of the second class giving an integral mean is p = q/gcd(r,q). Theorem `all_class_periods` shows that a shift preserves the answer for every starting size exactly when it is a multiple of p.

For a second class of size s, `addCenters` returns the smallest nonnegative addition t that gives an integral mean. It is zero at a multiple of p and otherwise equals p − (s mod p). Theorem `all_additions` gives the entire list of solutions t + kp for natural k. Each extra center brings n records. For m = 2, n = 3, r = 2 and s = 7, the valid additions are 3, 8, 13 and so on. The smallest adds nine records.

### Reproduce the baseline

The eight main modules, [31 subject entries](Atlas/Areas.lean) and Atlas.lean contain 16,333 nonblank lines and 1,676 theorem declarations including private lemmas.

```sh
lake build
grep -h . Atlas/*.lean Atlas.lean | wc -l
grep -hE '^(private )?theorem ' Atlas/*.lean Atlas.lean | wc -l
```
