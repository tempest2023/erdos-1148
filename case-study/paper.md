---
title: "From Proof Search to Lean Verification: Human–AI Collaboration on Erdős Problem 1148"
author: Tao REN
affiliation: AI Research, Rein Protocol Foundation
email: tempest.ren@rein-protocol.org
date: November 2026
abstract: |
  How does a proof search recover when it has proved a statement about almost every integer and must still prove one about every sufficiently large integer? We reconstruct one such search from the original interaction between a human researcher and GPT-6.2 Astra in T3 Code. A dedicated proof session received the problem and instructions to work offline with local Lean and mathlib. A coordinating session subsequently supplied mathematical proposals, including the two-digit continued-fraction target. The proof session found a counting contradiction and translated it into an unconditional Lean theorem. Two human requests to explain the gap between the manuscript and the compiled result expose distinct stages of incomplete formalization. Across the recorded proof-session work through typesetting, 606 model responses accounted for 85.45 million tokens, including 83.13 million cached input tokens. A later audit replayed the final theorem from an empty Lean environment. This is a retrospective case study of one collaboration. The coordinator had seen a description of the public proof before the offline session began, which limits claims about independence across the whole system.
---

# A problem with two finish lines

At message 500 the assistant reported a complete mathematical argument. At message 808, hundreds of interaction items later, the strongest compiled implication still had a hypothesis. At message 1007 the assistant first reported that the unconditional theorem had passed Lean. All three reports concerned exactly the same goal. What changed between them was the evidence available for crossing each finish line.

Erdős Problem 1148 (Bloom, n.d.) asks whether there exists an integer $N$ such that every integer $n\ge N$ admits integers $x,y,z$ satisfying
$$n=x^2+y^2-z^2,\qquad \max(x^2,y^2,z^2)\le n.$$
The bound on the squares rules out some integers, including 6563. Chojecki (2026) had already proved the eventual assertion using a point-counting consequence of Duke's equidistribution theorem. The public Lean development also included an unconditional proof (Alexeev, 2026). This supplied a known mathematical destination for the experiment. The research question here is how a guided proof session reached it, which changes of direction mattered, and what its final certificate establishes.

The author redirected the search in natural language and asked the assistant to account for gaps between the manuscript and the strongest theorem that Lean had checked. The case includes substantial mathematical input from a second AI context. Describing every incoming prompt as a human insight would change the history of the proof.

# Protocol and evidence

The author requested a fresh GPT-6.2 Astra conversation with the problem statement and an offline constraint. The opening message at P0 prohibited web search, remote research services, downloads, consultation of prior solutions or formalizations of this problem, and reading other conversations. It allowed installed Lean and mathlib, required source and a self-contained paper, and asked for an explicit account of any gap. Here *offline* describes the research tools and source-access instructions in the designated session. The interaction used a model service. The record does not establish air-gapped inference.

There were two contexts. Before selecting the problem, the **coordinating context** retrieved the prize catalog and extracted the public Lean file's opening lines, imports, namespaces and theorem declarations. Those lines identify packet entropy and full support as the route to removing a Duke hypothesis. The **proof context** received the statement and the restrictions in its launch prompt. Messages carrying later suggestions arrived through T3 from the coordinator. At positions 35–36 the author asked about model memory. The proof assistant replied that it could not reliably recall a complete solution or the problem's public status. Self-report cannot identify training exposure. The resulting theorem has no dependency on the public proof. The record supports a separate derivation in the proof context, with methodological exposure in the upstream coordinator.

Our evidence consists of the original T3 messages, selected command activity, a per-response accounting summarized by turn and stage, the finished source, and a later kernel replay. Numbers prefixed by P below are positions in the proof conversation. Tool actions also occupy positions in that sequence. The conversation remains private. The accompanying ledger reports usage by turn. We identified transitions by changes in the mathematical statement claimed or checked, then compared the preceding instructions with the response. We distinguished direct web/mobile user messages from agent-originated messages delivered through T3. We could trace when a proposal reached the proof session even when its origin remained uncertain. User-facing messages were in Chinese. The descriptions below are English paraphrases.

# Three changes in the search

## Density one left the original question open

The first construction chose $x=\lfloor\sqrt n\rfloor$. This choice covered three of the four residue classes. Moving the square introduced prime constraints in the remaining cases. The estimated number of exceptions up to $X$ fell to $O(X/(\log X)^2)$. An infinite sparse sequence of failures is compatible with that estimate. The answer at P36 correctly retained this obstruction. When the author authorized a change of direction, the coordinator asked at P38 for a pointwise count of solutions on the rescaled quadratic surface and for explicit attention to square factors.

A narrow target on that surface could miss even when a valid representation existed. The case $271803=3\cdot301^2$ made square factors an operational concern. At P58 an incoming coordinator message supplied a candidate matrix construction for large multiples $ds^2$ with $d$ fixed. It asked the proof session to check integrality and bounds. The eventual formal argument handles large squarefree kernels by scaling their representations and takes a maximum of finitely many thresholds for small kernels. This step changes the domain of the remaining search while preserving the quantifier on *all* sufficiently large integers.

## A failed converse helped select a useful target

Searching a single class of forms excluded valid representations. At P200 a wider modular window produced an equivalence, but the existence of a hit for each discriminant remained open. At P319 the coordinating context proposed using integral changes of basis to obtain a representation whenever two consecutive continued-fraction digits equal one. The prompt supplied the three candidate bases, the parity checks to perform, and the instruction to look for represented integers whose cycles avoid the word. The proof session checked the basis changes and at P341 exhibited the representation
$$6683=44^2+74^2-27^2.$$
Its exact enumeration found no adjacent ones in the reduced cycles for that parameter. The identity proves representability. The exhaustive search shows that the two-digit condition can fail for a represented integer.

At P423 the proof session obtained a hit for sufficiently large parameters splitting at three prescribed primes. Its threshold depended on that choice. The author asked the session to continue at P425. At P454 it proposed comparing two counts. Write $R(d)$ for the total number of reduced states of discriminant $4d$. If all cycles avoid the word, both continued-fraction endpoints are constrained. Covering the surviving endpoint pairs and bounding close pairs of forms at fixed mixed trace gives a power saving below $d^{1/2}$. Counting roots of quadratic congruences yields, for each sufficiently large relevant $d$, a lower bound of size $d^{1/2-\epsilon}$ for any fixed positive $\epsilon$ in the manuscript. The contradiction concerns the same $d$ and the same $R(d)$. It avoids the earlier need to select three small primes that work uniformly. This comparison appears in the proof session after the word target had already been supplied to it.

## The formalization changed the argument

At P502 the author asked how the written proof could be complete while Lean was unfinished. The response at P503 identified both bounds as missing formal work. At P505 the author explicitly requested completion. The written root count moved a marked vector along a cycle and estimated an area. At P530 and P590 the proof session developed a different argument for Lean. It reduced integral data by descent and counted finite slots. The slots needed a bound on how many input roots could share one label. A count of available labels alone would have been insufficient.

By P808 the program proved `RootDensityAt 16384 → Statement`. Its axiom list could be clean even if nobody had proved the premise. When the author asked again at P810, the assistant showed this implication in its reply at P811. The coordinator at P813 suggested expressing the root count through a square-supported convolution, taking a limit separately for each discriminant and proving a lower estimate uniform over discriminants. The proof session reported the fixed-parameter limit at P924 and a residue estimate from nonnegative coefficients on a complex disk at P983. Fixing a possible exceptional character *before* varying the discriminant allowed one constant and one threshold for the whole family. The final type at P1007 carries no density parameter. Asking for the type of the strongest theorem let the author see which premise still needed a proof.

# What the checks establish

The final proof gives existence of a threshold without computing it. In its discrete comparison, a missed word gives $R(d)^{8192}\le d^{4095}$ while the lower bound gives the strict reverse inequality beyond a common threshold. The seven project modules compile under Lean 4.33.0. After the original session, an independent audit checked the correspondence with the natural-number formulation, including its use of truncated subtraction, recompiled the modules and replayed the final theorem's 68,759 dependent declarations in an empty environment. The resulting axiom set was `propext`, `Classical.choice`, and `Quot.sound`. The proof and build instructions are archived together (Ren, 2026). This later check was outside the offline research and its usage accounting.

The comparison with prior work also occurred separately from the proof-session derivation. To derive the qualitative two-digit hit from the equidistribution theorem of Einsiedler et al. (2012), take a small open neighborhood of the normalized golden-ratio form, whose positive root lies strictly between $3/2$ and $2$. The first two digits are then one. The present argument obtains a hit by counting states that could avoid the word. Both routes use arithmetic information about nearby pairs. Thus there is a substantive difference of proof strategy alongside a recognizable mathematical relationship. A theorem dependency audit tests the former at the level of formal imports and proof terms. An author's or a model's prior knowledge lies outside the scope of that check.

# Resource accounting

The local ledger covers 17 completed turns, from 27 November 2026 at 02:56 UTC through 28 November at 23:05 UTC, ending with the original LaTeX delivery. Its 606 response records include repeated cached context. They span pauses between turns and do not measure continuous accelerator time. Summing the stage rows gives the following disjoint groups.

| Work in the proof session | Turns | Accounted tokens |
|:---|:---|---:|
| Mathematical search through the written proof | 1–2, 4–7, 9–12 | 26,785,214 |
| Discretizing the counts and proving the upper bound | 14 | 31,345,373 |
| Character means and the unconditional Lean conclusion | 16 | 23,663,041 |
| Questions about memory, usage and outstanding formal work | 3, 8, 13, 15 | 736,893 |
| Original typesetting and final recheck | 17 | 2,918,188 |
| **Total** | **1–17** | **85,448,709** |

Of the total, 83,125,120 were cached inputs, 1,867,508 uncached inputs and 456,081 outputs. Reasoning-output counts in the ledger are a subdivision of output. The two major implementation turns together account for 55,008,414 tokens, about 64.4 percent of the total. This measures traffic under this session's context-reuse pattern. Converting it to monetary cost, energy, or a ratio of human to machine effort would require other measurements. It excludes coordinating-context usage, the subsequent audit, later manuscript revisions and the present case study. The accompanying usage.csv preserves the stage breakdown, timestamps and component counts.

# Interpretation and limitations

Three features appear consequential in this trajectory. First, the operator continued to demand the original quantifier after a density-one result. Second, the coordinator supplied specific lemmas that the proof session could test. Third, the project kept finite evidence, a written proof, a conditional Lean implication and an unconditional theorem distinguishable. This last distinction allowed the human to direct substantial work to an obligation that a compilation status alone would have concealed.

The evidence is strongest for the sequence of interventions and the validity of the final artifact. It is weaker for causal comparisons. There was one successful trajectory, a selected known-solvable problem, no unguided control, no randomized intervention and no recorded denominator of comparable attempts. Neither a success rate nor a speedup can be inferred. A prospective replication could separate problem selection from mathematical steering, preserve the exact materials visible to each context and log each proposed lemma before verification. That design would make stronger claims about independence and attribution testable. In this case a researcher and coordinated model sessions carried a search from partial constructions to a separately checkable, unconditional proof, with a record of where crucial mathematical input entered and where verification still failed.

# Acknowledgments

The author thanks GPT-6.2 Astra for assistance with proof search, Lean formalization, and drafting this case study. The interaction record documents its contributions to individual steps.

# References

Boris Alexeev. 2026. [Unconditional completion of the Lean formalization of Erdős Problem 1148](https://github.com/plby/lean-proofs/blob/1268917deaaaa0d674f651287027baa26cea9920/src/latest/ErdosProblems/Erdos1148.lean). Lean source, revision 1268917.

Thomas F. Bloom. n.d. [Erdős Problem #1148](https://www.erdosproblems.com/1148).

Przemyslaw Chojecki. 2026. [Bounded representations by $x^2+y^2-z^2$](https://www.ulam.ai/research/erdos1148-full.pdf). Manuscript, March 16.

Manfred Einsiedler, Elon Lindenstrauss, Philippe Michel, and Akshay Venkatesh. 2012. [The distribution of closed geodesics on the modular surface, and Duke's theorem](https://doi.org/10.4171/LEM/58-3-2). *L’Enseignement Mathématique*, 58(3/4):249–313.

Tao Ren. 2026. [Bounded representations by three signed squares and the continued fractions of real quadratic forms](https://github.com/tempest2023/erdos-1148/tree/85598c834e6d1a2de10160a039a8f4bb27252741). Manuscript and Lean source, revision 85598c8.
