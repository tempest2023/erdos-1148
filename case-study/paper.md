---
title: "From Proof Search to Lean Verification: Human–AI Collaboration on Erdős Problem 1148"
author: Tao REN
affiliation: AI Researcher
email: tempest.ren@rein-protocol.org
date: November 2026
abstract: |
  How does a proof search recover when it has proved a statement about almost every integer and must still prove one about every sufficiently large integer? We reconstruct one such search from the original interaction between a human researcher and GPT-6.2 Astra in T3 Code. A dedicated proof session received the problem and instructions to work offline with local Lean and mathlib. A coordinating session subsequently supplied mathematical proposals, including the two-digit continued-fraction target. The proof session found a counting contradiction and translated it into an unconditional Lean theorem. Two human requests to explain the gap between the manuscript and the compiled result expose distinct stages of incomplete formalization. Across the recorded proof-session work through typesetting, 606 model responses accounted for 85.45 million tokens, including 83.13 million cached input tokens. A later audit replayed the final theorem from an empty Lean environment. This is a retrospective case study of one collaboration. The coordinator had seen a description of the public proof before the offline session began, which limits claims about independence across the whole system.
---

# The representation problem and its verification

The proof assistant first reported a complete written argument. When the author later asked what Lean had verified, the assistant could exhibit only an implication with an unproved hypothesis. By the end of the search it reported a theorem with that hypothesis discharged. These three reports mark the stages examined here.

Erdős Problem 1148 (Bloom, n.d.) asks whether there exists an integer $N$ such that every integer $n\ge N$ admits integers $x,y,z$ satisfying
$$n=x^2+y^2-z^2,\qquad \max(x^2,y^2,z^2)\le n.$$
The bound on the squares rules out some integers, including 6563. Chojecki (2026) had already proved the eventual assertion using a point-counting consequence of Duke's equidistribution theorem. The public Lean development also included an unconditional proof (Alexeev, 2026). This supplied a known mathematical destination for the experiment. The research question here is how a guided proof session reached it, which changes of direction mattered, and what its final certificate establishes.

The author redirected the search in natural language and asked the assistant to account for gaps between the manuscript and the strongest theorem that Lean had checked. The case includes substantial mathematical input from a second AI context. Describing every incoming prompt as a human insight would change the history of the proof.

# Protocol and evidence

The author requested a fresh GPT-6.2 Astra conversation with the problem statement and an offline constraint. The opening message prohibited web search, remote research services, downloads, consultation of prior solutions or formalizations of this problem, and reading other conversations. It allowed installed Lean and mathlib, required source and a self-contained paper, and asked for an explicit account of any gap. Here *offline* describes the research tools and source-access instructions in the designated session. The interaction used a model service. The record does not establish air-gapped inference.

There were two contexts. Before selecting the problem, the **coordinating context** retrieved the prize catalog and extracted the public Lean file's opening lines, imports, namespaces and theorem declarations. Those lines identify packet entropy and full support as the route to removing a Duke hypothesis. The **proof context** received the statement and the restrictions in its launch prompt. Messages carrying later suggestions arrived through T3 from the coordinator. The author asked about model memory. The proof assistant replied that it could not reliably recall a complete solution or the problem's public status. Self-report cannot identify training exposure. The resulting theorem has no dependency on the public proof. The record supports a separate derivation in the proof context, with methodological exposure in the upstream coordinator.

Our evidence consists of the original T3 messages, selected command activity, a per-response accounting summarized by turn and stage, the finished source, and a later kernel replay. The conversation remains private. We summarize the exchanges in English and report token counts by stage below. We identified transitions by changes in the mathematical statement claimed or checked, then compared the preceding instructions with the response. We distinguished direct web/mobile user messages from agent-originated messages delivered through T3. We could trace when a proposal reached the proof session even when its origin remained uncertain. User-facing messages were in Chinese.

# Three changes in the search

## Density one left the original question open

The proof session first fixed $x=\lfloor\sqrt n\rfloor$. The remainder $n-x^2$ can be a difference of two squares in three of the four residue classes modulo four. Varying $x$ covered more cases and bounded the number of exceptions up to $X$ by $O(X/(\log X)^2)$. The author still needed a proof for every sufficiently large integer. Even an infinite sequence of exceptions could satisfy that estimate. After the author authorized a change of direction, the coordinator asked the proof session to count solutions for each individual integer and to track the effect of square factors.

A search restricted to a small region of the quadratic surface could miss a valid representation. The example $271803=3\cdot301^2$ led the coordinator to propose a construction for integers $ds^2$, where $d$ is squarefree (no prime square divides it). The coordinator asked the proof session to check integrality and the bounds on all three squares. The eventual argument treats large $d$ by scaling a representation of $d$ by $s$. For each of the finitely many smaller $d$, a separate construction works above a threshold depending on $d$. Taking the largest of these thresholds covers all the remaining square classes.

## A failed converse helped select a useful target

Searching a single class of quadratic forms missed valid representations. Widening the search gave a criterion for representability but left open whether every sufficiently large integer satisfied it. The coordinator then proposed a sufficient condition for squarefree $d\equiv2,3\pmod4$. Consider the integral forms $Au^2-2Puv-Qv^2$ with $A,Q>0$, $P^2+AQ=d$ and $|A-Q|<2P$. Each triple $(A,P,Q)$ is a reduced state. Taking successive continued-fraction digits of the positive root of $Au^2-2Pu-Q=0$ moves through a cycle of these states. The coordinator supplied three candidate changes of basis and asked the proof session to check whether two consecutive digits equal to one would yield a bounded representation. It also asked whether a represented integer could miss this pair of digits in every cycle. The proof session verified the basis changes and found an example: $$6683=44^2+74^2-27^2.$$ Its enumeration found no adjacent ones in any reduced cycle for 6683. Thus the digit test could certify a representation even though some represented integers failed the test.

The proof session first established the digit condition for a family specified by three primes, with a threshold depending on those primes. When the author asked it to continue, the session proposed comparing two counts for the same $d$. Let $R(d)$ be the number of reduced states just defined. If every cycle avoids adjacent ones, the digits in both directions restrict the two roots of each form. Covering the possible root pairs by small boxes and bounding the number of forms in each box gives an upper bound proportional to $d^{1/2-\delta}$ for some fixed $\delta>0$. Counting solutions of quadratic congruences gives a lower bound proportional to $d^{1/2-\epsilon}$ for every fixed $\epsilon>0$ and all sufficiently large squarefree $d\equiv2,3\pmod4$. Taking $\epsilon<\delta$ makes the lower bound exceed the upper bound. Hence some cycle must contain adjacent ones. The coordinator had proposed the digit test. The proof session supplied the argument that forces it to succeed.

## The formalization changed the argument

When the author first asked how the written proof could be complete while Lean was unfinished, the assistant identified both counting bounds as outstanding. The author asked it to finish the formal proof. The written lower bound moved a marked vector along a cycle and estimated an area. For Lean, the proof session instead reduced the integral data by descent and assigned the inputs to finitely many labels. To recover a bound on the number of inputs, it also had to bound how many inputs could receive each label.

When the author asked a second time what Lean had proved, the assistant displayed a conditional theorem. Its conclusion, called `Statement` in the code, was the bounded representation asserted in the introduction. Its premise, `RootDensityAt 16384`, required sufficiently many solutions of $b^2\equiv d\pmod m$. More precisely, let $S_d(X)$ count these residue classes over positive moduli $m\le X$. For every sufficiently large squarefree $d\equiv2,3\pmod4$, the premise required some integer $T\ge1$ for which $S_d(dT^2)/(dT^2)\ge d^{-1/16384}$. Lean had checked the implication while this premise was still open.

The coordinator suggested first taking a limit for each fixed $d$, then proving an estimate valid across the family. The proof session obtained the fixed-parameter limit and used nonnegative coefficients of a power series to bound the residue. By fixing a possible exceptional character before varying $d$, it obtained one constant and one threshold valid throughout the family. This supplied the missing density estimate. The final Lean theorem asserts bounded representability for every sufficiently large integer without a density hypothesis.

# What the checks establish

The proof establishes that a threshold exists but gives no numerical value for it. In its discrete comparison, if every cycle avoids adjacent ones, the upper bound is $R(d)^{8192}\le d^{4095}$ while the lower bound gives the strict reverse inequality beyond a common threshold. The seven project modules compile under Lean 4.33.0. After the original session, a separate audit checked the correspondence with the natural-number formulation, including its use of truncated subtraction, recompiled the modules and replayed the final theorem's 68,759 dependent declarations in an empty environment. The resulting axiom set was `propext`, `Classical.choice`, and `Quot.sound`. The proof and build instructions are archived together (Ren, 2026). This later check was outside the offline research and its usage accounting.

The comparison with prior work also occurred separately from the proof-session derivation. To derive the qualitative two-digit hit from the equidistribution theorem of Einsiedler et al. (2012), take a small open neighborhood of the normalized golden-ratio form, whose positive root lies strictly between $3/2$ and $2$. The first two digits are then one. The present argument obtains a hit by counting states that could avoid the word. Both routes use arithmetic information about nearby pairs. The audit establishes which declarations the Lean proof uses. Comparing the two mathematical arguments requires examining how each establishes the occurrence of adjacent ones. An author's or a model's prior knowledge lies outside the scope of that check.

# Resource accounting

The local ledger covers 17 completed turns, from 27 November 2026 at 02:56 UTC through 28 November at 23:05 UTC, ending with the original LaTeX delivery. Its 606 response records include repeated cached context. They span pauses between turns and do not measure continuous accelerator time. The table groups turns by the work performed and totals the tokens in each group.

| Work in the proof session | Turns | Accounted tokens |
|:---|:---|---:|
| Mathematical search through the written proof | 1–2, 4–7, 9–12 | 26,785,214 |
| Discretizing the counts and proving the upper bound | 14 | 31,345,373 |
| Character means and the unconditional Lean conclusion | 16 | 23,663,041 |
| Questions about memory, usage and outstanding formal work | 3, 8, 13, 15 | 736,893 |
| Original typesetting and final recheck | 17 | 2,918,188 |
| **Total** | **1–17** | **85,448,709** |

Of the total, 83,125,120 were cached inputs, 1,867,508 uncached inputs and 456,081 outputs. Reasoning-output counts in the ledger are a subdivision of output. The two major implementation turns together account for 55,008,414 tokens, about 64.4 percent of the total. This measures traffic under this session's context-reuse pattern. Converting it to monetary cost, energy, or a ratio of human to machine effort would require other measurements. It excludes coordinating-context usage, the subsequent audit, later manuscript revisions and the present case study.

# Interpretation and limitations

Three features of the interaction are visible in the record. First, after the density-one estimate, the author asked for a proof covering every sufficiently large integer. Second, the coordinator supplied specific lemmas that the proof session could test. Third, the project kept finite evidence, a written proof, a conditional Lean implication and an unconditional theorem distinguishable. This last distinction allowed the human to direct substantial work to an obligation that a compilation status alone would have concealed.

The evidence is strongest for the sequence of interventions and the validity of the final artifact. It is weaker for causal comparisons. There was one successful trajectory, a selected known-solvable problem, no unguided control, no randomized intervention and no recorded denominator of comparable attempts. Neither a success rate nor a speedup can be inferred. A prospective replication could separate problem selection from mathematical steering, preserve the exact materials visible to each context and log each proposed lemma before verification. That design would make stronger claims about independence and attribution testable. In this case a researcher and coordinated model sessions carried a search from partial constructions to a separately checkable, unconditional proof, with a record of where crucial mathematical input entered and where verification still failed.

# Acknowledgments

The author thanks GPT-6.2 Astra for assistance with proof search, Lean formalization, and drafting this case study. The interaction record documents its contributions to individual steps.

# References

Boris Alexeev. 2026. [Unconditional completion of the Lean formalization of Erdős Problem 1148](https://github.com/plby/lean-proofs/blob/1268917deaaaa0d674f651287027baa26cea9920/src/latest/ErdosProblems/Erdos1148.lean). Lean source, revision 1268917.

Thomas F. Bloom. n.d. [Erdős Problem #1148](https://www.erdosproblems.com/1148).

Przemyslaw Chojecki. 2026. [Bounded representations by $x^2+y^2-z^2$](https://www.ulam.ai/research/erdos1148-full.pdf). Manuscript, March 16.

Manfred Einsiedler, Elon Lindenstrauss, Philippe Michel, and Akshay Venkatesh. 2012. [The distribution of closed geodesics on the modular surface, and Duke's theorem](https://doi.org/10.4171/LEM/58-3-2). *L’Enseignement Mathématique*, 58(3/4):249–313.

Tao Ren. 2026. [Bounded representations by three signed squares and the continued fractions of real quadratic forms](https://github.com/tempest2023/erdos-1148/tree/85598c834e6d1a2de10160a039a8f4bb27252741). Manuscript and Lean source, revision 85598c8.
