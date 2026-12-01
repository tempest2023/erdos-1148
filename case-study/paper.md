---
title: "Why Was the Lean Proof Still Unfinished? Two Exchanges in AI-Assisted Mathematics"
author: Tao REN
affiliation: AI Researcher
email: tempest.ren@rein-protocol.org
date: November 2026
bibliography: references.bib
abstract: |
  A researcher supervising an AI-assisted proof twice asked why the written proof was complete while its Lean formalization remained unfinished. In both cases the model had already disclosed the gap. What did the questions accomplish? We examine the preceding reports, the researcher's questions, the replies, and the next work orders in a 17-turn record of work on Erdős Problem 1148. The first reply located two missing estimates in the written argument and explained which parts Lean already checked. The second explained why a single remaining hypothesis carried a substantial mathematical obligation. The same three foundational axioms appeared in checks of both conditional and unconditional theorems. The difference was visible in their statements. A final exchange about the mathematics, the code, and the typeset paper shows how the researcher distinguished three deliverables even after the theorem was complete. This case identifies information a proof interface could preserve across handoffs: the requested claim, the checked declaration, and a mathematical explanation of any assumptions that still separate them.
---

# A successful check, twice

At the end of a work session on Erdős Problem 1148, a model reported that its Lean file had compiled with exit code zero. It also named two estimates that still needed proofs. Hours later it reported another successful build, now with just one mathematical hypothesis separating the compiled theorem from the requested result. On both occasions the researcher came back with essentially the same question. First, “Why is the proof on paper finished, but the formal proof in Lean unfinished?” Then, “Why is the paper proof already finished, but the corresponding Lean code *still* unfinished?” The word *still* matters. Between the questions, the model had done the work the researcher had asked it to continue. How much closer had that work brought the project to completion?

This paper studies what the answers made available to the researcher at those two moments. In the first, the useful answer was a map from the steps in a written argument to the steps Lean had checked. In the second, it was an explanation of the mathematical work contained in one surviving assumption. In both cases the report preceding the question had been accurate. This makes the exchanges informative for designers of AI systems that report progress on a user's behalf: improving the accuracy of a status message alone would have left the same questions available to ask.

Lean checks whether a proof establishes its declared statement. A file can compile while proving “if $P$, then $Q$,” even when the user requested $Q$ and establishing $P$ is the hardest part of the problem. The type of the theorem records that obligation. A check of the axioms tells a different part of the story: an assumption supplied as an argument to a theorem need not introduce an axiom at all. These distinctions let us compare what the researcher was told with evidence external to the model's explanation.

# Case and method

**Task and participants.** One researcher, the author, commissioned a written proof and a locally checked Lean proof of the following statement. Every sufficiently large integer $n$ can be written as $x^2+y^2-z^2$, with $x,y,z$ integers and each square at most $n$. “Sufficiently large” permits only finitely many exceptions. The question had already been answered affirmatively by Chojecki, and an unconditional Lean proof was publicly available ([Bloom, n.d.](#ref-bloom1148); [Chojecki, 2026](#ref-chojecki2026); [Alexeev, 2026](#ref-alexeev2026)). The known result supplied a fixed destination against which to assess the scope of a declaration.

The researcher worked in Chinese with GPT-6.2 Astra in T3 Code. A coordinating model session sent a dedicated proof session the problem, a request to report any unfinished steps, and instructions to work with local Lean and mathlib. The proof session could write files, run the compiler, and return explanations and links. It was instructed to avoid web searches, downloads, and prior solutions. The coordinator had already inspected the public proof's opening material and theorem declarations, and later supplied specific proposals, including a condition involving two consecutive continued-fraction digits equal to one. The proof session developed a counting argument around that condition. The record identifies who delivered a suggestion. It cannot establish that the suggestion arose independently of prior exposure. The offline restriction concerned the proof session's research tools; inference used a model service.

**Selection and analysis.** This is a retrospective, participant-authored case. The corpus runs from the initial assignment on 27 November 2026 through delivery of the typeset paper on 28 November, in UTC. A turn is one completed run in the proof session, which can contain many model responses. We examined the initiating messages and closing reports across all 17 turns. We selected every direct question from the researcher asking why the written proof was complete while its formalization remained incomplete. Two met that criterion, at turns 13 and 15. The request for final confirmation at turn 17 is retained as a comparison. Earlier requests to continue the mathematics, a question about model memory, and a token query served other purposes. The criterion was set retrospectively and selects for the distinction under study.

For each selected exchange we aligned four items in time: the previous closing report, the direct question, the answer, and the next instruction. We checked the named declarations against source and compared the reports with timestamped tool output. We also looked for what the previous report had *already* disclosed. Without that last comparison, a plausible but mistaken reading would credit the question with uncovering a hidden assumption. We attribute direct human messages and coordinator-delivered messages separately. The extracts below reproduce short contiguous passages in Chinese with English translations. Times are from the local session record, to the minute, in UTC on 28 November. Formatting emphasis and local file paths are omitted. Source links point to a fixed revision of the finished development. The timestamps describe the historical run; those links alone cannot date an intermediate result.

# Two questions, two explanations

## The first question located the missing work

**What the researcher had already been told.** At 00:56, the turn 12 report opened with “原命题的纸面证明已完成，完整的 Lean 形式化仍未完成。” (“The paper proof of the original statement is complete; the full Lean formalization is still incomplete.”) It named both missing estimates. They bound the same count from opposite sides. If a particular pattern never occurs, the count must be small. A separate argument says the count must be large. For sufficiently large parameters these conclusions are incompatible. Lean had checked how to derive the target from the two bounds, along with some ingredients of the bounds. At 00:56 the tool record already showed an axiom audit for the conditional declaration. [Declaration with both bounds](https://github.com/tempest2023/erdos-1148/blob/85598c834e6d1a2de10160a039a8f4bb27252741/Erdos1148.lean#L2344).

> **Researcher, turn 13, 08:42.** “为什么纸面证明完成了，但是 lean 的形式化证明没有完成呢？”<br>
> “Why is the proof on paper finished, but the formal proof in Lean unfinished?”

> **Proof session, 08:42.** “源码把两个估计明确列为定理的参数。”<br>
> “The source code explicitly lists the two estimates as parameters of the theorem.”

The answer traced the upper estimate from matrix identities that already had proofs to a covering and counting argument still missing from Lean. For the lower estimate it identified a separate argument about congruence roots and quadratic characters. The useful distinction for the researcher was that another successful compiler run on the same file would check exactly the same implication. Moving forward required writing proofs of both estimates or finding another route to the target.

**What followed.** At 08:43 the researcher wrote “把 lean 的形式化证明也完成” (“Finish the formal proof in Lean as well”). Turn 14 produced a checked upper bound. It also changed how the lower-bound argument was approached: a written area estimate gave way to counting finitely coded objects and bounding how many could share a code. The sequence establishes a request followed by specific work. It does not tell us what the model would have accomplished without that request.

## The second question made one hypothesis intelligible

**What had changed.** At 09:49 the turn 14 report opened with “完整原命题的 Lean 证明仍未完成。” (“The Lean proof of the full original statement is still incomplete.”) It explicitly displayed the implication `RootDensityAt 16384 → Statement` and linked to its source. This was tangible progress. One side of the counting contradiction now had an unconditional proof. The remaining premise compressed a family of lower bounds into one name. The tool record contains the declaration at 09:44 and an axiom audit under its name in the same minute. [Declaration with the density premise](https://github.com/tempest2023/erdos-1148/blob/85598c834e6d1a2de10160a039a8f4bb27252741/Erdos1148.lean#L6194).

> **Researcher, turn 15, 22:00.** “为什么纸面证明已经完成，但对应的 lean code 依然没有完成？”<br>
> “Why is the paper proof already finished, but the corresponding Lean code still unfinished?”

> **Proof session, 22:00.** “上一次交付的是从一个密度下界推出原命题的机器证明，这个下界本身还只有纸面推导。”<br>
> “The previous delivery was a machine proof deriving the original statement from a density lower bound. The bound itself still had only a derivation on paper.”

Why could one line stand for so much work? Imagine proving that every member of a sequence is positive. Each value might still be too small to satisfy the lower bound needed at that index. Here the argument needed one rate of decay that worked across a family of discriminants. Checking the local counts for individual prime powers did not establish that uniform estimate. The 09:49 report had already stated the formula and named the remaining steps. The reply at 22:00 explained *why* separate positivity results could all hold while the proof still fell short. It did so without adding a new theorem.

**Who directed the next step.** At 22:19 a message from the coordinating model proposed first taking a limit for each fixed discriminant and then proving a bound across the family. The user had asked for an explanation in the proof session; the mathematical proposal that followed arrived from the coordinator. At 22:56 tool output displayed the final declaration and its axiom list. The turn 16 report at 22:59 linked the unconditional theorem to the original quantifiers. The final source takes a route through `arbitrary_scale_density`; describing it as simply supplying an argument to the earlier declaration would conceal a change in the proof. [Final proof and expanded target check](https://github.com/tempest2023/erdos-1148/blob/85598c834e6d1a2de10160a039a8f4bb27252741/Erdos1148Proof.lean#L187).

## A third question tested the interpretation

At 23:01 the researcher asked, “Lean Code 也成功通过，对应的证明 latex 论文也完成了吗” (“Did the Lean code pass as well, and is the corresponding LaTeX paper finished too?”). This was part of a longer message confirming the mathematical result. The proof session reported at 23:05 that it had rechecked the seven modules and supplied the typeset paper. Its previous manuscript delivery had been in Markdown.

This last exchange is evidence against treating every repeated question as a response to a defective progress report. By then the formal target had been reached, and the researcher was checking the state of three deliverables. Across the earlier exchanges, the record likewise establishes what the researcher requested and what distinctions the replies offered. It gives no direct measure of confusion, distrust, or a change of belief.

# What a collaborator could inspect

The following three types abbreviate the declarations at successive handoffs. Here $Q$ denotes the user's full target. A premise to the left of an arrow is work a caller must supply. Lean accepted all three declarations.

| Turn | What the declaration establishes | What remained for the task |
|:---|:---|:---|
| 12 | Lower bound → upper bound → $Q$ | Supply proofs of both estimates. |
| 14 | Root-density bound → $Q$ | Establish sufficient density uniformly across the family. |
| 16 | $Q$ | The requested mathematical statement has a proof term. Typesetting was checked separately. |

All three audits listed `propext`, `Classical.choice`, and `Quot.sound`. The identical lists are compatible with the three different states in the table. For the conditional declarations, Lean checked a function that takes proofs of the premises as inputs. Those inputs do not become foundational axioms. A supervisor reading only the build outcome and axiom list would therefore receive the same signals at precisely the moments when the researcher had materially different decisions to make. For this revision we compared the quantified goal and the three square bounds with the problem statement, rebuilt all seven project modules from the archived source in a clean directory using the pinned dependencies, and replayed each module with Lean 4.33.0. The check produced the archived transcript byte for byte. This retrospective build confirms the final artifact; the dated reports and tool outputs establish the sequence of earlier states. The artifact's [definitions of the target](https://github.com/tempest2023/erdos-1148/blob/85598c834e6d1a2de10160a039a8f4bb27252741/Erdos1148.lean#L5) and its [verification transcript](https://github.com/tempest2023/erdos-1148/blob/85598c834e6d1a2de10160a039a8f4bb27252741/lean-check.txt) allow readers to inspect the end state ([Ren, 2026](#ref-ren2026)).

# Implications for human–AI proof work

**Preserve what changed between runs.** Shi and colleagues observed 30 Rocq and Lean users adapting their work to proof-assistant feedback ([Shi et al., 2025](#ref-shi2025)). In this case a model operated the proof assistant, while the person allocating further work encountered its feedback through reports separated by hours. At the second handoff the useful comparison was quite small: the upper bound now had a proof, the density estimate still entered as an argument, and the requested target had stayed the same. A proof interface could retain the requested target beside the previous and current checked types, each linked to the relevant source revision. Other goals or exploratory lemmas could still be displayed without making them the unit of progress for the original request.

**Explain the assumption at the level of the next decision.** Barke and colleagues describe programmers inspecting suggestions closely when trying to understand unfamiliar code ([Barke et al., 2023](#ref-barke2023)). Our case adds a concrete difficulty for formal code. Even the evaluator's strongest positive signal, successful checking, can apply to a weaker statement than the user requested. At turn 14 a line explaining that the lower bound must hold at one rate across a family would complement the signature. A living proof blueprint such as MathCoPilot's offers a place to attach that explanation to the relevant node ([Zhang et al., 2026](#ref-zhang2026)). An interface could derive the signature from the artifact and label the natural-language account as the model's interpretation. Mapping arbitrary user prose to a Lean target would still require human judgment; in this case an explicit target was already available.

**Keep a proposal's source with the handoff.** The researcher authorized further work at 08:43. The coordinator later supplied a mathematical approach. Both messages steered the proof session, but crediting them to one human speaker would misdescribe the work. The First Proof project pairs system logs with solutions and referee reports so that readers can inspect evidence behind retrospective evaluations ([Abouzaid et al., 2026](#ref-abouzaid2026)). For a live collaborator here, a smaller intervention would be to preserve who sent a proposed lemma and which declaration subsequently used or superseded it. Provenance of a message can be recorded even when authorship of its underlying idea remains uncertain.

These are design proposals. A focused evaluation could give Lean readers the three historical handoffs in counterbalanced versions: the original reports or the same reports with linked before-and-after declarations and an explanation of each open assumption. Readers could identify the strongest certified claim and choose the next necessary action. Correct answers can be keyed to the archived declarations. The present study has no measurements of how either interface would perform.

# Scope and access to evidence

The researcher selected a successful case, participated in it, and helped prepare the account. This position gives access to the original exchanges and also favors a coherent retrospective explanation. We used the reports *before* the questions and the final confirmation as checks on that interpretation. A researcher might have asked the same questions to elicit a plain-language briefing or to document the project. The messages alone cannot distinguish those motives. There were no interviews, comparison group, independent coding, or denominator of attempted problems. The findings concern the work these explanations performed in this interaction. General claims about how frequently users need such explanations, the model's mathematical independence, and gains in productivity require different evidence.

The accompanying [evidence file](evidence.csv) contains 17 timestamped excerpts from turns 12–17, including tool output for each of the three theorem states. It preserves the Chinese text of the selected message passages and gives English translations. The paper quotes the participating researcher's own messages and model replies. The underlying private session also contains tool traces and local workspace details. Readers can inspect the bilingual excerpts, UTC event order, linked declarations, public verification transcript, and accompanying turn-level usage ledger. They can evaluate the quoted exchanges and the formal distinctions, but cannot independently recode every message from these materials. The researcher used GPT-6.2 Astra in proof search, Lean formalization, reconstruction of the interaction, translation of excerpts, and drafting and revising this account.

# Conclusion

The researcher asked nearly the same question twice and received different, appropriate answers. At the first handoff, two central parts of the written argument needed formal proofs. At the next, a successfully checked theorem still required one premise whose uniformity carried much of the mathematics. Both reports had disclosed their limits. What the follow-up explanations supplied was a way to connect those accurately reported limits to the work left to do.

# Appendix. Resource accounting

The accompanying [usage ledger](usage.csv) covers 17 completed proof-session turns, from 02:56 UTC on 27 November to 23:05 UTC on 28 November 2026. Its 28 rows group 606 model responses by turn and work stage. They total 85,448,709 tokens: 83,125,120 cached input, 1,867,508 uncached input, and 456,081 output. The output total includes reasoning output. The ledger excludes the coordinator, later audits, and manuscript revision. These counts describe recorded model traffic; the wall-clock intervals include pauses between turns and do not estimate human labor or compute time.

# References

<a id="ref-abouzaid2026"></a>

Mohammed Abouzaid, Nikhil Srivastava, Rachel Ward, Lauren Williams. 2026. [First proof second batch](https://arxiv.org/abs/2606.18119). arXiv:2606.18119.

<a id="ref-alexeev2026"></a>

Boris Alexeev. 2026. [Unconditional completion of the Lean formalization of Erdős problem 1148](https://github.com/plby/lean-proofs/blob/1268917deaaaa0d674f651287027baa26cea9920/src/latest/ErdosProblems/Erdos1148.lean). Lean source, revision 1268917.

<a id="ref-barke2023"></a>

Shraddha Barke, Michael B. James, Nadia Polikarpova. 2023. [Grounded copilot: How programmers interact with code-generating models](https://doi.org/10.1145/3586030). Proceedings of the ACM on Programming Languages.

<a id="ref-bloom1148"></a>

Thomas F. Bloom. n.d. [Erdős problem #1148](https://www.erdosproblems.com/1148).

<a id="ref-chojecki2026"></a>

Przemyslaw Chojecki. 2026. [Bounded representations by $x^2+y^2-z^2$](https://www.ulam.ai/research/erdos1148-full.pdf). Manuscript, March 16.

<a id="ref-ren2026"></a>

Tao Ren. 2026. [Bounded representations by three signed squares and the continued fractions of real quadratic forms](https://github.com/tempest2023/erdos-1148/tree/85598c834e6d1a2de10160a039a8f4bb27252741). Manuscript and Lean source, revision 85598c8.

<a id="ref-shi2025"></a>

Jessica Shi, Cassia Torczon, Harrison Goldstein, Benjamin C. Pierce, Andrew Head. 2025. [QED in context: An observation study of proof assistant users](https://doi.org/10.1145/3720426). Proceedings of the ACM on Programming Languages.

<a id="ref-zhang2026"></a>

Junjie Zhang, Jiayu Liu, Wenbin Liu, Zhenya Huang, Doudou Wang, Yan Jiang, Leiye Xu, Tao Xiong, Wen Huang, Qi Liu, Guoping Hu, Enhong Chen, Mengping Zhang, Xiangdong Ye. 2026. [MathCoPilot: An interactive system for human-AI symbiotic paradigm of mathematical research](https://arxiv.org/abs/2607.14582). arXiv:2607.14582.
