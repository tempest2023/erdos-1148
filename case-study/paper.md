# Steering a Long-Running AI Proof Search with Two Agents

Tao REN · November 2026

**Abstract.** How could I tell whether to let a proof search continue, ask for a different approach, or accept the result? I reconstruct my work with two GPT-6.2 Astra agents running in the Codex harness on Erdős Problem 1148. One agent maintained the proof and ran local checks. I used the other to inspect progress, compare possible directions, and send selected proposals back for testing. Across 17 proof-session runs, separated by hours away from the task, I sometimes had an outdated picture of the result. At other times I could identify a mismatch between a valid result and my goal before I knew how to fix it. I trace these decisions through messages exchanged with and between the agents, intermediate claims, and usage records. The proof session accumulated 5 hours 30 minutes 50 seconds of run time across 44 hours of elapsed time. Its longest run produced the written argument, while two shorter formalization runs accounted for 64.4 percent of its tokens. The case shows what I needed at each handoff: a current account of what had changed, a reason to pursue the proposed direction, and evidence I could use to decide whether the task was complete.

## Introduction

Early in the search I asked the coordinating agent whether three proposed approaches, taken together, covered all the cases the problem required. It answered that they still left cases open. I then narrowed its assignment: “不需要你进行证明，只需要你在思路上给出判断” (“I only need your judgment on the approach here”). After discussing an alternative, I wrote, “按这个方向，让刚刚的离线 chat 继续推进” (“Have the offline chat continue in this direction”). By separating advice from execution, I could question a promising route before asking the proof session to spend another run on it.

The task began as practice on a solved problem and a check of a local Lean environment. I asked for a proof agent in a fresh session to derive a proof of Erdős Problem 1148 using local tools and to deliver both a paper and machine-checkable code. The mathematical endpoint was known. My proof manuscript is available separately as a [Hexagon preprint](https://hexagonmath.org/pdf/2611.01420v1). It gives the argument and discusses the earlier solution ([Ren, 2026](#ref-renhex2026); [Chojecki, 2026](#ref-chojecki2026)). Here I examine the work that happened *between* attempts. How did I select a direction when I could recognize a shortfall but could not supply the next proof? What evidence let me distinguish an informative failure, a useful partial result, and a completed task?

I use the full proof-session trajectory as the unit of analysis. Two late questions about Lean provide evidence about my stopping rule. An earlier exchange, in which the coordinator corrected *my* outdated estimate of progress, is equally important. Both the operator and the model could have an incomplete picture of where the project stood.

## Setting and reconstruction

**Roles and access.** I worked in T3 Code with two agents, each running GPT-6.2 Astra through the Codex harness in a separate persistent session. The proof agent had its own conversation history, a local workspace, Lean, and mathlib. It could test a suggestion, edit the manuscript, and produce a checked artifact over multiple runs. The coordinating agent could inspect progress and send new instructions, including during an ongoing run. I could also speak directly to the proof agent. I used that path for brief continuations, questions about resource use, requests for explanations, and final delivery. Of the 17 completed proof-session runs through typesetting, nine began with a direct message from me and eight with an instruction delivered by the coordinator. One coordinator-initiated run received two further suggestions while it was underway. A run therefore differs from an individual prompt or model response.

I chose a problem with an existing solution and public Lean development ([Bloom, n.d.](#ref-bloom1148); [Alexeev, 2026](#ref-alexeev2026)). Before I commissioned the new proof, the coordinator had inspected the opening material and declarations of the public formalization. I instructed the proof agent to work offline with respect to research tools and to avoid consulting prior solutions. Subsequent messages from the coordinator carried mathematical ideas into the proof session. The separation gave me two working contexts with different responsibilities. It also means that the experiment cannot establish independence from prior knowledge across the system.

**How I reconstructed decisions.** I read the initiating instructions and closing reports for all 17 proof runs, beginning on 27 November 2026 UTC and ending with the typeset manuscript on 28 November. In the coordination record I followed the requests from problem selection through the last proof-direction handoff (runs 3–25 in the coordination session). I aligned messages by timestamp and identified their sender from the conversation provenance. For each proof run I recorded the requested action, the reported result, and the question that remained. Where a direction changed, I looked backward for the result under discussion and forward for the instruction the proof agent actually received. I used the stored Lean declarations and contemporary command output to check changes in the scope of the formal result.

The [turn-by-turn trajectory](trajectory.csv) gives my coding of all runs. The [evidence excerpts](evidence.csv) provide selected Chinese messages with English translations and short tool outputs. A proof-turn number on a coordination excerpt identifies the run being discussed or prepared. I selected excerpts to document a change of direction, a correction, a technical handoff, or a completion decision. They establish what each participant said and in what order. My interpretation of why an exchange mattered is retrospective. I make no claim that a second analyst would assign the same labels.

## How the search changed direction

### Correcting my own estimate of progress (turns 1–3)

When the first proof run stopped, I asked the coordinator whether the task had finished. The run had produced a construction covering three quarters of the integers under study. The coordinator resumed the search. A few minutes later I described three quarters as the *current* result. The coordinator corrected me: that had been the first run. The second had shown that the proportion of exceptions tended to zero. This was a genuine improvement, but an infinite sequence of exceptions could still remain. The original question allowed only finitely many.

That exchange gave me two different judgments to make. I had to update my own picture of the latest result, then decide whether more of the same work would reach the goal. I could do the second without being able to derive a proof myself. I asked about alternative directions with the coordinating agent and about possible memory of an existing solution with the proof agent. Its account of what it could recall is evidence of its reply, not a test of training exposure.

![Selected handoffs between me, the coordinator, and the proof agent](collaboration.png)

*Figure 1. Selected handoffs in time order. T denotes a proof-session turn. The return arrow marked ¹ means the coordinator consulted the proof agent's reported result. It does not imply that the proof agent initiated a message. The last two arrows show the direct path I also used.*

### Using a failed test to commission different work (turns 4–10)

After I questioned whether the proposed methods covered all cases, I asked the coordinator to assess a different direction. It suggested looking for a representation for each individual number. I authorized the switch. The instruction the proof agent received specified how to test the idea and which difficult cases to check. The proof agent found a revealing example: the number had a valid representation, but the proposed search region missed it. That gave the coordinator evidence about a limitation of its proposed method. It also gave me a reason to keep the example while changing the search.

In the next round I approved a proposal to group inputs into families. The proof agent reported a reduction that removed part of the task. Subsequent runs exposed a limitation of a restricted construction, recast the remaining question, and obtained results for particular families. In turn 7 the coordinator sent two follow-up suggestions while the proof agent was working. I did not author those technical suggestions. My recurring instruction was to check how far the latest result reached and identify what to try next. In turn 8 I asked about token use. That run returned an accounting while the mathematical question remained open.

For me the most useful output from this phase was the example the search had missed. A report saying that the model had “tried another approach” would have given me little basis to choose the next one. A concrete instance that the proposed method could not recover allowed the coordinator to explain what had to change. The value of a run sometimes lay in the next assignment it made possible.

### Allowing a longer run once the target was specific (turns 11–12)

On returning to the task, I asked the coordinator to inspect the latest proof and guide the next direction. It sent the proof agent a candidate test involving a two-digit pattern. The proof agent checked a restricted family and investigated where the test failed. The remaining question was whether some suitable instance of the pattern must occur for every sufficiently large input. That was a much more specific target than the original request to prove the theorem.

My next direct instruction was simply “继续完成证明” (“Continue working toward the complete proof”). Turn 12 lasted 2 hours 20 minutes and ended with a full written argument. The coordinator had supplied the candidate pattern in the preceding run. The proof agent supplied the argument comparing two counts to force it to occur. My short instruction made sense because the previous handoff had already established the target. Crediting the breakthrough to the final prompt alone would erase the work that made the prompt actionable.

### Changing the question from discovery to acceptance (turns 13–17)

After the written argument arrived, my decision was whether the commissioned deliverables were ready. Twice I asked why the paper was complete while the Lean proof was unfinished. The model had disclosed the gap *before* each question. The first explanation identified two steps in the paper awaiting formal proofs. I asked it to complete that work. The resulting declaration still required one substantial assumption. The second explanation told me why that assumption mattered. The coordinator then proposed how to address it, and the proof agent returned a declaration of the full target without the extra premise. The [conditional declaration](https://github.com/tempest2023/erdos-1148/blob/85598c834e6d1a2de10160a039a8f4bb27252741/Erdos1148.lean#L6194) and the [final declaration](https://github.com/tempest2023/erdos-1148/blob/85598c834e6d1a2de10160a039a8f4bb27252741/Erdos1148Proof.lean#L190) preserve the distinction.

In turn 17 I explicitly asked about the mathematical result, the checked code, and the typeset paper. The preceding delivery had included a Markdown manuscript. This last request led to a compiled paper as well as another check of the code. I had used one standard for authorizing another search step and a stricter one for accepting delivery. An unsuccessful test with a clear explanation could justify another run. To close the task I wanted the artifacts themselves.

## Where the time and tokens went

I reconstructed proof-session usage from the per-response ledger and checked its totals against the 17 turn intervals. I summed each run's end time minus its start time, omitting gaps between runs. This yields **5 h 30 min 50 s** across **44 h 08 min 22 s** from launch to typeset delivery. A run can include local tools, compilation, waiting, and model responses. This measure cannot isolate inference time or my own working time. The coordinating agent sometimes overlapped the proof agent, so I keep their time accounts separate.

![Minutes and recorded tokens for each of the 17 proof-session runs](run-profile.png)

*Figure 2. Each row is one proof-session run. The panels use independent linear scales. The printed values give minutes and millions of tokens, respectively. Turn 12 was longest by time. Turns 14 and 16 dominate recorded token traffic.*

The longest run accounted for 2 h 20 min 08 s and 6.43 million tokens. Turns 14 and 16, which turned the written result into a checked one, took 1 h 46 min 12 s combined but accounted for 55.01 million tokens, **64.4%** of proof-session traffic. Turn 14 alone comprised 195 model responses; turn 12 comprised 43. Reading the time column alone would put the emphasis on discovery. Reading the token column alone would put it on formalization. Neither tells me whether a direction succeeded. I needed the result associated with each run to interpret either quantity.

| Account | Responses | Cached input | Uncached input | Output |
|:---|---:|---:|---:|---:|
| Proof agent | 606 | 83,125,120 | 1,867,508 | 456,081 |
| Coordinating agent | 123 | 15,357,696 | 849,646 | 44,399 |

The proof agent recorded 85,448,709 tokens. Cached input contributed 97.3%: a long, reused context can be counted again on each response. The coordinator recorded a further 16,251,741 tokens across the selected interval, including problem selection, local setup, and progress checks. I deduplicated usage records by response ID and grouped them under the original run intervals. One failed coordinator request had zero recorded responses; the next successful request supplied the status update. The combined figure of 101,700,450 tokens describes traffic within these boundaries. It cannot price the work, measure independent ideas, or estimate human effort. The [proof ledger](usage.csv) and [coordination ledger](coordination-usage.csv) expose the two denominators.

## Implications for supervising long AI tasks

**At resumption, show what changed and what remains.** The coordinator's correction of my three-quarters figure was a small but important service. It restored a shared starting point for my next decision. Shi and colleagues describe proof writers reacting to proof-assistant feedback, and MathCoPilot gives users a navigable proof blueprint ([Shi et al., 2025](#ref-shi2025); [Zhang et al., 2026](#ref-zhang2026)). In my case the relevant information had to survive hours away and a switch between agents. A return view could pair the previous result I saw with the latest artifact and the part of my acceptance criterion that is still open. That would serve the user who has fallen behind as well as the user who suspects an agent has overstated progress.

**Give me a place to deliberate and an explicit way to dispatch.** Work on programming assistants distinguishes exploration from acceleration ([Barke et al., 2023](#ref-barke2023)). Multi-agent frameworks support conversations among agents, people, and tools ([Wu et al., 2023](#ref-wu2023)). In my workflow, a consequential boundary was the moment I moved from discussing three possible directions to asking the coordinator to send one for execution. Later I gave broader instructions to inspect progress and guide the next step, and the coordinator could send technical suggestions while the proof agent ran. An interface could preserve the question under discussion, the proposal actually sent, and the result returned. That would help a returning user recover the reason for a branch and give fair credit to the person or model that supplied the proposal.

**Keep the basis for continuing distinct from the basis for stopping.** During exploration I needed a result that changed which experiment was worth running. Near delivery I needed the exact claim and the corresponding artifact. The same display of elapsed time, tokens, or successful tool calls could accompany either situation. A design suggested by this case is to attach the resource record to the run's result and offer two follow-up questions: “What would we try next with this evidence?” and “Which part of my original request can I accept now?” A follow-up study could test this with interrupted tasks, measuring whether returning users identify the latest result, select a justified next action, and distinguish a partial delivery from a completed one.

## Limits and evidence

I selected one successful project after I knew the outcome. I participated in the exchanges and used GPT-6.2 Astra to help reconstruct the trajectory, aggregate usage, translate excerpts, and draft this paper. The messages document my instructions, the agents' replies, and the order of work. They do not establish that my interventions were necessary, that two agents were more efficient than one, or that another researcher would make the same choices. Comparing workflows would require further tasks, including unsuccessful trajectories, and an independently specified evaluation. The full sessions contain private workspace details. The accompanying files expose selected evidence and the quantitative record while leaving the complete conversations private.

What I would carry to another long AI task is a question I could ask before knowing the answer myself: *If this approach succeeds on its own terms, will it cover what I asked for?* It helped me challenge a line of work that was producing real results, choose when to let a model continue, and recognize when the right next action was to inspect a deliverable. The two-agent workflow made those decisions visible enough to reconstruct.

## References

<a id="ref-alexeev2026"></a>

Boris Alexeev. 2026. [Unconditional completion of the Lean formalization of Erdős problem 1148](https://github.com/plby/lean-proofs/blob/1268917deaaaa0d674f651287027baa26cea9920/src/latest/ErdosProblems/Erdos1148.lean). Lean source, revision 1268917.

<a id="ref-barke2023"></a>

Shraddha Barke, Michael B. James, Nadia Polikarpova. 2023. [Grounded copilot: How programmers interact with code-generating models](https://doi.org/10.1145/3586030). Proceedings of the ACM on Programming Languages.

<a id="ref-bloom1148"></a>

Thomas F. Bloom. n.d. [Erdős problem #1148](https://www.erdosproblems.com/1148).

<a id="ref-chojecki2026"></a>

Przemyslaw Chojecki. 2026. [Bounded representations by $x^2+y^2-z^2$](https://www.ulam.ai/research/erdos1148-full.pdf). Manuscript, March 16.

<a id="ref-renhex2026"></a>

Tao Ren. 2026. [Bounded representations by three signed squares and the continued fractions of real quadratic forms](https://hexagonmath.org/pdf/2611.01420v1). Hexagon preprint 2611.01420v1.

<a id="ref-shi2025"></a>

Jessica Shi, Cassia Torczon, Harrison Goldstein, Benjamin C. Pierce, Andrew Head. 2025. [QED in context: An observation study of proof assistant users](https://doi.org/10.1145/3720426). Proceedings of the ACM on Programming Languages.

<a id="ref-wu2023"></a>

Qingyun Wu, Gagan Bansal, Jieyu Zhang, Yiran Wu, Beibin Li, Erkang Zhu, Li Jiang, Xiaoyun Zhang, Shaokun Zhang, Jiale Liu, Ahmed Hassan Awadallah, Ryen W. White, Doug Burger, Chi Wang. 2023. [AutoGen: Enabling next-gen LLM applications via multi-agent conversation](https://arxiv.org/abs/2308.08155). arXiv:2308.08155.

<a id="ref-zhang2026"></a>

Junjie Zhang, Jiayu Liu, Wenbin Liu, Zhenya Huang, Doudou Wang, Yan Jiang, Leiye Xu, Tao Xiong, Wen Huang, Qi Liu, Guoping Hu, Enhong Chen, Mengping Zhang, Xiangdong Ye. 2026. [MathCoPilot: An interactive system for human-AI symbiotic paradigm of mathematical research](https://arxiv.org/abs/2607.14582). arXiv:2607.14582.
