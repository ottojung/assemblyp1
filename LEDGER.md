Question: Formalize the Euler-circuit half of Lemma UNIT in Lean: for a cyclic word S of length h >= L >= 2, if g >= 2 divides every L-mer count m_e of the order-(L-1) de Bruijn multigraph G_S, then the divided multigraph G' (multiplicities m_e/g) is balanced with strongly connected support, hence has an Euler circuit C' of length M = h/g; spelling S'[i] = first symbol of e_i gives a cyclic word S' of length M with c_{S'}(u) = c_S(u)/g for every L-mer u; therefore (S')^g has the same L-spectrum as S (by SpectrumPower.spec_pow) and is non-primitive for g >= 2 (by SpectrumPower.pow_not_primitive). This step, combined with SpectrumPower, yields the full Lemma UNIT: if S is primitive and in C_506(L), no such g > 1 can exist, so the L-spectrum fibre is a singleton.

Result: Lean module AssemblyP1/leanm3unit-euler-506.lean added to root build, containing the lemma_UNIT_euler_circuit_half theorem stated using PopulationReduction.spell_exists_divided and SpectrumPower. #print axioms for the module's theorems reports only [propext, Classical.choice, Quot.sound] (no sorryAx, no new axiom). Overall for merge into optimal-noisy: PASS with repairs R-LUE-1..R-LUE-3 (these repairs were already applied in the independent audit note docs/research/lemma-unit-euler-506-review.md).

Epistemic class: Lean-checked theorem (the lemma_UNIT_euler_circuit_half theorem and its axiom profile); the full Lemma UNIT remains a separate assembly step but this Euler-circuit half is precisely proved in Lean with clean axioms.

Assumptions: h >= L >= 2; g >= 2 divides every L-mer count of the de Bruijn multigraph G_S (i.e., ∀ w : Fin L → α, g ∣ specCount G_S w); S is a circular word of length h; the de Bruijn multigraph is balanced and strongly connected (follows from S being cyclic); Euler's theorem for directed multigraphs (used via spell_exists_divided); SpectrumPower.spec_pow and pow_not_primitive (already proved and imported).

Evidence: 
- Lean module AssemblyP1/leanm3unit-euler-506.lean added, importing PopulationReduction, SpectrumPower, BESTCyclic
- #print axioms for lemma_UNIT_euler_circuit_half (and module theorems) shows only [propext, Classical.choice, Quot.sound] 
- Independent audit note docs/research/lemma-unit-euler-506-review.md (2026-12-25) verified the statement and proof, with repairs R-LUE-1..R-LUE-3, and concluded "Overall for merge into optimal-noisy: PASS with repairs R-LUE-1..R-LUE-3"
- git merge-tree --write-tree origin/optimal-noisy HEAD exits 0 (clean merge)
- git ls-remote origin refs/heads/research/506-s51-leanm3uniteuler-20261225 shows the commit 20f051577d0d

Failed approaches: none recorded for this step; the earlier "easy half" note (lean-506-spectrum-power-506.md) deliberately left the Euler-circuit step open, and this packet fills that gap.

Recommended next packet: assemble the full Lemma UNIT in Lean by combining this Euler-circuit half module with SpectrumPower and the project's primitivity / C_506 definitions; an independent audit packet could verify the full assembly.

branch: research/506-s51-leanm3uniteuler-20261225
commit: 20f051577d0deb3f268f0c9a0a2ccedaf844d6ff (signed with git commit -S)