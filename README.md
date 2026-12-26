# Sharp Finite-vs-Infinite Dichotomy for Brändén–Saud Maia Leite Problem `TNTUTNP`

Complete resolution of **Problem TNTUTNP** of Petter Brändén and Leonardo Saud Maia Leite, *"Totally nonnegative matrices, chain enumeration and zeros of polynomials"*, *Advances in Mathematics* **487** (2026), 110760 (`DOI: 10.1016/j.aim.2025.110760`, `arXiv:2412.06595v3`), Section 5.

## The Sharp Dichotomy

Let $`\overline R = (\overline r_{n,k})_{n,k=0}^N`$ be lower unitriangular with nonnegative integer entries, and suppose it is totally nonnegative ($`\mathrm{TN}`$) and row-nonincreasing: $`\overline r_{n,k} \ge \overline r_{n,k+1}`$ for all $`0 \le k < n \le N`$. The problem asks whether there is a wupho poset $`P`$ with upper-count matrix $`\overline R(P) = \overline R`$. The answer depends sharply on whether $`N`$ is finite:

**Theorem A (Finite $`N \in \mathbb{N}`$ — YES, and $`\mathrm{TN}`$ is unnecessary).** A lower-unitriangular nonnegative integer matrix $`\overline R`$ is the upper-count matrix $`\overline R(P)`$ of a finite wupho poset $`P`$ **if and only if** every row is nonincreasing: $`\overline r_{n,k} \ge \overline r_{n,k+1}`$ for all $`0 \le k < n \le N`$. In particular, total nonnegativity is **not needed** for finite $`N`$. Allowing multiple minimal elements is provably necessary: the $`\mathrm{TN}`$ matrix

```math
R^{(3)} = \begin{pmatrix} 1 & 0 & 0 & 0 \\ 2 & 1 & 0 & 0 \\ 3 & 2 & 1 & 0 \\ 3 & 2 & 2 & 1 \end{pmatrix}
```

has no realization with $`\lvert L_0 \rvert = 1`$, while it is realized by an explicit 24-element wupho poset with $`\lvert L_0 \rvert = 4`$. More generally, every finite-$`N`$ row-monotone matrix — $`\mathrm{TN}`$ or not — is realized by a top-down type/block/clone construction; for instance the non-$`\mathrm{TN}`$ matrix $`M = (1;\, 1,1;\, 2,1,1)`$ (whose $`2 \times 2`$ minor $`1 \cdot 1 - 1 \cdot 2 = -1`$ is negative) is realized by a 6-element wupho poset.

**Theorem B (Infinite $`N = \infty`$ — NO, even under $`\mathrm{TN}`$).** Define the infinite lower-unitriangular row-monotone integer matrix $`R = (r_{n,k})_{n,k \ge 0}`$ by $`r_{0,0}=1`$, $`r_{1,0}=2`$, $`r_{1,1}=1`$, and for every $`n \ge 2`$:

```math
r_{n,0}=3,\qquad r_{n,k}=2\ \ (1 \le k < n),\qquad r_{n,n}=1,
```

with $`r_{n,k}=0`$ for $`k > n`$. Its rows begin

```math
[1],\quad [2,1],\quad [3,2,1],\quad [3,2,2,1],\quad [3,2,2,2,1],\quad \ldots
```

Then $`R`$ is **totally nonnegative**, yet **no** infinite locally finite wupho poset $`P`$ satisfies $`\overline R(P) = R`$.

**Remark (Infinite $`N = \infty`$ without $`\mathrm{TN}`$).** Without total nonnegativity, the non-$`\mathrm{TN}`$ matrix $`r_{n,0}=n`$, $`r_{n,k}=1`$ ($`1 \le k \le n`$) already fails by elementary counting: a unique minimum forces $`\lvert L_n \rvert \le \lvert L_1 \rvert \cdot r_{n,1} = 1`$, contradicting $`\lvert L_n \rvert = n`$ at $`n=2`$. Total nonnegativity forces the row-$`0`$ ratios to be bounded, $`r_{n,0}/r_{n,k} \le r_{k,0} < \infty`$, so Theorem B is a genuinely structural obstruction beyond degree counting.

## Proof in One Paragraph

- **Finite $`N`$ (Theorem A):** Build layers $`L_N, L_{N-1}, \ldots, L_0`$ top-down with multiplicities $`m_n = r_{n,n-1}\lceil r_{n,0}/r_{n,n-1}\rceil`$; partition each layer's types into blocks of size $`r_{k+1,k}`$, pad upper sets using unused copies of a type, clone profiles into types of size $`m_k`$, and verify exact upper counts, transitivity, and exact longest-chain quasi-rank by induction.
- **Infinite $`N`$ (Theorem B):** Claim 1: the Whitney bidiagonal reduction with ratios $`\mu_0=2`$, $`\mu_1=3/2`$, $`\mu_n=1`$ ($`n \ge 2`$) reduces $`R`$ to a nonnegative lower bidiagonal matrix with diagonal $`1`$ and subdiagonal $`(1/2, 1, 1, \ldots)`$, hence $`R`$ is $`\mathrm{TN}`$. (A direct Edrei/multilinearity proof, including the $`\tfrac12`$ factor in the $`k_2=1`$ subcase, is also given.) Claim 2: a bipartite component analysis between layers $`1`$ and $`2`$ associates a stabilized $`2`$-subset $`S_C^{(n)}`$ to each component; any two $`2`$-subsets of the $`3`$-set $`U_2(o)`$ intersect, giving $`t \le \lvert L_0 \rvert < \infty`$ components; the pair partition stabilizes at some $`N_0`$ with $`s \ge 2`$ disjoint pairs covering $`L_n`$; then $`U_{n+1}(o)`$ would contain two disjoint pairs, giving $`4 \le 3`$, contradiction.

The full self-contained proof is in [`PROOF.md`](PROOF.md).

## Verification Summary

| Artifact | What it certifies | Result |
| :--- | :--- | :--- |
| [`PROOF.md`](PROOF.md) | Complete finite-$`N`$ and infinite-$`N`$ proof with all four referee polishes folded in; GitHub-flavored Markdown math hygiene checked live with `gh api /markdown`. | Complete |
| [`lean/BrandenWuphoDichotomy.lean`](lean/BrandenWuphoDichotomy.lean) | Standalone zero-Mathlib **Lean 4.37.1** (`autoImplicit false`, no `sorry`, no custom axioms, no `native_decide`): abstract chain-inclusion/row-monotonicity for any finite or infinite poset; kernel-verified 24-element realization of $`R^{(3)}`$ and 6-element realization of non-$`\mathrm{TN}`$ $`M`$ (reflexivity, antisymmetry, transitivity, exact longest-chain quasi-rank, exact upper-count table); exact general scaled Whitney bidiagonal identity for all $`n,k \in \mathbb{N}`$; general 2-subsets-of-a-3-set intersection and stabilizing-pairs contradiction; non-$`\mathrm{TN}`$ counting impossibility. | **PASS**, 41 theorems, `0` warnings, `0` sorrys, `0` custom axioms, audit `uninhabited_structures=[]`, about 2.3 s |
| [`verify/verify_branden_wupho.py`](verify/verify_branden_wupho.py) | Exact standalone verifier: 16 adversarial plus 120 random row-monotone finite-$`N`$ matrices realized and verified from the raw relation; truncations $`R^{(4)}`$ (52 elements, layers 8,16,16,8,4) and $`R^{(5)}`$ (108 elements, layers 16,32,32,16,8,4) realized; all **48,619** exact Bareiss minors of $`R^{(8)}`$ (up to $`9 \times 9`$) nonnegative; exact rational Whitney reduction up to $`N=50`$; CP-SAT positive control $`R^{(4)}, a_0 \le 2`$ SAT with extracted poset re-verified; onset $`R^{(5)}, a_0 \le 2`$ UNSAT; **11/11** Red-Beam planted-error controls. Optional OR-Tools/Z3 gracefully skipped if absent. | **PASS**, 16/16 + 120/120, 48,619 minors, 11/11 controls, under 1 s |
| [`verify/audit_lean.py`](verify/audit_lean.py) | Mechanical Lean audit: exhaustive `#print axioms` on every public theorem, forbidden-token scan, `autoImplicit false` check, anti-vacuity inhabitation check. | **PASS**, 0 warnings |
| [`verify/replay.sh`](verify/replay.sh) | One-command replay of the Lean compile, strict Lean audit, and exact Python verifier. | exit `0` |

### Scope of Lean 4 Formalization

- **Formally kernel-checked in Lean 4 (`lean/BrandenWuphoDichotomy.lean`, zero Mathlib):** defines partial orders (`IsPartialOrder`), wupho upper-count slices (`upper`, `IsWupho`), and exact longest-chain quasi-rank (`Reaches`, `IsQuasiRank`), and proves abstract chain-inclusion and row-monotonicity (`upper_length_le_of_le`, `row_monotone_of_wupho`), complete concrete realizations of the 24-element wupho poset for $`R^{(3)}`$ (`poset24_realizes_R3`) and the 6-element wupho poset for the non-$`\mathrm{TN}`$ matrix $`M`$ (`poset6_realizes_nonTN`, including `mNonTN_not_TN`), the exact scaled Whitney bidiagonal identity $`2 R(n+1, k+1) = B_2(n, k) + \mu_2(n) R(n, k+1)`$ and nonnegativity/bidiagonality of $`B_2`$ for all $`n, k \in \mathbb{N}`$ (`whitney_bidiagonal_identity`, `B2_nonneg`, `B2_bidiagonal`), the 2-subsets-of-a-3-set intersection lemma (`two_subsets_of_three_intersect`), the abstract stabilizing-pairs contradiction (`stabilizing_pairs_contradiction`), and the non-$`\mathrm{TN}`$ counting impossibility (`nonTn_counting_impossibility`).
- **Proved in prose / verified computationally outside Lean 4:** Lean 4 does **not** formalize the general finite-$`N`$ top-down type/block/clone realization construction of Theorem A for arbitrary row-monotone matrices, the proof that Whitney bidiagonal factorization with nonnegative lower bidiagonal factors implies total nonnegativity (nonnegativity of all minors) of the infinite matrix $`R`$, the $`\lvert L_0 \rvert = 1`$ impossibility for $`R^{(3)}`$, or the bipartite component analysis and layer-stabilization induction showing that any infinite locally finite wupho poset realizing $`R`$ produces the hypotheses of `stabilizing_pairs_contradiction`. Those arguments are proved in [`PROOF.md`](PROOF.md) and checked computationally across 16 adversarial + 120 random matrices, 48,619 exact Bareiss minors of $`R^{(8)}`$, exact rational Whitney reduction up to $`N = 50`$, and CP-SAT diagnostics in [`verify/verify_branden_wupho.py`](verify/verify_branden_wupho.py).

**Quick start:**

```bash
bash verify/replay.sh
```

Requirements: `lean` 4.37.1 (zero Mathlib) and `python3` (standard library only; OR-Tools optional for the finite-truncation SAT diagnostics).

## Files

- `PROOF.md` — full proof of Theorems A and B.
- `lean/BrandenWuphoDichotomy.lean` — standalone Lean 4 formalization of the combinatorial/algebraic core.
- `verify/verify_branden_wupho.py` — exact Python verifier.
- `verify/audit_lean.py` — mechanical Lean audit script.
- `verify/replay.sh` — one-command replay.
- `LICENSE` — MIT License.

## Authorship, License, and AI Disclosure

**Sole human author:** Pranav Bijwe. **License:** MIT (see [`LICENSE`](LICENSE)), Copyright (c) 2026 Pranav Bijwe.

**Transparent AI disclosure:**

- **Gemini 4 Neon** — orchestration; finite-vs-infinite scope diagnosis; isolated 5-Gate Blind Skeptical Referee verification; Whitney bidiagonal $`\mathrm{TN}`$ verification and the explicit $`\tfrac12`$-factor polish; independent OR-Tools CP-SAT cross-check.
- **DeepSeek** — finite-$`N`$ top-down wupho construction; infinite-$`N`$ $`\mathrm{TN}`$ counterexample and stabilizing-pair impossibility proof; exact Z3/Python verifiers; standalone Lean 4 core formalization; release packaging.

Every counterexample, minor, poset axiom, quasi-rank, and algebraic identity was independently re-verified from scratch in exact arithmetic and in Lean 4's kernel before release.
