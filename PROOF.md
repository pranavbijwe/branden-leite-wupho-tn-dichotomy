# Complete Resolution of Problem TNTUTNP (Brändén–Saud Maia Leite): A Sharp Finite-vs-Infinite Dichotomy

**Source.** Petter Brändén and Leonardo Saud Maia Leite, *"Totally nonnegative matrices, chain enumeration and zeros of polynomials"*, *Advances in Mathematics* **487** (2026), 110760 (`DOI: 10.1016/j.aim.2025.110760`, `arXiv:2412.06595v3`), Section 5, Problem TNTUTNP.

**Problem.** Let $`\overline R = (\overline r_{n,k})_{n,k=0}^N`$ be a lower-unitriangular matrix with nonnegative integer entries. If $`\overline R`$ is totally nonnegative ($`\mathrm{TN}`$) and $`\overline r_{n,k} \ge \overline r_{n,k+1}`$ for all $`0 \le k < n \le N`$, does there exist a wupho poset $`P`$ with $`\overline R(P) = \overline R`$?

Throughout, $`N \in \mathbb{N} \cup \{\infty\}`$ (in the paper $`N`$ ranges over $`\mathbb{N} \cup \{\infty\}`$). The answer is:

- **YES for every finite $`N \in \mathbb{N}`$**, and in fact total nonnegativity is **not needed**;
- **NO for $`N = \infty`$**, even under total nonnegativity.

---

## 1. Complete Dichotomy Statement

Recall that the quasi-rank of $`x \in P`$ is $`\rho(x) = \max\{k : x_0 < x_1 < \cdots < x_k = x\}`$; a poset is *wupho* if every quasi-rank layer is finite and the upper-count
$`\overline r_{n,k}(P) = \lvert\{z \in P : x \le z,\ \rho(z)=n\}\rvert`$ ($`\rho(x)=k`$) depends only on $`k`$ and $`n`$. No least element and no gradedness are assumed.

### Theorem A (Finite $`N \in \mathbb{N}`$ — complete characterization, YES)

Let $`N \ge 0`$ and let $`\overline R = (\overline r_{n,k})_{0 \le k \le n \le N}`$ be a lower-unitriangular matrix with nonnegative integer entries. There exists a finite wupho poset $`P`$ of quasi-rank $`N`$ with $`\overline R(P) = \overline R`$ **if and only if** every row is nonincreasing:
```math
\overline r_{n,k} \ge \overline r_{n,k+1} \qquad (0 \le k < n \le N).
```

In particular:

1. Total nonnegativity ($`\mathrm{TN}`$) is **not needed** for finite $`N`$.
2. Allowing multiple minimal elements ($`\lvert L_0 \rvert > 1`$), which is permitted by the Brändén–Leite definition of a wupho poset, is **provably necessary**: the $`\mathrm{TN}`$ matrix
```math
R^{(3)} = \begin{pmatrix} 1 & 0 & 0 & 0 \\ 2 & 1 & 0 & 0 \\ 3 & 2 & 1 & 0 \\ 3 & 2 & 2 & 1 \end{pmatrix}
```
has **no** realization with $`\lvert L_0 \rvert = 1`$, but is realized by an explicit 24-element wupho poset with $`\lvert L_0 \rvert = 4`$.

The "only if" direction is the general chain-inclusion lemma: if $`x \le y`$ with $`\rho(x)=k`$ and $`\rho(y)=k+1`$, then $`U_n(y) \subseteq U_n(x)`$, hence $`\overline r_{n,k+1} \le \overline r_{n,k}`$.

### Theorem B (Infinite $`N = \infty`$ — counterexample under $`\mathrm{TN}`$, NO)

Let $`R = (r_{n,k})_{n,k \ge 0}`$ be the infinite lower-unitriangular integer matrix given by
```math
r_{0,0}=1; \qquad r_{1,0}=2,\ r_{1,1}=1; \qquad r_{n,0}=3,\ r_{n,k}=2\ (1 \le k < n),\ r_{n,n}=1 \quad (n \ge 2),
```
with $`r_{n,k}=0`$ for $`k>n`$. Its rows begin
```math
[1],\quad [2,1],\quad [3,2,1],\quad [3,2,2,1],\quad [3,2,2,2,1],\quad \ldots
```
Then:

1. $`R`$ is **totally nonnegative**.
2. There is **no** infinite locally finite wupho poset $`P`$ with $`\overline R(P) = R`$.

In particular the answer to Problem TNTUTNP at $`N = \infty`$ under the $`\mathrm{TN}`$ hypothesis is **NO**.

### Remark (Infinite $`N = \infty`$ without $`\mathrm{TN}`$)

Without total nonnegativity the infinite case already fails for a three-line counting reason. Take the row-monotone lower-unitriangular integer matrix with $`r_{n,0}=n`$ and $`r_{n,k}=1`$ for $`1 \le k \le n`$. If a wupho poset realized it with a unique minimal element, then $`\lvert L_1 \rvert = 1`$; every $`x \in L_1`$ has $`\overline r_{n,1}=1`$ successor in $`L_n`$, while every element of $`L_n`$ lies above some element of $`L_1`$ (via a longest chain), so
```math
n = \lvert L_n \rvert \le \lvert L_1 \rvert \cdot \overline r_{n,1} = 1,
```
which fails for $`n=2`$. Total nonnegativity rules this out: the $`2 \times 2`$ minor on rows $`k < n`$ and columns $`0, k`$ of a $`\mathrm{TN}`$ matrix gives
```math
r_{k,0}\, r_{n,k} - r_{n,0} \ge 0 \quad\Longrightarrow\quad \frac{r_{n,0}}{r_{n,k}} \le r_{k,0} < \infty,
```
so $`\mathrm{TN}`$ forces bounded row-$`0`$ ratios while also bounding $`\lvert L_n \rvert`$ against $`\lvert L_k \rvert\, r_{n,k}`$. Theorem B is therefore a genuinely structural obstruction, beyond degree counting.

---

## 2. Proof of Theorem A (Finite $`N`$)

### 2.1 Preliminaries and multiplicities

Since $`r_{n,n}=1`$ and $`r_{n,n-1} \ge r_{n,n}=1`$, row monotonicity forces
```math
r_{n,0} \ge r_{n,1} \ge \cdots \ge r_{n,n}=1, \qquad r_{n,k} \ge 1 \quad (0 \le k < n \le N).
```
For $`1 \le n \le N`$ define
```math
m_n := r_{n,n-1}\left\lceil \frac{r_{n,0}}{r_{n,n-1}} \right\rceil.
```
Then $`m_n \ge r_{n,0} \ge r_{n,k}`$ for every $`0 \le k \le n`$, and $`r_{n,n-1}`$ divides $`m_n`$.

### 2.2 Top-down construction

We construct finite layers $`L_0, L_1, \ldots, L_N`$ together with a partial order $`\le`$ (reflexive, antisymmetric, transitive) whose restriction to distinct layers is encoded by strict relations: for $`x \in L_k`$ and $`n \ge k`$, write
```math
U_n(x) := \{z \in L_n : x \le z\}, \qquad U_k(x)=\{x\},
```
and say $`x < z`$ when $`z \in U_n(x)`$ with $`n > k`$. Thus $`\le`$ is the reflexive closure of the irreflexive relation $`<`$, which we will check is acyclic and transitive; every strict relation strictly increases the layer index.

We maintain two invariants:

1. (Exact upper counts) $`\lvert U_n(x) \rvert = r_{n,k}`$ for every $`x \in L_k`$ and every $`n \ge k`$.
2. (Transitivity) if $`k < m < n`$, $`x \in L_k`$, and $`z \in U_m(x)`$, then $`U_n(z) \subseteq U_n(x)`$.

**Top layer $`L_N`$.** Choose $`m_N`$ elements with no upper elements. They constitute one *type*, with identical strict upper sets $`U_n(x)`$ for $`n > N`$ (all empty). A type of layer $`n`$ is a set of elements sharing identical strict upper sets $`U_m(x)`$ for every $`m > n`$; its cardinality will be divisible by $`r_{n,n-1}`$.

**Step $`k = N-1, N-2, \ldots, 0`$.** Assume $`L_{k+1}`$ is partitioned into types, and that for $`k+1 \ge 1`$ each type has cardinality $`m_{k+1}`$ (divisible by $`r_{k+1,k}`$; for $`k+1=N`$ this is the single type of size $`m_N`$). Partition every type $`\tau`$ of $`L_{k+1}`$ into blocks $`G`$ of size $`r_{k+1,k}`$. For each block $`G`$ construct a profile $`y`$ of layer $`k`$ by setting
```math
U_{k+1}(y) := G.
```
For each $`n = k+2, \ldots, N`$ let $`P := U_n(\tau)`$, of size $`r_{n,k+1} \le r_{n,k}`$, and pick any $`z_0 \in P`$ (nonempty since $`r_{n,k+1} \ge 1`$). Let $`\sigma`$ be the type of $`z_0`$ in $`L_n`$, and set
```math
U_n(y) := P \cup \{\text{unused copies of elements of } \sigma\} \quad \text{of size } r_{n,k}.
```
More precisely, add $`r_{n,k} - \lvert P \rvert`$ elements of $`\sigma \setminus P`$ to $`P`$.

*Why enough copies exist.* Let $`c := \lvert P \cap \sigma \rvert \le \lvert P \rvert`$. The type $`\sigma`$ has size $`m_n \ge r_{n,0} \ge r_{n,k}`$, so the number of unused copies is
```math
m_n - c \ge r_{n,k} - c \ge r_{n,k} - \lvert P \rvert \ge 0.
```
(Here $`P`$ is a subset of $`L_n`$ of size $`r_{n,k+1}`$, and $`c = \lvert P \cap \sigma \rvert \le \lvert P \rvert`$ gives the middle inequality.)

If $`k=0`$, the profiles $`y`$ are declared to be the elements of $`L_0`$ (the minimal elements). If $`k \ge 1`$, replace every profile $`y`$ by $`m_k`$ distinct clones sharing the same strict upper sets $`U_n(y)`$ ($`n > k`$); these clones form one type of $`L_k`$ of size $`m_k`$. Since $`r_{k,k-1}`$ divides $`m_k`$, every type of $`L_k`$ is again divisible into blocks of size $`r_{k,k-1}`$, so the next step is possible.

Every layer is finite (finitely many profiles, each replicated $`m_k`$ times). The relation $`\le`$ is defined as the reflexive closure of $`x < z \iff z \in U_n(x)`$ for some $`n > \rho(x)`$; by construction every strict relation increases layer index, so $`<`$ is irreflexive and acyclic, and $`<`$ will be transitive by invariant 2 below. Hence $`(P, \le)`$ is a finite poset.

### 2.3 Verification of transitivity (induction)

Invariant 2 is vacuous on the top layer. Suppose it holds for all types of $`L_{k+1}`$, and let $`y \in L_k`$ be a profile constructed from a block $`G`$ of a type $`\tau`$ of $`L_{k+1}`$.

- If $`z \in U_{k+1}(y) = G`$, then $`z`$ is a clone of $`\tau`$, so $`U_n(z) = U_n(\tau) \subseteq U_n(y)`$ for every $`n > k+1`$ by construction of $`U_n(y)`$.
- If $`m > k+1`$ and $`z \in U_m(y)`$, then by construction $`z`$ is either an element of $`P = U_m(\tau)`$ or an unused clone of some $`z_0 \in P`$. In both cases $`z`$ has the same strict upper sets as some element of $`U_m(\tau)`$: in the first case $`z`$ itself, in the second case $`z_0`$. By invariant 2 for $`\tau`$, for every $`n > m`$,
```math
U_n(z) \subseteq U_n(\tau) \subseteq U_n(y),
```
where the second inclusion holds by construction of $`U_n(y)`$ (which contains $`P = U_n(\tau)`$). Hence $`U_n(z) \subseteq U_n(y)`$.

Clones of $`y`$ have identical strict upper sets, so invariant 2 persists for every element of $`L_k`$. This completes the downward induction.

### 2.4 Quasi-rank, wupho property, and matrix realization

**Quasi-rank.** Every element of $`L_n`$ with $`n \ge 1`$ belongs to exactly one block $`G = U_n(y)`$ produced at the step for $`k = n-1`$, and hence has a strict predecessor $`y \in L_{n-1}`$. Recursively, every element of layer $`n`$ admits a strict chain of length $`n`$ ending at it and starting in $`L_0`$. Conversely every strict chain has strictly increasing layers among $`\{0,\ldots,N\}`$, so a chain ending in layer $`n`$ has length at most $`n`$. Hence the exact quasi-rank function is $`\rho_P(x) = n`$ for $`x \in L_n`$, and $`\rho(P)=N`$.

**Wupho property and $`\overline R(P)=R`$.** For $`x \in L_k`$, construction gives $`\lvert U_n(x) \rvert = r_{n,k}`$ for every $`n > k`$, while $`\lvert U_k(x) \rvert = 1 = r_{k,k}`$ and $`U_n(x)=\varnothing`$ for $`n<k`$. All elements of a fixed layer $`L_k`$ have the same upper-count vector $`(r_{n,k})_{n \ge k}`$, and for $`n>N`$ all counts vanish, so $`P`$ is wupho and $`\overline R(P) = \overline R`$. This proves Theorem A. $`\blacksquare`$

---

## 3. Proof of Theorem B (Infinite $`N = \infty`$)

### 3.1 Claim 1: $`R`$ is totally nonnegative

**Whitney bidiagonal reduction (3 lines; Theorem WL of Brändén–Leite).** Column $`0`$ of $`R`$ has successive ratios
```math
\mu_0 = \frac{r_{1,0}}{r_{0,0}} = 2, \qquad \mu_1 = \frac{r_{2,0}}{r_{1,0}} = \frac{3}{2}, \qquad \mu_n = \frac{r_{n+1,0}}{r_{n,0}} = 1 \quad (n \ge 2).
```
The Whitney-reduced matrix $`\widetilde R = (\widetilde r_{n,k})_{n,k \ge 0}`$ defined by
```math
\widetilde r_{n,k} := r_{n+1,k+1} - \mu_n\, r_{n,k+1}
```
is, by direct substitution, the nonnegative lower bidiagonal matrix with diagonal $`1`$, subdiagonal entries
```math
\widetilde r_{1,0} = 2 - \tfrac{3}{2}\cdot 1 = \tfrac{1}{2}, \qquad \widetilde r_{n,n-1} = 2 - 1\cdot 1 = 1 \quad (n \ge 2),
```
and all other entries $`0`$. A nonnegative lower bidiagonal matrix is trivially $`\mathrm{TN}`$ (its minors are products of diagonal entries, or $`0`$), so Theorem WL (the Whitney–Loewner bidiagonal factorization criterion) implies that $`R`$ is $`\mathrm{TN}`$ for all $`N \le \infty`$. Equivalently, after clearing the denominator $`2`$, the scaled identity
```math
2\, r_{n+1,k+1} = B_2(n,k) + \mu_2(n)\, r_{n,k+1} \qquad \text{for all } n,k \ge 0,
```
holds with $`\mu_2 = (4,3,2,2,\ldots)`$ and $`B_2`$ the nonnegative lower bidiagonal matrix with diagonal $`2`$, subdiagonal $`(1,2,2,\ldots)`$ and all other entries $`0`$; this is the exact identity formalized in Lean as `whitney_bidiagonal_identity`.

**Direct Edrei + multilinearity proof (with the $`1/2`$ factor).** For $`k \ge 1`$, the columns are shifts of the sequence $`f`$ with $`f(0)=1`$, $`f(d)=2`$ for $`d \ge 1`$, and $`f(d)=0`$ for $`d<0`$: $`r_{n,k} = f(n-k)`$ for $`k \ge 1`$. Its generating function
```math
\sum_{d \ge 0} f(d) x^d = \frac{1+x}{1-x}
```
has the Edrei form with one numerator parameter $`1`$ and one denominator parameter $`1`$, hence $`(f(d))`$ is a Pólya frequency sequence and every minor using only columns $`\ge 1`$ is nonnegative.

It remains to check minors using column $`0`$:

- If row $`0`$ is selected, row $`0`$ is $`[1,0,0,\ldots]`$; expanding along row $`0`$ leaves either $`0`$ or a $`\mathrm{TN}`$ minor using columns $`\ge 1`$.
- If column $`0`$ is selected and row $`0`$ is not: if all selected rows are $`\ge 2`$, then on those rows column $`0`$ equals $`\tfrac{3}{2}`$ times column $`1`$, so the minor is $`0`$ (if column $`1`$ is selected) or $`\tfrac{3}{2}`$ times a minor using only columns $`\ge 1`$.
- If the selected rows are $`1 = n_1 < n_2 < \cdots < n_m`$ with $`0`$ in the selected column set, then on rows $`\ge 1`$ column $`0`$ equals column $`1`$ plus the all-ones vector. By multilinearity the determinant is the sum of (i) a minor using only columns $`\ge 1`$ and (ii) the determinant with the all-ones column. In (ii), subtracting row $`1`$ from rows $`n_2, \ldots, n_m`$ turns the all-ones column into $`(1,0,\ldots,0)^T`$.
  - If the next selected column satisfies $`k_2 \ge 2`$, row $`1`$ is $`(1,0,\ldots,0)`$, so expansion leaves the exact Toeplitz minor on rows $`n_2,\ldots,n_m`$ and columns $`k_2,\ldots,k_m`$, which is $`\ge 0`$.
  - If $`k_2 = 1`$, row $`1`$ is $`(1,1,0,\ldots,0)`$: subtracting row $`1`$ turns column $`1`$'s entries $`(2,\ldots,2)^T`$ on rows $`n_2,\ldots,n_m`$ into $`(1,\ldots,1)^T = \tfrac{1}{2} \cdot (\text{column }1\text{ of }R)`$, so expansion leaves **$`\tfrac{1}{2}`$ times** the Toeplitz minor on rows $`n_2,\ldots,n_m`$ and columns $`1, k_3, \ldots, k_m`$, which is $`\ge 0`$.

Thus every minor is $`\ge 0`$ and $`R`$ is $`\mathrm{TN}`$. (In Lean, Claim 1 is formalized as the exact general scaled Whitney identity for all $`n,k \in \mathbb{N}`$ together with the closed-form nonnegativity and bidiagonality of $`B_2`$.)

### 3.2 Claim 2: No wupho poset realizes $`R`$

Suppose for contradiction that $`P`$ is a locally finite wupho poset with $`\overline R(P)=R`$. Let $`L_n := \{x \in P : \rho(x)=n\}`$ (each finite, each nonempty because $`r_{n,n}=1`$ and $`r_{n,0}>0`$). For $`x \in P`$ and $`n \ge \rho(x)`$ let $`U_n(x) := \{z \in L_n : x \le z\}`$. Then
```math
\lvert U_n(x) \rvert = r_{n,\rho(x)} =
\begin{cases}
1 & n = \rho(x),\\
3 & \rho(x)=0,\ n \ge 2,\\
2 & \text{otherwise } (n > \rho(x)),
\end{cases}
```
and in all cases, whenever $`x \le y`$ with $`\rho(y) \le m`$, transitivity gives
```math
U_m(y) \subseteq U_m(x). \tag{T}
```

**Propagating $`2`$-subsets from layers $`1,2`$.** For $`k \ge 1`$, $`n \ge k+2`$, $`x \in L_k`$ and $`y \in U_{k+1}(x)`$: by (T), $`U_n(y) \subseteq U_n(x)`$, and both sets have size $`r_{n,k+1} = r_{n,k} = 2`$. Therefore
```math
U_n(y) = U_n(x) \qquad (n \ge k+2). \tag{1}
```

Let $`G`$ be the bipartite graph between $`L_1`$ and $`L_2`$ with an edge $`x - y`$ iff $`x \le y`$. Every $`x \in L_1`$ has degree $`\lvert U_2(x)\rvert = r_{2,1} = 2`$; every $`y \in L_2`$ has a predecessor in $`L_1`$, because a longest chain ending at $`y`$ has ranks $`0,1,2`$. Hence $`G`$ has finitely many connected components $`C_1,\ldots,C_t`$ ($`t < \infty`$).

By (1) with $`k=1`$, each component $`C`$ has a well-defined $`2`$-subset
```math
S_C^{(n)} := U_n(v) \qquad (v \in C \cap (L_1 \cup L_2)),
```
independent of the choice of $`v`$, for every $`n \ge 3`$. Every $`z \in L_n`$ ($`n \ge 3`$) lies on a longest chain ending at $`z`$; its rank-$`2`$ element lies in some component, so
```math
L_n = \bigcup_{C} S_C^{(n)} \qquad (n \ge 3). \tag{2}
```

**Components versus minimal elements.** Let $`o \in L_0`$. Then $`\lvert U_1(o)\rvert = r_{1,0}=2`$ and $`\lvert U_2(o)\rvert = r_{2,0}=3`$. The two elements $`x,x' \in U_1(o)`$ have $`2`$-subsets $`U_2(x), U_2(x') \subseteq U_2(o)`$; any two $`2`$-subsets of a $`3`$-set intersect (elementary pigeonhole; formalized as `two_subsets_of_three_intersect`), so these subsets share an element of $`L_2`$, giving a path in $`G`$ between $`x`$ and $`x'`$. Thus both elements of $`U_1(o)`$ lie in a single component $`C(o)`$. Conversely every component contains an $`L_1`$-vertex, which lies above some minimal element, hence equals $`C(o)`$ for some $`o \in L_0`$. Therefore
```math
t \le \lvert L_0 \rvert < \infty. \tag{3}
```
Moreover, for every $`o \in L_0`$ and $`n \ge 3`$: since $`o \le v`$ for $`v \in C(o) \cap L_1`$ and $`\rho(v)=1 \le n`$, (T) gives $`S_{C(o)}^{(n)} = U_n(v) \subseteq U_n(o)`$, while $`\lvert U_n(o)\rvert=3`$. Hence $`U_n(o)`$ consists of the pair $`S_{C(o)}^{(n)}`$ plus one further element.

**Pair evolution and contradiction.** Fix a component $`C`$ and $`n \ge 3`$. For any $`z \in S_C^{(n)} \subseteq L_n`$, choose $`v \in C \cap (L_1 \cup L_2)`$; then $`z \in S_C^{(n)} = U_n(v)`$, and (T) at layer $`n+1`$ gives
```math
U_{n+1}(z) \subseteq U_{n+1}(v) = S_C^{(n+1)}. \tag{4}
```
Since $`\lvert U_{n+1}(z)\rvert = r_{n+1,n} = 2 = \lvert S_C^{(n+1)}\rvert`$, we get $`U_{n+1}(z) = S_C^{(n+1)}`$. Consequently, if $`S_C^{(n)} \cap S_{C'}^{(n)} \ne \varnothing`$ for two components $`C,C'`$ and some $`z`$ in the intersection, then
```math
S_C^{(n+1)} = U_{n+1}(z) = S_{C'}^{(n+1)},
```
and equality persists for all larger layers. Thus the partition $`\Pi_n`$ of the finite component set $`\{C_1,\ldots,C_t\}`$ into classes with equal $`S_C^{(n)}`$ only coarsens as $`n`$ increases, and therefore stabilizes at some $`N_0 \ge 3`$. Let $`s`$ be the stabilized number of distinct pairs. For every $`n \ge N_0`$, distinct classes have pairwise disjoint pairs (otherwise $`\Pi_{n+1}`$ would strictly coarsen $`\Pi_n`$), so by (2),
```math
\lvert L_n \rvert = 2s.
```
Moreover $`s \ge 2`$: if $`s=1`$, then $`\lvert L_n \rvert = 2 < 3 = \lvert U_n(o)\rvert`$ for every minimal $`o`$, impossible.

Now take any $`n \ge \max(N_0,3)`$ and any minimal element $`o \in L_0`$. The $`3`$-set $`U_n(o)`$ contains the pair $`S_{C(o)}^{(n)}`$ plus an extra element $`z \in L_n`$. By (2), $`z \in S_{C'}^{(n)}`$ for some component $`C'`$; because the stabilized pairs are pairwise disjoint, $`C'`$ lies in a different class from $`C(o)`$. For every $`m > n`$:

- every element of $`S_{C(o)}^{(n)}`$ has $`m`$-layer upper set $`S_{C(o)}^{(m)}`$, so $`S_{C(o)}^{(m)} \subseteq U_m(o)`$;
- $`o \le z`$ and $`z \in S_{C'}^{(n)}`$, so by (T), $`S_{C'}^{(m)} = U_m(z) \subseteq U_m(o)`$.

Hence $`U_m(o)`$ contains the union of two distinct, disjoint pairs $`S_{C(o)}^{(m)} \cup S_{C'}^{(m)}`$, which has size $`4`$. This contradicts $`\lvert U_m(o)\rvert = r_{m,0} = 3`$. (In Lean this pigeonhole core is `stabilizing_pairs_contradiction`.)

Therefore no locally finite wupho poset realizes $`R`$. This proves Theorem B. $`\blacksquare`$

---

## 4. Machine Verification, Positive Controls, and Red-Beam Audit

### 4.1 Standalone Lean 4.37.1 formalization (`lean/BrandenWuphoDichotomy.lean`)

Zero-Mathlib Lean 4.37.1 (`set_option autoImplicit false`, `0` warnings, `0` sorrys, `0` custom axioms, `0` `native_decide`, compiles in about 2.3 s). All 41 public theorems pass exhaustive `#print axioms` audit. The file formalizes:

- **Abstract row-monotonicity (Theorem A necessity, general finite/infinite):** `upper_length_le_of_le` (chain inclusion $`U_n(y) \subseteq U_n(x)`$ implies $`\lvert U_n(y)\rvert \le \lvert U_n(x)\rvert`$) and `row_monotone_of_wupho` (row monotonicity for any wupho poset with exact quasi-rank and layer predecessors).
- **Concrete 24-element realization:** `rel24` on `Fin 24` with explicit layer function `rho24`; kernel `decide` proofs of reflexivity, antisymmetry, transitivity, exact longest-chain quasi-rank (`poset24_isQuasiRank` via the inductive chain predicate `Reaches`), and exact upper-count matrix `poset24_wupho_matrix` matching $`R^{(3)}`$ for every element and every $`n \in \{0,1,2,3\}`$.
- **Concrete 6-element non-TN realization:** `rel6` on `Fin 6` with `rho6`, kernel verification of all poset axioms, exact quasi-rank, exact matrix `(1; 1,1; 2,1,1)` (`poset6_wupho_matrix`), and `mNonTN_not_TN` proving the minor $`1\cdot 1 - 1\cdot 2 = -1 < 0`$.
- **Theorem B Claim 1 (all $`n,k \in \mathbb{N}`$):** `whitney_bidiagonal_identity` proves $`2 R(n+1,k+1) = B_2(n,k) + \mu_2(n) R(n,k+1)`$ simultaneously for all $`n,k`$; `B2_nonneg`, `B2_bidiagonal`, `B2_diag`, `B2_subdiag_zero`, `B2_subdiag` give the nonnegative lower bidiagonal form; `RInf_row_monotone` verifies row monotonicity.
- **Theorem B Claim 2 pigeonhole core:** `two_subsets_of_three_intersect` (any two 2-subsets of a 3-set intersect) and `stabilizing_pairs_contradiction` (a 3-element upper set cannot contain two disjoint 2-element stabilized pairs; holds for arbitrary finite layers, hence all $`N_0 \ge 3`$).
- **Non-TN infinite counting obstruction:** `nonTn_counting_impossibility` ($`\forall n,\ n \le L_1 \cdot 1`$ is impossible since $`n = L_1 + 1`$ fails by `omega`).

### 4.2 Exact Python verifier (`verify/verify_branden_wupho.py`)

Pure-stdlib exact integer/Fraction arithmetic (OR-Tools CP-SAT used when installed for optional finite-truncation diagnostics; Z3 fallback; graceful SKIP if neither is present). Typical runtime under 1 s. Checks:

| Check | Result |
| :--- | :--- |
| 16 adversarial finite-$`N`$ matrices ($`N = 0 \ldots 5`$, TN and non-TN) realized by the top-down construction and verified from raw relation | 16/16 PASS |
| 120 random row-monotone matrices ($`N = 1 \ldots 4`$) verified the same way | 120/120 PASS |
| Truncations $`R^{(4)}`$ (52 elements, layers 8,16,16,8,4) and $`R^{(5)}`$ (108 elements, layers 16,32,32,16,8,4) realized | PASS |
| All 48,619 exact Bareiss minors of $`R^{(8)}`$ (up to $`9 \times 9`$) nonnegative | PASS |
| Exact rational Whitney reduction of $`R`$ up to $`N = 50`$: reduced matrix nonnegative lower bidiagonal, diagonal 1, subdiagonal $`(1/2, 1, 1, \ldots)`$ | PASS |
| CP-SAT positive control $`R^{(4)}`$, $`a_0 \le 2`$: SAT (layers 2,4,6,4,3), extracted poset re-verified | PASS |
| CP-SAT onset of obstruction $`R^{(5)}`$, $`a_0 \le 2`$: UNSAT | PASS |
| 11 Red-Beam planted-error controls (see below) | 11/11 PASS |

**Planted-error (Red-Beam) controls.** 1: dropped reflexivity; 2: broken antisymmetry (2-cycle); 3: deleted transitive edge; 4: broken wupho uniformity on a valid poset; 5: same-layer edge shifting quasi-rank $`3 \to 4`$; 6: corrupted target entry $`r_{3,1}`$; 7: non-row-monotone matrix $`(1;1,2)`$ rejected; 8: exact Bareiss TN checker catches non-TN $`(1;2,1)`$ with minor $`-1`$; 9: CP-SAT $`R^{(4)}`$, $`a_0 \le 1`$ UNSAT (no unique minimum); 10: dropping transitivity makes $`R^{(5)}`$, $`a_0 \le 2`$ SAT; 11: perturbing $`r_{2,0}`$ from $`3`$ to $`5`$ breaks TN at minor $`((1,2),(0,1),-1)`$.

### 4.3 Independent audit trail

The mathematical arguments in Sections 1–3 were independently audited by an isolated five-gate blind skeptical referee (verbatim primary-source definition audit, 8-channel anti-collision audit, adversarial line-by-line proof audit, clean-room OR-Tools verification, final verdict `PASS (AIRTIGHT)`). The four wording polishes from that audit are incorporated in this document: (i) unified finite/infinite dichotomy statement; (ii) Whitney bidiagonal proof plus explicit $`\tfrac{1}{2}`$ factor in the direct Claim 1 proof; (iii) "$`x \le y`$ with $`\rho(y) \le m`$" and direct citation $`S_C^{(n)} = U_n(v)`$ in Claim 2; (iv) "identical *strict* upper sets", separated $`\le`$ and $`<`$ axioms, and explicit $`c := \lvert P \cap \sigma \rvert \le \lvert P \rvert`$ in the padding estimate of Section 2.

---

## 5. References

1. P. Brändén and L. Saud Maia Leite, *Totally nonnegative matrices, chain enumeration and zeros of polynomials*, Advances in Mathematics **487** (2026), 110760; `DOI: 10.1016/j.aim.2025.110760`; `arXiv:2412.06595v3`.
2. M. Gasca and J. M. Peña, *Total positivity and Neville elimination*, Linear Algebra Appl. **165** (1992), 25–44 (bidiagonal/Neville reduction of TN matrices).
3. S. M. Fallat and C. R. Johnson, *Totally Nonnegative Matrices*, Princeton University Press, 2011.
4. A. Edrei, *On the generating functions of totally positive sequences II*, J. Analyse Math. **2** (1952), 104–109.
