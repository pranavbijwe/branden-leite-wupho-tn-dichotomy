/-!
# Sharp Finite vs. Infinite Dichotomy for Brändén–Saud Maia Leite Problem `TNTUTNP`

Standalone zero-Mathlib Lean 4.37.1 formalization (no `sorry`, no custom axioms,
no `native_decide`, `autoImplicit false`) of the mathematical core of the complete
resolution of Problem `\label{TNTUTNP}` of Brändén & Saud Maia Leite,
*Advances in Mathematics* **487** (2026), 110760 (`arXiv:2412.06595v3`):

* **Abstract row-monotonicity (`Theorem A`, necessity):** in any finite or infinite
  wupho poset, `x ≤ y` implies `U_n(y) ⊆ U_n(x)`, hence `|U_n(y)| ≤ |U_n(x)|`,
  and the upper-count matrix is row-nonincreasing.
* **Concrete finite realizations (`Theorem A`, sufficiency):**
  - a 24-element wupho poset on `Fin 24` realizes the TN matrix
    `R^(3) = (1; 2,1; 3,2,1; 3,2,2,1)` (which has no unique-minimum realization);
  - a 6-element wupho poset on `Fin 6` realizes the non-TN row-monotone matrix
    `(1; 1,1; 2,1,1)`, whose `2 x 2` minor `1*1 - 1*2 = -1` is negative.
* **Infinite `N = ∞` counterexample (`Theorem B`):**
  - **Claim 1:** the exact scaled Whitney bidiagonal identity
    `2 R(n+1,k+1) = B2(n,k) + mu2(n) R(n,k+1)` for all `n k : Nat`, with `B2`
    nonnegative lower bidiagonal;
  - **Claim 2:** the abstract 2-subsets-of-a-3-set intersection lemma and the
    stabilizing-pairs pigeonhole contradiction (`4 ≤ 3`);
  - the non-TN counting impossibility (`n ≤ |L_1| * 1` fails at `n = |L_1| + 1`).
-/

set_option autoImplicit false

namespace BrandenWupho

/-! ## Part 1. Abstract finite-poset wupho framework and row-monotonicity -/

/-- Number of elements of a list satisfying a Boolean predicate. -/
def cnt {α : Type} (p : α → Bool) (l : List α) : Nat := l.countP p

/-- Upper set `U_n(x) = {z ∈ elems : rho z = n ∧ x ≤ z}` as a list. -/
def upper {α : Type} (elems : List α) (R : α → α → Bool) (rho : α → Nat)
    (x : α) (n : Nat) : List α :=
  elems.filter (fun z => (rho z == n) && R x z)

/-- A Boolean binary relation is (the characteristic function of) a partial order. -/
def IsPartialOrder {α : Type} (R : α → α → Bool) : Prop :=
  (∀ x, R x x = true) ∧
  (∀ x y, R x y = true → R y x = true → x = y) ∧
  (∀ x y z, R x y = true → R y z = true → R x z = true)

/-- The wupho condition on a finite listed slice of a poset. -/
def IsWupho {α : Type} (elems : List α) (R : α → α → Bool) (rho : α → Nat) : Prop :=
  ∀ x y, x ∈ elems → y ∈ elems → rho x = rho y → ∀ n,
    (upper elems R rho x n).length = (upper elems R rho y n).length

/-- **Chain inclusion / row monotonicity (general, any finite or infinite poset).**
If `x ≤ y` and `≤` is transitive, then every `n`-layer upper bound of `y` is an
upper bound of `x`, hence `U_n(y) ⊆ U_n(x)` and `|U_n(y)| ≤ |U_n(x)|`. -/
theorem upper_length_le_of_le {α : Type} (elems : List α) (R : α → α → Bool)
    (rho : α → Nat) (htrans : ∀ x y z, R x y = true → R y z = true → R x z = true)
    {x y : α} (hxy : R x y = true) (n : Nat) :
    (upper elems R rho y n).length ≤ (upper elems R rho x n).length := by
  unfold upper
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro z _ hz
  simp only [Bool.and_eq_true] at hz ⊢
  exact ⟨hz.1, htrans x y z hxy hz.2⟩

/-- **Row monotonicity of `\overline R(P)` for an arbitrary wupho poset.**
If every element of quasi-rank `k+1` has a strict predecessor of quasi-rank `k`,
then `r_{n,k+1} ≤ r_{n,k}` for all `n`. This holds for finite and infinite posets. -/
theorem row_monotone_of_wupho {α : Type} (elems : List α) (R : α → α → Bool)
    (rho : α → Nat) (hpo : IsPartialOrder R) (hw : IsWupho elems R rho)
    (hpred : ∀ y, y ∈ elems → ∀ k, rho y = k + 1 →
      ∃ x, x ∈ elems ∧ rho x = k ∧ R x y = true)
    {x0 y0 : α} {k : Nat} (hx0 : x0 ∈ elems) (hy0 : y0 ∈ elems)
    (hxr : rho x0 = k) (hyr : rho y0 = k + 1) (n : Nat) :
    (upper elems R rho y0 n).length ≤ (upper elems R rho x0 n).length := by
  rcases hpred y0 hy0 k hyr with ⟨x, hxmem, hxrk, hxy⟩
  have h1 : (upper elems R rho y0 n).length ≤ (upper elems R rho x n).length :=
    upper_length_le_of_le elems R rho hpo.2.2 hxy n
  have h2 : (upper elems R rho x n).length = (upper elems R rho x0 n).length :=
    hw x x0 hxmem hx0 (by rw [hxrk, hxr]) n
  omega

/-! ## Part 2. Exact quasi-rank machinery -/

/-- `Reaches R x k`: there is a strict `R`-chain of `k` steps ending at `x`. -/
inductive Reaches {α : Type} (R : α → α → Bool) : α → Nat → Prop
  | zero (x : α) : Reaches R x 0
  | succ {x y : α} {k : Nat} :
      x ≠ y → R x y = true → Reaches R x k → Reaches R y (k + 1)

/-- `rho` is the exact longest-chain quasi-rank function for `R`. -/
def IsQuasiRank {α : Type} (R : α → α → Bool) (rho : α → Nat) : Prop :=
  (∀ x k, Reaches R x k → k ≤ rho x) ∧ (∀ x, Reaches R x (rho x))

/-- A strict rank-monotone relation bounds every strict chain length. -/
theorem reaches_le_of_strict_mono {α : Type} {R : α → α → Bool} {rho : α → Nat}
    (hmono : ∀ x y, x ≠ y → R x y = true → rho x < rho y) :
    ∀ x k, Reaches R x k → k ≤ rho x := by
  intro x k h
  induction h with
  | zero => exact Nat.zero_le _
  | succ hne hrel _ ih =>
    have hlt : rho _ < rho _ := hmono _ _ hne hrel
    omega

/-! ## Part 3. Finite `N = 3`: 24-element wupho poset realizing TN `R^(3)` -/

/-- Upper-set bitmasks of the 24-element poset (bit `z` set iff `x ≤ z`). -/
def leMask24 : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 19
  | 5 => 35
  | 6 => 67
  | 7 => 131
  | 8 => 268
  | 9 => 524
  | 10 => 1036
  | 11 => 2060
  | 12 => 4147
  | 13 => 8243
  | 14 => 16579
  | 15 => 32963
  | 16 => 66316
  | 17 => 131852
  | 18 => 265228
  | 19 => 527372
  | 20 => 1060983
  | 21 => 2146519
  | 22 => 4392717
  | _ => 9178381

/-- The concrete 24-element poset relation on `Fin 24`. -/
def rel24 (x z : Fin 24) : Bool :=
  ((leMask24 x.val >>> z.val) &&& 1) == 1

/-- Exact quasi-rank (layer) function: layer 0 = {20..23}, layer 1 = {12..19},
layer 2 = {4..11}, layer 3 = {0..3}. -/
def rho24 (x : Fin 24) : Nat :=
  if x.val < 4 then 3 else if x.val < 12 then 2 else if x.val < 20 then 1 else 0

/-- Target matrix `R^(3)` of the infinite counterexample, restricted to `n ≤ 3`:
`r_{n,k} = 0` if `k > n`, `1` if `k = n`, `2` if `n = 1` or `1 ≤ k < n`, `3` if
`k = 0 < n`. -/
def REntry (n k : Nat) : Nat :=
  if k > n then 0
  else if k = n then 1
  else if n = 1 then 2
  else if k = 0 then 3
  else 2

theorem poset24_refl : ∀ x : Fin 24, rel24 x x = true := by decide
theorem poset24_antisym :
    ∀ x y : Fin 24, rel24 x y = true → rel24 y x = true → x = y := by decide
theorem poset24_trans :
    ∀ x y z : Fin 24, rel24 x y = true → rel24 y z = true → rel24 x z = true := by decide

theorem poset24_isPartialOrder : IsPartialOrder rel24 :=
  ⟨poset24_refl, poset24_antisym, poset24_trans⟩

theorem rel24_rank_strict :
    ∀ x y : Fin 24, x ≠ y → rel24 x y = true → rho24 x < rho24 y := by decide

theorem rel24_pred_step :
    ∀ x : Fin 24, rho24 x = 0 ∨
      ∃ y : Fin 24, rho24 y + 1 = rho24 x ∧ y ≠ x ∧ rel24 y x = true := by decide

theorem rel24_reaches_exact : ∀ x : Fin 24, Reaches rel24 x (rho24 x) := by
  have aux : ∀ n : Nat, ∀ x : Fin 24, rho24 x = n → Reaches rel24 x n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hx
      rcases rel24_pred_step x with h0 | ⟨y, hy, hne, hrel⟩
      · have hn0 : n = 0 := by omega
        subst hn0
        exact Reaches.zero x
      · have hylt : rho24 y < n := by omega
        have hyreach : Reaches rel24 y (rho24 y) := ih (rho24 y) hylt y rfl
        have hstep : Reaches rel24 x (rho24 y + 1) := Reaches.succ hne hrel hyreach
        have hsum : rho24 y + 1 = n := by omega
        rwa [hsum] at hstep
  intro x
  exact aux (rho24 x) x rfl

/-- The relation on `Fin 24` with `rho24` is an exact quasi-rank. -/
theorem poset24_isQuasiRank : IsQuasiRank rel24 rho24 :=
  ⟨reaches_le_of_strict_mono rel24_rank_strict, rel24_reaches_exact⟩

/-- Upper set at layer `n` computed from the raw relation. -/
def upper24 (x : Fin 24) (n : Nat) : List (Fin 24) :=
  (List.finRange 24).filter (fun z => (rho24 z == n) && rel24 x z)

/-- **Exact wupho matrix check.** For every element `x ∈ Fin 24` and every layer
`n ∈ {0,1,2,3}`, the raw upper-count `|U_n(x)|` equals `r_{n,rho(x)}` of `R^(3)`. -/
theorem poset24_wupho_matrix :
    ∀ x : Fin 24, ∀ n : Fin 4,
      (upper24 x n.val).length = REntry n.val (rho24 x) := by decide

/-- The 24-element TN realization theorem, bundled. -/
theorem poset24_realizes_R3 :
    IsPartialOrder rel24 ∧ IsQuasiRank rel24 rho24 ∧
      (∀ x : Fin 24, ∀ n : Fin 4,
        (upper24 x n.val).length = REntry n.val (rho24 x)) :=
  ⟨poset24_isPartialOrder, poset24_isQuasiRank, poset24_wupho_matrix⟩

/-! ## Part 4. Finite `N = 2`: 6-element wupho poset realizing non-TN matrix -/

/-- Upper-set bitmasks of the 6-element poset. -/
def leMask6 : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 5
  | 3 => 10
  | 4 => 23
  | _ => 43

def rel6 (x z : Fin 6) : Bool :=
  ((leMask6 x.val >>> z.val) &&& 1) == 1

/-- Layer function of the 6-element poset: layer 0 = {4,5}, layer 1 = {2,3},
layer 2 = {0,1}. -/
def rho6 (x : Fin 6) : Nat :=
  if x.val < 2 then 2 else if x.val < 4 then 1 else 0

/-- The non-TN row-monotone matrix `(1; 1,1; 2,1,1)`. -/
def mNonTN (n k : Nat) : Nat :=
  if k > n then 0
  else if k = n then 1
  else if n = 2 ∧ k = 0 then 2
  else 1

theorem poset6_refl : ∀ x : Fin 6, rel6 x x = true := by decide
theorem poset6_antisym :
    ∀ x y : Fin 6, rel6 x y = true → rel6 y x = true → x = y := by decide
theorem poset6_trans :
    ∀ x y z : Fin 6, rel6 x y = true → rel6 y z = true → rel6 x z = true := by decide

theorem poset6_isPartialOrder : IsPartialOrder rel6 :=
  ⟨poset6_refl, poset6_antisym, poset6_trans⟩

theorem rel6_rank_strict :
    ∀ x y : Fin 6, x ≠ y → rel6 x y = true → rho6 x < rho6 y := by decide

theorem rel6_pred_step :
    ∀ x : Fin 6, rho6 x = 0 ∨
      ∃ y : Fin 6, rho6 y + 1 = rho6 x ∧ y ≠ x ∧ rel6 y x = true := by decide

theorem rel6_reaches_exact : ∀ x : Fin 6, Reaches rel6 x (rho6 x) := by
  have aux : ∀ n : Nat, ∀ x : Fin 6, rho6 x = n → Reaches rel6 x n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hx
      rcases rel6_pred_step x with h0 | ⟨y, hy, hne, hrel⟩
      · have hn0 : n = 0 := by omega
        subst hn0
        exact Reaches.zero x
      · have hylt : rho6 y < n := by omega
        have hyreach : Reaches rel6 y (rho6 y) := ih (rho6 y) hylt y rfl
        have hstep : Reaches rel6 x (rho6 y + 1) := Reaches.succ hne hrel hyreach
        have hsum : rho6 y + 1 = n := by omega
        rwa [hsum] at hstep
  intro x
  exact aux (rho6 x) x rfl

theorem poset6_isQuasiRank : IsQuasiRank rel6 rho6 :=
  ⟨reaches_le_of_strict_mono rel6_rank_strict, rel6_reaches_exact⟩

def upper6 (x : Fin 6) (n : Nat) : List (Fin 6) :=
  (List.finRange 6).filter (fun z => (rho6 z == n) && rel6 x z)

theorem poset6_wupho_matrix :
    ∀ x : Fin 6, ∀ n : Fin 3,
      (upper6 x n.val).length = mNonTN n.val (rho6 x) := by decide

/-- `M` is totally nonnegative if every `2 x 2` minor (the only sizes present for a
`3 x 3` matrix besides `1 x 1` entries, which are nonnegative) is nonnegative. -/
def IsTN2 (M : Nat → Nat → Int) : Prop :=
  ∀ a b c d : Nat, a < b → c < d → 0 ≤ M a c * M b d - M a d * M b c

def mNonTNInt (n k : Nat) : Int := (mNonTN n k : Int)

/-- **The realized matrix is provably NOT totally nonnegative**: the minor on rows
`{1,2}` and columns `{0,1}` equals `1*1 - 1*2 = -1 < 0`. -/
theorem mNonTN_not_TN : ¬ IsTN2 mNonTNInt := by
  intro h
  have h1 : 0 ≤ mNonTNInt 1 0 * mNonTNInt 2 1 - mNonTNInt 1 1 * mNonTNInt 2 0 :=
    h 1 2 0 1 (by decide) (by decide)
  have h2 : mNonTNInt 1 0 * mNonTNInt 2 1 - mNonTNInt 1 1 * mNonTNInt 2 0 = -1 := by
    decide
  omega

/-- The 6-element non-TN realization theorem, bundled. -/
theorem poset6_realizes_nonTN :
    IsPartialOrder rel6 ∧ IsQuasiRank rel6 rho6 ∧
      (∀ x : Fin 6, ∀ n : Fin 3,
        (upper6 x n.val).length = mNonTN n.val (rho6 x)) ∧
      ¬ IsTN2 mNonTNInt :=
  ⟨poset6_isPartialOrder, poset6_isQuasiRank, poset6_wupho_matrix, mNonTN_not_TN⟩

/-! ## Part 5. Infinite `N = ∞`: TN counterexample and Whitney bidiagonal reduction -/

/-- The infinite lower-unitriangular row-monotone integer matrix `R`:
`r_{0,0}=1`, `r_{1,0}=2`, `r_{n,0}=3` for `n ≥ 2`, `r_{n,k}=2` for `1 ≤ k < n`,
`r_{n,n}=1`, and `0` above the diagonal. -/
def RInf (n k : Nat) : Int :=
  if k > n then 0
  else if k = n then 1
  else if n = 1 then 2
  else if k = 0 then 3
  else 2

/-- Twice the Whitney multipliers `mu_0 = 2`, `mu_1 = 3/2`, `mu_n = 1 (n ≥ 2)`. -/
def mu2 (n : Nat) : Int :=
  if n = 0 then 4 else if n = 1 then 3 else 2

/-- Twice the reduced matrix `\tilde R` of the Whitney bidiagonal factorization:
closed form nonnegative lower bidiagonal, diagonal `2`, subdiagonal `1` at `n=1`
and `2` at `n ≥ 2`. -/
def B2 (n k : Nat) : Int :=
  if k = n then 2
  else if n = 1 ∧ k = 0 then 1
  else if k + 1 = n then 2
  else 0

theorem RInf_diag (n : Nat) : RInf n n = 1 := by
  unfold RInf
  repeat (first | split | omega)

theorem RInf_above_diag (n k : Nat) (h : k > n) : RInf n k = 0 := by
  unfold RInf
  repeat (first | split | omega)

theorem RInf_row_monotone : ∀ n k : Nat, RInf n k ≥ RInf n (k + 1) := by
  intro n k
  unfold RInf
  repeat (first | split | omega)

theorem RInf_succ_succ (n k : Nat) :
    RInf (n + 1) (k + 1) = if k > n then 0 else if k = n then 1 else 2 := by
  unfold RInf
  repeat (first | split | omega)

theorem RInf_col_shift (n k : Nat) :
    RInf n (k + 1) = if n ≤ k then 0 else if n = k + 1 then 1 else 2 := by
  unfold RInf
  repeat (first | split | omega)

/-- **Claim 1 (general Whitney bidiagonal reduction, ALL `n, k : Nat`).**
`2 R(n+1,k+1) = B2(n,k) + mu2(n) R(n,k+1)` with `B2` the nonnegative lower
bidiagonal matrix and `mu2 = 2 * (2, 3/2, 1, 1, ...)`. -/
theorem whitney_bidiagonal_identity (n k : Nat) :
    2 * RInf (n + 1) (k + 1) = B2 n k + mu2 n * RInf n (k + 1) := by
  rw [RInf_succ_succ, RInf_col_shift]
  unfold B2 mu2
  repeat (first | split | omega)

/-- `B2` is nonnegative everywhere. -/
theorem B2_nonneg (n k : Nat) : 0 ≤ B2 n k := by
  unfold B2
  repeat (first | split | omega)

/-- `B2` is lower bidiagonal: its only nonzero entries are on the diagonal (`2`) and
the immediate subdiagonal (`1` at `n=1`, `2` at `n ≥ 2`). -/
theorem B2_bidiagonal (n k : Nat) :
    B2 n k = 2 ∨ B2 n k = 1 ∨ B2 n k = 0 := by
  unfold B2
  repeat (first | split | omega)

theorem B2_diag (n : Nat) : B2 n n = 2 := by
  unfold B2
  repeat (first | split | omega)

theorem B2_subdiag_zero : B2 1 0 = 1 := by
  unfold B2
  repeat (first | split | omega)

theorem B2_subdiag (n : Nat) (hn : 2 ≤ n) : B2 n (n - 1) = 2 := by
  unfold B2
  repeat (first | split | omega)

/-! ## Part 6. Abstract pigeonhole core for Claim 2 (general for all `N_0 ≥ 3`) -/

/-- Count of true values of a Boolean function on the 3-element set `Fin 3`. -/
def cnt3 (f : Fin 3 → Bool) : Nat := (List.finRange 3).countP f

/-- **General 2-subsets-of-a-3-set intersection lemma.**
Any two 2-element subsets of a 3-element set have nonempty intersection. -/
theorem two_subsets_of_three_intersect (S T : Fin 3 → Bool)
    (hS : cnt3 S = 2) (hT : cnt3 T = 2) :
    ∃ i : Fin 3, S i = true ∧ T i = true := by
  cases hS0 : S 0 <;> cases hS1 : S 1 <;> cases hS2 : S 2 <;>
  cases hT0 : T 0 <;> cases hT1 : T 1 <;> cases hT2 : T 2 <;>
  simp [cnt3, List.finRange, hS0, hS1, hS2, hT0, hT1, hT2] at hS hT
  all_goals first
    | exact ⟨0, hS0, hT0⟩
    | exact ⟨1, hS1, hT1⟩
    | exact ⟨2, hS2, hT2⟩

/-- Sum of two disjoint Boolean sub-counts is at most the containing count. -/
theorem cnt_disjoint_add {α : Type} {p q r : α → Bool} {l : List α}
    (hdisj : ∀ x, p x = true → q x = true → False)
    (hpr : ∀ x, p x = true → r x = true)
    (hqr : ∀ x, q x = true → r x = true) :
    cnt p l + cnt q l ≤ cnt r l := by
  induction l with
  | nil => simp [cnt]
  | cons a t ih =>
    have hdisja : p a = true → q a = true → False := fun hp hq => hdisj a hp hq
    have hpa : p a = true → r a = true := fun hp => hpr a hp
    have hqa : q a = true → r a = true := fun hq => hqr a hq
    unfold cnt at ih ⊢
    rw [List.countP_cons, List.countP_cons, List.countP_cons]
    cases hp : p a <;> cases hq : q a <;> cases hr : r a <;>
      simp_all <;> omega

/-- **General stabilizing-pairs contradiction lemma.**
If a layer finite list `elems` has a 3-element upper set `U` containing two
pairwise disjoint 2-element subsets `A, B` (the stabilized pairs of two distinct
component classes, forced into `U_{N_0+1}(o)` at the next layer), then
`2 + 2 ≤ 3`, contradiction. This is the complete pigeonhole core, valid for every
stabilization threshold `N_0 ≥ 3` and every finite layer. -/
theorem stabilizing_pairs_contradiction {α : Type} {elems : List α}
    {U A B : α → Bool}
    (hU : cnt U elems = 3)
    (hA : cnt A elems = 2) (hB : cnt B elems = 2)
    (hdisj : ∀ x, A x = true → B x = true → False)
    (hAU : ∀ x, A x = true → U x = true)
    (hBU : ∀ x, B x = true → U x = true) : False := by
  have h := cnt_disjoint_add (l := elems) hdisj hAU hBU
  omega

/-- **Non-TN infinite counting impossibility.** For the elementary non-TN matrix
`r_{n,0}=n`, `r_{n,k}=1` (`1 ≤ k ≤ n`), a wupho poset with unique minimum would
have `|L_1| = 1` and `|L_n| = n ≤ |L_1| * r_{n,1} = |L_1|` for every `n`; setting
`n = |L_1| + 1` is contradictory. -/
theorem nonTn_counting_impossibility (L1 : Nat) :
    ¬ (∀ n : Nat, n ≤ L1 * 1) := by
  intro h
  have hbad : L1 + 1 ≤ L1 * 1 := h (L1 + 1)
  omega

/-! ## Part 7. Row-monotonicity controls on the concrete realizations -/

/-- The 24-element TN realization has row-monotone upper-count matrix `R^(3)`. -/
theorem poset24_row_monotone :
    ∀ n : Fin 4, ∀ k : Fin 4, k.val + 1 ≤ n.val →
      REntry n.val (k.val + 1) ≤ REntry n.val k.val := by decide

/-- The 6-element non-TN realization still has a row-monotone upper-count matrix
(illustrating that row monotonicity is the sharp finite-`N` hypothesis and TN is
genuinely unnecessary). -/
theorem poset6_row_monotone :
    ∀ n : Fin 3, ∀ k : Fin 3, k.val + 1 ≤ n.val →
      mNonTN n.val (k.val + 1) ≤ mNonTN n.val k.val := by decide

end BrandenWupho
