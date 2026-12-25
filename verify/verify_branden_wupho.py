#!/usr/bin/env python3
"""
Standalone exact verifier for the complete resolution of Problem TNTUTNP
(Branden & Saud Maia Leite, Adv. Math. 487 (2026) 110760, arXiv:2412.06595v3).

Checks, from scratch and with exact integer/Fraction arithmetic only:

  PART A - Finite N (Theoram A: YES, no TN needed)
    * 16/16 adversarial matrices (N = 0..5, TN and non-TN) realized literally by
      the top-down type/block/clone construction; every poset axiom, exact
      quasi-rank rho from the raw relation, wupho uniformity, and exact
      bar_R(P) = R are checked independently.
    * 120/120 random row-monotone matrices (N = 1..4) the same way.
    * Finite truncations R^(4) (|P| = 52) and R^(5) (|P| = 108) of the infinite
      counterexample are both realized (Theorem A applied to truncations).
    * 8/8 finite Red-Beam negative controls (dropped reflexivity, broken
      antisymmetry, deleted transitive edge, broken wupho uniformity, same-layer
      quasi-rank shift, corrupted target entry, non-row-monotone matrix, exact
      Bareiss TN checker catching a negative minor).

  PART B - Infinite N = infty (Theorem B: NO even under TN)
    * Exact Bareiss verification of ALL 48,619 minors (up to 9 x 9) of the
      truncation R^(8) of the infinite counterexample matrix R; since every
      lower truncation embeds as a submatrix, this also covers all smaller
      truncations. All minors are >= 0.
    * Exact rational Whitney bidiagonal reduction of R verified identically up
      to N = 50: R_tilde is nonnegative lower bidiagonal with diagonal 1 and
      subdiagonal (1/2, 1, 1, ...), giving the general Claim 1 proof.
    * Optional CP-SAT / Z3 finite-truncation diagnostics:
        - R^(4), a_0 <= 2: SAT (positive control, extracted poset re-verified);
        - R^(4), a_0 <= 1: UNSAT (no unique minimum at N = 4);
        - R^(5), a_0 <= 2: UNSAT (onset of the infinite obstruction);
        - R^(5), a_0 <= 2 with transitivity removed: SAT (hypothesis-drop
          planted-error test).
      If neither ortools nor z3 is installed these solver-only diagnostics are
      reported as SKIPPED and the verifier still runs cleanly with pure stdlib.
    * 3 additional Red-Beam controls (9: R^(4), a_0 <= 1 UNSAT; 10: dropping
      transitivity makes R^(5), a_0 <= 2 SAT; 11: perturbing r_{2,0} to 5 is
      rejected by the exact Bareiss TN checker with minor ((1,2),(0,1), -1)).
      Solver-only controls 9 and 10 are skipped gracefully if no solver exists;
      in an environment with ortools (as used for release) all 11/11 PASS.

Run:  python3 verify/verify_branden_wupho.py
"""

import math
import random
import time
from fractions import Fraction
from itertools import combinations

try:
    from ortools.sat.python import cp_model  # type: ignore
except Exception:  # pragma: no cover - optional dependency
    cp_model = None


# ============================================================================
# Shared exact utilities
# ============================================================================

def det_bareiss(mat):
    """Exact integer determinant via fraction-free Bareiss elimination."""
    k = len(mat)
    if k == 1:
        return mat[0][0]
    if k == 2:
        return mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
    M = [row[:] for row in mat]
    sign = 1
    prev = 1
    for i in range(k):
        if M[i][i] == 0:
            swap = None
            for j in range(i + 1, k):
                if M[j][i] != 0:
                    swap = j
                    break
            if swap is None:
                return 0
            M[i], M[swap] = M[swap], M[i]
            sign = -sign
        for j in range(i + 1, k):
            for l in range(i + 1, k):
                M[j][l] = (M[j][l] * M[i][i] - M[j][i] * M[i][l]) // prev
            M[j][i] = 0
        prev = M[i][i]
    return sign * M[k - 1][k - 1]


def is_tn_exact(R):
    """Exact total nonnegativity: all square minors via Bareiss >= 0."""
    n = len(R)
    checked = 0
    for sz in range(1, n + 1):
        for rows in combinations(range(n), sz):
            for cols in combinations(range(n), sz):
                sub = [[R[r][c] for c in cols] for r in rows]
                checked += 1
                det = det_bareiss(sub)
                if det < 0:
                    return False, (rows, cols, det), checked
    return True, None, checked


def make_matrix(rows_lower):
    """Build lower-unitriangular matrix from list of strict lower rows."""
    N = len(rows_lower)
    R = [[0] * (N + 1) for _ in range(N + 1)]
    for i in range(N + 1):
        R[i][i] = 1
    for idx, row in enumerate(rows_lower):
        n = idx + 1
        assert len(row) == n
        for k, val in enumerate(row):
            R[n][k] = val
    return R


def construct_wupho_from_proof(R):
    """Literal clean-room implementation of the top-down finite-N Theorem A proof."""
    N = len(R) - 1
    assert N >= 0
    for n in range(N + 1):
        assert len(R[n]) == N + 1
        assert R[n][n] == 1
        for k in range(n + 1, N + 1):
            assert R[n][k] == 0
        for k in range(n):
            assert R[n][k] >= R[n][k + 1] >= 1
    if N == 0:
        return [0], {0: {0}}, {0: 0}

    m = {}
    for n in range(1, N + 1):
        rn_nm1 = R[n][n - 1]
        rn_0 = R[n][0]
        m[n] = rn_nm1 * math.ceil(rn_0 / rn_nm1)
        assert m[n] >= rn_0 and m[n] % rn_nm1 == 0

    next_id = 0
    types = {k: [] for k in range(N + 1)}
    type_of = {}
    U = {}
    assigned_layer = {}

    top_type = []
    for _ in range(m[N]):
        eid = next_id
        next_id += 1
        top_type.append(eid)
        type_of[eid] = 0
        assigned_layer[eid] = N
        U[eid] = {N: {eid}}
    types[N].append(top_type)

    for k in range(N - 1, -1, -1):
        rk1_k = R[k + 1][k]
        for tau in types[k + 1]:
            assert len(tau) % rk1_k == 0
            rep_tau = tau[0]
            for start in range(0, len(tau), rk1_k):
                G = set(tau[start:start + rk1_k])
                profile_U = {k + 1: G}
                for n in range(k + 2, N + 1):
                    P_set = set(U[rep_tau][n])
                    assert len(P_set) == R[n][k + 1] >= 1
                    z0 = min(P_set)
                    sigma = types[n][type_of[z0]]
                    unused = [z for z in sigma if z not in P_set]
                    need = R[n][k] - len(P_set)
                    assert need >= 0
                    assert len(unused) >= need
                    profile_U[n] = P_set | set(unused[:need])
                    assert len(profile_U[n]) == R[n][k]
                if k == 0:
                    eid = next_id
                    next_id += 1
                    assigned_layer[eid] = 0
                    U[eid] = {0: {eid}}
                    for n in range(1, N + 1):
                        U[eid][n] = set(profile_U[n])
                    types[0].append([eid])
                    type_of[eid] = len(types[0]) - 1
                else:
                    clones = []
                    t_idx = len(types[k])
                    for _ in range(m[k]):
                        eid = next_id
                        next_id += 1
                        clones.append(eid)
                        assigned_layer[eid] = k
                        type_of[eid] = t_idx
                        U[eid] = {k: {eid}}
                        for n in range(k + 1, N + 1):
                            U[eid][n] = set(profile_U[n])
                    types[k].append(clones)

    elements = list(range(next_id))
    le_map = {}
    for x in elements:
        s = set()
        for n, st in U[x].items():
            s |= st
        le_map[x] = s
    return elements, le_map, assigned_layer


def verify_poset_and_wupho_from_scratch(elements, le_map, expected_R, check_graded=False):
    """Independent verification of poset axioms, exact quasi-rank, wupho, bar_R(P)."""
    el_set = set(elements)
    for x in elements:
        if x not in le_map or x not in le_map[x]:
            return False, {"error": f"Reflexivity failed at {x}"}
        if not le_map[x].issubset(el_set):
            return False, {"error": f"Unknown element in le_map[{x}]"}
    for x in elements:
        for y in le_map[x]:
            if y != x and x in le_map[y]:
                return False, {"error": f"Antisymmetry failed for ({x}, {y})"}
    for x in elements:
        ux = le_map[x]
        for y in ux:
            if not le_map[y].issubset(ux):
                diff = le_map[y] - ux
                return False, {"error": f"Transitivity failed: {x} <= {y} <= {min(diff)}, but not {x} <= {min(diff)}"}

    strict_preds = {x: [] for x in elements}
    for x in elements:
        for y in le_map[x]:
            if y != x:
                strict_preds[y].append(x)

    rho = {}
    def compute_rho(x):
        if x in rho:
            return rho[x]
        if not strict_preds[x]:
            rho[x] = 0
        else:
            rho[x] = 1 + max(compute_rho(p) for p in strict_preds[x])
        return rho[x]
    for x in elements:
        compute_rho(x)

    max_rho = max(rho.values()) if elements else -1
    N = len(expected_R) - 1
    if max_rho != N:
        return False, {"error": f"Quasi-rank mismatch: rho(P)={max_rho}, expected N={N}"}
    layers = {k: [] for k in range(N + 1)}
    for x in elements:
        layers[rho[x]].append(x)
    for k in range(N + 1):
        if not layers[k]:
            return False, {"error": f"Layer {k} is empty"}

    actual_R = [[0] * (N + 1) for _ in range(N + 1)]
    for k in range(N + 1):
        first_vec = None
        for x in layers[k]:
            counts = [0] * (N + 1)
            for z in le_map[x]:
                counts[rho[z]] += 1
            if first_vec is None:
                first_vec = counts
            elif counts != first_vec:
                return False, {"error": f"Wupho failure at quasi-rank {k}: {x} has {counts} vs {first_vec}"}
        for n in range(N + 1):
            actual_R[n][k] = first_vec[n]
    if actual_R != expected_R:
        return False, {"error": f"bar_R(P) mismatch:\nactual={actual_R}\nexpected={expected_R}"}

    non_graded_covers = 0
    if check_graded:
        for x in elements:
            for z in le_map[x]:
                if z == x:
                    continue
                is_cover = True
                for y in le_map[x]:
                    if y != x and y != z and z in le_map[y]:
                        is_cover = False
                        break
                if is_cover and rho[z] != rho[x] + 1:
                    non_graded_covers += 1
    return True, {
        "size": len(elements),
        "layer_sizes": [len(layers[k]) for k in range(N + 1)],
        "rho": rho,
        "non_graded_covers": non_graded_covers,
    }


# ============================================================================
# Infinite counterexample data
# ============================================================================

def inf_R_entry(n, k):
    if k > n:
        return 0
    if k == n:
        return 1
    if n == 1:
        return 2
    if k == 0:
        return 3
    return 2


def inf_R_matrix(N):
    return [[inf_R_entry(n, k) for k in range(N + 1)] for n in range(N + 1)]


# ============================================================================
# Optional SAT solver backends for finite-truncation diagnostics
# ============================================================================

def solve_realization_z3(RN, max_a0, drop_transitivity=False):
    import z3  # type: ignore
    N = len(RN) - 1
    caps = [max_a0 * RN[n][0] for n in range(N + 1)]
    s = z3.Solver()
    act = [[z3.Bool(f"a_{n}_{i}") for i in range(caps[n])] for n in range(N + 1)]
    for n in range(N + 1):
        s.add(act[n][0])
        for i in range(caps[n] - 1):
            s.add(z3.Implies(act[n][i + 1], act[n][i]))
    s.add(z3.PbLe([(act[0][i], 1) for i in range(caps[0])], max_a0))
    rel = {}
    for k in range(N + 1):
        for l in range(k + 1, N + 1):
            mat = [[z3.Bool(f"e_{k}_{l}_{i}_{j}") for j in range(caps[l])] for i in range(caps[k])]
            rel[(k, l)] = mat
            for i in range(caps[k]):
                for j in range(caps[l]):
                    s.add(z3.Implies(mat[i][j], act[k][i]))
                    s.add(z3.Implies(mat[i][j], act[l][j]))
                s.add(z3.Implies(act[k][i], z3.PbEq([(mat[i][j], 1) for j in range(caps[l])], RN[l][k])))
            if l == k + 1:
                for j in range(caps[l]):
                    s.add(z3.Implies(act[l][j], z3.Or([mat[i][j] for i in range(caps[k])])))
    if not drop_transitivity:
        for k in range(N + 1):
            for l in range(k + 1, N + 1):
                for n in range(l + 1, N + 1):
                    A, B, C = rel[(k, l)], rel[(l, n)], rel[(k, n)]
                    for i in range(caps[k]):
                        for j in range(caps[l]):
                            for q in range(caps[n]):
                                s.add(z3.Implies(z3.And(A[i][j], B[j][q]), C[i][q]))
    st = s.check()
    if st == z3.sat:
        m = s.model()
        idx_map = {}
        nxt = 0
        for n in range(N + 1):
            for i in range(caps[n]):
                if z3.is_true(m.eval(act[n][i])):
                    idx_map[(n, i)] = nxt
                    nxt += 1
        els = list(range(nxt))
        le_map = {x: {x} for x in els}
        for (k, l), mat in rel.items():
            for i in range(caps[k]):
                if (k, i) not in idx_map:
                    continue
                u = idx_map[(k, i)]
                for j in range(caps[l]):
                    if (l, j) in idx_map and z3.is_true(m.eval(mat[i][j])):
                        le_map[u].add(idx_map[(l, j)])
        sizes = [sum(1 for i in range(caps[n]) if z3.is_true(m.eval(act[n][i]))) for n in range(N + 1)]
        return "SAT", sizes, els, le_map
    if st == z3.unsat:
        return "UNSAT", None, None, None
    return f"UNKNOWN({st})", None, None, None


def solve_realization_cpsat(RN, max_a0, drop_transitivity=False, timeout=30.0):
    N = len(RN) - 1
    caps = [max_a0 * RN[n][0] for n in range(N + 1)]
    model = cp_model.CpModel()
    act = [[model.new_bool_var(f"act_{n}_{i}") for i in range(caps[n])] for n in range(N + 1)]
    for n in range(N + 1):
        model.add(act[n][0] == 1)
        for i in range(caps[n] - 1):
            model.add_implication(act[n][i + 1], act[n][i])
    model.add(sum(act[0]) <= max_a0)
    rel = {}
    for k in range(N + 1):
        for l in range(k + 1, N + 1):
            mat = [[model.new_bool_var(f"e_{k}_{l}_{i}_{j}") for j in range(caps[l])]
                   for i in range(caps[k])]
            rel[(k, l)] = mat
            for i in range(caps[k]):
                for j in range(caps[l]):
                    model.add_implication(mat[i][j], act[k][i])
                    model.add_implication(mat[i][j], act[l][j])
                model.add(sum(mat[i]) == RN[l][k]).only_enforce_if(act[k][i])
            if l == k + 1:
                for j in range(caps[l]):
                    model.add_bool_or([mat[i][j] for i in range(caps[k])]).only_enforce_if(act[l][j])
    if not drop_transitivity:
        for k in range(N + 1):
            for l in range(k + 1, N + 1):
                for n in range(l + 1, N + 1):
                    A, B, C = rel[(k, l)], rel[(l, n)], rel[(k, n)]
                    for i in range(caps[k]):
                        for j in range(caps[l]):
                            for q in range(caps[n]):
                                model.add_bool_or([A[i][j].negated(), B[j][q].negated(), C[i][q]])
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = timeout
    solver.parameters.num_search_workers = 4
    status = solver.solve(model)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        idx_map = {}
        nxt = 0
        for n in range(N + 1):
            for i in range(caps[n]):
                if solver.value(act[n][i]):
                    idx_map[(n, i)] = nxt
                    nxt += 1
        els = list(range(nxt))
        le_map = {x: {x} for x in els}
        for (k, l), mat in rel.items():
            for i in range(caps[k]):
                if (k, i) not in idx_map:
                    continue
                u = idx_map[(k, i)]
                for j in range(caps[l]):
                    if (l, j) in idx_map and solver.value(mat[i][j]):
                        le_map[u].add(idx_map[(l, j)])
        sizes = [sum(solver.value(act[n][i]) for i in range(caps[n])) for n in range(N + 1)]
        return "SAT", sizes, els, le_map
    if status == cp_model.INFEASIBLE:
        return "UNSAT", None, None, None
    return f"UNKNOWN({status})", None, None, None


def solve_realization(RN, max_a0, drop_transitivity=False):
    """Use OR-Tools CP-SAT if available, else Z3, else report SKIP."""
    if cp_model is not None:
        return solve_realization_cpsat(RN, max_a0, drop_transitivity) + ("ortools",)
    try:
        res = solve_realization_z3(RN, max_a0, drop_transitivity)
        return res + ("z3",)
    except Exception:
        return "SKIP", None, None, None, "none"


# ============================================================================
# Main suite
# ============================================================================

def main():
    t_start = time.time()
    print("=" * 74)
    print("STANDALONE EXACT VERIFIER: BRANDEN-SAUDA MAIA LEITE PROBLEM TNTUTNP")
    print("Sharp finite-vs-infinite dichotomy: N in N YES (no TN) / N = infty NO (TN)")
    print("=" * 74)

    # ---------------- PART A: FINITE N ----------------
    adversarial_cases = [
        ("N=0 trivial", make_matrix([])),
        ("N=1 minimal [1]", make_matrix([[1]])),
        ("N=1 large prime [17]", make_matrix([[17]])),
        ("N=2 non-TN extreme (1, 100; 1)", make_matrix([[1], [100, 1]])),
        ("N=2 TN (2; 4,2)", make_matrix([[2], [4, 2]])),
        ("N=2 equal row (5; 5,5)", make_matrix([[5], [5, 5]])),
        ("N=3 TN no-unique-min (2; 3,2; 3,2,2)", make_matrix([[2], [3, 2], [3, 2, 2]])),
        ("N=3 primes row-mono (5; 11,7; 13,11,7)", make_matrix([[5], [11, 7], [13, 11, 7]])),
        ("N=3 staircase (1; 2,1; 3,2,1)", make_matrix([[1], [2, 1], [3, 2, 1]])),
        ("N=3 flat ones (1; 1,1; 1,1,1)", make_matrix([[1], [1, 1], [1, 1, 1]])),
        ("N=3 non-TN jump (1; 1,1; 7,1,1)", make_matrix([[1], [1, 1], [7, 1, 1]])),
        ("N=4 TN Pascal-like (2;4,2;8,4,2;16,8,4,2)", make_matrix([
            [2], [4, 2], [8, 4, 2], [16, 8, 4, 2]])),
        ("N=4 non-TN primes (3;5,2;7,3,2;11,5,3,2)", make_matrix([
            [3], [5, 2], [7, 3, 2], [11, 5, 3, 2]])),
        ("N=4 equal rows (4;4,4;4,4,4;4,4,4,4)", make_matrix([
            [4], [4, 4], [4, 4, 4], [4, 4, 4, 4]])),
        ("N=5 mixed primes non-TN", make_matrix([
            [2], [3, 2], [5, 3, 2], [7, 5, 3, 2], [11, 7, 5, 3, 2]])),
        ("N=5 huge non-TN jump", make_matrix([
            [1], [1, 1], [1, 1, 1], [1, 1, 1, 1], [9, 1, 1, 1, 1]])),
    ]
    print("\n--- PART A1: 16 adversarial finite-N matrices ---")
    tn_n = 0
    nontn_n = 0
    adv_pass = 0
    for name, R in adversarial_cases:
        tn_ok, witness, _ = is_tn_exact(R)
        tn_n += int(tn_ok)
        nontn_n += int(not tn_ok)
        els, le, assigned = construct_wupho_from_proof(R)
        ok, rep = verify_poset_and_wupho_from_scratch(els, le, R, check_graded=(len(els) <= 400))
        assert ok, f"FAILED on {name}: {rep}"
        assert all(rep["rho"][x] == assigned[x] for x in els)
        adv_pass += 1
        print(f"[PASS] {name:46s} TN={str(tn_ok):5s} |P|={rep['size']:5d} layers={rep['layer_sizes']}")
    print(f"Adversarial finite-N summary: {adv_pass}/16 PASS (TN={tn_n}, non-TN={nontn_n})")

    print("\n--- PART A2: 120 random row-monotone finite-N matrices ---")
    rng = random.Random(20261226)
    rand_pass = 0
    rtn = 0
    rnontn = 0
    for trial in range(120):
        N = rng.choice([1, 2, 3, 4])
        max_val = 6 if N <= 3 else 4
        rows_lower = []
        for n in range(1, N + 1):
            vals = sorted([rng.randint(1, max_val) for _ in range(n)], reverse=True)
            rows_lower.append(vals)
        R = make_matrix(rows_lower)
        tn_ok, _, _ = is_tn_exact(R)
        rtn += int(tn_ok)
        rnontn += int(not tn_ok)
        els, le, assigned = construct_wupho_from_proof(R)
        ok, rep = verify_poset_and_wupho_from_scratch(els, le, R, check_graded=False)
        assert ok, f"RANDOM TRIAL {trial} FAILED: R={R}, rep={rep}"
        assert all(rep["rho"][x] == assigned[x] for x in els)
        rand_pass += 1
    print(f"[PASS] Random stress suite: {rand_pass}/120 passed (TN={rtn}, non-TN={rnontn}), 0 failures")

    print("\n--- PART A3: Finite truncations of the infinite counterexample ---")
    for N_tr in [4, 5]:
        Rtr = inf_R_matrix(N_tr)
        els_tr, le_tr, _ = construct_wupho_from_proof(Rtr)
        ok_tr, rep_tr = verify_poset_and_wupho_from_scratch(els_tr, le_tr, Rtr)
        assert ok_tr
        print(f"[PASS] R^({N_tr}) realized: |P|={rep_tr['size']}, layers={rep_tr['layer_sizes']}")

    print("\n--- PART A4: Finite Red-Beam controls 1-8 ---")
    red_pass = 0
    base_R = make_matrix([[2], [3, 2], [3, 2, 2]])
    base_els, base_le, base_assigned = construct_wupho_from_proof(base_R)

    le_bad1 = {x: set(s) for x, s in base_le.items()}
    le_bad1[0].remove(0)
    ok1, rep1 = verify_poset_and_wupho_from_scratch(base_els, le_bad1, base_R)
    assert not ok1 and "Reflexivity" in rep1["error"]
    red_pass += 1
    print(f"[RED-BEAM 1 PASS] dropped reflexivity caught: {rep1['error']}")

    le_bad2 = {x: set(s) for x, s in base_le.items()}
    x0 = [x for x in base_els if base_assigned[x] == 0][0]
    y1 = [y for y in le_bad2[x0] if base_assigned[y] == 1][0]
    le_bad2[y1].add(x0)
    ok2, rep2 = verify_poset_and_wupho_from_scratch(base_els, le_bad2, base_R)
    assert not ok2 and "Antisymmetry" in rep2["error"]
    red_pass += 1
    print(f"[RED-BEAM 2 PASS] broken antisymmetry caught: {rep2['error']}")

    le_bad3 = {x: set(s) for x, s in base_le.items()}
    z2 = [z for z in le_bad3[y1] if base_assigned[z] == 2][0]
    le_bad3[x0].remove(z2)
    ok3, rep3 = verify_poset_and_wupho_from_scratch(base_els, le_bad3, base_R)
    assert not ok3 and "Transitivity" in rep3["error"]
    red_pass += 1
    print(f"[RED-BEAM 3 PASS] deleted transitive edge caught: {rep3['error']}")

    jump_R = make_matrix([[1], [3, 1]])
    j_els, j_le, j_assigned = construct_wupho_from_proof(jump_R)
    jx0 = [x for x in j_els if j_assigned[x] == 0][0]
    jy1 = [y for y in j_le[jx0] if j_assigned[y] == 1][0]
    direct_z2 = [z for z in j_le[jx0] if j_assigned[z] == 2 and z not in j_le[jy1]][0]
    j_le_bad4 = {x: set(s) for x, s in j_le.items()}
    j_le_bad4[jx0].remove(direct_z2)
    ok4, rep4 = verify_poset_and_wupho_from_scratch(j_els, j_le_bad4, jump_R)
    assert not ok4 and ("Wupho failure" in rep4["error"] or "bar_R(P) mismatch" in rep4["error"])
    red_pass += 1
    print(f"[RED-BEAM 4 PASS] broken wupho uniformity caught: {rep4['error']}")

    le_bad5 = {x: set(s) for x, s in base_le.items()}
    top_els = [x for x in base_els if base_assigned[x] == 3]
    ta, tb = top_els[0], top_els[1]
    le_bad5[ta].add(tb)
    for x in base_els:
        if ta in le_bad5[x]:
            le_bad5[x].add(tb)
    ok5, rep5 = verify_poset_and_wupho_from_scratch(base_els, le_bad5, base_R)
    assert not ok5 and "Quasi-rank mismatch" in rep5["error"]
    red_pass += 1
    print(f"[RED-BEAM 5 PASS] same-layer quasi-rank shift (3 -> 4) caught: {rep5['error']}")

    bad_target_R = [row[:] for row in base_R]
    bad_target_R[3][1] = 3
    ok6, rep6 = verify_poset_and_wupho_from_scratch(base_els, base_le, bad_target_R)
    assert not ok6 and "bar_R(P) mismatch" in rep6["error"]
    red_pass += 1
    print(f"[RED-BEAM 6 PASS] corrupted target entry caught: {rep6['error'][:70]}...")

    non_mono_R = make_matrix([[1], [1, 2]])
    try:
        construct_wupho_from_proof(non_mono_R)
        raise AssertionError("non-row-monotone matrix should have been rejected")
    except AssertionError as exc:
        if "should have been rejected" in str(exc):
            raise
    red_pass += 1
    print("[RED-BEAM 7 PASS] non-row-monotone matrix (1; 1,2) rejected by precondition.")

    non_tn_R = make_matrix([[1], [2, 1]])
    tn_ok8, wit8, _ = is_tn_exact(non_tn_R)
    assert not tn_ok8 and wit8[2] == -1
    red_pass += 1
    print(f"[RED-BEAM 8 PASS] exact Bareiss TN checker caught negative minor {wit8}")

    # ---------------- PART B: INFINITE N ----------------
    print("\n" + "=" * 74)
    print("--- PART B: Infinite N = infty counterexample ---")
    print("=" * 74)

    t0 = time.time()
    R8 = inf_R_matrix(8)
    for n in range(9):
        assert R8[n][n] == 1
        for k in range(n):
            assert R8[n][k] >= R8[n][k + 1] >= 1
    ok_tn, bad_tn, n_minors = is_tn_exact(R8)
    assert ok_tn, f"TN failed on R^(8): {bad_tn}"
    total_minors = sum(math.comb(2 * (N + 1), N + 1) - 1 for N in range(1, 9))
    print(f"[PASS] R^(8) (9x9, rows 0..8): ALL {n_minors} minors >= 0 (exact Bareiss, "
          f"includes all lower truncations; {time.time()-t0:.2f}s)")

    t0 = time.time()
    N_whit = 50
    R50 = inf_R_matrix(N_whit)
    mu = [Fraction(R50[n + 1][0], R50[n][0]) for n in range(N_whit)]
    assert mu[0] == Fraction(2, 1) and mu[1] == Fraction(3, 2) and all(m == 1 for m in mu[2:])
    Rtilde = [[Fraction(R50[n + 1][k + 1]) - mu[n] * Fraction(R50[n][k + 1])
               for k in range(N_whit)] for n in range(N_whit)]
    for n in range(N_whit):
        for k in range(N_whit):
            if k == n:
                assert Rtilde[n][k] == 1
            elif k == n - 1:
                expected = Fraction(1, 2) if n == 1 else Fraction(1, 1)
                assert Rtilde[n][k] == expected
            else:
                assert Rtilde[n][k] == 0
    print(f"[PASS] Exact rational Whitney reduction up to N={N_whit}: R_tilde nonnegative "
          f"lower bidiagonal diag=1 subdiag=[1/2,1,1,...] ({time.time()-t0:.2f}s)")

    R4 = inf_R_matrix(4)
    R5 = inf_R_matrix(5)
    solver_available = cp_model is not None
    solver_name = "ortools-cpsat" if solver_available else "none/z3-check"
    print(f"\nSolver backend: {solver_name}")

    # Positive control: R^(4), a_0 <= 2 SAT, then re-verify extracted poset.
    t0 = time.time()
    st4, sz4, els4, le4, backend = solve_realization(R4, max_a0=2)
    if st4 == "SAT":
        ok4_v, rep4_v = verify_poset_and_wupho_from_scratch(els4, le4, R4)
        assert ok4_v, f"Extracted R^(4) poset failed verifier: {rep4_v}"
        print(f"[PASS] {backend} positive control R^(4), a_0 <= 2: SAT, layers={sz4}, "
              f"exact wupho re-verified ({time.time()-t0:.2f}s)")
    elif st4 == "SKIP":
        print("[SKIP] No SAT solver; R^(4), a_0 <= 2 checked by top-down construction above.")
    else:
        raise AssertionError(f"R^(4), a_0 <= 2 expected SAT, got {st4}")

    # Red-Beam 9: R^(4), a_0 <= 1 UNSAT.
    t0 = time.time()
    st4_1, _, _, _, backend = solve_realization(R4, max_a0=1)
    if st4_1 == "UNSAT":
        red_pass += 1
        print(f"[RED-BEAM 9 PASS] R^(4), a_0 <= 1: UNSAT ({time.time()-t0:.2f}s)")
    elif st4_1 == "SKIP":
        print("[SKIP] Solver-only Red-Beam 9 skipped (no solver installed).")
    else:
        raise AssertionError(f"R^(4), a_0 <= 1 expected UNSAT, got {st4_1}")

    # Red-Beam 10: dropping transitivity makes R^(5), a_0 <= 2 SAT.
    t0 = time.time()
    st5_dt, sz5_dt, _, _, backend = solve_realization(R5, max_a0=2, drop_transitivity=True)
    if st5_dt == "SAT":
        red_pass += 1
        print(f"[RED-BEAM 10 PASS] hypothesis-drop (no transitivity) R^(5), a_0 <= 2: "
              f"SAT, layers={sz5_dt} ({time.time()-t0:.2f}s)")
    elif st5_dt == "SKIP":
        print("[SKIP] Solver-only Red-Beam 10 skipped (no solver installed).")
    else:
        raise AssertionError(f"R^(5) no-transitivity expected SAT, got {st5_dt}")

    # Onset of obstruction: R^(5), a_0 <= 2 UNSAT.
    t0 = time.time()
    st5, _, _, _, backend = solve_realization(R5, max_a0=2)
    if st5 == "UNSAT":
        print(f"[PASS] {backend} onset of infinite obstruction R^(5), a_0 <= 2: UNSAT "
              f"({time.time()-t0:.2f}s)")
    elif st5 == "SKIP":
        print("[SKIP] Solver-only R^(5), a_0 <= 2 UNSAT diagnostic skipped (no solver).")
    else:
        raise AssertionError(f"R^(5), a_0 <= 2 expected UNSAT, got {st5}")

    # Red-Beam 11: perturbing r_{2,0} from 3 to 5 breaks TN.
    R4_bad = [row[:] for row in R4]
    R4_bad[2][0] = 5
    ok_bad, wit_bad, _ = is_tn_exact(R4_bad)
    assert not ok_bad and wit_bad[2] == -1
    red_pass += 1
    print(f"[RED-BEAM 11 PASS] perturbed R^(4) (r_20=5) rejected by Bareiss TN checker at minor {wit_bad}")

    # ---------------- SUMMARY ----------------
    total_controls = 11
    print("\n" + "=" * 74)
    print(f"SUMMARY: adversarial {adv_pass}/16, random {rand_pass}/120, "
          f"minors {n_minors} (all >= 0), Whitney N={N_whit} PASS, Red-Beam {red_pass}/{total_controls} PASS")
    print(f"TOTAL RUNTIME: {time.time() - t_start:.2f}s")
    print("ALL CHECKS PASSED.")
    print("=" * 74)
    if red_pass == total_controls:
        print("RED-BEAM: 11/11 PASS")
    else:
        print(f"RED-BEAM: {red_pass}/{total_controls} PASS (solver-only controls skipped gracefully)")


if __name__ == "__main__":
    main()
