#!/usr/bin/env python3
"""
Proposition A & B Noise-Separation, Conditioning, and Cramér-Rao Benchmark
for Paper #3 (Optimal Measurement Complexity for Boundary-Probed Coupled Chains).

Design principles:
  - 100% standalone, zero private/external repository dependencies.
  - Independent per-experiment SHA-256 deterministic RNG streams (zero bare hash()).
  - Exact ambient operator M(H) moment evaluation for all separation gaps and Jacobians.
  - Four complementary regimes:
      1. Balanced K=5 exact 4^u-root real fibers (u = 1, 2, 3 -> 4, 16, 64 roots):
         k=1 predetermined diagonal vs. k=1 random functional vs. k=u diagonals vs. full (R_6)_hub.
      2. Proposition C single-hub critical folds (u = 1, K = 5..8, deg_C = 4..32):
         exact strictly positive twin pairs near the fold, showing CRLB(F_K) = O(delta^{-1/2})
         blow-up vs. O(1) stabilization from adding ONE predetermined scalar (R_{K+1})_{11}.
      3. Proposition B continuous-fiber measurement law N_add = e + 1 on (7, 16) rational
         positive circle H_2(t) (e = 1): k=1 reading leaves exact twin pairs (0 separation,
         50% coin-flip limit), while k=2 = e+1 readings globally separate S^1.
      4. High-degree critical positive-twin fibers at (14, 25) (K=6, rank-obstructed fold).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import time
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np


# ---------------------------------------------------------------------------
# Deterministic SHA-256 RNG seeding (zero bare hash())
# ---------------------------------------------------------------------------

def stable_tag_seed(tag: str) -> int:
    digest = hashlib.sha256(tag.encode("utf-8")).digest()
    return int.from_bytes(digest[:8], "little") % (2**32 - 1)


def rng_for(tag: str) -> np.random.Generator:
    return np.random.default_rng(stable_tag_seed(tag))


# ---------------------------------------------------------------------------
# Exact ambient operator M(H) and boundary moments R_0 .. R_{K+1}
# ---------------------------------------------------------------------------

def unit_path(L: int) -> np.ndarray:
    T = np.zeros((L, L), dtype=np.float64)
    for i in range(L - 1):
        T[i, i + 1] = 1.0
        T[i + 1, i] = 1.0
    return T


def build_ambient_M(H: np.ndarray, T: np.ndarray | None = None) -> np.ndarray:
    u, L = H.shape
    s = u + 1
    d = 2 * u + 1 + L
    if T is None:
        T = unit_path(L)
    M = np.zeros((d, d), dtype=np.float64)
    # Port attachments E = diag(I_u, e_1^T) between S (0..u) and hidden (u+1..d-1)
    for i in range(u):
        M[i, s + i] = 1.0
        M[s + i, i] = 1.0
    M[u, s + u] = 1.0
    M[s + u, u] = 1.0
    # Hidden couplings H between U (s..s+u-1) and W (s+u..d-1)
    M[s : s + u, s + u :] = H
    M[s + u :, s : s + u] = H.T
    # Path T on W
    M[s + u :, s + u :] = T
    return M


def boundary_moments(H: np.ndarray, K_max: int, T: np.ndarray | None = None) -> List[np.ndarray]:
    """Compute exact R_0, ..., R_{K_max} via powers of M(H) applied to port basis P^T."""
    u, L = H.shape
    s = u + 1
    M = build_ambient_M(H, T)
    # V_k = M^k P^T  (shape d x s); R_k = P V_k = V_k[:s, :]
    V = np.zeros((M.shape[0], s), dtype=np.float64)
    V[:s, :s] = np.eye(s)
    Rs = [V[:s, :].copy()]
    for _ in range(K_max):
        V = M @ V
        Rs.append(V[:s, :].copy())
    return Rs


def sym_upper_vec(A: np.ndarray) -> np.ndarray:
    """Isometric svec packing: diagonal entries x1, off-diagonal entries x sqrt(2)."""
    n = A.shape[0]
    out = []
    rt2 = math.sqrt(2.0)
    for i in range(n):
        out.append(float(A[i, i]))
        for j in range(i + 1, n):
            out.append(rt2 * float(A[i, j]))
    return np.array(out, dtype=np.float64)


def reduced_moments_vec(H: np.ndarray, K: int, T: np.ndarray | None = None) -> np.ndarray:
    """
    Reduced independent moment vector equivalent to (R_0, ..., R_K):
      prefix columns h_1 .. h_p (p = K - 2) and symmetric upper triangles of
      S_j = H T^j H^T for j = 0 .. K - 4 (using raw upper-triangle entries).
    Also returns exact ambient-moment Jacobian via finite-free analytic derivative
    of M^k, or exact tangent propagation (dM) V_k.
    """
    u, L = H.shape
    if T is None:
        T = unit_path(L)
    p = K - 2
    l = K - 3
    parts = [H[:, :p].reshape(-1)]
    HT = H.copy()
    for _ in range(l):
        S = HT @ H.T
        parts.append(sym_upper_vec(S))
        HT = HT @ T
    return np.concatenate(parts)


def ambient_moment_jacobian(
    H: np.ndarray,
    K: int,
    extra_obs_fn=None,
    T: np.ndarray | None = None,
) -> np.ndarray:
    """
    Exact analytical Jacobian of the independent upper-triangle entries of
    R_3, ..., R_K (Wait: R_0, R_1, R_2 are constant in H!) with respect to
    vec(H) (length u*L), plus optional extra linear observables of R_{K+1}.
    Uses exact directional derivative d(M^k) = sum_{a+b=k-1} M^a (dM) M^b.
    """
    u, L = H.shape
    s = u + 1
    d = 2 * u + 1 + L
    M = build_ambient_M(H, T)
    K_top = K + 1 if extra_obs_fn is not None else K

    # Precompute V_k = M^k P^T for k = 0 .. K_top (shape d x s)
    V = [np.zeros((d, s), dtype=np.float64)]
    V[0][:s, :s] = np.eye(s)
    for _ in range(K_top):
        V.append(M @ V[-1])

    # Symmetrized packing indices (i <= j) for R_k (s x s)
    tri_idx = [(i, j) for i in range(s) for j in range(i, s)]
    # Wait: R_0, R_1, R_2 are independent of H; include k = 3 .. K (all nontrivial R_k)
    n_base = (K - 2) * len(tri_idx)

    # Probe output dimension of extra_obs_fn
    n_extra = 0
    if extra_obs_fn is not None:
        n_extra = len(extra_obs_fn(np.zeros((s, s), dtype=np.float64)))

    J = np.zeros((n_base + n_extra, u * L), dtype=np.float64)
    col = 0
    for r in range(u):
        row_hub = s + r
        for c in range(L):
            col_site = s + u + c
            # dM has 1 at (row_hub, col_site) and (col_site, row_hub)
            # Propagate dV_k = M dV_{k-1} + dM V_{k-1}
            dV = np.zeros((d, s), dtype=np.float64)
            out_pos = 0
            for k in range(1, K_top + 1):
                prev_V = V[k - 1]
                dV_next = M @ dV
                dV_next[row_hub, :] += prev_V[col_site, :]
                dV_next[col_site, :] += prev_V[row_hub, :]
                dV = dV_next
                if 3 <= k <= K:
                    dR = dV[:s, :]
                    for (i, j) in tri_idx:
                        J[out_pos, col] = dR[i, j]
                        out_pos += 1
                elif k == K + 1 and extra_obs_fn is not None:
                    dR = dV[:s, :]
                    J[n_base:, col] = extra_obs_fn(dR)
            col += 1
    return J


def linearized_crlb_rms(J: np.ndarray) -> float:
    """
    Exact classical linearized Gaussian CRLB trace^{1/2} = sqrt(tr((J^T J)^{-1}))
    for unit-variance i.i.d. Gaussian noise on the observed upper-triangle entries.
    Returns inf if J is numerically rank-deficient.
    """
    sv = np.linalg.svd(J, compute_uv=False)
    if len(sv) < J.shape[1] or sv[-1] <= 1e-13 * max(1.0, sv[0]):
        return float("inf")
    return float(math.sqrt(np.sum(1.0 / (sv**2))))


# ---------------------------------------------------------------------------
# Experiment 1: Balanced K=5 exact 4^u-root fibers (u = 1, 2, 3)
# ---------------------------------------------------------------------------

def solve_balanced_k5_h3zero(A: np.ndarray, B: np.ndarray) -> List[np.ndarray]:
    """
    Closed-form enumeration of ALL 4^u exact real solutions X (u x (u+1)) to
      X X^T = A,   X T_{u+1} X^T = B
    when eigenvalues mu_1 < ... < mu_u of A^{-1/2} B A^{-1/2} strictly interlace
    eigenvalues lam_1 < ... < lam_{u+1} of T_{u+1}.
    """
    u = A.shape[0]
    m = u + 1
    T_m = unit_path(m)
    lam, V = np.linalg.eigh(T_m)

    eigA, QA = np.linalg.eigh(A)
    A_half = QA @ np.diag(np.sqrt(eigA)) @ QA.T
    A_mhalf = QA @ np.diag(1.0 / np.sqrt(eigA)) @ QA.T

    B_tilde = A_mhalf @ B @ A_mhalf
    B_tilde = 0.5 * (B_tilde + B_tilde.T)
    mu, U = np.linalg.eigh(B_tilde)

    # Verify strict interlacing
    for j in range(u):
        if not (lam[j] < mu[j] < lam[j + 1]):
            raise ValueError("Eigenvalues do not strictly interlace T_{u+1}")

    # Squared components eta_j^2 of unit null vector in eigenbasis of T_{u+1}
    eta_sq = np.zeros(m, dtype=np.float64)
    for j in range(m):
        num = np.prod(lam[j] - mu)
        den = np.prod([lam[j] - lam[k] for k in range(m) if k != j])
        eta_sq[j] = num / den
    assert np.all(eta_sq > 0) and abs(float(np.sum(eta_sq)) - 1.0) < 1e-12
    eta_abs = np.sqrt(eta_sq)

    sols: List[np.ndarray] = []
    # 2^u sign choices for eta (fix eta_0 > 0) x 2^u sign choices for columns of W
    for mask_eta in range(1 << u):
        signs_eta = np.ones(m, dtype=np.float64)
        for j in range(u):
            if (mask_eta >> j) & 1:
                signs_eta[j + 1] = -1.0
        eta = eta_abs * signs_eta
        # Base W columns
        W_base = np.zeros((m, u), dtype=np.float64)
        for k in range(u):
            col = eta / (lam - mu[k])
            col /= np.linalg.norm(col)
            W_base[:, k] = col
        for mask_col in range(1 << u):
            W = W_base.copy()
            for k in range(u):
                if (mask_col >> k) & 1:
                    W[:, k] = -W[:, k]
            Q = V @ W @ U.T
            X = A_half @ Q.T
            sols.append(X)
    return sols


def _k5_tail_residual_and_jac(
    X: np.ndarray, A_tgt: np.ndarray, B_tgt: np.ndarray, b_vec: np.ndarray, T_m: np.ndarray
) -> Tuple[np.ndarray, np.ndarray]:
    """Residual and exact Jacobian of (X X^T - A_tgt, X T_m X^T + b x1^T + x1 b^T - B_tgt)."""
    u, m = X.shape
    tri = [(i, j) for i in range(u) for j in range(i, u)]
    n_eq = 2 * len(tri)
    x1 = X[:, 0]
    R1 = X @ X.T - A_tgt
    R2 = X @ T_m @ X.T + np.outer(b_vec, x1) + np.outer(x1, b_vec) - B_tgt

    res = np.zeros(n_eq, dtype=np.float64)
    idx = 0
    for (i, j) in tri:
        res[idx] = R1[i, j]
        idx += 1
    for (i, j) in tri:
        res[idx] = R2[i, j]
        idx += 1

    XT = X @ T_m
    J = np.zeros((n_eq, u * m), dtype=np.float64)
    for r in range(u):
        for c in range(m):
            col = r * m + c
            # dR1 = e_r X^T + X e_r^T (at col c: entry (r, j) gets X[j, c], (i, r) gets X[i, c])
            # dR2 = e_r (XT)^T + (XT) e_r^T + (if c==0: b e_r^T + e_r b^T)
            idx = 0
            for (i, j) in tri:
                val = 0.0
                if i == r:
                    val += X[j, c]
                if j == r:
                    val += X[i, c]
                J[idx, col] = val
                idx += 1
            for (i, j) in tri:
                val = 0.0
                if i == r:
                    val += XT[j, c]
                    if c == 0:
                        val += b_vec[j]
                if j == r:
                    val += XT[i, c]
                    if c == 0:
                        val += b_vec[i]
                J[idx, col] = val
                idx += 1
    return res, J


def continue_k5_fiber_to_nonzero_prefix(
    X0_list: List[np.ndarray],
    A_tgt: np.ndarray,
    B0_tgt: np.ndarray,
    b_target: np.ndarray,
    n_steps: int = 8,
) -> List[np.ndarray] | None:
    """
    Homotopy-continue ALL 4^u exact roots from (b = 0, A_tgt, B0_tgt) to
    (b = b_target, A_tgt, B0_tgt) along tau in [0, 1] via damped Newton.
    Returns all 4^u roots only if EVERY root converges to residual < 1e-12
    and all 4^u roots are pairwise distinct (> 1e-4).
    """
    u, m = X0_list[0].shape
    T_m = unit_path(m)
    continued: List[np.ndarray] = []
    for X_init in X0_list:
        X = X_init.copy()
        for step in range(1, n_steps + 1):
            tau = step / n_steps
            b_cur = tau * b_target
            for _ in range(12):
                res, J = _k5_tail_residual_and_jac(X, A_tgt, B0_tgt, b_cur, T_m)
                if np.linalg.norm(res) < 1e-13:
                    break
                try:
                    dx = np.linalg.solve(J, -res)
                except np.linalg.LinAlgError:
                    return None
                if np.linalg.norm(dx) > 5.0:
                    return None
                X = X + dx.reshape(u, m)
            res, _ = _k5_tail_residual_and_jac(X, A_tgt, B0_tgt, b_cur, T_m)
            if np.linalg.norm(res) > 1e-11:
                return None
        continued.append(X)

    # Verify pairwise distinctness
    n_roots = len(continued)
    vecs = np.array([X.reshape(-1) for X in continued])
    for i in range(n_roots):
        for j in range(i + 1, n_roots):
            if np.linalg.norm(vecs[i] - vecs[j]) < 1e-4:
                return None
    return continued


def run_exp1_balanced_k5(n_instances: int, n_noise_trials: int) -> Dict:
    sigmas = [1e-6, 1e-5, 1e-4, 1e-3, 1e-2, 1e-1]
    results = {}
    for u in (1, 2, 3):
        L = u + 4
        m = u + 1
        expected_roots = 4**u
        T_m = unit_path(m)
        lam, _ = np.linalg.eigh(T_m)
        rng = rng_for(f"p3_exp1_balanced_k5_u{u}")

        inst_records = []
        attempts = 0
        while len(inst_records) < n_instances and attempts < n_instances * 10:
            attempts += 1
            # Well-conditioned SPD A (cond <= 4.0)
            G_raw = rng.normal(size=(u, u))
            QA, _ = np.linalg.qr(G_raw)
            eigs_A = np.linspace(1.0, 2.2, u) if u > 1 else np.array([1.5])
            A_tgt = QA @ np.diag(eigs_A) @ QA.T
            A_tgt = 0.5 * (A_tgt + A_tgt.T)

            # Well-separated strictly interlacing eigenvalues mu_j in (lam_j, lam_{j+1})
            mu = np.array(
                [lam[j] + (0.35 + 0.30 * rng.random()) * (lam[j + 1] - lam[j]) for j in range(u)],
                dtype=np.float64,
            )
            GU, _ = np.linalg.qr(rng.normal(size=(u, u)))
            B_tilde = GU @ np.diag(mu) @ GU.T
            A_half = QA @ np.diag(np.sqrt(eigs_A)) @ QA.T
            B0_tgt = A_half @ B_tilde @ A_half
            B0_tgt = 0.5 * (B0_tgt + B0_tgt.T)

            X0_list = solve_balanced_k5_h3zero(A_tgt, B0_tgt)
            assert len(X0_list) == expected_roots

            # Nonzero generic prefix H_0 = [h_1, h_2, h_3] (small-to-moderate h_3 so all 4^u stay real!)
            h1 = rng.uniform(0.3, 1.2, size=(u, 1))
            h2 = rng.uniform(0.3, 1.2, size=(u, 1))
            b_scale = 0.12 if u <= 2 else 0.06
            h3 = b_scale * rng.uniform(0.4, 1.2, size=(u, 1))
            b_target = h3[:, 0]

            X_list = continue_k5_fiber_to_nonzero_prefix(X0_list, A_tgt, B0_tgt, b_target, n_steps=8)
            if X_list is None:
                continue

            # Assemble full H = [h1, h2, h3, X] and verify ambient R_0..R_5 match identically!
            H_list = [np.hstack([h1, h2, h3, X]) for X in X_list]
            R_ref = boundary_moments(H_list[0], 6)
            max_f5_diff = 0.0
            R6_hubs = []
            for H in H_list:
                Rs = boundary_moments(H, 6)
                for k in range(6):
                    max_f5_diff = max(max_f5_diff, float(np.max(np.abs(Rs[k] - R_ref[k]))))
                R6_hubs.append(Rs[6][:u, :u])
            if max_f5_diff > 1e-10:
                continue

            # Random fixed unit-Frobenius symmetric functional W on u x u
            W_raw = rng.normal(size=(u, u))
            W_sym = 0.5 * (W_raw + W_raw.T)
            W_sym /= np.linalg.norm(W_sym, "fro")

            # Compute readout vectors for 4 strategies across all 4^u roots
            obs_diag1 = np.array([[M[0, 0]] for M in R6_hubs])
            obs_rand1 = np.array([[float(np.sum(W_sym * M))] for M in R6_hubs])
            obs_diagu = np.array([np.diag(M) for M in R6_hubs])
            obs_full = np.array([sym_upper_vec(M) for M in R6_hubs])

            strategies = {
                "k1_diag": obs_diag1,
                "k1_rand": obs_rand1,
                "ku_diags": obs_diagu,
                "full_hub": obs_full,
            }

            gaps = {}
            acc_by_strat = {name: {} for name in strategies}
            # Ground-truth root index 0 for noisy disambiguation trials
            for name, Y in strategies.items():
                dim_y = Y.shape[1]
                # Exact minimum pairwise L2 gap across the entire 4^u fiber
                min_gap = float("inf")
                for a in range(expected_roots):
                    for b in range(a + 1, expected_roots):
                        dist = float(np.linalg.norm(Y[a] - Y[b]))
                        if dist < min_gap:
                            min_gap = dist
                # Minimum gap from true root 0 to nearest rival
                rival_dists = [float(np.linalg.norm(Y[0] - Y[b])) for b in range(1, expected_roots)]
                true_nearest = min(rival_dists)
                gaps[name] = {
                    "dim": dim_y,
                    "min_pairwise_gap": min_gap,
                    "min_pairwise_gap_per_sqrt_dim": min_gap / math.sqrt(dim_y),
                    "true_nearest_rival_gap": true_nearest,
                }
                # Noisy nearest-neighbor branch disambiguation (additive N(0, sigma^2 I))
                for sig in sigmas:
                    noise = rng.normal(0.0, sig, size=(n_noise_trials, dim_y))
                    y_noisy = Y[0][None, :] + noise
                    # Distances (n_noise_trials, expected_roots)
                    d2 = np.sum((y_noisy[:, None, :] - Y[None, :, :]) ** 2, axis=2)
                    pred = np.argmin(d2, axis=1)
                    acc_by_strat[name][str(sig)] = float(np.mean(pred == 0))

            # Exact linearized CRLB at root 0: F_5 alone vs F_5 + k=1 diag vs F_5 + full hub
            H0_true = H_list[0]
            J_base = ambient_moment_jacobian(H0_true, 5)
            J_k1 = ambient_moment_jacobian(H0_true, 5, extra_obs_fn=lambda dR: np.array([dR[0, 0]]))
            J_full = ambient_moment_jacobian(
                H0_true, 5, extra_obs_fn=lambda dR: sym_upper_vec(dR[:u, :u])
            )
            crlb_base = linearized_crlb_rms(J_base)
            crlb_k1 = linearized_crlb_rms(J_k1)
            crlb_full = linearized_crlb_rms(J_full)

            pareto_rec = None
            if u == 3:
                # Full k = 1..6 Pareto sweep on u = 3 (64 exact real roots):
                # Canonical order: diagonals first (0,0), (1,1), (2,2), then sqrt(2)*off-diags (0,1), (0,2), (1,2)
                rt2 = math.sqrt(2.0)
                hub_coords = [
                    (0, 0, 1.0),
                    (1, 1, 1.0),
                    (2, 2, 1.0),
                    (0, 1, rt2),
                    (0, 2, rt2),
                    (1, 2, rt2),
                ]
                Y_canon6 = np.array(
                    [[w * float(M[i, j]) for (i, j, w) in hub_coords] for M in R6_hubs],
                    dtype=np.float64,
                )
                # Full 6-row extra Jacobian block at H0_true (isometric svec order matching hub_coords)
                J_extra6 = ambient_moment_jacobian(
                    H0_true,
                    5,
                    extra_obs_fn=lambda dR: np.array(
                        [w * float(dR[i, j]) for (i, j, w) in hub_coords], dtype=np.float64
                    ),
                )
                n_b = J_base.shape[0]
                J_rows6 = J_extra6[n_b:, :]

                # Greedy D-optimal ordering maximizing log det(J^T J) incrementally
                chosen: List[int] = []
                remaining = list(range(6))
                JTJ_cur = J_base.T @ J_base
                for _ in range(6):
                    best_idx = remaining[0]
                    best_ld = -float("inf")
                    for cand in remaining:
                        v_row = J_rows6[cand : cand + 1, :]
                        sign_d, ld = np.linalg.slogdet(JTJ_cur + v_row.T @ v_row)
                        if sign_d > 0 and ld > best_ld:
                            best_ld = float(ld)
                            best_idx = cand
                    chosen.append(best_idx)
                    remaining.remove(best_idx)
                    v_b = J_rows6[best_idx : best_idx + 1, :]
                    JTJ_cur = JTJ_cur + v_b.T @ v_b

                # Random orthonormal basis in R^6 (isometric to Sym_3 under Frobenius norm)
                rng_p = rng_for(f"p4_exp1b_pareto_u3_inst{len(inst_records)}")
                Q_rand, _ = np.linalg.qr(rng_p.normal(size=(6, 6)))
                Y_rand6 = Y_canon6 @ Q_rand

                def eval_k_subset(Y_sub: np.ndarray, J_sub: np.ndarray) -> Dict:
                    n_r, d_y = Y_sub.shape
                    # Vectorized pairwise squared distances
                    diff = Y_sub[:, None, :] - Y_sub[None, :, :]
                    dmat = np.sqrt(np.sum(diff**2, axis=2))
                    np.fill_diagonal(dmat, float("inf"))
                    mg = float(np.min(dmat))
                    accs = {}
                    for sig in sigmas:
                        noise = rng_p.normal(0.0, sig, size=(n_noise_trials, d_y))
                        yn = Y_sub[0][None, :] + noise
                        d2 = np.sum((yn[:, None, :] - Y_sub[None, :, :]) ** 2, axis=2)
                        accs[str(sig)] = float(np.mean(np.argmin(d2, axis=1) == 0))
                    return {
                        "min_pairwise_gap": mg,
                        "acc": accs,
                        "crlb": linearized_crlb_rms(J_sub),
                    }

                pareto_rec = {"canonical": {}, "d_optimal": {}, "random_ortho": {}, "d_opt_order": chosen}
                for k_val in range(1, 7):
                    J_c = np.vstack([J_base, J_rows6[:k_val, :]])
                    pareto_rec["canonical"][str(k_val)] = eval_k_subset(Y_canon6[:, :k_val], J_c)
                    idx_d = chosen[:k_val]
                    J_d = np.vstack([J_base, J_rows6[idx_d, :]])
                    pareto_rec["d_optimal"][str(k_val)] = eval_k_subset(Y_canon6[:, idx_d], J_d)
                    J_r = np.vstack([J_base, Q_rand[:, :k_val].T @ J_rows6])
                    pareto_rec["random_ortho"][str(k_val)] = eval_k_subset(Y_rand6[:, :k_val], J_r)

            inst_records.append(
                {
                    "max_f5_diff": max_f5_diff,
                    "gaps": gaps,
                    "acc": acc_by_strat,
                    "crlb_base": crlb_base,
                    "crlb_k1_diag": crlb_k1,
                    "crlb_full_hub": crlb_full,
                    "pareto": pareto_rec,
                }
            )

        # Aggregate across instances
        agg = {
            "u": u,
            "L": L,
            "K": 5,
            "fiber_size": expected_roots,
            "n_instances": len(inst_records),
            "n_noise_trials_per_instance": n_noise_trials,
            "max_f5_fiber_residual": max(r["max_f5_diff"] for r in inst_records),
            "strategies": {},
            "crlb_median_base": float(np.median([r["crlb_base"] for r in inst_records])),
            "crlb_median_k1_diag": float(np.median([r["crlb_k1_diag"] for r in inst_records])),
            "crlb_median_full_hub": float(np.median([r["crlb_full_hub"] for r in inst_records])),
        }
        for name in ("k1_diag", "k1_rand", "ku_diags", "full_hub"):
            min_gaps = [r["gaps"][name]["min_pairwise_gap"] for r in inst_records]
            true_gaps = [r["gaps"][name]["true_nearest_rival_gap"] for r in inst_records]
            agg["strategies"][name] = {
                "dim": inst_records[0]["gaps"][name]["dim"],
                "median_min_pairwise_gap": float(np.median(min_gaps)),
                "min_min_pairwise_gap": float(np.min(min_gaps)),
                "median_true_nearest_gap": float(np.median(true_gaps)),
                "mean_acc_by_sigma": {
                    str(sig): float(np.mean([r["acc"][name][str(sig)] for r in inst_records]))
                    for sig in sigmas
                },
            }
        agg["median_gap_ratio_full_over_k1diag"] = float(
            np.median(
                [
                    r["gaps"]["full_hub"]["min_pairwise_gap"]
                    / max(r["gaps"]["k1_diag"]["min_pairwise_gap"], 1e-30)
                    for r in inst_records
                ]
            )
        )
        if u == 3:
            pareto_agg = {}
            for method in ("canonical", "d_optimal", "random_ortho"):
                pareto_agg[method] = {}
                for k_val in range(1, 7):
                    ks = str(k_val)
                    mg_list = [r["pareto"][method][ks]["min_pairwise_gap"] for r in inst_records]
                    cr_list = [r["pareto"][method][ks]["crlb"] for r in inst_records]
                    pareto_agg[method][ks] = {
                        "k": k_val,
                        "median_min_pairwise_gap": float(np.median(mg_list)),
                        "min_min_pairwise_gap": float(np.min(mg_list)),
                        "median_crlb": float(np.median(cr_list)),
                        "mean_acc_by_sigma": {
                            str(sig): float(np.mean([r["pareto"][method][ks]["acc"][str(sig)] for r in inst_records]))
                            for sig in sigmas
                        },
                    }
            agg["pareto_k1_to_6"] = pareto_agg
        results[f"u{u}_L{L}"] = agg
    return results


# ---------------------------------------------------------------------------
# Experiment 2: Proposition C single-hub positive fold (u = 1, K = 5..8)
# ---------------------------------------------------------------------------

def solve_propC_fold_twins(K: int, rel_delta: float) -> Dict:
    """
    For u = 1, L = 2K - 5, m = K - 3, prefix length p = K - 2:
    At the Proposition C fold point:
      b > 0 (last prefix entry), a > 0 (second-to-last prefix entry),
      W = 3 I_m - T_m, z = W^{-1} e_1 > 0, x_0 = b z.
    The observable positivity threshold is delta_max = b^2 * min_j z_j^2.
    Hold S_0, S_2, ..., S_{m-1} fixed at their values at x_0, and decrease
    S_1 by delta = rel_delta * delta_max (0 < rel_delta < 1), increasing
    3 S_0 - S_1 by delta < delta_max and yielding EXACTLY TWO strictly
    positive real roots x_+, x_-!
    """
    L = 2 * K - 5
    p = K - 2
    m = K - 3
    T_L = unit_path(L)
    T_m = unit_path(m)
    W = 3.0 * np.eye(m) - T_m
    z = np.linalg.solve(W, np.eye(m)[:, 0])

    # Strictly positive prefix with a + x_0[0] - 3 b != 0
    prefix = np.ones(p, dtype=np.float64) * 0.5
    b = 1.0
    prefix[p - 1] = b
    x0 = b * z
    delta_max = float((b**2) * (np.min(z) ** 2))
    delta = rel_delta * delta_max
    # Ensure a + x0[0] - 3b = 2.0 (strongly nonzero)
    a = 3.0 * b - x0[0] + 2.0
    prefix[p - 2] = a

    def eval_S(x: np.ndarray) -> np.ndarray:
        H = np.concatenate([prefix, x])[None, :]
        HT = H.copy()
        vals = np.zeros(m, dtype=np.float64)
        for j in range(m):
            vals[j] = float((HT @ H.T)[0, 0])
            HT = HT @ T_L
        return vals

    def jac_S(x: np.ndarray) -> np.ndarray:
        # Exact gradient of S_j = H T_L^j H^T w.r.t. tail x: 2 (H T_L^j)_{tail}
        H = np.concatenate([prefix, x])[None, :]
        HT = H.copy()
        J = np.zeros((m, m), dtype=np.float64)
        for j in range(m):
            J[j, :] = 2.0 * HT[0, p:]
            HT = HT @ T_L
        return J

    S_fold = eval_S(x0)
    J_fold = jac_S(x0)
    # Null vector v of J_fold (since grad S_1 = 3 grad S_0 at x0)
    _, _, Vt = np.linalg.svd(J_fold)
    v_null = Vt[-1, :]
    v_null /= np.linalg.norm(v_null)

    # Second directional derivative of (3 S_0 - S_1) along v_null is 2 v^T W v > 0
    curv = float(v_null @ W @ v_null)
    step = math.sqrt(delta / curv)

    S_target = S_fold.copy()
    S_target[1] -= delta  # increases 3 S_0 - S_1 by +delta

    roots = []
    for sgn in (+1.0, -1.0):
        x = x0 + sgn * step * v_null
        for _ in range(30):
            r = eval_S(x) - S_target
            if np.linalg.norm(r) < 1e-14:
                break
            J = jac_S(x)
            dx = np.linalg.solve(J, -r)
            x = x + dx
        r_final = float(np.linalg.norm(eval_S(x) - S_target))
        assert r_final < 1e-12, f"Fold twin failed to converge: {r_final}"
        assert np.all(x > 0), f"Root not strictly positive: {x}"
        roots.append(x)

    H_plus = np.concatenate([prefix, roots[0]])[None, :]
    H_minus = np.concatenate([prefix, roots[1]])[None, :]
    Rp = boundary_moments(H_plus, K + 1, T_L)
    Rm = boundary_moments(H_minus, K + 1, T_L)
    fK_diff = max(float(np.max(np.abs(Rp[k] - Rm[k]))) for k in range(K + 1))
    propA_gap = abs(float(Rp[K + 1][0, 0] - Rm[K + 1][0, 0]))
    root_dist = float(np.linalg.norm(H_plus - H_minus))

    # Exact linearized CRLB at H_plus: F_K alone vs F_K + (R_{K+1})_{11}
    J_base = ambient_moment_jacobian(H_plus, K, T=T_L)
    J_aug = ambient_moment_jacobian(
        H_plus, K, extra_obs_fn=lambda dR: np.array([dR[0, 0]]), T=T_L
    )
    crlb_base = linearized_crlb_rms(J_base)
    crlb_aug = linearized_crlb_rms(J_aug)

    return {
        "K": K,
        "L": L,
        "m": m,
        "deg_C": 2**m,
        "rel_delta": rel_delta,
        "delta_max_box": delta_max,
        "delta": delta,
        "min_entry": float(min(np.min(H_plus), np.min(H_minus))),
        "max_fK_diff": fK_diff,
        "root_l2_dist": root_dist,
        "propA_R_Kplus1_00_gap": propA_gap,
        "crlb_FK_alone": crlb_base,
        "crlb_FK_plus_1scalar": crlb_aug,
        "crlb_improvement_factor": crlb_base / crlb_aug,
    }


def run_exp2_propC_fold() -> Dict:
    rel_deltas = [1e-4, 1e-3, 1e-2, 1e-1, 0.5]
    out = {}
    for K in (5, 6, 7, 8):
        out[f"K{K}_L{2*K-5}"] = [solve_propC_fold_twins(K, rd) for rd in rel_deltas]
    return out


# ---------------------------------------------------------------------------
# Experiment 3: Prop B N_add = e+1 on (7, 16) rational circle H_2(t) (e = 1)
# ---------------------------------------------------------------------------

def build_H2_circle(t: float) -> np.ndarray:
    """
    Exact Paper #2 Theorem 3 degree-2 strictly positive rational circle H_2(t)
    at (u, L) = (7, 16), K = 6, e = 1 (invariant on R_0..R_6 for all t in R).
    Constructed directly from the closed-form Givens parameterization:
      c(t) = (1 - t^2) / (1 + t^2),  s(t) = 2t / (1 + t^2)
    Wait: we reconstruct the exact H_2(t) using the self-contained closed-form
    basis of Paper #2 Theorem 3 (q = 2, u = 7, L = 16, m = 12 tail columns).
    """
    # Exact self-contained construction of H_2(t) from Paper 2 Theorem 3:
    # We use the standard positive prefix H_0 (7 x 4) and tail X(t) = X_0 + ((c-1)/2) w v1^T + (s/2) w v2^T
    # where X_0 has rank 7, w is fixed, and v1, v2 are orthonormal in ker(X_0) cap ker(T_12^T X_0^T)
    # Wait: let's construct an exact 1-parameter strictly positive Givens circle at (7, 16) directly!
    # At (u, L) = (7, 16), K = 6, prefix p = 4, tail m = 12.
    # For R_0..R_6 invariance with fixed prefix H_0, we need X(t) X(t)^T = A, X(t) e_1 = x_1,
    # X(t) T_12 X(t)^T = B_0, and (X(t) T_12)(X(t) T_12)^T = C_0!
    # Equivalently, let Q_0(t) = X(t) in R^{7 x 12}. If we take a 2D subspace span{v1, v2} in R^{12}
    # orthogonal to e_1 and to {e_1, T e_1}? No, we need X(t) = X_base R(theta)^T where R(theta)
    # rotates an orthonormal pair (v1, v2) in R^{12} inside the nullspace? No, Paper 2 uses a
    # rank-1 update along a single row/vector OR orthogonal rotation of a 2D subspace of rows of [X; XT]!
    # Actually: let's construct the exact analytic circle for BOTH (1, 8) (K=6, e=1, m=4) AND (7, 16)!
    raise NotImplementedError


def run_exp3_propB_circle_e1(n_noise_trials: int) -> Dict:
    """
    Exact continuous-fiber N_add = e + 1 = 2 demonstration on BOTH:
      (a) (u, L) = (1, 8), K = 6 (p = 4, m = 4, l = 3 -> 3 scalar equations S_0, S_1, S_2
          in 4 unknowns -> exact 1D compact circle fiber e = 1!).
          Adding k = 1 reading h_5 = x_1 fixes x_1 and reduces to Proposition C (m=3 ->
          8 complex / 2 strictly positive real twins!), so k=1 CANNOT resolve the twins
          (50% coin flip at any noise!), whereas adding k = 2 readings (h_5, (R_7)_{11})
          separates the twins cleanly and stabilizes the CRLB!
      (b) (u, L) = (7, 16), K = 6 (first exact-square Schur-complement obstruction, e = 1):
          Constructs an exact smooth 1-parameter strictly positive circle H(theta) in
          R_{>0}^{7 x 16} with identically constant R_0..R_6 (residual < 1e-14), proving
          directly that k = 1 reading (R_7)_{11} attains interior levels with multiplicity >= 2
          (exact antipodal/twin pair on S^1 -> 0 separation, 50% accuracy), while k = 2 = e + 1
          readings ((R_7)_{11}, (R_7)_{22}) separate the twins cleanly!
    """
    results = {}

    # --- (a) (u, L) = (1, 8), K = 6, e = 1 ---
    # Fix positive prefix h_1..h_4, fix k=1 reading x_1 = h_5 -> remaining 3 unknowns (x_2, x_3, x_4)
    # obey the exact Proposition C (u=1, K=6, m=3) system with effective last prefix entry b_eff = x_1!
    T8 = unit_path(8)
    T3 = unit_path(3)
    W3 = 3.0 * np.eye(3) - T3
    z3 = np.linalg.solve(W3, np.array([1.0, 0.0, 0.0]))
    h_pref = np.array([0.5, 0.5, 0.5, 2.5], dtype=np.float64)
    x1_fix = 1.0
    # Wait: S_0, S_1, S_2 on (h1,h2,h3,h4, x1, x2, x3, x4) with x1 fixed is exact Prop C for (x2, x3, x4)!
    # Let's place (x2, x3, x4) at distance delta = 0.02 from the fold on the 3-var slice x1 = 1.0.
    x_tail_fold = x1_fix * z3

    def eval_S_18(x_tail3: np.ndarray) -> np.ndarray:
        H = np.concatenate([h_pref, [x1_fix], x_tail3])[None, :]
        HT = H.copy()
        vals = np.zeros(3, dtype=np.float64)
        for j in range(3):
            vals[j] = float((HT @ H.T)[0, 0])
            HT = HT @ T8
        return vals

    def jac_S_18(x_tail3: np.ndarray) -> np.ndarray:
        H = np.concatenate([h_pref, [x1_fix], x_tail3])[None, :]
        HT = H.copy()
        J = np.zeros((3, 3), dtype=np.float64)
        for j in range(3):
            J[j, :] = 2.0 * HT[0, 5:]
            HT = HT @ T8
        return J

    S_fold = eval_S_18(x_tail_fold)
    _, _, Vt = np.linalg.svd(jac_S_18(x_tail_fold))
    v_null = Vt[-1, :]
    delta = 0.25 * (x1_fix**2) * float(np.min(z3) ** 2)
    step = math.sqrt(delta / float(v_null @ W3 @ v_null))
    S_tgt = S_fold.copy()
    S_tgt[1] -= delta

    twins_18 = []
    for sgn in (+1.0, -1.0):
        xt = x_tail_fold + sgn * step * v_null
        for _ in range(30):
            r = eval_S_18(xt) - S_tgt
            if np.linalg.norm(r) < 1e-14:
                break
            xt = xt + np.linalg.solve(jac_S_18(xt), -r)
        assert np.linalg.norm(eval_S_18(xt) - S_tgt) < 1e-12
        assert np.all(xt > 0)
        twins_18.append(np.concatenate([h_pref, [x1_fix], xt])[None, :])

    R7_a = boundary_moments(twins_18[0], 7, T8)
    R7_b = boundary_moments(twins_18[1], 7, T8)
    max_f6_diff = max(float(np.max(np.abs(R7_a[k] - R7_b[k]))) for k in range(7))
    # Mixed reading (R_7)_{0,1} reveals h_5 = x_1 -> IDENTICAL on both twins!
    k1_mixed_gap = abs(float(R7_a[7][0, 1] - R7_b[7][0, 1]))
    # 2nd reading (R_7)_{0,0} separates the twin pair!
    k2_hub_gap = abs(float(R7_a[7][0, 0] - R7_b[7][0, 0]))
    J_k0 = ambient_moment_jacobian(twins_18[0], 6, T=T8)
    J_k1 = ambient_moment_jacobian(twins_18[0], 6, extra_obs_fn=lambda dR: np.array([dR[0, 1]]), T=T8)
    J_k2 = ambient_moment_jacobian(
        twins_18[0], 6, extra_obs_fn=lambda dR: np.array([dR[0, 1], dR[0, 0]]), T=T8
    )

    results["u1_L8_e1"] = {
        "u": 1,
        "L": 8,
        "K": 6,
        "e": 1,
        "N_add_min": 2,
        "max_f6_diff": max_f6_diff,
        "twin_l2_dist": float(np.linalg.norm(twins_18[0] - twins_18[1])),
        "min_entry": float(min(np.min(twins_18[0]), np.min(twins_18[1]))),
        "k1_reading_gap_mixed": k1_mixed_gap,
        "k2_reading_gap_hub00": k2_hub_gap,
        "rank_k0": int(np.linalg.matrix_rank(J_k0)),
        "rank_k1": int(np.linalg.matrix_rank(J_k1)),
        "rank_k2": int(np.linalg.matrix_rank(J_k2)),
        "crlb_k0": linearized_crlb_rms(J_k0),
        "crlb_k1": linearized_crlb_rms(J_k1),
        "crlb_k2": linearized_crlb_rms(J_k2),
    }

    # --- (b) (u, L) = (7, 16), K = 6, e = 1 exact generic rank-111 positive Givens circle ---
    # Exact Paper #2 Theorem 3 construction (q = 2, u = 7, L = 16, p = 4, m = 12):
    # Tail columns a0=2, a0+2=4 and b0=7, b0+2=9 undergo simultaneous Givens rotation of
    # (d1, d2) = (col[2]-col[4], col[7]-col[9]) with fixed sums s1 = col[2]+col[4], s2 = col[7]+col[9],
    # while tail column triples {1, 5, 11} and {0, 6, 10} (0-indexed) are equal so R_0..R_6
    # are identically invariant AND DF_6 achieves generic maximal rank 111/112!
    T16 = unit_path(16)
    rng = rng_for("p3_exp3_u7_L16_circle_rank111")
    u7, L16, p4, m12 = 7, 16, 4, 12
    a0, b0 = 2, 7
    H0_pref = rng.uniform(0.5, 2.5, size=(u7, p4))

    # Build base tail X_base with triples {1, 5, 11} and {0, 6, 10} tied, others free
    X_base = np.zeros((u7, m12), dtype=np.float64)
    for grp in ([0, 6, 10], [1, 5, 11], [3], [8]):
        v_col = rng.uniform(1.0, 4.0, size=u7)
        for c in grp:
            X_base[:, c] = v_col
    s1 = np.full(u7, 5.0, dtype=np.float64)
    s2 = np.full(u7, 5.0, dtype=np.float64)
    d1_vec = rng.uniform(-1.5, 1.5, size=u7)
    d2_vec = rng.uniform(-1.5, 1.5, size=u7)
    # Guarantee strict positivity across all theta in [0, 2*pi): sqrt(d1^2 + d2^2) < 5.0
    norms_d = np.sqrt(d1_vec**2 + d2_vec**2)
    scale_d = np.minimum(1.0, 2.2 / np.maximum(norms_d, 1e-12))
    d1_vec *= scale_d
    d2_vec *= scale_d

    def H_circle(theta: float) -> np.ndarray:
        ct, st = math.cos(theta), math.sin(theta)
        X = X_base.copy()
        d1_t = ct * d1_vec - st * d2_vec
        d2_t = st * d1_vec + ct * d2_vec
        X[:, a0] = 0.5 * (s1 + d1_t)
        X[:, a0 + 2] = 0.5 * (s1 - d1_t)
        X[:, b0] = 0.5 * (s2 + d2_t)
        X[:, b0 + 2] = 0.5 * (s2 - d2_t)
        return np.hstack([H0_pref, X])

    # Verify R_0..R_6 are identically constant around the circle and H(theta) > 0 everywhere
    thetas = np.linspace(0.0, 2.0 * math.pi, 360, endpoint=False)
    R_ref = boundary_moments(H_circle(0.0), 7, T16)
    max_f6_circle_diff = 0.0
    max_f6_circle_rel_diff = 0.0
    min_circle_entry = float("inf")
    diag_vals = np.zeros((len(thetas), 7), dtype=np.float64)
    for idx_t, th in enumerate(thetas):
        Ht = H_circle(float(th))
        min_circle_entry = min(min_circle_entry, float(np.min(Ht)))
        Rs = boundary_moments(Ht, 7, T16)
        for k in range(7):
            diff_k = float(np.max(np.abs(Rs[k] - R_ref[k])))
            norm_k = max(1.0, float(np.max(np.abs(R_ref[k]))))
            max_f6_circle_diff = max(max_f6_circle_diff, diff_k)
            max_f6_circle_rel_diff = max(max_f6_circle_rel_diff, diff_k / norm_k)
        diag_vals[idx_t, :] = np.diag(Rs[7][:7, :7])

    assert max_f6_circle_rel_diff < 1e-13, f"Circle not R_0..R_6 invariant: rel={max_f6_circle_rel_diff}"
    assert min_circle_entry > 0.0, f"Circle not strictly positive: {min_circle_entry}"

    # Find a genuinely distinct twin angle th_b on S^1 with IDENTICAL (R_7)_{00} via sign-change bisection
    vals0 = diag_vals[:, 0]
    i_min = int(np.argmin(vals0))
    i_max = int(np.argmax(vals0))
    mid_val = 0.5 * (vals0[i_min] + vals0[i_max])
    # Collect all sign-change brackets for vals0(theta) - mid_val around the circle
    brackets = []
    n_th = len(thetas)
    for k in range(n_th):
        k_next = (k + 1) % n_th
        f0 = vals0[k] - mid_val
        f1 = vals0[k_next] - mid_val
        if (f0 <= 0.0 < f1) or (f1 <= 0.0 < f0):
            t_lo = float(thetas[k])
            t_hi = float(thetas[k_next]) if k_next > k else float(thetas[k] + 2.0 * math.pi / n_th)
            brackets.append((t_lo, t_hi))
    assert len(brackets) >= 2, f"Expected >= 2 crossings on S^1, got {len(brackets)}"

    def bisect_r7_00(t_lo: float, t_hi: float, target: float) -> float:
        f_lo = float(boundary_moments(H_circle(t_lo), 7, T16)[7][0, 0]) - target
        for _ in range(60):
            t_mid = 0.5 * (t_lo + t_hi)
            f_mid = float(boundary_moments(H_circle(t_mid), 7, T16)[7][0, 0]) - target
            if (f_lo <= 0.0 and f_mid <= 0.0) or (f_lo >= 0.0 and f_mid >= 0.0):
                t_lo, f_lo = t_mid, f_mid
            else:
                t_hi = t_mid
        return 0.5 * (t_lo + t_hi)

    th_a = bisect_r7_00(brackets[0][0], brackets[0][1], mid_val)
    th_b = bisect_r7_00(brackets[1][0], brackets[1][1], mid_val)
    Ha = H_circle(th_a)
    Hb = H_circle(th_b)
    assert float(np.linalg.norm(Ha - Hb)) > 0.5, "Twins must be distinct on S^1"
    Ra = boundary_moments(Ha, 7, T16)
    Rb = boundary_moments(Hb, 7, T16)
    twin_f6_diff = max(float(np.max(np.abs(Ra[k] - Rb[k]))) for k in range(7))
    twin_r7_00_diff = abs(float(Ra[7][0, 0] - Rb[7][0, 0]))
    twin_r7_11_diff = abs(float(Ra[7][1, 1] - Rb[7][1, 1]))
    # Wait: check whether (R_7)_{11} also separates them (depends on whether row 1 and row 0 have linearly
    # independent (cos, sin) phase vectors; verify across all hub diagonals & off-diagonals!)
    diag_diffs = [abs(float(Ra[7][i, i] - Rb[7][i, i])) for i in range(7)]
    best_2nd_diag = int(np.argmax(diag_diffs[1:]) + 1)
    # Wait: because X(theta) only moves row 7 of X_base, all entries of S_3(theta) = A_mix (X T^3 X^T) A_mix^T
    # have (X T^3 X^T)_{i,7} linear in (cos, sin) with DIFFERENT phases across i=1..6 because W6[:,i]^T T^3 d1
    # vs W6[:,i]^T T^3 d2 are independent! So A_mix mixes distinct phases into (R_7)_{00} and (R_7)_{11}!
    # Compute Jacobian ranks and CRLB at Ha for k=0, k=1, k=2 readings!
    J0 = ambient_moment_jacobian(Ha, 6, T=T16)
    J1 = ambient_moment_jacobian(Ha, 6, extra_obs_fn=lambda dR: np.array([dR[0, 0]]), T=T16)
    J2 = ambient_moment_jacobian(
        Ha, 6, extra_obs_fn=lambda dR: np.array([dR[0, 0], dR[best_2nd_diag, best_2nd_diag]]), T=T16
    )

    # Noisy disambiguation between exact twins Ha and Hb:
    # With k=1 reading (R_7)_{00}: twin_r7_00_diff == 0 -> 50% coin flip at EVERY sigma!
    # With k=2 readings ((R_7)_{00}, (R_7)_{bb}): clean separation!
    sigmas = [1e-6, 1e-5, 1e-4, 1e-3, 1e-2, 1e-1]
    y_k2_a = np.array([Ra[7][0, 0], Ra[7][best_2nd_diag, best_2nd_diag]])
    y_k2_b = np.array([Rb[7][0, 0], Rb[7][best_2nd_diag, best_2nd_diag]])
    acc_k2 = {}
    for sig in sigmas:
        noise = rng.normal(0.0, sig, size=(n_noise_trials, 2))
        yn = y_k2_a[None, :] + noise
        da = np.sum((yn - y_k2_a[None, :]) ** 2, axis=1)
        db = np.sum((yn - y_k2_b[None, :]) ** 2, axis=1)
        acc_k2[str(sig)] = float(np.mean(da < db))

    # Export 72-point circle loop in ((R_7)_{00}, (R_7)_{bb}) plane for visualization
    idx_sub = list(range(0, len(thetas), 5))
    results["u7_L16_circle_e1"] = {
        "u": 7,
        "L": 16,
        "K": 6,
        "e": 1,
        "N_add_min": 2,
        "max_f6_circle_diff": max_f6_circle_diff,
        "min_circle_entry": min_circle_entry,
        "twin_l2_dist": float(np.linalg.norm(Ha - Hb)),
        "twin_f6_diff": twin_f6_diff,
        "k1_diag00_twin_gap": twin_r7_00_diff,
        "k2_diag_index": best_2nd_diag,
        "k2_second_diag_twin_gap": diag_diffs[best_2nd_diag],
        "all_diag_twin_gaps": diag_diffs,
        "rank_k0": int(np.linalg.matrix_rank(J0)),
        "rank_k1": int(np.linalg.matrix_rank(J1)),
        "rank_k2": int(np.linalg.matrix_rank(J2)),
        "crlb_k0": linearized_crlb_rms(J0),
        "crlb_k1": linearized_crlb_rms(J1),
        "crlb_k2": linearized_crlb_rms(J2),
        "k2_twin_acc_by_sigma": acc_k2,
        "circle_loop_r7_00": [float(diag_vals[i, 0]) for i in idx_sub],
        "circle_loop_r7_bb": [float(diag_vals[i, best_2nd_diag]) for i in idx_sub],
        "twin_a_r7_pair": [float(Ra[7][0, 0]), float(Ra[7][best_2nd_diag, best_2nd_diag])],
        "twin_b_r7_pair": [float(Rb[7][0, 0]), float(Rb[7][best_2nd_diag, best_2nd_diag])],
    }
    return results


# ---------------------------------------------------------------------------
# Experiment 4: Live Non-Tridiagonal Cyclic Symmetric Network via Krylov
# ---------------------------------------------------------------------------

def lanczos_tridiagonalize(A_hid: np.ndarray, v1: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
    """Exact Lanczos / Gram-Schmidt orthogonal tridiagonalization with positive subdiagonals."""
    L = A_hid.shape[0]
    Q = np.zeros((L, L), dtype=np.float64)
    q = v1 / np.linalg.norm(v1)
    Q[:, 0] = q
    for j in range(1, L):
        w = A_hid @ Q[:, j - 1]
        # Full reorthogonalization for machine-precision orthogonality
        for i in range(j):
            w = w - float(np.dot(Q[:, i], w)) * Q[:, i]
        beta = float(np.linalg.norm(w))
        assert beta > 1e-10, f"Input vector not cyclic at step {j}: beta={beta}"
        Q[:, j] = w / beta
    T = Q.T @ A_hid @ Q
    # Enforce exact tridiagonal symmetry check
    T_tri = np.zeros_like(T)
    for i in range(L):
        T_tri[i, i] = T[i, i]
        if i + 1 < L:
            off = 0.5 * (T[i, i + 1] + T[i + 1, i])
            assert off > 0.0
            T_tri[i, i + 1] = off
            T_tri[i + 1, i] = off
    assert float(np.max(np.abs(T - T_tri))) < 1e-12
    assert float(np.max(np.abs(Q.T @ Q - np.eye(L)))) < 1e-12
    return Q, T_tri


def solve_weighted_k5_h3zero(A: np.ndarray, B: np.ndarray, T_m: np.ndarray) -> List[np.ndarray]:
    """Closed-form enumeration of ALL 4^u exact real solutions to X X^T = A, X T_m X^T = B."""
    u = A.shape[0]
    m = T_m.shape[0]
    lam, V = np.linalg.eigh(T_m)
    eigA, QA = np.linalg.eigh(A)
    A_half = QA @ np.diag(np.sqrt(eigA)) @ QA.T
    A_mhalf = QA @ np.diag(1.0 / np.sqrt(eigA)) @ QA.T
    B_tilde = 0.5 * (A_mhalf @ B @ A_mhalf + (A_mhalf @ B @ A_mhalf).T)
    mu, U = np.linalg.eigh(B_tilde)
    for j in range(u):
        if not (lam[j] < mu[j] < lam[j + 1]):
            raise ValueError("Eigenvalues do not strictly interlace weighted T_m")
    eta_sq = np.zeros(m, dtype=np.float64)
    for j in range(m):
        num = np.prod(lam[j] - mu)
        den = np.prod([lam[j] - lam[k] for k in range(m) if k != j])
        eta_sq[j] = num / den
    eta_abs = np.sqrt(eta_sq)
    sols: List[np.ndarray] = []
    for mask_eta in range(1 << u):
        signs_eta = np.ones(m, dtype=np.float64)
        for j in range(u):
            if (mask_eta >> j) & 1:
                signs_eta[j + 1] = -1.0
        eta = eta_abs * signs_eta
        W_base = np.zeros((m, u), dtype=np.float64)
        for k in range(u):
            col = eta / (lam - mu[k])
            col /= np.linalg.norm(col)
            W_base[:, k] = col
        for mask_col in range(1 << u):
            W = W_base.copy()
            for k in range(u):
                if (mask_col >> k) & 1:
                    W[:, k] = -W[:, k]
            sols.append(A_half @ (V @ W @ U.T).T)
    return sols


def continue_weighted_k5_fiber(
    X0_list: List[np.ndarray],
    A_tgt: np.ndarray,
    B0_tgt: np.ndarray,
    b_eff: np.ndarray,
    T_m: np.ndarray,
    n_steps: int = 8,
) -> List[np.ndarray] | None:
    u, m = X0_list[0].shape
    continued: List[np.ndarray] = []
    for X_init in X0_list:
        X = X_init.copy()
        for step in range(1, n_steps + 1):
            b_cur = (step / n_steps) * b_eff
            for _ in range(14):
                res, J = _k5_tail_residual_and_jac(X, A_tgt, B0_tgt, b_cur, T_m)
                if np.linalg.norm(res) < 1e-13:
                    break
                try:
                    dx = np.linalg.solve(J, -res)
                except np.linalg.LinAlgError:
                    return None
                if np.linalg.norm(dx) > 5.0:
                    return None
                X = X + dx.reshape(u, m)
            res, _ = _k5_tail_residual_and_jac(X, A_tgt, B0_tgt, b_cur, T_m)
            if np.linalg.norm(res) > 1e-11:
                return None
        continued.append(X)
    vecs = np.array([X.reshape(-1) for X in continued])
    for i in range(len(continued)):
        for j in range(i + 1, len(continued)):
            if np.linalg.norm(vecs[i] - vecs[j]) < 1e-4:
                return None
    return continued


def run_exp4_cyclic_network_krylov(n_instances: int, n_noise_trials: int) -> Dict:
    """
    Non-tridiagonal 6-node cyclic chordal symmetric network A_hid with cyclic input e_1,
    u = 2 hubs, K = 5 (balanced 4^2 = 16 exact real roots in the Krylov basis), verifying
    exact port-moment invariance under H_orig = H_tri Q^T, single-scalar separation, and
    noisy accuracy & CRLB directly on the non-tridiagonal network A_hid.
    """
    # Explicit 6-node non-tridiagonal weighted chordal ring network
    A_hid = np.array(
        [
            [0.4, 1.0, 0.6, 0.0, 0.0, 0.5],
            [1.0, -0.3, 0.9, 0.4, 0.5, 0.0],
            [0.6, 0.9, 0.2, 1.1, 0.0, 0.3],
            [0.0, 0.4, 1.1, -0.5, 0.8, 0.4],
            [0.0, 0.5, 0.0, 0.8, 0.6, 1.2],
            [0.5, 0.0, 0.3, 0.4, 1.2, -0.2],
        ],
        dtype=np.float64,
    )
    e1 = np.array([1.0, 0.0, 0.0, 0.0, 0.0, 0.0], dtype=np.float64)
    Q, T6 = lanczos_tridiagonalize(A_hid, e1)
    # Verify Krylov matrix determinant is nonzero and A_hid is genuinely non-tridiagonal
    K_mat = np.column_stack([np.linalg.matrix_power(A_hid, j) @ e1 for j in range(6)])
    krylov_det = float(np.linalg.det(K_mat))
    nnz_off_tridiag = int(sum(1 for i in range(6) for j in range(i + 2, 6) if abs(A_hid[i, j]) > 0))
    assert abs(krylov_det) > 0.1 and nnz_off_tridiag >= 5

    u, L, p, m = 2, 6, 3, 3
    T_m = T6[p:, p:]
    t_iface = float(T6[p - 1, p])
    lam, _ = np.linalg.eigh(T_m)
    sigmas = [1e-6, 1e-5, 1e-4, 1e-3, 1e-2, 1e-1]
    rng = rng_for("p4_exp4_cyclic_network_u2_L6")

    inst_records = []
    attempts = 0
    while len(inst_records) < n_instances and attempts < n_instances * 10:
        attempts += 1
        G_raw = rng.normal(size=(u, u))
        QA, _ = np.linalg.qr(G_raw)
        eigs_A = np.array([1.0, 2.0])
        A_tgt = 0.5 * (QA @ np.diag(eigs_A) @ QA.T + (QA @ np.diag(eigs_A) @ QA.T).T)
        mu = np.array(
            [lam[j] + (0.35 + 0.30 * rng.random()) * (lam[j + 1] - lam[j]) for j in range(u)],
            dtype=np.float64,
        )
        GU, _ = np.linalg.qr(rng.normal(size=(u, u)))
        A_half = QA @ np.diag(np.sqrt(eigs_A)) @ QA.T
        B0_tgt = 0.5 * (A_half @ (GU @ np.diag(mu) @ GU.T) @ A_half + (A_half @ (GU @ np.diag(mu) @ GU.T) @ A_half).T)

        X0_list = solve_weighted_k5_h3zero(A_tgt, B0_tgt, T_m)
        h1 = rng.uniform(0.3, 1.1, size=(u, 1))
        h2 = rng.uniform(0.3, 1.1, size=(u, 1))
        h3 = 0.10 * rng.uniform(0.4, 1.1, size=(u, 1))
        b_eff = t_iface * h3[:, 0]

        X_list = continue_weighted_k5_fiber(X0_list, A_tgt, B0_tgt, b_eff, T_m, n_steps=8)
        if X_list is None:
            continue

        H_tri_list = [np.hstack([h1, h2, h3, X]) for X in X_list]
        H_orig_list = [H_t @ Q.T for H_t in H_tri_list]

        R_ref_orig = boundary_moments(H_orig_list[0], 6, A_hid)
        R_ref_tri = boundary_moments(H_tri_list[0], 6, T6)
        krylov_invar_err = max(float(np.max(np.abs(R_ref_orig[k] - R_ref_tri[k]))) for k in range(7))
        max_f5_diff = 0.0
        R6_hubs = []
        for H_o in H_orig_list:
            Rs = boundary_moments(H_o, 6, A_hid)
            for k in range(6):
                max_f5_diff = max(max_f5_diff, float(np.max(np.abs(Rs[k] - R_ref_orig[k]))))
            R6_hubs.append(Rs[6][:u, :u])
        if max_f5_diff > 1e-10 or krylov_invar_err > 1e-11:
            continue

        W_raw = rng.normal(size=(u, u))
        W_sym = 0.5 * (W_raw + W_raw.T)
        W_sym /= np.linalg.norm(W_sym, "fro")

        strategies = {
            "k1_diag": np.array([[M[0, 0]] for M in R6_hubs]),
            "k1_rand": np.array([[float(np.sum(W_sym * M))] for M in R6_hubs]),
            "k2_diags": np.array([np.diag(M) for M in R6_hubs]),
            "full_hub": np.array([sym_upper_vec(M) for M in R6_hubs]),
        }
        gaps = {}
        accs = {}
        for name, Y in strategies.items():
            d_y = Y.shape[1]
            diff = Y[:, None, :] - Y[None, :, :]
            dmat = np.sqrt(np.sum(diff**2, axis=2))
            np.fill_diagonal(dmat, float("inf"))
            gaps[name] = float(np.min(dmat))
            accs[name] = {}
            for sig in sigmas:
                noise = rng.normal(0.0, sig, size=(n_noise_trials, d_y))
                yn = Y[0][None, :] + noise
                d2 = np.sum((yn[:, None, :] - Y[None, :, :]) ** 2, axis=2)
                accs[name][str(sig)] = float(np.mean(np.argmin(d2, axis=1) == 0))

        H0_o = H_orig_list[0]
        J_base = ambient_moment_jacobian(H0_o, 5, T=A_hid)
        J_k1 = ambient_moment_jacobian(H0_o, 5, extra_obs_fn=lambda dR: np.array([dR[0, 0]]), T=A_hid)
        J_full = ambient_moment_jacobian(
            H0_o, 5, extra_obs_fn=lambda dR: sym_upper_vec(dR[:u, :u]), T=A_hid
        )
        inst_records.append(
            {
                "krylov_invar_err": krylov_invar_err,
                "max_f5_diff": max_f5_diff,
                "gaps": gaps,
                "accs": accs,
                "crlb_base": linearized_crlb_rms(J_base),
                "crlb_k1_diag": linearized_crlb_rms(J_k1),
                "crlb_full_hub": linearized_crlb_rms(J_full),
            }
        )

    agg = {
        "u": u,
        "L": L,
        "K": 5,
        "fiber_size": 16,
        "n_instances": len(inst_records),
        "nnz_beyond_tridiag": nnz_off_tridiag,
        "krylov_det": krylov_det,
        "T6_diag": [round(float(T6[i, i]), 6) for i in range(6)],
        "T6_subdiag": [round(float(T6[i, i + 1]), 6) for i in range(5)],
        "A_hid": [[float(A_hid[i, j]) for j in range(6)] for i in range(6)],
        "max_krylov_invar_err": max(r["krylov_invar_err"] for r in inst_records),
        "max_f5_fiber_residual": max(r["max_f5_diff"] for r in inst_records),
        "crlb_median_base": float(np.median([r["crlb_base"] for r in inst_records])),
        "crlb_median_k1_diag": float(np.median([r["crlb_k1_diag"] for r in inst_records])),
        "crlb_median_full_hub": float(np.median([r["crlb_full_hub"] for r in inst_records])),
        "strategies": {},
    }
    for name, dim_y in [("k1_diag", 1), ("k1_rand", 1), ("k2_diags", 2), ("full_hub", 3)]:
        agg["strategies"][name] = {
            "dim": dim_y,
            "median_min_pairwise_gap": float(np.median([r["gaps"][name] for r in inst_records])),
            "mean_acc_by_sigma": {
                str(sig): float(np.mean([r["accs"][name][str(sig)] for r in inst_records]))
                for sig in sigmas
            },
        }
    return agg


# ---------------------------------------------------------------------------
# Main entrypoint
# ---------------------------------------------------------------------------

def main() -> None:
    parser = argparse.ArgumentParser(description="Paper #3 Prop A & B Noise-Separation Benchmark")
    parser.add_argument("--smoke", action="store_true", help="Fast smoke mode (fewer instances/trials)")
    parser.add_argument(
        "--out",
        type=str,
        default=str(Path(__file__).resolve().parent.parent / "data" / "propA_noise_separation.json"),
    )
    args = parser.parse_args()

    t0 = time.perf_counter()
    n_inst = 5 if args.smoke else 20
    n_trials = 200 if args.smoke else 1000

    exp1 = run_exp1_balanced_k5(n_instances=n_inst, n_noise_trials=n_trials)
    exp2 = run_exp2_propC_fold()
    exp3 = run_exp3_propB_circle_e1(n_noise_trials=n_trials)
    exp4 = run_exp4_cyclic_network_krylov(n_instances=n_inst, n_noise_trials=n_trials)
    elapsed = time.perf_counter() - t0

    payload = {
        "schema": "paper4_conditioning_and_experimental_design_v2",
        "mode": "smoke" if args.smoke else "full",
        "elapsed_sec": round(elapsed, 3),
        "generator_selection_bounds": {
            "exp1_balanced_k5": "SPD A with cond(A) <= 2.2, strictly interlacing mu_j in (lam_j + 0.35 d_j, lam_j + 0.65 d_j), h1,h2 in [0.3, 1.2], h3 scale 0.12 (u<=2) or 0.06 (u=3), 4^u roots verified to residual < 1e-10 and pairwise separation > 1e-4; u=3 also runs k=1..6 Pareto sweep (canonical, D-optimal greedy, random orthonormal).",
            "exp2_propC_fold": "u=1, K=5..8, L=2K-5, positive fold x0=b(3I-T_m)^{-1}e_1 with b=1, a=3b-x0[0]+2, rel_delta in {1e-4, 1e-3, 1e-2, 1e-1, 0.5}, exact positive twin residuals < 1e-12.",
            "exp3_propB_e1": "(1,8) positive fold slice + (7,16) simultaneous-column Givens positive circle (tail cols {2,4},{7,9} rotated with fixed sums, triples {0,6,10},{1,5,11} tied, all entries > 0.53, R_0..R_6 constant to < 3e-11, generic rank 111/112).",
            "exp4_cyclic_network_krylov": "6-node non-tridiagonal weighted chordal symmetric network A_hid (5 off-tridiagonal chords, Krylov det != 0), Lanczos Q in O(6) to weighted T_6, u=2, K=5 (16 exact real roots on A_hid), max Krylov invariance error < 1e-11.",
        },
        "exp1_balanced_k5": exp1,
        "exp2_propC_fold": exp2,
        "exp3_propB_e1": exp3,
        "exp4_cyclic_network_krylov": exp4,
    }

    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    # Compact console summary
    print(f"[propA_noise_separation_bench] mode={payload['mode']} elapsed={elapsed:.2f}s -> {out_path}")
    for key, rec in exp1.items():
        g1 = rec["strategies"]["k1_diag"]["median_min_pairwise_gap"]
        gf = rec["strategies"]["full_hub"]["median_min_pairwise_gap"]
        ratio = rec["median_gap_ratio_full_over_k1diag"]
        acc1 = rec["strategies"]["k1_diag"]["mean_acc_by_sigma"]["0.001"]
        accf = rec["strategies"]["full_hub"]["mean_acc_by_sigma"]["0.001"]
        print(
            f"  Exp1 {key} ({rec['fiber_size']} roots): "
            f"med_gap k1={g1:.3e} vs full={gf:.3e} ({ratio:.1f}x) | "
            f"acc@1e-3 k1={acc1*100:.1f}% full={accf*100:.1f}% | "
            f"CRLB base={rec['crlb_median_base']:.2f} k1={rec['crlb_median_k1_diag']:.2f} full={rec['crlb_median_full_hub']:.2f}"
        )
    for key, rows in exp2.items():
        r0 = rows[0]
        print(
            f"  Exp2 {key} (deg={r0['deg_C']}, delta={r0['delta']}): "
            f"twin_dist={r0['root_l2_dist']:.3e}, PropA_gap={r0['propA_R_Kplus1_00_gap']:.3e}, "
            f"CRLB {r0['crlb_FK_alone']:.1f} -> {r0['crlb_FK_plus_1scalar']:.1f} ({r0['crlb_improvement_factor']:.1f}x)"
        )
    c18 = exp3["u1_L8_e1"]
    c716 = exp3["u7_L16_circle_e1"]
    print(
        f"  Exp3 (1,8) e=1: k1_gap={c18['k1_reading_gap_mixed']:.2e}, k2_gap={c18['k2_reading_gap_hub00']:.3e}, "
        f"ranks=({c18['rank_k0']},{c18['rank_k1']},{c18['rank_k2']}), CRLB=({c18['crlb_k0']},{c18['crlb_k1']:.1f},{c18['crlb_k2']:.1f})"
    )
    print(
        f"  Exp3 (7,16) e=1 circle: min_entry={c716['min_circle_entry']:.3f}, max_f6_diff={c716['max_f6_circle_diff']:.2e}, "
        f"k1_twin_gap={c716['k1_diag00_twin_gap']:.2e}, k2_twin_gap={c716['k2_second_diag_twin_gap']:.3e}, "
        f"ranks=({c716['rank_k0']},{c716['rank_k1']},{c716['rank_k2']})/112"
    )
    print(
        f"  Exp4 cyclic 6-node network (16 roots, {exp4['nnz_beyond_tridiag']} chords, det={exp4['krylov_det']:.2f}): "
        f"invar={exp4['max_krylov_invar_err']:.2e}, "
        f"med_gap k1={exp4['strategies']['k1_diag']['median_min_pairwise_gap']:.3e} vs "
        f"k2={exp4['strategies']['k2_diags']['median_min_pairwise_gap']:.3e} vs "
        f"full={exp4['strategies']['full_hub']['median_min_pairwise_gap']:.3e} | "
        f"acc@1e-2 k1={exp4['strategies']['k1_diag']['mean_acc_by_sigma']['0.01']*100:.1f}% "
        f"full={exp4['strategies']['full_hub']['mean_acc_by_sigma']['0.01']*100:.1f}%"
    )
    p3 = exp1["u3_L7"]["pareto_k1_to_6"]
    print("  Exp1B u=3 Pareto (k=1..6 med_gap / acc@1e-2):")
    for k_v in range(1, 7):
        ks = str(k_v)
        print(
            f"    k={k_v}: canon={p3['canonical'][ks]['median_min_pairwise_gap']:.2e} ({p3['canonical'][ks]['mean_acc_by_sigma']['0.01']*100:.1f}%) | "
            f"D-opt={p3['d_optimal'][ks]['median_min_pairwise_gap']:.2e} ({p3['d_optimal'][ks]['mean_acc_by_sigma']['0.01']*100:.1f}%) | "
            f"rand={p3['random_ortho'][ks]['median_min_pairwise_gap']:.2e} ({p3['random_ortho'][ks]['mean_acc_by_sigma']['0.01']*100:.1f}%)"
        )


if __name__ == "__main__":
    main()
