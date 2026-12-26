# Glück Converse Dini Theorem for Ordered Banach Spaces (`op:dini-normal`)

Complete resolution of **Open Problem `op:dini-normal`** of Jochen Glück, *"Increasing sequences in ordered Banach spaces – new theorems and open problems"* (*J. Math. Anal. Appl.* **551**(2) (2025), 129694; `arXiv:2409.19768v1`): **the answer is YES**, even for uniformly norm-bounded nets.

## Main Theorem

Let $X$ be a real ordered Banach space (real Banach space with closed pointed cone $X_+$). The following are equivalent:

1. $X_+$ is normal: there is $C\ge0$ with $0\le x\le y\Rightarrow \|x\|\le C\|y\|$.
2. Every increasing net in $X$ that converges weakly converges in norm.
3. Every **uniformly norm-bounded** increasing net in $X$ that converges weakly converges in norm.

Moreover, if $X_+$ is not normal, there exist $c_0>0$ and an increasing net $(v_F)$ in $X_+$ with $\|v_F\|\le \|w\|+19c_0/16$, converging weakly to $w$, and satisfying $\|w-v_F\|\ge 13c_0/16>0$ for every nonempty $F$; equivalently, with $u_F=w-v_F$, the net $(u_F)$ is uniformly norm-bounded, decreasing in $X_+$, weakly null, and $\|u_F\|\in[13c_0/16,\,19c_0/16]$.

This answers `op:dini-normal` and its norm-bounded companion remark affirmatively. In particular it resolves Glück's explicit question about Example `exa:ell-1-non-normal` on $\ell^1(\mathbb N_0)$ (where the Schur property makes every weakly convergent sequence norm convergent, so sequential Dini holds trivially, while the constructed net is a counterexample). The proof needs only Rosenthal's $\ell^1$ theorem and the Bessaga–Pełczyński basic-subsequence theorem; it never assumes $X_+$ is generating, separable, or reflexive, nor that $X''_+$ is a cone.

## Proof Architecture

1. Non-normality of a closed cone yields bounded sequences $0\le x_n\le y_n$ with $\|x_n\|=1$ and $\|y_n\|\le 4^{-n}$.
2. For the midpoint shift $z_n=x_n-\tfrac12 y_n$, one has $0\le\tfrac12 y_n+t z_n\le y_n$ for $|t|\le1$, $\|z_n\|\in[7/8,9/8]$, and $(z_n)$ has no norm-convergent subsequence (closed + pointed cone).
3. Rosenthal's $\ell^1$ theorem yields either an $\ell^1$-equivalent subsequence (Case A), or a weakly Cauchy subsequence; in the latter case differences $W_k=(z_{p_k}-z_{q_k})/2$ with $p_1<q_1<p_2<q_2<\cdots$, followed by Bessaga–Pełczyński, give a basic subsequence.
4. This produces $(Y_k)\subset X_+$ and $(W_k)\subset X$ with $\sum_k\|Y_k\|<\infty$, $\|W_k\|\le M$, $0\le\tfrac12 Y_k+tW_k\le Y_k$ for $|t|\le1$, and $\|\sum_j a_jW_j\|\ge c\max_j|a_j|$.
5. Put $c_0=c/2$ and $w=\sum_kY_k$. Index by finite subsets $F\subset X'$ ordered by inclusion; recursively choose $K(F)>\max_{F'\subsetneq F}M(F')$ with tail $T_{K(F)}\le\min\{c_0/8,\,1/(|F|+1)\}$ and set $M(F)=K(F)+|F|+1$.
6. The linear map $\Phi_F:\mathbb R^{|F|+1}\to\mathbb R^F$ has a nonzero kernel vector; rescaling gives coefficients $t_{F,j}$ with $\max_j|t_{F,j}|\le1/2$, $\|\sum_j t_{F,j}W_{K(F)+j}\|=c_0$, and $f(\sum_j t_{F,j}W_{K(F)+j})=0$ for all $f\in F$.
7. Define $u_F$ on $K(F)<k\le M(F)$ by $\tfrac12Y_k+t_{F,k-K(F)}W_k$ and on $k>M(F)$ by $Y_k$.
8. For $F\subsetneq F'$, the block separation $K(F')>M(F)$ makes $u_F-u_{F'}$ a finite sum of cone elements, so $u_{F'}\le u_F\le w$.
9. Weak convergence: $|f(u_F)|\le\tfrac32\|f\|T_{K(F)}\le 3\|f\|/(2(|F|+1))\to0$. Norm separation: $\|u_F\|\ge 13c_0/16$ for every nonempty $F$.
10. Hence $v_F=w-u_F$ is increasing, uniformly norm bounded, weakly convergent to $w$, and not norm convergent to $w$; therefore `op:dini-normal` has answer **YES**.

## Verification

| Gate | Exact check | Result |
| --- | --- | --- |
| Lean 4 algebraic core | Standalone zero-Mathlib `lean/GlueckConverseDini.lean` with `set_option autoImplicit false`; 4 pillars (midpoint and Case-B order-interval algebra, Schauder/kernel rescaling and norm-weak bounds, finite-subset telescoping monotonicity, sharp cone $C_n$ witnesses) audited by `verify/audit_lean.py` | **PASS**: 28 theorems checked, 0 warnings, 0 sorrys, 0 custom axioms, 0 `native_decide`, compiles in under 1 second |
| Exact rational verifier | `verify/verify_glueck.py` using only `fractions.Fraction`: Model 1 Glück $\ell^1$ cone with 5 dual functionals including linearly dependent $f_5$ (32 subsets, 211 strict pairs, 570 chains); Model 2 direct-sum sharp cone $C_n$ in both Case A and Case B (16 subsets, 65 strict pairs each); exact kernel equations, cone memberships, monotonicity, weak bounds and uniform norm bounds | **PASS**: 2 models and 10/10 Red-Beam planted-error and hypothesis-drop controls (pointedness, closedness, wrong sign, $\lvert t\rvert=101/100>1$, normal cone, overlapping blocks, non-kernel vector, tail bound violation, interval endpoints, Case-B thresholds) |
| One-command replay | `bash verify/replay.sh` runs Lean compile, strict audit with `--strict-warnings --require-autoimplicit-false`, and the exact verifier | **exit 0** |

### Scope of Lean 4 Formalization

- **Formally kernel-checked in Lean 4 (`lean/GlueckConverseDini.lean`, zero Mathlib, 28 theorems):** Over integer sequences `Nat -> Int` (`nonneg`) and 2D integer cones (`inCone`, `l1`), kernel-checks all four algebraic and combinatorial pillars: (1) cleared-denominator midpoint shift and Case-B order-interval identities and cone-membership preservation (`midpoint_identity`, `midpoint_gap_identity`, `midpoint_coeff_nonneg`, `midpoint_cone_member`, `caseB_identity`, `caseB_gap_identity`, `caseB_cone_member`); (2) Schauder coordinate bound, kernel rescaling, residual norm bound, uniform norm separation $(13/16)c_0 \le \|u_F\| \le (19/16)c_0$, and weak-convergence bound (`schauder_coordinate_bound`, `kernel_rescale_unit`, `kernel_rescale_coords`, `kernel_rescale_norm`, `residual_norm_bound`, `uniform_norm_bounds`, `weak_bound`); (3) disjoint-block `blockSeq` exact telescoping and pointwise monotonicity of $u_F$ and $v_F = w - u_F$ (`telescoping_piece_exact`, `telescoping_diff_nonneg`, `telescoping_v_monotone`, `finite_subset_block_gap`); and (4) closure, pointedness, unbounded non-normality ratio, and sharp boundary membership/escape for the cone $C_n \subset \mathbb{Z}^2$ (`cone_zero`, `cone_add`, `cone_smul`, `cone_pointed`, `l1_pos_rat`, `l1_2_0`, `nonnormal_ratio_witness`, `nonnormal_ratio_unbounded`, `sharp_boundary_lower`, `sharp_boundary_escape`).
- **Proved in prose / verified computationally outside Lean 4:** General real Banach spaces, continuous duals $X'$, weak topology, ordered Banach spaces, nets, and the infinite-dimensional functional-analytic pillars — Rosenthal's $\ell^1$ theorem, the Bessaga–Pełczyński basic-subsequence theorem, Hahn–Banach / finite-dimensional kernel existence for $\Phi_F$, and norm convergence of $w = \sum_k Y_k$ — are **not** defined or proved in Lean 4; the full functional-analytic proof is in `PROOF.md`. The concrete finite-subset net constructions for Glück's $\ell^1$ cone and the direct-sum sharp cone $C_n$ (Cases A and B), exact rational kernel solves, and 10 Red-Beam controls are verified outside Lean 4 in `verify/verify_glueck.py`.

## Reproduce

```bash
bash verify/replay.sh
```

Requirements: `lean` (Lean 4.37.1) and `python3` (standard library only).

## Repository Layout

- `PROOF.md` — complete self-contained proof with exact constants and referee polishes.
- `lean/GlueckConverseDini.lean` — standalone Lean 4.37.1 algebraic core (zero Mathlib, zero sorrys).
- `verify/verify_glueck.py` — exact `Fraction` verifier (2 models, 10 Red-Beam controls).
- `verify/audit_lean.py` — deterministic Lean auditor (forbidden tokens, `autoImplicit`, exhaustive `#print axioms`, anti-vacuity).
- `verify/replay.sh` — one-command replay of all checks.
- `SPEC.lock.md`, `DECISION_CARD.md` — frozen source definitions and convention record.
- `LICENSE` — MIT License, Copyright (c) 2026 Pranav Bijwe.

## Transparent AI Disclosure

Sole human author: **Pranav Bijwe** (MIT License). This release was produced under his direction with AI systems:

- **Gemini 4 Neon**: orchestration, the Rosenthal $\ell^1$ + Bessaga–Pełczyński + finite-subset $K(F)$ uniformly norm-bounded decreasing-net proof architecture, and the isolated 5-Gate Blind Skeptical Referee verification.
- **DeepSeek**: complete proof formalization, Lean 4 verification core, and exact verification packaging.
