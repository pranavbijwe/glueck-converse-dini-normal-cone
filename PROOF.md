# Complete proof for Glück's Open Problem `op:dini-normal`

**Answer: YES.** Let $`X`$ be an ordered Banach space (real Banach space with closed pointed cone $`X_+`$). If every increasing net in $`X`$ that converges weakly is norm convergent, then $`X_+`$ is normal. Equivalently, every non-normal closed cone admits an increasing net which is **uniformly norm bounded**, converges weakly, and fails to converge in norm. Thus the answer is also unchanged if one restricts to norm-bounded nets (the companion question in Glück, `src/increasing_sequences.tex`, after `op:dini-normal`).

The proof uses Rosenthal's $`\ell^1`$ theorem and the Bessaga–Pełczyński basic-subsequence theorem; all remaining steps are elementary.

---

## 1. Non-normality witness and an auxiliary sequence

Assume $`X_+`$ is not normal. By Proposition `prop:normal-dom` (equivalently `prop:normal-dom:itm:dom-bdd-sequence`), there are bounded sequences with $`0\le x_n\le y_n`$, $`\|y_n\|\to0`$, and $`\|x_n\|\not\to0`$. Passing to a subsequence and rescaling each pair gives
```math
0\le x_n\le y_n,\qquad \|x_n\|=1,\qquad \|y_n\|\le 4^{-n}\quad(n\ge1).
\tag{1}
```
Define
```math
z_n:=x_n-\tfrac12 y_n .
\tag{2}
```
For every $`t\in[-1,1]`$,
```math
\tfrac12 y_n+t z_n
 =\frac{1+t}{2}x_n+\frac{1-t}{2}(y_n-x_n)\in X_+,
```
and since the same expression with $`t`$ replaced by $`-t`$ is also in $`X_+`$,
```math
0\le \tfrac12 y_n+t z_n\le y_n\qquad(t\in[-1,1]).
\tag{3}
```
Also $`\|z_n\|\in[\,1-\tfrac12\|y_n\|,\ 1+\tfrac12\|y_n\|\,]\subseteq[7/8,9/8]`$.

**Claim 1.** $`(z_n)`$ has no norm-convergent subsequence.

Indeed, if $`z_{n_k}\to z`$ in norm, then $`x_{n_k}=z_{n_k}+\frac12 y_{n_k}\to z`$ and
$`y_{n_k}-x_{n_k}=\frac12 y_{n_k}-z_{n_k}\to -z`$. Since both $`x_{n_k}`$ and $`y_{n_k}-x_{n_k}`$ belong to the closed cone $`X_+`$, we get $`z\in X_+\cap(-X_+)=\{0\}`$, contradicting $`\|z_{n_k}\|\ge7/8`$.

---

## 2. Extracting ordered block vectors with a uniform lower estimate

We need the following standard facts:
- **Rosenthal's $`\ell^1`$ theorem:** every bounded sequence in a Banach space has a subsequence that is either weakly Cauchy or equivalent to the unit vector basis of $`\ell^1`$.
- **Bessaga–Pełczyński theorem:** every norm-bounded sequence converging weakly to $`0`$ with $`\liminf\|w_k\|>0`$ has a basic subsequence.

**Claim 2.** There exist sequences $`(Y_k)\subseteq X_+`$, $`(W_k)\subseteq X`$, and constants $`c>0`$, $`M<\infty`$, such that
```math
\sum_{k=1}^\infty\|Y_k\|<\infty,\qquad
\|W_k\|\le M,\qquad
0\le \tfrac12 Y_k+tW_k\le Y_k\quad(|t|\le1),
\tag{4}
```
and for all $`m\ge1`$ and all $`a_1,\dots,a_m\in\mathbb R`$,
```math
\Big\|\sum_{j=1}^m a_j W_j\Big\|\ge c\max_{1\le j\le m}|a_j|.
\tag{5}
```

**Proof.** Apply Rosenthal's theorem to $`(z_n)`$.

**Case A.** A subsequence $`(z_{n_j})`$ is equivalent to the $`\ell^1`$ unit basis. Then there is $`c>0`$ with $`\|\sum a_j z_{n_j}\|\ge c\sum|a_j|\ge c\max|a_j|`$. Put $`Y_k:=y_{n_k}`$, $`W_k:=z_{n_k}`$. Then (4) follows from (1),(3) and $`\|z_n\|\le9/8`$; (5) holds with this $`c`$.

**Case B.** A subsequence $`(z_{n_j})`$ is weakly Cauchy. It has no norm-convergent subsequence by Claim 1, hence it is not norm-Cauchy (by completeness of $`X`$). Thus there is $`\delta>0`$ such that for every $`N\in\mathbb N`$ there exist $`N\le p<q`$ with $`\|z_{n_p}-z_{n_q}\|\ge\delta`$. Choosing such pairs recursively with $`N_1:=1`$ and $`N_{k+1}:=q_k+1`$ yields indices

```math
p_1 < q_1 < p_2 < q_2 < \cdots
```

with $`p_k,q_k\to\infty`$ and $`\|z_{n_{p_k}}-z_{n_{q_k}}\|\ge\delta`$. Set
```math
W_k:=\frac{z_{n_{p_k}}-z_{n_{q_k}}}{2},\qquad
Y_k:=y_{n_{p_k}}+y_{n_{q_k}}.
```
Then $`W_k\to0`$ weakly (weak Cauchy), $`\delta/2\le\|W_k\|\le9/8`$, and by (1)
$`\sum_k\|Y_k\|\le2\sum_n\|y_n\|<\infty`$.
Moreover, for $`|t|\le1`$, writing $`p=p_k,q=q_k`$,
```math
\tfrac12 Y_k+tW_k
 =\Big(\tfrac12 y_{n_p}+\tfrac t2 z_{n_p}\Big)
 +\Big(\tfrac12 y_{n_q}-\tfrac t2 z_{n_q}\Big)\in[0,y_{n_p}+y_{n_q}]=[0,Y_k]
```
by (3). Finally apply Bessaga–Pełczyński to $`(W_k)`$ and pass to a basic subsequence (still denoted $`(W_k)`$, with the corresponding $`Y_k`$). If $`C_B\ge1`$ is its basis constant, then for any finite sum $`S=\sum_{j=1}^m a_jW_j`$ and each $`\ell`$, using the partial-sum projections $`P_\ell`$,
```math
|a_\ell|\,\|W_\ell\|=\|(P_\ell-P_{\ell-1})S\|\le 2C_B\|S\|.
```
Since $`\|W_\ell\|\ge\delta/2`$, this gives
$`\|S\|\ge \frac{\delta}{4C_B}\max_j|a_j|`$, i.e. (5) with $`c=\delta/(4C_B)`$. This proves Claim 2. $`\square`$

Fix such sequences $`(Y_k),(W_k)`$ and put
```math
c_0:=\frac c2>0,\qquad w:=\sum_{k=1}^\infty Y_k\in X_+
\tag{6}
```
(the series converges absolutely since $`\sum\|Y_k\|<\infty`$ and $`X_+`$ is closed).

---

## 3. The finite-subset net

Let $`\mathcal F`$ be the directed set of all **finite subsets** $`F\subseteq X'`$, ordered by inclusion. We construct $`u_F\in X_+`$ recursively on $`|F|`$.

**Empty set.** Put $`M(\varnothing):=0`$ and $`u_\varnothing:=w`$.

**Nonempty $`F`$.** Assume $`M(F')`$ has already been defined for every proper subset $`F'\subsetneq F`$. Since $`F`$ is finite, $`A_F:=\max_{F'\subsetneq F}M(F')`$ is a finite integer. Choose an integer $`K(F)>A_F`$ so large that, with
```math
T_K:=\sum_{k>K}\|Y_k\|,
\qquad
T_{K(F)}\le \min\Big\{\frac{c_0}{8},\ \frac{1}{|F|+1}\Big\}.
\tag{7}
```
Set
```math
M(F):=K(F)+|F|+1.
\tag{8}
```

**Kernel choice.** Let $`m:=|F|`$. Consider the linear map
```math
\Phi_F:\mathbb R^{m+1}\to\mathbb R^F,\qquad
(a_1,\dots,a_{m+1})\longmapsto
\Big(f\Big(\sum_{j=1}^{m+1}a_j W_{K(F)+j}\Big)\Big)_{f\in F}.
```
Since $`\dim\mathbb R^{m+1}=m+1>m=\dim\mathbb R^F`$, there is a nonzero $`a=(a_1,\dots,a_{m+1})\in\ker\Phi_F`$. By (5),
$`S_F:=\|\sum_j a_jW_{K+j}\|\ge c\max_j|a_j|>0`$. Define
```math
t_{F,j}:=\frac{c_0}{S_F}\,a_j\qquad(1\le j\le m+1).
\tag{9}
```
Then
```math
\max_{1\le j\le m+1}|t_{F,j}|\le\frac{c_0}{c}=\frac12,
\qquad
\Big\|\sum_{j=1}^{m+1}t_{F,j}W_{K(F)+j}\Big\|=c_0,
\tag{10}
```
and, for every $`f\in F`$,
```math
f\Big(\sum_{j=1}^{m+1}t_{F,j}W_{K(F)+j}\Big)=0.
\tag{11}
```

Now define, for nonempty $`F`$,
```math
u_F:=
\sum_{k=K(F)+1}^{M(F)}
\Big(\tfrac12 Y_k+t_{F,k-K(F)}W_k\Big)
+\sum_{k=M(F)+1}^{\infty}Y_k .
\tag{12}
```
The last series converges absolutely. Every summand in (12) lies in $`[0,Y_k]\subseteq X_+`$ by (4) and $`|t_{F,j}|\le1`$; hence $`u_F\in X_+`$ because $`X_+`$ is closed.

---

## 4. Verification of the net properties

### (a) Order interval and decreasing monotonicity

For nonempty $`F`$,
```math
w-u_F=\sum_{k=1}^{K(F)}Y_k+
\sum_{k=K(F)+1}^{M(F)}\Big(Y_k-\big(\tfrac12Y_k+t_{F,k-K(F)}W_k\big)\Big)\in X_+.
\tag{13}
```
So $`0\le u_F\le w`$.

If $`F\subsetneq F'`$ are finite and nonempty, then $`K(F')>A_{F'}\ge M(F)`$, and by (12) the difference $`u_F-u_{F'}`$ collapses (all tails $`k>M(F')`$ cancel) to the finite sum
```math
u_F-u_{F'}=
\sum_{k=K(F)+1}^{M(F)}\!\!\Big(\tfrac12Y_k+t_{F,k-K(F)}W_k\Big)
+\sum_{k=M(F)+1}^{K(F')}Y_k
+\sum_{k=K(F')+1}^{M(F')}\!\!\Big(Y_k-\tfrac12Y_k-t_{F',k-K(F')}W_k\Big).
\tag{14}
```
Every summand is in $`X_+`$ by (3)/(4), so $`u_{F'}\le u_F`$. (The same formula with $`K(\varnothing)=M(\varnothing)=0`$ and an empty first block covers $`F=\varnothing`$.) Thus $`(u_F)`$ is decreasing.

### (b) Weak convergence to $`0`$

Fix $`f\in X'`$. For every finite $`F\ni f`$, using (11) in (12) and $`\|f\|`$ for its operator norm,
```math
|f(u_F)|
=\Big|\tfrac12\sum_{k=K(F)+1}^{M(F)}f(Y_k)+\sum_{k>M(F)}f(Y_k)\Big|
\le\frac32\|f\|\,T_{K(F)}
\le\frac{3\|f\|}{2(|F|+1)}.
\tag{15}
```
(Here $`X\ne\{0\}`$ since $`\|x_1\|=1`$; by Hahn–Banach $`X'\ne\{0\}`$, and since $`X'`$ is a real vector space it is infinite, so every $`f\in X'`$ is contained in finite subsets $`F_0`$ of arbitrarily large cardinality.) Hence, for any $`\varepsilon>0`$, all finite $`F`$ containing a sufficiently large finite $`F_0\ni f`$ satisfy $`|f(u_F)|<\varepsilon`$. Therefore $`u_F\to0`$ weakly along $`\mathcal F`$.

### (c) Uniform norm bounds and failure of norm convergence

For nonempty $`F`$, write
```math
u_F=\sum_{j=1}^{m+1}t_{F,j}W_{K(F)+j}+R_F,
\quad
R_F:=\sum_{k=K(F)+1}^{M(F)}\tfrac12Y_k+\sum_{k>M(F)}Y_k.
```
By (7) and (10),
```math
\|R_F\|
\le\frac12 T_{K(F)}+T_{M(F)}
\le\frac32\,T_{K(F)}
\le\frac32\cdot\frac{c_0}{8}
=\frac{3c_0}{16}.
```
Consequently, for every nonempty $`F`$,
```math
\frac{13c_0}{16}\le\|u_F\|\le\frac{19c_0}{16}.
\tag{16}
```
In particular $`(u_F)`$ is uniformly norm bounded and stays at norm distance at least $`13c_0/16`$ from $`0`$.

---

## 5. Conclusion

Put
```math
v_F:=w-u_F\qquad(F\in\mathcal F).
\tag{17}
```
By (a), each $`v_F\in X_+`$ and $`F\subseteq F'\Rightarrow v_F\le v_{F'}`$, so $`(v_F)`$ is an increasing net in $`X_+`$. By (b), $`u_F\to0`$ weakly, hence $`v_F\to w`$ weakly. By (16), for all nonempty $`F`$,
```math
\|w-v_F\|=\|u_F\|\ge\frac{13c_0}{16}>0,
```
so $`(v_F)`$ does not converge to $`w`$ in norm. (Indeed, norm convergence implies weak convergence and the weak topology is Hausdorff, so any norm limit of $`(v_F)`$ would have to coincide with its weak limit $`w`$, which is ruled out by $`\|w-v_F\|=\|u_F\|\ge13c_0/16>0`$ for every nonempty $`F`$.) Moreover, $`(v_F)`$ is uniformly norm bounded since $`\|v_F\|\le\|w\|+\|u_F\|\le\|w\|+19c_0/16`$ (and $`v_\varnothing=0`$).

Thus every ordered Banach space with non-normal cone violates the hypothesis of Open Problem `op:dini-normal`, even for uniformly norm-bounded nets. Therefore `op:dini-normal` has the answer **YES**: normality of $`X_+`$ is equivalent to norm convergence of all weakly convergent increasing nets.

---

## 6. Concrete instantiation on Glück's Example `exa:ell-1-non-normal`

On $`\ell^1(\mathbb N_0)`$ with
$`C=\{x:x_0\ge\sum_{k\ge1}|x_k|/2^k\}`$ (Glück's explicit non-normal cone), we can take $`n_k=2k+2`$ and
```math
r_k=\tfrac12+4^k,\quad
y_k=\frac1{r_k}e_0,\quad
w_k=\tfrac12 e_0+4^k e_{n_k},\quad
x_k=\frac{w_k}{r_k}.
```
Then $`0\le x_k\le y_k`$, $`\|x_k\|_1=1`$, $`\|y_k\|_1=1/r_k\le4^{-k}`$, and
$`z_k=x_k-\frac12y_k=d_k e_{n_k}`$ with $`d_k=4^k/r_k\ge8/9`$. Hence (5) holds directly in Case A with $`c=8/9`$ and $`Y_k=y_k,W_k=z_k`$. The exact rational verifier `verify_glueck.py` checks all finite-block cone memberships, kernel equations, monotonicity, weak bounds and uniform norm bounds for all $`16`$ subsets of four dual functionals, with exact `Fraction` arithmetic and exact tail bounds $`\sum_{k>K}\|y_k\|_1\le4^{-K}/3`$; it also passes $`4`$ planted-error/hypothesis-drop tests (scaling outside the interval, a normal cone, dropping pointedness, and a non-kernel coefficient).

The same construction works for any non-normal closed cone, including spaces where $`X''_+`$ is not a cone (e.g. Glück's $`\ell^1`$ example, to which `thm:no-dini` does not apply).
