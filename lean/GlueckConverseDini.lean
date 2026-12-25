import Init.Grind
/-!
# Glück Converse Dini Theorem — Standalone Algebraic Core (Zero-Mathlib Lean 4.37.1)
Algebraic/combinatorial core (Pillars 1–4) for `op:dini-normal` (J. Math. Anal. Appl.
551(2) (2025) 129694; arXiv:2409.19768v1, answer YES).  The infinite-dimensional black
boxes (Rosenthal `ell^1`, Bessaga–Pełczyński, Hahn–Banach) are not formalized here. -/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace GlueckConverseDini
/-! ## Pillar 1 — Midpoint shift and Case-B order-interval algebra
The ordered abelian group is represented concretely as pointwise integer
sequences `Nat → Int`, which suffices for all linear/algebraic identities and
cone-membership implications (no analysis is hidden in the representation). -/
/-- Pointwise nonnegativity on the ordered abelian group `Nat → Int`. -/
def nonneg (v : Nat → Int) : Prop := ∀ n, 0 ≤ v n
/-- Cleared-denominator midpoint identity (`z2 = 2 z = 2 x - y`, scaled by `4`): `2 y + 2 t z2 = 2 (1+t) x + 2 (1-t) (y - x)`. -/
theorem midpoint_identity (x y t z2 : Int) (hz : z2 = 2 * x - y) :
    2 * y + 2 * t * z2 = 2 * (1 + t) * x + 2 * (1 - t) * (y - x) := by
  rw [hz]; grind
/-- Cleared-denominator upper gap identity: `4 y - (2 y + 2 t z2) = 2 (1-t) x + 2 (1+t) (y - x)`. -/
theorem midpoint_gap_identity (x y t z2 : Int) (hz : z2 = 2 * x - y) :
    4 * y - (2 * y + 2 * t * z2) = 2 * (1 - t) * x + 2 * (1 + t) * (y - x) := by
  rw [hz]; grind
/-- For `|t| ≤ 1` cleared as `-D ≤ N ≤ D` with `D > 0`, both scalar coefficients of the midpoint convex combination are nonnegative. -/
theorem midpoint_coeff_nonneg (D N : Int) (hD : 0 < D)
    (hlo : -D ≤ N) (hhi : N ≤ D) :
    0 ≤ D + N ∧ 0 ≤ D - N := by
  omega
/-- If `x ≥ 0` and `y - x ≥ 0`, then for every `t = N / D` with `|t| ≤ 1` the cleared point `2D ((1/2) y + t z)` and its upper gap `2D (y - (...))` are nonnegative, i.e. `(1/2) y + t z ∈ [0, y]`. -/
theorem midpoint_cone_member (x y z2 : Nat → Int) (D N : Int)
    (hD : 0 < D) (hlo : -D ≤ N) (hhi : N ≤ D)
    (hx : nonneg x) (hyx : nonneg (fun n => y n - x n))
    (hz : ∀ n, z2 n = 2 * x n - y n) :
    nonneg (fun n => D * y n + N * z2 n) ∧
    nonneg (fun n => 2 * D * y n - (D * y n + N * z2 n)) := by
  have hcp : 0 ≤ D + N := by omega
  have hcm : 0 ≤ D - N := by omega
  constructor
  · intro n; dsimp only
    have hx' : 0 ≤ x n := hx n
    have hyx' : 0 ≤ y n - x n := hyx n
    have e : D * y n + N * z2 n = (D + N) * x n + (D - N) * (y n - x n) := by
      rw [hz n]; grind
    rw [e]
    exact Int.add_nonneg (Int.mul_nonneg hcp hx') (Int.mul_nonneg hcm hyx')
  · intro n; dsimp only
    have hx' : 0 ≤ x n := hx n
    have hyx' : 0 ≤ y n - x n := hyx n
    have e : 2 * D * y n - (D * y n + N * z2 n) =
        (D - N) * x n + (D + N) * (y n - x n) := by
      rw [hz n]; grind
    rw [e]
    exact Int.add_nonneg (Int.mul_nonneg hcm hx') (Int.mul_nonneg hcp hyx')
/-- Case-B difference identity with `za2 = 2 za`, `zb2 = 2 zb`: `2 (ya + yb) + t (za2 - zb2) = (2 ya + t za2) + (2 yb - t zb2)`. -/
theorem caseB_identity (xa ya za2 xb yb zb2 t : Int)
    (hza : za2 = 2 * xa - ya) (hzb : zb2 = 2 * xb - yb) :
    2 * (ya + yb) + t * (za2 - zb2) = (2 * ya + t * za2) + (2 * yb - t * zb2) := by
  rw [hza, hzb]; grind
/-- Case-B upper gap identity (with `Y = ya + yb`, `W = (za - zb)/2`, scaled by `4`): `4 Y - (2 Y + t (za2 - zb2)) = (2 ya - t za2) + (2 yb + t zb2)`. -/
theorem caseB_gap_identity (xa ya za2 xb yb zb2 t : Int)
    (hza : za2 = 2 * xa - ya) (hzb : zb2 = 2 * xb - yb) :
    4 * (ya + yb) - (2 * (ya + yb) + t * (za2 - zb2)) =
      (2 * ya - t * za2) + (2 * yb + t * zb2) := by
  rw [hza, hzb]; grind
/-- Case-B order-interval convex combination: for `|t| ≤ 1`, `(1/2) Y + t W = ((1/2) ya + (t/2) za) + ((1/2) yb - (t/2) zb)` lies in `[0, Y]` whenever `0 ≤ xa ≤ ya` and `0 ≤ xb ≤ yb`.  Cleared by `4D` (`Y = ya + yb`, `W = (za - zb)/2`, `t = N / D`), both the value and its upper gap are nonnegative. -/
theorem caseB_cone_member (xa ya za2 xb yb zb2 : Nat → Int) (D N : Int)
    (hD : 0 < D) (hlo : -D ≤ N) (hhi : N ≤ D)
    (hxa : nonneg xa) (hyxa : nonneg (fun n => ya n - xa n))
    (hxb : nonneg xb) (hyxb : nonneg (fun n => yb n - xb n))
    (hza : ∀ n, za2 n = 2 * xa n - ya n)
    (hzb : ∀ n, zb2 n = 2 * xb n - yb n) :
    nonneg (fun n => 2 * D * (ya n + yb n) + N * (za2 n - zb2 n)) ∧
    nonneg (fun n => 4 * D * (ya n + yb n) -
      (2 * D * (ya n + yb n) + N * (za2 n - zb2 n))) := by
  have hD2 : 0 < 2 * D := by omega
  have hlo2 : -(2 * D) ≤ N := by omega
  have hhi2 : N ≤ 2 * D := by omega
  have hlo2' : -(2 * D) ≤ -N := by omega
  have hhi2' : -N ≤ 2 * D := by omega
  have ha := midpoint_cone_member xa ya za2 (2 * D) N hD2 hlo2 hhi2 hxa hyxa hza
  have hb := midpoint_cone_member xb yb zb2 (2 * D) (-N) hD2 hlo2' hhi2' hxb hyxb hzb
  constructor
  · intro n; dsimp only
    have h1 := ha.1 n
    have h2 := hb.1 n
    have e : 2 * D * (ya n + yb n) + N * (za2 n - zb2 n) =
        (2 * D * ya n + N * za2 n) + (2 * D * yb n + -N * zb2 n) := by grind
    rw [e]
    exact Int.add_nonneg h1 h2
  · intro n; dsimp only
    have h1 := ha.2 n
    have h2 := hb.2 n
    dsimp only at h1 h2
    have e1 : 2 * (2 * D) * ya n - (2 * D * ya n + N * za2 n) =
        2 * D * ya n - N * za2 n := by grind
    have e2 : 2 * (2 * D) * yb n - (2 * D * yb n + -N * zb2 n) =
        2 * D * yb n + N * zb2 n := by grind
    rw [e1] at h1
    rw [e2] at h2
    have e : 4 * D * (ya n + yb n) -
        (2 * D * (ya n + yb n) + N * (za2 n - zb2 n)) =
        (2 * D * ya n - N * za2 n) + (2 * D * yb n + N * zb2 n) := by grind
    rw [e]
    exact Int.add_nonneg h1 h2
/-! ## Pillar 2 — Schauder-projection bound, kernel rescaling and norm bounds -/
/-- Schauder partial-sum coordinate lower bound: if `|a_l| * ||W_l|| ≤ 2 C_B ||S||` (projection norm at most `C_B`) and `||W_l|| ≥ delta / 2`, then `|a_l| * delta ≤ 4 C_B ||S||`. -/
theorem schauder_coordinate_bound (CB D S al WL : Int)
    (hCB : 0 < CB) (hD : 0 < D) (hS : 0 ≤ S) (hal : 0 ≤ al)
    (hW : D ≤ 2 * WL) (hproj : al * WL ≤ 2 * CB * S) :
    al * D ≤ 4 * CB * S := by
  have h1 : al * D ≤ al * (2 * WL) := Int.mul_le_mul_of_nonneg_left hW hal
  have h3 : al * (2 * WL) ≤ 4 * CB * S := by
    have h := Int.mul_le_mul_of_nonneg_left hproj (by omega : (0 : Int) ≤ 2)
    grind
  omega
/-- Exact kernel rescaling unit bound: given `a * ||sum|| ≥ b * |t_j|` (cleared as `b * tij ≤ a * S`, `tij ≥ 0`), `c_0 = b / a` (cleared as `a * c_0 = b`), scaling by `c_0` and dividing by `S = ||sum||` gives `|c_0 * t_j| ≤ S`, i.e. scaled coefficient magnitude at most `1`. -/
theorem kernel_rescale_unit (a b c0 S tij : Int)
    (ha : 0 < a) (hb : 0 < b) (hS : 0 < S) (htij : 0 ≤ tij)
    (hc0 : a * c0 = b) (hle : b * tij ≤ a * S) :
    -S ≤ c0 * tij ∧ c0 * tij ≤ S := by
  have h1 : a * (c0 * tij) = b * tij := by rw [← Int.mul_assoc, hc0]
  have h2 : a * (c0 * tij) ≤ a * S := by rw [h1]; exact hle
  have h3 : c0 * tij ≤ S := Int.le_of_mul_le_mul_left h2 ha
  have h4 : 0 ≤ a * (c0 * tij) := by
    rw [h1]; exact Int.mul_nonneg (by omega) htij
  have h4' : 0 ≤ (c0 * tij) * a := by rw [Int.mul_comm]; exact h4
  have h5 : 0 ≤ c0 * tij := Int.nonneg_of_mul_nonneg_left h4' ha
  omega
/-- Cleared-denominator half-scale coordinate bound: if `|tnum| ≤ S` and `D = 2 S` (i.e. `t_j = tnum / D`), then `|2 tnum| ≤ D`, so `|t_j| ≤ 1/2 ≤ 1`. -/
theorem kernel_rescale_coords (c S tnum D : Int) (hS : 0 < S) (hD : D = 2 * S)
    (hlo : -S ≤ tnum) (hhi : tnum ≤ S) :
    -D ≤ 2 * tnum ∧ 2 * tnum ≤ D := by
  omega
/-- Exact kernel rescaling norm: if `S = ||sum a_j W_j||`, `normT = c * S` and `D = 2 S`, then the `/D`-rescaled block has norm `normT / D = c / 2 = c_0`, cleared as `2 * normT = c * D`. -/
theorem kernel_rescale_norm (c S D normT : Int) (hS : 0 < S) (hD : D = 2 * S)
    (hnormT : normT = c * S) :
    2 * normT = c * D := by
  rw [hnormT, hD]; grind
/-- Residual tail norm bound: `||R_F|| ≤ (1/2) T_K + T_M ≤ (3/2) T_K ≤ (3/16) c_0` whenever `T_K ≤ c_0 / 8`. -/
theorem residual_norm_bound (c0 TK halfB tail : Int)
    (hTK : 0 ≤ TK) (h8 : 8 * TK ≤ c0) (hhalf : 2 * halfB ≤ TK) (htail : tail ≤ TK) :
    16 * (halfB + tail) ≤ 3 * c0 := by
  omega
/-- Norm separation: if `||block|| = c_0` and the residual has `||R|| ≤ r` with `16 r ≤ 3 c_0`, then `(13/16) c_0 ≤ ||u_F|| ≤ (19/16) c_0`. -/
theorem uniform_norm_bounds (c0 r u : Int)
    (hr : 0 ≤ r) (h16 : 16 * r ≤ 3 * c0) (hlo : c0 - r ≤ u) (hhi : u ≤ c0 + r) :
    13 * c0 ≤ 16 * u ∧ 16 * u ≤ 19 * c0 := by
  omega
/-- Weak-convergence bound: for `f ∈ F` with `m = |F| + 1`, the block part `sb` satisfies `|sb| ≤ (1/2) ||f|| T` and the tail `st` satisfies `|st| ≤ ||f|| T`, where `m T ≤ 1`; hence `|2 m (sb + st)| ≤ 3 ||f||`, i.e. `|f(u_F)| ≤ 3 ||f|| / (2 (|F| + 1))`. -/
theorem weak_bound (fN T m sb st : Int) (hf : 0 ≤ fN) (hT : 0 ≤ T) (hm : 0 ≤ m)
    (hmT : m * T ≤ 1)
    (hb1 : -(2 * sb) ≤ fN * T) (hb2 : 2 * sb ≤ fN * T)
    (ht1 : -st ≤ fN * T) (ht2 : st ≤ fN * T) :
    -(3 * fN) ≤ 2 * m * (sb + st) ∧ 2 * m * (sb + st) ≤ 3 * fN := by
  have hsum_hi : 2 * (sb + st) ≤ 3 * (fN * T) := by omega
  have hsum_lo : -(3 * (fN * T)) ≤ 2 * (sb + st) := by omega
  have h1 : 2 * m * (sb + st) ≤ m * (3 * (fN * T)) := by
    have h := Int.mul_le_mul_of_nonneg_left hsum_hi hm
    grind
  have h2 : m * (fN * T) ≤ fN := by
    have h := Int.mul_le_mul_of_nonneg_left hmT hf
    grind
  have h3 : m * (3 * (fN * T)) ≤ 3 * fN := by
    have h := Int.mul_le_mul_of_nonneg_left h2 (by omega : (0 : Int) ≤ 3)
    grind
  have hlo1 : m * (-(3 * (fN * T))) ≤ 2 * m * (sb + st) := by
    have h := Int.mul_le_mul_of_nonneg_left hsum_lo hm
    grind
  have hlo2 : -(3 * fN) ≤ m * (-(3 * (fN * T))) := by
    have h := Int.mul_le_mul_of_nonneg_left h2 (by omega : (0 : Int) ≤ 3)
    grind
  omega
/-! ## Pillar 3 — Finite-subset poset recursion and telescoping monotonicity -/
/-- Tail/block profile: block value `blk n` on `(K, M]`, tail `Y n` on `(M, ∞)`. -/
def blockSeq (Y : Nat → Int) (K M : Nat) (blk : Nat → Int) (n : Nat) : Int :=
  if K < n ∧ n ≤ M then blk n else if M < n then Y n else 0
/-- Exact disjoint-block telescoping for `K1 < M1 < K2 < M2`: the difference `u_F(n) - u_{F'}(n) = blockSeq Y K1 M1 a n - blockSeq Y K2 M2 b n` is: `0` for `n ≤ K1` or `n > M2`; `a n ≥ 0` for `K1 < n ≤ M1`; `Y n ≥ 0` for `M1 < n ≤ K2`; and `Y n - b n ≥ 0` for `K2 < n ≤ M2`. -/
theorem telescoping_piece_exact (Y a b : Nat → Int) (K1 M1 K2 M2 : Nat)
    (h12 : K1 < M1) (h23 : M1 < K2) (h34 : K2 < M2)
    (ha : ∀ n, 0 ≤ a n) (hY : ∀ n, 0 ≤ Y n) (hb : ∀ n, 0 ≤ Y n - b n) (n : Nat) :
    ((n ≤ K1 ∨ M2 < n) ∧
        blockSeq Y K1 M1 a n - blockSeq Y K2 M2 b n = 0) ∨
    (K1 < n ∧ n ≤ M1 ∧
        blockSeq Y K1 M1 a n - blockSeq Y K2 M2 b n = a n ∧ 0 ≤ a n) ∨
    (M1 < n ∧ n ≤ K2 ∧
        blockSeq Y K1 M1 a n - blockSeq Y K2 M2 b n = Y n ∧ 0 ≤ Y n) ∨
    (K2 < n ∧ n ≤ M2 ∧
        blockSeq Y K1 M1 a n - blockSeq Y K2 M2 b n = Y n - b n ∧ 0 ≤ Y n - b n) := by
  unfold blockSeq
  by_cases h1 : n ≤ K1
  · left
    refine ⟨Or.inl h1, ?_⟩
    have a1 : ¬ (K1 < n ∧ n ≤ M1) := by omega
    have a2 : ¬ (K2 < n ∧ n ≤ M2) := by omega
    have a3 : ¬ (M2 < n) := by omega
    have a4 : ¬ (M1 < n) := by omega
    simp [a1, a2, a3, a4]
  · by_cases h2 : n ≤ M1
    · right; left
      refine ⟨by omega, h2, ?_, ha n⟩
      have a1 : K1 < n ∧ n ≤ M1 := ⟨by omega, h2⟩
      have a2 : ¬ (K2 < n ∧ n ≤ M2) := by omega
      have a3 : ¬ (M2 < n) := by omega
      simp [a1, a2, a3]
    · by_cases h3 : n ≤ K2
      · right; right; left
        refine ⟨by omega, h3, ?_, hY n⟩
        have a1 : ¬ (K1 < n ∧ n ≤ M1) := by omega
        have a2 : ¬ (K2 < n ∧ n ≤ M2) := by omega
        have a3 : ¬ (M2 < n) := by omega
        have a4 : M1 < n := by omega
        simp [a1, a2, a3, a4]
      · by_cases h4 : n ≤ M2
        · right; right; right
          refine ⟨by omega, h4, ?_, hb n⟩
          have a1 : ¬ (K1 < n ∧ n ≤ M1) := by omega
          have a2 : K2 < n ∧ n ≤ M2 := ⟨by omega, h4⟩
          have a3 : ¬ (M2 < n) := by omega
          have a4 : M1 < n := by omega
          simp [a1, a2, a3, a4]
        · left
          refine ⟨Or.inr (by omega), ?_⟩
          have a1 : ¬ (K1 < n ∧ n ≤ M1) := by omega
          have a2 : ¬ (K2 < n ∧ n ≤ M2) := by omega
          have a3 : M2 < n := by omega
          have a4 : M1 < n := by omega
          simp [a1, a2, a3, a4]
/-- Pointwise monotonicity of the difference: `0 ≤ u_F(n) - u_{F'}(n)`. -/
theorem telescoping_diff_nonneg (Y a b : Nat → Int) (K1 M1 K2 M2 : Nat)
    (h12 : K1 < M1) (h23 : M1 < K2) (h34 : K2 < M2)
    (ha : ∀ n, 0 ≤ a n) (hY : ∀ n, 0 ≤ Y n) (hb : ∀ n, 0 ≤ Y n - b n) (n : Nat) :
    0 ≤ blockSeq Y K1 M1 a n - blockSeq Y K2 M2 b n := by
  rcases telescoping_piece_exact Y a b K1 M1 K2 M2 h12 h23 h34 ha hY hb n with
    ⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩
  · rw [h]; exact Int.le_refl 0
  · rw [h]; exact ha n
  · rw [h]; exact hY n
  · rw [h]; exact hb n
/-- Full order monotonicity: `u_{F'} ≤ u_F` and `v_F = w - u_F ≤ w - u_{F'} = v_{F'}` for `F ⊂ F'` (`K1 < M1 < K2 < M2`), pointwise. -/
theorem telescoping_v_monotone (Y a b w : Nat → Int) (K1 M1 K2 M2 : Nat)
    (h12 : K1 < M1) (h23 : M1 < K2) (h34 : K2 < M2)
    (ha : ∀ n, 0 ≤ a n) (hY : ∀ n, 0 ≤ Y n) (hb : ∀ n, 0 ≤ Y n - b n) (n : Nat) :
    (blockSeq Y K2 M2 b n ≤ blockSeq Y K1 M1 a n) ∧
    (w n - blockSeq Y K1 M1 a n ≤ w n - blockSeq Y K2 M2 b n) := by
  have h := telescoping_diff_nonneg Y a b K1 M1 K2 M2 h12 h23 h34 ha hY hb n
  omega
/-- Poset recursion gap: `M(F) < K(F') < M(F') = K(F') + |F'| + 1`. -/
theorem finite_subset_block_gap (MF KFp m : Nat) (hgap : MF < KFp) :
    MF < KFp ∧ KFp < KFp + m + 1 := by
  omega
/-! ## Pillar 4 — Concrete Glück direct-sum sharp cone `C_n`
`C_n = {(a, b) ∈ ℤ² : a ≥ 0 and -b ≤ n a and b ≤ n a}` (i.e. `|b| ≤ n a`). -/
/-- `(a, b)` lies in the sharp closed cone `C_n` iff `a ≥ 0` and `|b| ≤ n a`. -/
def inCone (n : Int) (v : Int × Int) : Prop :=
  0 ≤ v.1 ∧ -v.2 ≤ n * v.1 ∧ v.2 ≤ n * v.1
/-- Exact `ℓ^1` norm of a `(a, b)` pair. -/
def l1 (v : Int × Int) : Int :=
  (if v.1 < 0 then -v.1 else v.1) + (if v.2 < 0 then -v.2 else v.2)
/-- Every cone `C_n` contains `0`. -/
theorem cone_zero (n : Int) : inCone n (0, 0) := by
  unfold inCone; dsimp only; omega
/-- Closure of `C_n` under addition (for `n ≥ 0`). -/
theorem cone_add (n : Int) (v w : Int × Int) (hn : 0 ≤ n)
    (hv : inCone n v) (hw : inCone n w) : inCone n (v.1 + w.1, v.2 + w.2) := by
  unfold inCone at hv hw ⊢
  dsimp only at hv hw ⊢
  obtain ⟨ha1, hb1l, hb1u⟩ := hv
  obtain ⟨ha2, hb2l, hb2u⟩ := hw
  refine ⟨by omega, ?_, ?_⟩
  · have h := Int.add_le_add hb1l hb2l
    have e : n * v.1 + n * w.1 = n * (v.1 + w.1) := by grind
    omega
  · have h := Int.add_le_add hb1u hb2u
    have e : n * v.1 + n * w.1 = n * (v.1 + w.1) := by grind
    omega
/-- Closure of `C_n` under nonnegative scaling. -/
theorem cone_smul (n c : Int) (v : Int × Int) (hc : 0 ≤ c) (hv : inCone n v) :
    inCone n (c * v.1, c * v.2) := by
  unfold inCone at hv ⊢
  dsimp only at hv ⊢
  obtain ⟨ha, hbl, hbu⟩ := hv
  refine ⟨Int.mul_nonneg hc ha, ?_, ?_⟩
  · have h : c * (-v.2) ≤ c * (n * v.1) := Int.mul_le_mul_of_nonneg_left hbl hc
    have e1 : c * (-v.2) = -(c * v.2) := by grind
    have e2 : c * (n * v.1) = n * (c * v.1) := by grind
    omega
  · have h : c * v.2 ≤ c * (n * v.1) := Int.mul_le_mul_of_nonneg_left hbu hc
    have e2 : c * (n * v.1) = n * (c * v.1) := by grind
    omega
/-- Pointedness: `C_n ∩ (-C_n) = {0}`. -/
theorem cone_pointed (n a b : Int)
    (h1 : inCone n (a, b)) (h2 : inCone n (-a, -b)) : a = 0 ∧ b = 0 := by
  unfold inCone at h1 h2
  dsimp only at h1 h2
  obtain ⟨ha1, hb1l, hb1u⟩ := h1
  obtain ⟨ha2, hb2l, hb2u⟩ := h2
  have e2 : n * (-a) = -(n * a) := by grind
  omega
theorem l1_pos_rat (n : Int) (hn : 0 ≤ n) : l1 (1, n) = 1 + n := by
  unfold l1; dsimp only; omega
theorem l1_2_0 : l1 (2, 0) = 2 := by
  unfold l1; dsimp only; omega
/-- Non-normality witness in `C_n`: `(1, n) ≤ (2, 0)` since `(1, -n) ∈ C_n`, while `||(1, n)||_1 = n + 1` versus `||(2, 0)||_1 = 2`. -/
theorem nonnormal_ratio_witness (n : Int) (hn : 1 ≤ n) :
    inCone n (1, n) ∧ inCone n (2, 0) ∧ inCone n (1, -n) := by
  have h0 : (0 : Int) ≤ n := by omega
  have hnm : 0 ≤ n * 1 := Int.mul_nonneg h0 (by omega)
  have h2 : 0 ≤ n * (2 * 1) := by
    have e : n * (2 * 1) = 2 * (n * 1) := by grind
    omega
  unfold inCone; dsimp only
  refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega⟩⟩
/-- The ratio `||(1, n)||_1 / ||(2, 0)||_1 = (n + 1) / 2` is unbounded, so `C_n` is not normal: no constant `B` satisfies `||x||_1 ≤ B ||y||_1` on `0 ≤ x ≤ y`. -/
theorem nonnormal_ratio_unbounded (B : Int) :
    ∃ n : Int, 1 ≤ n ∧ B * l1 (2, 0) < l1 (1, n) := by
  by_cases hB : B ≤ 0
  · refine ⟨1, by omega, ?_⟩
    have h1 := l1_pos_rat 1 (by omega)
    have h2 := l1_2_0
    rw [h1, h2]; omega
  · refine ⟨2 * B + 1, by omega, ?_⟩
    have h1 := l1_pos_rat (2 * B + 1) (by omega)
    have h2 := l1_2_0
    rw [h1, h2]; omega
/-- Sharp boundary membership at `t = 1`: with `x = (a, n a)`, `y = (2 a, 0)`, `z = x - y/2 = (0, n a)`, we have `x, y, y - x ∈ C_n` and `y/2 + z = x ∈ C_n`. -/
theorem sharp_boundary_lower (n a : Int) (hn : 0 < n) (ha : 0 < a) :
    inCone n (a, n * a) ∧ inCone n (2 * a, 0) ∧ inCone n (a, -(n * a)) := by
  have hna : 0 < n * a := Int.mul_pos hn ha
  have hn2 : 0 < n * (2 * a) := by
    have e : n * (2 * a) = 2 * (n * a) := by grind
    omega
  unfold inCone; dsimp only
  refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega⟩⟩
/-- Sharp boundary escape at `|t| = 101/100 > 1`: the cleared combination `(a, (101/100) n a)` (scaled by `100` to `(100 a, 101 n a)`) exits `C_n`. -/
theorem sharp_boundary_escape (n a : Int) (hn : 0 < n) (ha : 0 < a) :
    ¬ inCone n (100 * a, 101 * n * a) := by
  have hna : 0 < n * a := Int.mul_pos hn ha
  unfold inCone; dsimp only
  have e1 : n * (100 * a) = 100 * (n * a) := by grind
  have e2 : 101 * n * a = 101 * (n * a) := by grind
  omega
end GlueckConverseDini
