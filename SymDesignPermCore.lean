/-
  SymDesignPermCore.lean
  Standalone zero-import Lean 4.37.1 formalization of the projective geometry
  symmetric design parameters PG(d, q) and their complements, the binary
  design family A_d = ([x . y = 1]) over F_2^d \ {0}, exact kernel-verified
  permanents per(A_3) = 144 and per(J - A_3) = 24, and the Egorychev-Falikman
  comparison from arXiv:2612.45275v1 (M. Fazeel Anwar, "Extremal permanents
  of regular matrices, symmetric designs and girth", December 28, 2026).

  Zero Mathlib, zero Std, zero imports, zero sorry, zero native_decide, std-3 axioms only.
  Author: Jarett Dunn (@staccoverflow)
  License: MIT
-/

namespace SymDesignPermCore

/-! ## Section 1: Geometric series and `PG(d, q)` symmetric design parameters -/

/-- Exact geometric sum `sum_{i=0}^{d} q^i = (q^(d+1) - 1) / (q - 1)`. -/
def geomSum (q : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => geomSum q d + q ^ (d + 1)

/-- Exact identity: `(q - 1) * geomSum q d = q^(d+1) - 1` for all `q >= 1, d : Nat`. -/
theorem geomSum_mul_eq (q d : Nat) (hq : 1 ≤ q) :
    (q - 1) * geomSum q d = q ^ (d + 1) - 1 := by
  induction d with
  | zero =>
    simp [geomSum]
  | succ k ih =>
    simp only [geomSum, Nat.mul_add]
    rw [ih]
    have hpow : 1 ≤ q ^ (k + 1) := Nat.one_le_pow (k + 1) q (by omega)
    have hsucc : q ^ (k + 2) = q ^ (k + 1) * q := Nat.pow_succ q (k + 1)
    have hmul : (q - 1) * q ^ (k + 1) = q ^ (k + 1) * q - q ^ (k + 1) := by
      have : (q - 1) * q ^ (k + 1) + q ^ (k + 1) = q * q ^ (k + 1) := by
        calc (q - 1) * q ^ (k + 1) + q ^ (k + 1)
            = (q - 1) * q ^ (k + 1) + 1 * q ^ (k + 1) := by rw [Nat.one_mul]
          _ = ((q - 1) + 1) * q ^ (k + 1) := by rw [← Nat.add_mul]
          _ = q * q ^ (k + 1) := by rw [show q - 1 + 1 = q by omega]
      rw [Nat.mul_comm q (q ^ (k + 1))] at this
      omega
    have hge : q ^ (k + 1) ≤ q ^ (k + 1) * q :=
      Nat.le_mul_of_pos_right _ (by omega)
    rw [hmul, hsucc]
    omega

/-- Number of points / hyperplanes in `PG(d, q)`: `v = geomSum q d`. -/
def pgV (q d : Nat) : Nat := geomSum q d

/-- Line sum of point-hyperplane incidence `P_d` in `PG(d, q)`: `k' = geomSum q (d - 1)`. -/
def pgK (q d : Nat) : Nat := geomSum q (d - 1)

/-- Pairwise overlap of `P_d` in `PG(d, q)`: `lam' = geomSum q (d - 2)`. -/
def pgLam (q d : Nat) : Nat := geomSum q (d - 2)

/-- Line sum of the complement `J - P_d` in `PG(d, q)`: `k = q^d`. -/
def pgCompK (q d : Nat) : Nat := q ^ d

/-- Pairwise overlap of the complement `J - P_d` in `PG(d, q)`: `lam = q^d - q^(d-1)`. -/
def pgCompLam (q d : Nat) : Nat := q ^ d - q ^ (d - 1)

/-- Exact identity: `v - k' = q^d` for all `q, d` with `d >= 1`. -/
theorem pg_comp_k_eq (q d : Nat) (hd : 1 ≤ d) :
    pgV q d - pgK q d = pgCompK q d := by
  unfold pgV pgK pgCompK
  cases d with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel, geomSum]
    omega

/-- Helper: `geomSum q (m + 1) - 1 = q * geomSum q m` for all `q, m : Nat`. -/
private theorem geomSum_sub_one (q m : Nat) :
    geomSum q (m + 1) - 1 = q * geomSum q m := by
  have hge : ∀ r : Nat, 1 ≤ geomSum q r := by
    intro r
    induction r with
    | zero => simp [geomSum]
    | succ r ih => simp only [geomSum]; omega
  induction m with
  | zero => simp [geomSum]
  | succ r ih =>
    have hpos : 1 ≤ geomSum q (r + 1) := hge (r + 1)
    have hstep : geomSum q (r + 2) = geomSum q (r + 1) + q ^ (r + 2) := rfl
    have hpow : q ^ (r + 2) = q * q ^ (r + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hlhs : geomSum q (r + 2) - 1 = (geomSum q (r + 1) - 1) + q ^ (r + 2) := by
      omega
    have hrhs : q * geomSum q (r + 1) = q * geomSum q r + q * q ^ (r + 1) := by
      simp only [geomSum, Nat.mul_add]
    rw [hlhs, ih, hpow, hrhs]

/-- Symmetric design identity `lam * (v - 1) = k * (k - 1)` for `J - P_d` in `PG(d, q)`
    for ALL `q >= 1` and ALL `d >= 1`. -/
theorem pg_complement_is_sym_design (q d : Nat) (hq : 1 ≤ q) (hd : 1 ≤ d) :
    pgCompLam q d * (pgV q d - 1) = pgCompK q d * (pgCompK q d - 1) := by
  unfold pgCompLam pgCompK pgV
  cases d with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have hv : geomSum q (k + 1) - 1 = q * geomSum q k := geomSum_sub_one q k
    have hlam : q ^ (k + 1) - q ^ k = q ^ k * (q - 1) := by
      have hsucc : q ^ (k + 1) = q ^ k * q := Nat.pow_succ q k
      have hmul : q ^ k * (q - 1) + q ^ k = q ^ k * q := by
        calc q ^ k * (q - 1) + q ^ k
            = q ^ k * (q - 1) + q ^ k * 1 := by rw [Nat.mul_one]
          _ = q ^ k * ((q - 1) + 1) := by rw [← Nat.mul_add]
          _ = q ^ k * q := by rw [show q - 1 + 1 = q by omega]
      rw [hsucc]
      omega
    rw [hv, hlam]
    have hgeom := geomSum_mul_eq q k hq
    calc q ^ k * (q - 1) * (q * geomSum q k)
        = q ^ k * q * ((q - 1) * geomSum q k) := by grind
      _ = q ^ (k + 1) * (q ^ (k + 1) - 1) := by rw [← Nat.pow_succ q k, hgeom]

/-- Symmetric design identity for `P_d` in `PG(d, q)` for ALL `q : Nat, d >= 2`. -/
theorem pg_is_sym_design (q d : Nat) (hd : 2 ≤ d) :
    pgLam q d * (pgV q d - 1) = pgK q d * (pgK q d - 1) := by
  unfold pgLam pgV pgK
  cases d with
  | zero => omega
  | succ d1 =>
    cases d1 with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel]
      rw [geomSum_sub_one q (k + 1), geomSum_sub_one q k]
      grind

/-- Binary case `A_d` (Theorem 1.1): for ALL `d >= 2`, `(2^d - 1, 2^(d-1), 2^(d-2))`
    satisfies `lam * (v - 1) = k * (k - 1)`. -/
theorem ad_is_sym_design_all_d (d : Nat) (hd : 2 ≤ d) :
    (2 ^ (d - 2)) * ((2 ^ d - 1) - 1) = (2 ^ (d - 1)) * (2 ^ (d - 1) - 1) := by
  have h := pg_complement_is_sym_design 2 (d - 1) (by decide) (by omega)
  have hq : pgV 2 (d - 1) = 2 ^ d - 1 := by
    have hg := geomSum_mul_eq 2 (d - 1) (by decide)
    simp only [pgV]
    have hd1 : d - 1 + 1 = d := by omega
    rw [hd1] at hg
    simpa only [show 2 - 1 = 1 by decide, Nat.one_mul] using hg
  have hk : pgCompK 2 (d - 1) = 2 ^ (d - 1) := rfl
  have hl : pgCompLam 2 (d - 1) = 2 ^ (d - 2) := by
    unfold pgCompLam
    have hsub : d - 1 - 1 = d - 2 := by omega
    rw [hsub]
    have hsucc : 2 ^ (d - 1) = 2 ^ (d - 2) * 2 := by
      have : d - 2 + 1 = d - 1 := by omega
      rw [← this, Nat.pow_succ]
    rw [hsucc]
    omega
  rw [hq, hk, hl] at h
  exact h

/-! ## Section 2: Binary matrix `A_3` (`7 x 7` complement of the Fano plane) -/

/-- Dot product mod `2` on `3`-bit vectors in `F_2^3`. -/
def gf2Dot3 (x y : Nat) : Nat :=
  (((x / 1) % 2) * ((y / 1) % 2) +
   ((x / 2) % 2) * ((y / 2) % 2) +
   ((x / 4) % 2) * ((y / 4) % 2)) % 2

/-- Entry `(i, j)` of `A_3 = ([x . y = 1])_{x, y in F_2^3 \ {0}}` (indexed `0..6` for `1..7`). -/
def matA3 (i j : Nat) : Bool := gf2Dot3 (i + 1) (j + 1) == 1

/-- Entry `(i, j)` of the complement `J - A_3 = ([x . y = 0])_{x, y in F_2^3 \ {0}}`. -/
def matCompA3 (i j : Nat) : Bool := !matA3 i j

/-- `A_3` is the incidence matrix of a symmetric `(7, 4, 2)` design:
    every row and column has `4` ones, and every pair of distinct rows shares `2` common ones. -/
theorem a3_is_7_4_2_design :
    ((List.range 7).all (fun i =>
      ((List.range 7).filter (fun j => matA3 i j)).length == 4) = true) ∧
    ((List.range 7).all (fun j =>
      ((List.range 7).filter (fun i => matA3 i j)).length == 4) = true) ∧
    ((List.range 7).all (fun i1 =>
      (List.range 7).all (fun i2 =>
        if i1 < i2 then
          ((List.range 7).filter (fun j => matA3 i1 j && matA3 i2 j)).length == 2
        else true)) = true) := by
  decide

/-- Structurally recursive exact permanent of a `7 x 7` boolean matrix via backtracking. -/
def perm7Go (m : Nat → Nat → Bool) : Nat → Nat → List Nat → Nat
  | 0, _, _ => 1
  | fuel + 1, row, used =>
    (List.range 7).foldl (fun acc col =>
      if m row col && !used.contains col then
        acc + perm7Go m fuel (row + 1) (col :: used)
      else acc) 0

/-- Exact permanent of `A_3`: `per(A_3) = 144`. -/
theorem perm_a3_eq_144 : perm7Go matA3 7 0 [] = 144 := by
  decide

/-- Exact permanent of `J - A_3` (the Fano plane): `per(J - A_3) = 24`. -/
theorem perm_comp_a3_eq_24 : perm7Go matCompA3 7 0 [] = 24 := by
  decide

/-- Egorychev-Falikman strict inequality at `A_3` (cleared denominator `7^7`):
    `7! * 4^7 < 7^7 * per(A_3)` (`82,575,360 < 118,590,192`). -/
theorem egorychev_falikman_a3 :
    5040 * 4 ^ 7 < 7 ^ 7 * perm7Go matA3 7 0 [] := by
  rw [perm_a3_eq_144]
  decide

/-- Egorychev-Falikman strict inequality at `J - A_3` (cleared denominator `7^7`):
    `7! * 3^7 < 7^7 * per(J - A_3)` (`11,022,480 < 19,765,032`). -/
theorem egorychev_falikman_comp_a3 :
    5040 * 3 ^ 7 < 7 ^ 7 * perm7Go matCompA3 7 0 [] := by
  rw [perm_comp_a3_eq_24]
  decide

end SymDesignPermCore
