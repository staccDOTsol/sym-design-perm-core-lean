> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# sym-design-perm-core-lean

Standalone, zero-import Lean `v4.37.1` formalization of projective geometry `PG(d, q)` symmetric design parameters and their complements, the binary design family `A_d = ([x . y = 1])`, exact kernel-verified permanents `per(A_3) = 144` and `per(J - A_3) = 24`, and Egorychev-Falikman comparisons from:

- M. Fazeel Anwar, *"Extremal permanents of regular matrices, symmetric designs and girth"*, `arXiv:2612.45275v1` (December 28, 2026).

Author: Jarett Dunn (`@staccoverflow`). License: MIT.

## Scope

This file formalizes the symmetric design identities, exact `7 x 7` binary design `A_3`, and kernel-verified permanents with zero external dependencies (`0` imports, `0` `set_option`, zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`):

- `geomSum` exact formula (`geomSum_mul_eq`), complement line sum (`pg_comp_k_eq`), and symmetric design identities `lambda * (v - 1) = k * (k - 1)` for `J - P_d` (`pg_complement_is_sym_design`), `P_d` (`pg_is_sym_design`), and the binary case `A_d` (`ad_is_sym_design_all_d`) for all `q, d`.
- Zero-axiom `(7, 4, 2)` design verification of `A_3` (`a3_is_7_4_2_design`), exact permanents `perm_a3_eq_144` and `perm_comp_a3_eq_24`, and cleared-denominator Egorychev-Falikman strict inequalities (`egorychev_falikman_a3`, `egorychev_falikman_comp_a3`).

It does not formalize the asymptotic theorem proving `J - P_d` uniquely minimizes the permanent in `Lambda_n^{q^d}` for large `d`.

## Theorems and Axioms

Verified with `lean -DautoImplicit=false SymDesignPermCore.lean` on Lean `v4.37.1` (`0` errors, `0` warnings).

| Theorem (`SymDesignPermCore.*`) | Axioms |
| --- | --- |
| `a3_is_7_4_2_design` | none (`0` axioms) |
| `perm_a3_eq_144` | none (`0` axioms) |
| `perm_comp_a3_eq_24` | none (`0` axioms) |
| `egorychev_falikman_a3` | none (`0` axioms) |
| `egorychev_falikman_comp_a3` | none (`0` axioms) |
| `geomSum_mul_eq` | `[propext, Classical.choice, Quot.sound]` |
| `pg_comp_k_eq` | `[propext, Classical.choice, Quot.sound]` |
| `pg_complement_is_sym_design` | `[propext, Classical.choice, Quot.sound]` |
| `pg_is_sym_design` | `[propext, Classical.choice, Quot.sound]` |
| `ad_is_sym_design_all_d` | `[propext, Classical.choice, Quot.sound]` |

## Reproduce

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false SymDesignPermCore.lean
sha256sum -c SHA256SUMS.txt
```
