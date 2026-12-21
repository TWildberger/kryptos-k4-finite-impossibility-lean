# Kryptos K4 Finite-Family Classical Cipher Impossibility Atlas in Pure-`Init` Lean 4

[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0-blue)](./lean-toolchain)
[![Pure Init](https://img.shields.io/badge/Dependencies-Pure%20Init%20(0%20External)-brightgreen)](./lakefile.toml)
[![Axioms](https://img.shields.io/badge/Sorry%20%7C%20native__decide%20%7C%20Custom%20Axioms-0%20%7C%200%20%7C%200-success)](./KryptosFiniteImpossibility.lean)
[![License: Apache-2.0 OR MIT](https://img.shields.io/badge/License-Apache--2.0%20OR%20MIT-blue)](./LICENSE)

**Author:** Tyler Wildberger ([ORCID `0009-0004-8896-0539`](https://orcid.org/0009-0004-8896-0539))

This repository provides a **pure-`Init` Lean `v4.36.0` machine-checked formalization** ([`KryptosFiniteImpossibility.lean`](./KryptosFiniteImpossibility.lean)) of finite-family classical cipher impossibility theorems over Kryptos K4's exact `97`-character ciphertext and `24` official revealed plaintext crib characters, paired with a **vectorized 18-core Python exhaustive sweep** ([`sweep_k4_m5.py`](./sweep_k4_m5.py)) refuting **`484,549,440` two-layer `Columnar Transposition × Periodic Cipher` configurations** (`100.000000%` UNSAT, `$0.00` external KMS hash-oracle spend).

---

## 1. Ground-Truth K4 Specification & Self-Encryption Witnesses

All formal definitions and vectorized checks operate directly over the `97`-character K4 ciphertext (`OBKRUOXOGHULBSOLIFBBW...CAR`) mapped into $\mathbb{Z}_{26}$ (`A = 0, ..., Z = 25`) and the `24` official plaintext crib characters:

| Official Crib Span | Length | 0-Indexed Positions | 1-Indexed Positions | Aligned Ciphertext | Self-Encrypted Position |
| :--- | ---: | :---: | :---: | :--- | :--- |
| `EASTNORTHEAST` | `13` | `[21..33]` | `[22..34]` | `FLRVQQPRNGKSS` | **`S -> S`** (`code 18`) at 0-idx **`32`** (1-idx **`33`**) |
| `BERLINCLOCK` | `11` | `[63..73]` | `[64..74]` | `NYPVTTMZFPK` | **`K -> K`** (`code 10`) at 0-idx **`73`** (1-idx **`74`**) |

The exact self-encryption characterization (`[32, 73]` 0-indexed / `[33, 74]` 1-indexed) immediately rules out every single-layer fixed-point-free family, including Enigma-style reflector involutions.

---

## 2. Summary of the `32` Pure-`Init` Lean `v4.36.0` Theorems

`KryptosFiniteImpossibility.lean` compiles under stock `leanprover/lean4:v4.36.0` with **zero external dependencies** (`Init` only), `set_option autoImplicit false`, **`0` `sorry`**, **`0` `native_decide`**, and **`0` custom axioms** (relying solely on Lean's standard `[propext, Classical.choice, Quot.sound]`, verified via `leanchecker --fresh`).

| § | Formal Scope | Count | Key Machine-Checked Theorems (`namespace KryptosK4`) |
| :---: | :--- | ---: | :--- |
| **1** | Ciphertext bounds, crib spans & fixed-point witnesses | `8` | `k4_ciphertext_length` (`97`), `k4_cribs_count` (`24`), `k4_all_cipher_codes_lt_26`, `k4_all_crib_bounds`, `k4_self_encryption_S_at_32_0idx`, `k4_self_encryption_K_at_73_0idx`, `k4_self_encrypted_crib_positions_exact`, `k4_no_fixed_point_free_cipher` |
| **2** | Exact $\mathbb{Z}_{26}$ key-recovery inversion lemmas | `3` | `vigenere_key_recovery`, `beaufort_key_recovery`, `varBeaufort_key_recovery` |
| **3** | $O(1)$-checkable conflict witness certificate soundness | `3` | `validAdditiveWitness_sound`, `certifiedAdditiveRefutation_sound`, `certifiedPeriodList_sound` |
| **4** | Single-layer periodic Vigenère, Beaufort & Variant-Beaufort impossibility (`periods 1..97`) | `8` | `k4_refuted_1_to_49_count` (`46`), `k4_refuted_1_to_97_count` (`49`), `k4_no_periodic_vigenere_46_of_49`, `k4_no_periodic_vigenere_49_of_97`, `k4_no_periodic_beaufort_46_of_49`, `k4_no_periodic_beaufort_49_of_97`, `k4_no_periodic_varBeaufort_49_of_97`, `k4_zero_collision_periods_have_24_distinct_residues` |
| **5** | General injective periodic polyalphabetic / Quagmire I–IV impossibility | `3` | `certifiedPolyRefutation_sound`, `k4_refuted_poly_periods_count` (`18`), `k4_no_periodic_polyalphabetic_18_periods` |
| **6** | Two-layer `Columnar Transposition × Periodic Cipher` reductions & pure-kernel (`decide`) UNSAT | `7` | `sub_then_trans_reduction`, `trans_then_sub_reduction`, `allColumnarWidthRefuted_sound`, `columnar_perms_w2_to_w4_counts`, `k4_no_2layer_columnar_vigenere_w2_to_w4`, `k4_no_2layer_columnar_beaufort_w2_to_w4`, `k4_no_2layer_columnar_varBeaufort_w2_to_w4` |
| **Total** | **Pure-`Init` Lean `v4.36.0` Certified Theorems** | **`32`** | **`0` `sorry` · `0` `native_decide` · `0` custom axioms · `leanchecker --fresh` `EXIT 0`** |

### Mathematical Highlights

1. **Universal Key Quantification (No Key Enumeration):** Every periodic impossibility theorem quantifies universally over *all* key functions `K : Nat → Nat` satisfying `∀ r, K r < 26` (or all residue-indexed alphabet injections `sigma : Nat → Nat → Nat` satisfying `∀ r, InjectiveOn26 (sigma r)`), using $O(1)$ crib-pair residue-collision certificates verified inside the Lean kernel via `decide`.
2. **Exact Single-Layer Algebraic Boundary (`49 / 97` Colliding Periods Refuted, `48 / 97` Zero-Collision):** For Periodic Vigenère, Beaufort, and Variant Beaufort, every period in `[1..26] ∪ [30..52]` (`46 / 49` in `1..49`; `49 / 97` overall) has `0` consistent keys, while `k4_zero_collision_periods_have_24_distinct_residues` proves that every remaining period in `{27, 28, 29} ∪ [53..97]` maps all `24` cribs to `24` pairwise-distinct residues modulo `p`.
3. **Two-Layer Composition Reductions:** `sub_then_trans_reduction` (`C[π(i)] = Enc(P[i], K[i mod p])`) and `trans_then_sub_reduction` (`C[π(i)] = Enc(P[i], K[π(i) mod p])`) reduce arbitrary 2-layer transposition-plus-periodic-substitution key existence to single-layer certified witness refutation, enabling pure-kernel `decide` (`0` `native_decide`) proofs over all `32` columnar permutations of widths `w ∈ {2, 3, 4}` × periods `1..20` × `{Vigenère, Beaufort, Variant Beaufort}` × `{Sub->Trans, Trans->Sub}` (`3,840` universally key-quantified 2-layer families).

---

## 3. 18-Core Apple M5 Max `484,549,440`-Configuration Exhaustive 2-Layer Sweep

To complement the pure-kernel Lean theorems across widths `2..10`, [`sweep_k4_m5.py`](./sweep_k4_m5.py) executes an exhaustive vectorized NumPy + `ProcessPoolExecutor` sweep across every incomplete-grid columnar transposition permutation of width $w \in \{2, \dots, 10\}$, every period $p \in \{1, \dots, 20\}$, all three additive periodic families (`Vigenère`, `Beaufort`, `Variant Beaufort`), and both composition orders (`Sub -> Trans` and `Trans -> Sub`):

| Columnar Width $w$ | Permutations ($w!$) | Periods $\times$ Families | Configs (`Sub -> Trans`) | Configs (`Trans -> Sub`) | Total 2-Layer Configs | Surviving Keys |
| ---: | ---: | :---: | ---: | ---: | ---: | ---: |
| `2..8` | `46,232` | `20 × 3` | `2,773,920` | `2,773,920` | `5,547,840` | **`0` (`100%` UNSAT)** |
| `9` | `362,880` | `20 × 3` | `21,772,800` | `21,772,800` | `43,545,600` | **`0` (`100%` UNSAT)** |
| *Subtotal `2..9`* | *`409,112`* | *`20 × 3`* | *`24,546,720`* | *`24,546,720`* | *`49,093,440`* | ***`0` (`100%` UNSAT)*** |
| `10` | `3,628,800` | `20 × 3` | `217,728,000` | `217,728,000` | `435,456,000` | **`0` (`100%` UNSAT)** |
| **Total `2..10`** | **`4,037,912`** | **`20 × 3`** | **`242,274,720`** | **`242,274,720`** | **`484,549,440`** | **`0` (`100.000000%` UNSAT)** |

- **Benchmark Throughput (18-Core Apple M5 Max, 64 GiB RAM):** **`3.891 s` wall-clock (`124.54M` configurations/s)**, `0` swapouts, `$0.00` external Paradigm KMS oracle spend.

---

## 4. Reproducible Verification

### 4.1 Machine-Check the Lean `v4.36.0` Proofs & Fresh Kernel Replay

Requires [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` from [`lean-toolchain`](./lean-toolchain) with zero network downloads once `v4.36.0` is installed):

```bash
lake build
lake env leanchecker --fresh KryptosFiniteImpossibility
```

Both commands exit with status `0` and print only the standard foundation axioms `[propext, Classical.choice, Quot.sound]` for the `#print axioms` audit lines at the bottom of [`KryptosFiniteImpossibility.lean`](./KryptosFiniteImpossibility.lean).

### 4.2 Run the Exhaustive Multi-Core `484,549,440`-Configuration Python Sweep

Requires Python 3.10+ and `numpy`:

```bash
python3 sweep_k4_m5.py
```

---

## 5. License & Citation

Dual-licensed under **`Apache-2.0 OR MIT`**, at your option (see [`LICENSE`](./LICENSE)). Citation metadata is provided in [`CITATION.cff`](./CITATION.cff).
