# OEIS A362732 Supercongruence — Lean 4 Formalization

Formal machine-checked proof in **Lean 4** (`leanprover/lean4:v4.37.0-rc1` with Mathlib4 `v4.37.0-rc1`) of **Peter Bala's 2023 supercongruence conjecture for [OEIS A362732](https://oeis.org/A362732)**.

## Main Results

Let $c_k = \frac{(3k)!}{(k!)^3}$ be the de Bruijn numbers ([OEIS A006480](https://oeis.org/A006480)), and define the formal power series

$$L(x) = \sum_{k=1}^{\infty} c_k \frac{x^k}{k}, \qquad E(x) = \exp(L(x)) \in \mathbb{Q}[[x]], \qquad a(n) = [x^n]\,E(x)^n.$$

This repository formally proves both of the following theorems with **zero `sorry`**, **zero `admit`**, and **no custom axioms**:

1. **Integrality (`coeff_E_int`, `aInt`, `aInt_spec` in `A362732Lean/Dwork.lean`)**:
   $E(x) \in \mathbb{Z}[[x]]$, and hence $a(n) \in \mathbb{Z}$ for all $n \ge 0$.
2. **OEIS A362732 Supercongruence (`A362732.oeis_a362732` in `A362732Lean/MainTheorem.lean`)**:
   For every prime $p \ge 3$, every integer $n \ge 0$, and every integer $r \ge 1$,

   $$a(np^r) \equiv a(np^{r-1}) \pmod{p^{3r}}.$$

```lean
theorem oeis_a362732 {p n r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hr : 1 ≤ r) :
    (p : ℤ) ^ (3 * r) ∣ aInt (n * p ^ r) - aInt (n * p ^ (r - 1))
```

*(Note: $p \ge 3$ is sharp; for $p = 2$, $a(2) - a(1) = 162 - 6 = 156 = 2^2 \cdot 39 \not\equiv 0 \pmod{2^3}$.)*

## Proof Architecture (Four Mechanisms)

1. **Dwork Integrality (`Dwork.lean`)**: Defines the Dwork series $B_p(x)$ satisfying $E(x)^p = \exp(p B_p(x)) E(x^p)$, proves $B_p(x) \in \mathbb{Z}_{(p)}[[x]]$ for all primes $p$ (including $p = 2$), and deduces $E(x) \in \mathbb{Z}[[x]]$.
2. **Exact $p$-adic Ratio Estimate (`Lemma1Ratio.lean`)**: Proves $v_p(c_{pm}/c_m - 1) \ge 3v_p(m) + 3$ for $p \ge 5$ and $\ge 3v_3(m) + 2$ for $p = 3$ via block decomposition, pairing $j \leftrightarrow p^{a+1} - j$, and the unit bijection $j \mapsto 2j \pmod{p^{a+1}}$ yielding $3T \equiv 0 \pmod{p^{a+1}}$.
3. **Kummer Carry Theory & $p=3$ Miracles (`Carries.lean`)**: Expresses $v_p(c_u)$ via triple-sum carries $\mathrm{carry}_3(p, u, t)$, proving $\mathrm{carry}_3(3, u, t) = \mathrm{dig}_3(u, t)$ (whence $v_3(c_u) \ge 1$ for $u \ge 1$) and a two-term Kummer carry lemma whose lower bound doubles from $t_1 - t_0$ to $2(t_1 - t_0) + 1$ when $p = 3$ and $t_0 < t_1$.
4. **Frobenius Telescoping & Case Analysis (`MainTheorem.lean`)**: Iterates the Frobenius identity $r$ times and proves the valuation bound $3r$ uniformly across all four exhaustive monomial cases.

## Repository Structure

| File | Lines | Role | Key Declarations |
| :--- | :---: | :--- | :--- |
| `A362732Lean/Defs.lean` | 78 | Definitions of $c_k, L(x), E(x), a(n)$ | `c`, `factorial_cube_dvd`, `L`, `E`, `aSeq` |
| `A362732Lean/PadicGe.lean` | 164 | Witness-based rational $p$-adic predicate | `PadicGe`, `padicGe_add`/`mul`/`pow`/`sum`/`prod`, `int_dvd_of_padicGe` |
| `A362732Lean/Lemma1Ratio.lean` | 852 | Ratio bound $v_p(c_{pm}/c_m - 1)$ | `c_ratio_eq_prod_Pblock`, `sum_inv_sq_zmod_zero_or_three`, `padicGe_c_ratio_sub_one` |
| `A362732Lean/Dwork.lean` | 842 | Dwork criterion & $E(x) \in \mathbb{Z}[[x]]$ | `two_dvd_c`, `b`, `B`, `E_pow_p_eq`, `coeff_E_int`, `aInt`, `aInt_spec` |
| `A362732Lean/Carries.lean` | 532 | Base-$p$ carries & two-term carry extraction | `dig`, `carry3`, `multiplicity_three_c_pos`, `two_term_carries_extract` |
| `A362732Lean/MainTheorem.lean` | 1,323 | $r$-step telescoping & main supercongruence | `padicGe_b_div`, `tuple_val_ge_3r`, `E_pow_diff_eq`, `oeis_a362732` |
| `A362732Lean/Basic.lean` | 1 | Template stub | — |
| `A362732Lean.lean` | 6 | Root module imports | Imports all modules above |

Total: **3,791 lines** of verified Lean 4 code (excluding the 1-line stub `Basic.lean`).

## Building & Verifying Locally

Ensure [elan / Lean 4](https://lean-lang.org/install/) is installed, then clone and build:

```bash
git clone https://github.com/seiei16/a362732-lean.git
cd a362732-lean
lake exe cache get   # optional: fetch prebuilt Mathlib4 oleans
lake build
```

To verify that no `sorry`, `admit`, or custom axioms are used:

```bash
rg "sorry|admit|axiom" A362732Lean/
lake env lean --stdin <<'EOF'
import A362732Lean
#print axioms A362732.oeis_a362732
#print axioms A362732.aInt_spec
EOF
```

Expected output:

```text
'A362732.oeis_a362732' depends on axioms: [propext, Classical.choice, Quot.sound]
'A362732.aInt_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Author & Acknowledgments

- **Author**: Ou Seiei (Independent Researcher, Nagoya, Japan — `wangcr2013@icloud.com`)
- **AI Assistance Disclosure**: AI tools were used as assistance in proof exploration, manuscript drafting, and Lean 4 formalization. The author independently verified all mathematical content and machine-checked verification results, and bears full responsibility for this work.

## Citation

If you reference this formalization or the accompanying paper, please cite:

```bibtex
@misc{ou2026a362732,
  author       = {Ou, Seiei},
  title        = {A Complete Proof and Formal Verification of the {OEIS A362732} Supercongruence Conjecture},
  year         = {2026},
  howpublished = {Lean 4 formalization},
  url          = {https://github.com/seiei16/a362732-lean}
}
```

## License

Licensed under the [Apache License, Version 2.0](LICENSE) (`Copyright 2026 Ou Seiei`).
