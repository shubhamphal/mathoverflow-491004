# Noncongruence Cube Roots of Modular Functions on X_0(3p)

This repository contains a complete, self-contained Lean 4 (`v4.35.0-rc2` /
Mathlib) negative resolution of MathOverflow Question 491004 (*"The cubic root
of modular functions"*, posed by `yhb` on April 14, 2025), together with a
companion 21-page AMS LaTeX paper (`paper/mathoverflow_491004.tex` and
`paper/mathoverflow_491004.pdf`).

## Main Results

Let $p \ne 3$ be a prime and let $f$ be a meromorphic modular function on
$\Gamma_0(3p)$ having finite nonzero limits at all cusps and triple degree-zero
divisor $\mathrm{div}(f) = 3 D$ on $X_0(3p)$. MathOverflow Question 491004 asks
whether a cube root $f^{1/3}$ is necessarily a modular function for some
congruence subgroup of $\mathrm{SL}_2(\mathbb{Z})$, such as $\Gamma_0(9p)$. We
disprove this claim via an explicit Dedekind eta-quotient counterexample on the
genus-one curve $X_0(21)$ ($p = 7$) and establish the complete structural and
enumerative theory across all primes $p \ne 3$:

1. **Explicit counterexample on $X_0(21)$ and negative resolution**
   (`weierstrass_equation_21` at `#L5581`, `torsion21_properties` at `#L5858`,
   `counterexample21_disproof` at `#L7976`, and
   `not_forall_cubeRoot_congruence` at `#L8006`): from the degree-two Dedekind
   eta-quotients $B(z) = \eta(z)\eta(3z)/(\eta(7z)\eta(21z))$ and
   $C(z) = (\eta(3z)\eta(7z)/(\eta(z)\eta(21z)))^2$, the coordinates
   $X = BC - 2$ and $Y = (BC - 1)B + BC + 1$ satisfy
   $E_{21} : Y^2 + XY = X^3 - 4X - 1$. At the unique real $3$-torsion inflection
   point $P_0 = (r_0, y_0)$ with $r_0 \in (299/100, 3)$ (root of
   $\psi_3(x) = 3x^4 + x^3 - 24x^2 - 12x - 17$) and tangent line $L_0 = 0$, the
   modular function $g_{21} = (X - r_0)^3 / L_0^2$ is finite and nonzero at all
   four cusps of $X_0(21)$, has divisor $3([-P_0] - [P_0])$ on
   $\Gamma_0(21) \backslash \mathcal{H}$, and admits a cusp-nonvanishing
   meromorphic cube root modular for an unramified noncongruence normal
   index-$3$ subgroup of $\Gamma_0(21)$, yet admits no meromorphic cube root
   modular for any congruence subgroup of $\mathrm{SL}_2(\mathbb{Z})$.
2. **Unramified normal cube-root monodromy**
   (`exists_meromorphic_cubeRoot` at `#L1020` and
   `exists_unramified_normal_cubeRoot_subgroup` at `#L1200`): for any subgroup
   $\Gamma \le \mathrm{SL}_2(\mathbb{Z})$ containing $-I_2$ with no trace-$0$
   elements, every cusp-nonvanishing meromorphic modular function $f$ on
   $\Gamma$ with triple degree-zero divisor admits a cusp-nonvanishing
   meromorphic cube root modular for a unique maximal unramified normal subgroup
   $H \trianglelefteq \Gamma$ with $H = \Gamma$ or $[\Gamma : H] = 3$.
3. **Congruence trichotomy, Shimura cubic subgroup, and $\Gamma_0(9p)$ descent**
   (`parabolic_whitehead_generation` at `#L1713`,
   `shimuraCubicSubgroup_properties` at `#L1836`,
   `isUnramified_shimuraCubicSubgroup_iff` at `#L1895`,
   `congruence_unramified_classification` at `#L1961`,
   `cubeRoot_congruence_trichotomy` at `#L2054`, and
   `cubeRoot_gamma0_9p_iff_gamma0_3p` at `#L2093`): an unramified normal
   index-$3$ subgroup $H \trianglelefteq \Gamma_0(3p)$ is congruence if and only
   if $p \equiv 1 \pmod 9$ and $H$ equals the Shimura cubic subgroup
   $\Delta_3(3p)$ of level $3p$. Hence an admissible $f$ on $\Gamma_0(3p)$ has a
   congruence modular cube root if and only if it has a cusp-nonvanishing cube
   root on $\Delta_3(3p)$ (when $p \equiv 1 \pmod 9$) or on $\Gamma_0(3p)$
   (otherwise); in particular, passing to $\Gamma_0(9p)$ never produces new cube
   roots.
4. **Exact cardinalities of normal index-$3$ subgroup families**
   (`card_congruence_normal_index3` at `#L2663`,
   `card_congruence_unramified_normal_index3` at `#L2824`,
   `gamma0_9p_normal_index3` at `#L2845`, `card_normal_index3` at `#L3856`,
   `card_noncongruence_normal_index3` at `#L3905`,
   `exists_noncongruence_normal_index3` at `#L3921`,
   `card_unramified_normal_index3` at `#L4255`,
   `card_noncongruence_unramified_normal_index3` at `#L4403`,
   `four_le_card_noncongruence_unramified_normal_index3` at `#L4443`, and
   `not_forall_index3_congruence` at `#L4466`): for every prime $p \ne 3$ with
   genus $g = \lfloor (p - 2)/3 \rfloor$, $\Gamma_0(3p)$ has
   $(3^{(2p+5)/3} - 1)/2$ (for $p \equiv 2 \pmod 3$) or $(3^{(2p+7)/3} - 1)/2$
   (for $p \equiv 1 \pmod 3$) normal index-$3$ subgroups, of which exactly $4$
   or $13$ are congruence, $(3^{2g} - 1)/2$ are unramified, and
   $(3^{2g} - 1)/2 - \mathbf{1}_{p \equiv 1 \pmod 9}$ are unramified
   noncongruence (at least $4$ for every prime $p \ge 5$).
5. **Sharp genus-zero dichotomy on $X_0(6)$**
   (`modularGenus3p_eq_zero_iff` at `#L4476`, `cubeRoot_modular_on_X0_6` at
   `#L6704`, and `exists_cuspUnit6_noncongruence_cubeRoot` at `#L6730`): for
   $p = 2$ (the unique genus-zero case), every cusp-nonvanishing $f$ on
   $\Gamma_0(6)$ with triple degree-zero divisor already has a cusp-nonvanishing
   modular cube root on $\Gamma_0(6)$, whereas the cusp-supported eta-quotient
   modular unit $u_6(z) = \eta(z)^4 \eta(6z)^8 / (\eta(2z)^8 \eta(3z)^4)$ has a
   cube root modular for a noncongruence normal index-$3$ subgroup of
   $\Gamma_0(6)$ and admits no congruence modular cube root.

## Repository Layout

- `Mathoverflow491004.lean` -- complete Lean 4 proof (8,021 lines, 1 public
  Mathlib import `Mathlib.NumberTheory.ModularForms.Discriminant`, 26 public
  definitions, 25 exported theorems, and 316 private helper declarations; zero
  `sorry`, zero `decide` or `native_decide`, zero heartbeat overrides, standard
  axioms `propext`, `Classical.choice`, and `Quot.sound` only).
- `Challenge.lean` and `Solution.lean` -- comparator challenge (verbatim public
  definitions and 25 theorem statements) and solution entry point, configured in
  `comparator.json`.
- `paper/mathoverflow_491004.tex` and `paper/mathoverflow_491004.pdf` --
  21-page AMS LaTeX exposition with declaration-to-line index.
- `formalization.yaml` -- project metadata and 25-theorem alignment manifest
  (`v0.4` schema).
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, and `docbuild/` --
  Lake package and documentation build configuration (`leanprover/lean4:v4.35.0-rc2`).
- `scripts/`, `test/`, and `.github/workflows/` -- source, metadata, and
  comparator verification tooling.

## Building and Verification

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py Mathoverflow491004.lean Solution.lean
ruby scripts/validate-formalization.rb formalization.yaml
ruby test/validate_formalization_test.rb
```

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under
the Apache License 2.0 (see `LICENSE`).
