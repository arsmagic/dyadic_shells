# Which claims of the abc preprint v1.3.1 are covered by Lean, and which are not

Audit date: 26 December 2026. Repository `arsmagic/dyadic_shells`, `origin/main` at
`589db28`. Preprint: *Dyadic shells and the abc conjecture*, v1.3.1
(`Khachatryan_A_A_0009-0006-7629-3833_Dyadic_shells_abc_v1.3.1.pdf`).

Method: the preprint's numbered statements were listed from its own text and its
summary table; the Lean side was listed from the declaration headers of every
module on `main`. **No Lean build was run for this audit** and no CI run was
inspected; the Lean column records what the sources state, not what a kernel
accepted today. Each mapping below is my reading of the two statements, not a
machine-checked correspondence — that is the statement-fidelity gap, and it is
exactly what an audit like this cannot close.

## 1. Headline result

Of **32 numbered statements** (excluding remarks), **none is fully formalised**
and **one is partially covered**. Of the eleven results the preprint's own
summary table labels `PO` — the potentially original ones — **zero** are
formalised in any part.

This is a stronger statement than "work remains on the global limit results". The
abc line of the programme is, as of today, **unformalised**, and the five Lean
modules added since the verified commit belong to three different things, only one
of which is the abc preprint.

## 2. What the new modules actually cover

| Lean module | Belongs to | Covers in abc v1.3.1 |
|---|---|---|
| `AxiomAuditExtra.lean` | assurance infrastructure | nothing (audit tooling) |
| `FidelityGaps.lean` | factorisation paper, corrigendum 11.11.05 | nothing |
| `TwoAdicCoordinate.lean` | Research Response IV-B, Props 2–3 | nothing |
| `ShellRange.lean` | abc / Target A | Prop. 1.1 (coprimality clause); Remark 1.1 (the inequalities) |
| `ShellCounts.lean` | Target A working note — **no manuscript** | nothing |

Precisely what `ShellRange.lean` gives against the preprint:

- `at_most_one_form_dvd` with `not_dvd_two_pow_of_odd` ⇒ `u, L, R` pairwise coprime.
  This is the **first clause of Proposition 1.1**. The second clause (the `rad(abc)`
  identity, `Q = (3/2)/(1 − t)`, and `Q > 3/2` always) is **not** formalised.
- `forms_pos`, `forms_lt_two_mul` ⇒ `0 < u < H`, `L < H`, `R < 2H`. These are the
  inequalities of **Remark 1.1**; the consequence `D ≤ uLR < 2H³` is not stated.
- `Z_eq_zero_of_two_mul_le_sq` (the cut-off: `Z_p ≡ 0` for `p² ≥ 2H`) is an
  **ingredient** of the sieve truncation used in Lemma 3.1 and Theorem 2.5. It
  corresponds to no numbered statement, so it cannot be entered as coverage of one.

`ShellCounts.lean` proves the counting identities `C_uu = C_LL` and
`C_uu + C_RR = C_uu(2H)`. These appear in **no preprint at all** — they are §4e/§4f
of the unpublished Target A note. That is a gap in the other direction: formal
results with no manuscript home, which the registry cannot map.

## 3. Coverage table

Status labels are the preprint's own (`E`, `EL`, `PO`, `C`, `N`).

| Statement | Label | Lean | Note |
|---|---|---|---|
| Prop. 1.1 (exact formula, coprimality) | EL | **partial** | coprimality done; `rad(abc)`, `Q = (3/2)/(1−t)`, `Q > 3/2` open |
| Remark 1.1 (`D ≤ uLR < 2H³`) | — | **partial** | inequalities done; the product bound not stated |
| Lemma 2.1 (fibres of `D`) | EL | no | |
| Lemma 2.2 (Rankin tail) | EL | no | |
| Lemma 2.3 (`n ↦ n·rad n` onto powerful numbers) | EL | no | |
| Lemma 2.4 (short intervals) | EL | no | |
| **Thm 2.5** (`N_{Q>1}(H) = O_ε(H^{2/3+ε})`) | PO | no | the paper's main unconditional bound |
| Prop. 2.6 (localisation off the balanced corner) | PO | no | |
| Cor. 2.7 (balanced window) | — | no | |
| Lemma 3.1 (three-form sieve) | EL | no | corrected in v1.3.1 (`ln²(2T)`, `ℓ ≤ H`) |
| **Thm 3.2** (joint law, rate `H^{−1/8+ε}`) | PO | no | |
| **Thm 3.3** (moment convergence rate) | PO | no | |
| Thm 3.4 (fluctuations) | PO | no | |
| **Thm 4.1** (all-orders expansion) | PO | no | uses the v1.3 rate |
| Prop. 4.2 (divergent series, `EV^j ≥ j!/2`) | PO | no | |
| Prop. 5.1 (exact cumulants, `Γ`) | EL | no | |
| Prop. 6.1 / Thm 6.2 (`sup_Y Y·P = ∞`) | EL/PO | no | |
| Thm 6.3 / Cor. 6.4 (Mellin asymptotics, Chernoff) | PO | no | |
| Thm 6.5 / 6.6 (second-order term; genuine limits) | PO | no | |
| Transport Lemma / Thm 6.7 (pointwise tail) | PO | no | |
| Prop. 6.8 (joint Mellin transform) | EL | no | |
| Thm 6.9 (negative association) | PO | no | finite-coordinate; heavy but not analytic |
| Lemma 6.10 (reserved-prime transport) | EL | no | |
| Prop. 6.11 / Thm 6.12 (ray asymptotics, joint tail) | PO | no | local factor corrected in v1.3 |
| Thm 6.13 / Cor. 6.14 (all-orders Lambert, Gevrey-1) | PO | no | |
| Fact 2 (kernel moments in closed form) | EL | no | |
| Prop. 6.15 / Cor. 6.16 (log asymptotic independence) | PO | no | |
| Prop. 7.1 (pole of the naive adjusted model) | EL | no | |
| §7 exhaustive data `k ≤ 28`, CDF brackets | N | n/a | numerical, not a formalisation target |

## 4. Roadmap, by what the statement actually needs

**Tier 1 — finite and algebraic; within what the existing modules already
demonstrate.** Prop. 1.1's remaining clause; Remark 1.1's product bound;
Lemma 2.1; Lemma 2.3; Prop. 7.1. Five statements, no analysis, no new Mathlib
dependency beyond `Nat.factorization`-level API. Completing these takes abc
coverage from one partial statement to six, and — this is the point — they are
the elementary statements that §§3–6 rest on.

**Tier 2 — needs analytic infrastructure.** Lemmas 2.2 and 2.4, Thm 2.5,
Prop. 2.6, Cor. 2.7, Prop. 4.2, Prop. 5.1, Prop. 6.8, Thm 6.9. Thm 2.5 is the
paper's headline and is the only Tier-2 item worth attempting on its own terms,
because it is what a referee will ask about.

**Tier 3 — Mellin asymptotics, saddle point, Gevrey bounds, Lambert variable.**
Thms 3.2–3.4, 6.2, 6.3, 6.5–6.7, 6.12, 6.13; Cors 6.4, 6.14, 6.16; Props 6.1,
6.11, 6.15; the Transport Lemma. **Not a realistic target before the review**, and
it would be a mistake to let a plan imply otherwise.

**Unverified, needs checking in a full Mathlib build:** whether Mathlib currently
has powerful numbers, a Rankin-type tail, squarefree counting, portmanteau/weak
convergence, cumulants, negative association, or Lambert `W`. The Mathlib copy
available to me here is a 157-file sparse subset, so I have no evidence either
way and have asserted nothing. One pass of `grep` over
`~/dyadic_shells/.lake/packages/mathlib/Mathlib` settles the whole Tier-2/Tier-3
estimate, and should be done before any schedule is attached to it.

## 5. What this audit does not establish

It does not verify that any Lean statement means what the manuscript statement
means — the mappings in §2 and §3 are read off the two texts by hand. It does not
rebuild Lean, does not inspect CI, and does not confirm the axiom-audit or
comparator numbers at `589db28`. Every "no" is a claim that I found no covering
declaration, which is weaker than a claim that none exists.
