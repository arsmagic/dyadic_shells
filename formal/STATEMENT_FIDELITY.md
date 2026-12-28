# Statement fidelity: paper text ↔ Lean statement

**State 4, commit `a8fc91a`, 28 December 2026.** Lean v4.33.1, Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`.

The axiom audit certifies that each listed declaration depends only on `propext`,
`Classical.choice` and `Quot.sound`, and the kernel build rejects `sorry`. **Neither certifies that a
Lean statement means what a statement in the paper means.** That correspondence is read off the two
texts by hand, and this file is that reading, made public because it is the only part of the
verification claim that no machine checks. It was previously an internal working note.

Assurance levels: **C** — second-kernel comparator (`lean4export` with `nanoda`, under `landrun`),
plus kernel build, plus axiom audit. **K** — kernel build plus axiom audit only.

Paper references are to *The Radical Deficit of Dyadic Shells* (v12.0.0), whose numbering supersedes
the earlier Target A working note; the registry rows (A.4 … A.8s) are the stable identifiers.

## The counting core

| Paper statement | Registry | Lean declaration | Level | Where the two texts differ |
|---|---|---|---|---|
| Thm 4.1(1), range | A.1–A.3 | `ShellRange` declarations | C | — |
| Thm 4.1(2), cut-off at `√(2H)` | A.3 | `shellCutoff` | C | Lean quantifies over integers `p ≥ 2`, the paper over the same; no primality is assumed on either side |
| Thm 4.1(3), exclusivity | A.4 | `shellExclusivity` | C | **Lean fixes `H = 2^k`.** The paper states the wider `p ∤ H`, proved in prose only. The still wider "every even `H`" is **false** (`H = 6`, `p = 3`, `u = 3`) |
| Thm 4.1(4), reflection | A.5 | `shellCountReflection` | C | Lean carries **no hypothesis on `M`**, not even oddness |
| Thm 4.1(5), split | A.6 | `shellCountSplit` | C | as above, no hypothesis on `M` |
| Thm 4.1(6), closed form | A.7 | `shellCountClosed`, `shellCountClosedRR`, `shellCountTotalClosed` | C | **natural-number division, not ceilings.** `CLL_closed` is level **K**, not C. The equivalence with the ceiling form is checked inside `sawtooth_eq_deficit`, not stated separately |
| Thm 4.1(7), window | A.8w | `shellWindow` | C | the dyadic specialisations `Cuu_*_pow` require `1 ≤ k` and read `Cuu M (2*2^k)`, not `2^(k+1)` |
| Thm 4.1(8) over `ℕ` | A.8r | `shellSawtooth` | C | the residue form. That `r₁`, `r₂` are the ceiling defects scaled by `2M` is A.8d's content, not this row's |
| Thm 4.1(8) over `ℝ` | A.8d | `shellSawtoothReal` | C | hypotheses `Even H`, `Odd M` only — **no bound `M ≤ H`**, so `A < 1` is covered, which §9 of the paper needs |

## The sawtooth

| Paper statement | Registry | Lean declaration | Level | Where the two texts differ |
|---|---|---|---|---|
| Prop. 3.1, algebraic identity | A.8f | `sawtooth_eq_ceils` | C | the identity alone |
| Prop. 3.1, global properties | — | **none** | — | **Minimal period 2, the discontinuity set, the jump sign and the continuity at even integers are prose only.** The paper says so |
| Prop. 3.1, sharp bound | A.8s | `sawtoothAbsLe` | C | `\|f\| ≤ 3/4` with the witness `sawtooth (5/2) = 3/4`. Attainment **above** is formalised; non-attainment below is implicit in the case analysis and is not stated |
| the ceiling pinning | A.8g | `ceil_half_sub_one`, `ceil_sub_half` | C | stated on an abstract `c` with the window as a hypothesis, so they are independent of `C_uu` |
| Prop. 3.2, values below `A = 1` | A.8h | `sawtoothBelowOne` | C | both branches over `ℝ`, `A = 1/2` included |

## Not formalised

Theorems 6.1, 6.2, 8.1, 9.1 and 10.1 of the paper — the evaluation of `I₀`, `J₀` and `I₁`, the
first-moment bias, the same-form second-moment deficit and the higher-power constant — together with
Lemmas 5.1 and 5.2 and everything derived from them. **None of these is open; all are proved by hand.**
The pinned Mathlib has no `ζ` on `Re s ≤ 1` in a usable form — no integral representation of
`riemannZeta`, no Dirichlet eta, and series representations that all require `1 < Re s` — and no
development of fractional-part integrals in analytic number theory. Supplying the Euler–Maclaurin
continuation in general is a library-scale contribution; particular real integral lemmas could be
formalised without it, so the obstruction is scale rather than principle.

## Definitional caveats that travel with every row

- `defect p m = padicValNat p m - 1` is **truncated** natural subtraction, i.e. `max (v_p - 1) 0`.
- `offsets H` filters `Odd` over `range H`, i.e. `0 < u < H`.
- `psi` is the paper's `δ`; the paper renamed it to free `ψ` for Chebyshev's function.
- `Psi` and `Sawtooth` in `MainResults.lean` are Mathlib-only copies of `psi` and `sawtooth`,
  definitionally equal to them; the comparator sees only the copies.
- `PaperIndex.lean` is an alias map for v11.0.3 and Target 4, **not** an index of this note.

## What no machine checks

That this file is accurate. It is a hand reading of two texts, and the one error it has already
caught was introduced in the paper rather than in Lean: a draft generalised the dyadic exclusivity of
A.4 to every even `H`, which is false. An independent human review of the source-to-text fidelity
remains the open item.
