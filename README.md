# Floquet's theorem

A fundamental matrix of a linear system x′ = A(t)x with T-periodic A factors as P(t)e^{tB} with P T-periodic.

**Source:** Wikipedia, "Floquet theory".
**Status:** verified, Tier 3.

## What is checked

`Theorems/FloquetTheorem/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

Mathlib has no matrix logarithm. Real log of M^2 (M real invertible) is obtained as follows: take a complex log L of M that lies in the double centralizer Z of M (exp is onto the unit group of the commutative Banach algebra Z: exp(Z) is clopen along the path z -> (1-z)I + zM through units, ℂ minus finitely many points being connected). Then L and its conjugate commute, so exp(L + conj L) = M * M, and L + conj L = 2 Re L is real. Invertibility of phi(t) via ODE uniqueness (A periodic and continuous hence bounded); phi(t+T) = phi(t) * monodromy because shifted columns lie in the span of the columns.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
