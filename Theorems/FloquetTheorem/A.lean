import Mathlib

/-!
# Floquet's theorem: statement A (Noether)

Source: Wikipedia, "Floquet theory", introduction and section "Floquet's theorem" (quoted in
TuriMath/floquet-theorem#1). Chicone, *Ordinary Differential Equations with Applications* (1999), §2.4;
Floquet (1883).
-/

open scoped Matrix

namespace TuriMath.FloquetTheorem.A

variable {n : ℕ}

/-- The solution set of `ẋ = A(t) x`: all differentiable `x : ℝ → ℝⁿ` with `x'(t) = A(t) x(t)` for every
real `t`. "The solutions of the linear differential equation form a vector space": it is a real subspace of
`ℝ → ℝⁿ`. -/
def solutionSpace (A : ℝ → Matrix (Fin n) (Fin n) ℝ) : Submodule ℝ (ℝ → Fin n → ℝ) where
  carrier := {x | ∀ t, HasDerivAt x (A t *ᵥ x t) t}
  zero_mem' := by
    intro t
    simp
  add_mem' := by
    intro x y hx hy t
    simpa [Matrix.mulVec_add] using (hx t).add (hy t)
  smul_mem' := by
    intro c x hx t
    simpa [Matrix.mulVec_smul] using (hx t).const_smul c

/-- The columns of a matrix function `φ`, each a function `ℝ → ℝⁿ`: column `j` is `t ↦ (φ t)_{· j}`. -/
def columns (φ : ℝ → Matrix (Fin n) (Fin n) ℝ) : Fin n → (ℝ → Fin n → ℝ) :=
  fun j t i => φ t i j

/-- "A matrix φ(t) is called a fundamental matrix solution if the columns form a basis of the solution set":
the columns are linearly independent and span exactly the solution space. (Spanning it puts every column in
it, so `φ' = A φ`.) -/
def IsFundamental (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (φ : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  LinearIndependent ℝ (columns φ) ∧ Submodule.span ℝ (Set.range (columns φ)) = solutionSpace A

/-- A real matrix seen as a complex matrix. -/
def toC (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  M.map Complex.ofReal

/-- **Floquet's theorem.** Line by line against the source quote:

* "x(t) is a column vector of length n": `x : ℝ → Fin n → ℝ`, for every `n : ℕ`. Real, per the issue
  ("x ∈ ℝⁿ and A(t) ∈ ℝ^{n×n}").
* "A(t) an n × n periodic matrix with period T (A(t + T) = A(t) for all real t)":
  `A : ℝ → Matrix (Fin n) (Fin n) ℝ`, `Function.Periodic A T`, with `0 < T` (a period is positive) and
  `Continuous A` (the source's standing assumption, per the issue).
* "ẋ = A(t)x", "solutions … form a vector space": `solutionSpace A`.
* "φ(t) be a fundamental matrix solution … the columns form a basis of the solution set": `IsFundamental A φ`.
* "φ(t + T) = φ(t) φ⁻¹(0) φ(T) for all t ∈ ℝ": first conjunct; `⁻¹` is Mathlib's matrix inverse.
* "monodromy matrix φ⁻¹(0) φ(T)": written out as `(φ 0)⁻¹ * φ T`.
* "for each choice of matrix B (possibly complex) such that e^{TB} = φ⁻¹(0) φ(T), there is a periodic (period T)
  matrix function P with φ(t) = P(t) e^{tB} for all t ∈ ℝ": second conjunct. `B`, `P` complex n × n;
  `φ` and the monodromy matrix are cast to ℂ entrywise (`toC`); `e^{·}` is `NormedSpace.exp`, the matrix
  exponential; periodicity is `Function.Periodic P T`. No regularity on `P` is demanded (the source names none).
* "if φ(t) is a real matrix for every t": holds by construction here (`φ` is real-valued), so the clause is
  not a hypothesis.
* "φ⁻¹(0) φ(2T) = (φ⁻¹(0) φ(T))²": third conjunct, stated on its own.
* "there also exists at least one real matrix R which satisfies … = e^{2TR}": fourth conjunct, `R` real.
* "For any choice of such R, there is a real periodic (period 2T) matrix function Q with φ(t) = Q(t) e^{tR}
  for all t ∈ ℝ": fifth conjunct; "such R" means `(φ⁻¹(0) φ(T))² = e^{2TR}` (the other equality of the chain
  is the third conjunct). `Q` real n × n, `Function.Periodic Q (2 * T)`.
-/
def Statement : Prop :=
  ∀ (n : ℕ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (φ : ℝ → Matrix (Fin n) (Fin n) ℝ),
    0 < T →
    Continuous A →
    Function.Periodic A T →
    IsFundamental A φ →
    -- monodromy identity
    (∀ t : ℝ, φ (t + T) = φ t * (φ 0)⁻¹ * φ T) ∧
    -- complex Floquet normal form, for every complex logarithm `B`
    (∀ B : Matrix (Fin n) (Fin n) ℂ,
      NormedSpace.exp ((T : ℂ) • B) = toC ((φ 0)⁻¹ * φ T) →
      ∃ P : ℝ → Matrix (Fin n) (Fin n) ℂ,
        Function.Periodic P T ∧ ∀ t : ℝ, toC (φ t) = P t * NormedSpace.exp ((t : ℂ) • B)) ∧
    -- φ⁻¹(0) φ(2T) is the square of the monodromy matrix
    ((φ 0)⁻¹ * φ (2 * T) = ((φ 0)⁻¹ * φ T) ^ 2) ∧
    -- a real `R` with e^{2TR} equal to that square exists
    (∃ R : Matrix (Fin n) (Fin n) ℝ, ((φ 0)⁻¹ * φ T) ^ 2 = NormedSpace.exp ((2 * T) • R)) ∧
    -- real 2T-periodic normal form, for every such `R`
    (∀ R : Matrix (Fin n) (Fin n) ℝ,
      ((φ 0)⁻¹ * φ T) ^ 2 = NormedSpace.exp ((2 * T) • R) →
      ∃ Q : ℝ → Matrix (Fin n) (Fin n) ℝ,
        Function.Periodic Q (2 * T) ∧ ∀ t : ℝ, φ t = Q t * NormedSpace.exp (t • R))

/-! ## Sanity section

The hypotheses of `Statement` can all hold at once: `n = 1`, `A ≡ 0` (continuous, periodic with period
`T = 1 > 0`), and `φ ≡ 1`, whose single column is the constant function `1`; the solutions of `ẋ = 0` are
exactly the constants, so that column is a basis of the solution space. -/

example : (0 : ℝ) < 1 ∧ Continuous (fun _ : ℝ => (0 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
    Function.Periodic (fun _ : ℝ => (0 : Matrix (Fin 1) (Fin 1) ℝ)) 1 ∧
    IsFundamental (fun _ : ℝ => (0 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ => 1) := by
  refine ⟨one_pos, continuous_const, fun _ => rfl, ?_, ?_⟩
  · -- the single column is the nonzero constant function `1`
    rw [linearIndependent_unique_iff]
    intro h
    have := congrFun (congrFun h 0) 0
    simp [columns, Matrix.one_apply] at this
  · have hcol : columns (fun _ : ℝ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) = fun _ _ => 1 := by
      funext j t i
      simp [columns, Matrix.one_apply, Subsingleton.elim i j]
    rw [hcol, Set.range_const]
    ext x
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, rfl⟩ t
      convert hasDerivAt_const t (c • (1 : Fin 1 → ℝ)) using 1
      simp
    · intro hx
      have hx' : ∀ t, HasDerivAt x 0 t := fun t => by simpa using hx t
      refine ⟨x 0 0, ?_⟩
      funext t i
      have hc := is_const_of_deriv_eq_zero (fun s => (hx' s).differentiableAt)
        (fun s => (hx' s).deriv) t 0
      simp [hc, Subsingleton.elim i 0]

end TuriMath.FloquetTheorem.A
