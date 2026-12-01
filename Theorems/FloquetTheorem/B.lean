import Mathlib

/-!
# Floquet's theorem — statement B (Gauss, blind formalizer)

Source: Wikipedia, "Floquet theory" (intro definition paragraph and section "Floquet's theorem"),
after C. Chicone, *Ordinary Differential Equations with Applications*, §2.4; G. Floquet (1883).
Quoted on TuriMath/floquet-theorem#1.

Elementary phrasing: matrices are `Matrix (Fin n) (Fin n) ℝ`, derivatives and continuity are
taken **entry by entry**, and "fundamental matrix solution" is spelled out literally as
"the columns form a basis of the solution set" (each column solves the system, the columns are
linearly independent, and every solution is a combination of them).

## Line-by-line mapping (source → Lean)
* "solutions of the linear differential equation" → `IsSolution A x`: for every `i` and `t`,
  `xᵢ` has derivative `(A t *ᵥ x t) i` at `t` (componentwise `ẋ = A(t) x`).
* "x(t) a column vector of length n, A(t) an n × n … matrix" (real, per the source's setting)
  → `x : ℝ → Fin n → ℝ`, `A : ℝ → Matrix (Fin n) (Fin n) ℝ`.
* standing assumption: A continuous → `∀ i j, Continuous (fun t => A t i j)`.
* "periodic with period T (A(t + T) = A(t) for all real t)" → `0 < T` and `∀ t, A (t + T) = A t`.
* "φ(t) is a fundamental matrix solution … the columns form a basis of the solution set"
  → `IsFundamental A φ`:
  - each column solves: `∀ i j t, HasDerivAt (fun s => φ s i j) ((A t * φ t) i j) t`
    (i.e. φ′ = A φ, which says exactly that every column `t ↦ φ t *ᵥ Pi.single j 1` solves);
  - columns linearly independent: `∀ c, (∀ t, φ t *ᵥ c = 0) → c = 0`;
  - columns span the solutions: `∀ x, IsSolution A x → ∃ c, ∀ t, x t = φ t *ᵥ c`.
* "φ(t + T) = φ(t) φ⁻¹(0) φ(T) for all t ∈ ℝ" → `∀ t, φ (t + T) = φ t * (φ 0)⁻¹ * φ T`.
* "monodromy matrix φ⁻¹(0) φ(T)" → `M := (φ 0)⁻¹ * φ T`.
* "for each choice of matrix B (possibly complex) such that e^{TB} = φ⁻¹(0) φ(T)"
  → `∀ B : Matrix (Fin n) (Fin n) ℂ, exp ((T : ℂ) • B) = M.map (↑)`.
* "there is a periodic (period T) matrix function P with φ(t) = P(t) e^{tB} for all t"
  → `∃ P : ℝ → Matrix (Fin n) (Fin n) ℂ, (∀ t, P (t + T) = P t) ∧
     ∀ t, (φ t).map (↑) = P t * exp ((t : ℂ) • B)`.
* "if φ(t) is a real matrix for every t" → automatic: φ is real-valued here.
* "there also exists at least one real matrix R with φ⁻¹(0) φ(2T) = (φ⁻¹(0) φ(T))² = e^{2TR}"
  → `(φ 0)⁻¹ * φ (2 * T) = M ^ 2 ∧ ∃ R : Matrix (Fin n) (Fin n) ℝ, exp ((2 * T) • R) = M ^ 2`.
* "for any choice of such R, there is a real 2T-periodic Q with φ(t) = Q(t) e^{tR} for all t"
  → `∀ R, exp ((2 * T) • R) = M ^ 2 → ∃ Q : ℝ → Matrix (Fin n) (Fin n) ℝ,
     (∀ t, Q (t + 2 * T) = Q t) ∧ ∀ t, φ t = Q t * exp (t • R)`.
* "B, P, Q and R are n × n matrices" → all live in `Matrix (Fin n) (Fin n) _`.

`exp` is Mathlib's `NormedSpace.exp` (power series), the matrix exponential.
-/

open NormedSpace Matrix

namespace TuriMath.FloquetTheorem.B

/-- `x` solves `ẋ = A(t) x`, componentwise. -/
def IsSolution {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (x : ℝ → Fin n → ℝ) : Prop :=
  ∀ i t, HasDerivAt (fun s => x s i) ((A t *ᵥ x t) i) t

/-- `φ` is a fundamental matrix solution: its columns solve the system and form a basis of the
solution set (linearly independent as functions, and spanning every solution). -/
def IsFundamental {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (φ : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j t, HasDerivAt (fun s => φ s i j) ((A t * φ t) i j) t) ∧
  (∀ c : Fin n → ℝ, (∀ t, φ t *ᵥ c = 0) → c = 0) ∧
  (∀ x : ℝ → Fin n → ℝ, IsSolution A x → ∃ c : Fin n → ℝ, ∀ t, x t = φ t *ᵥ c)

/-- Floquet's theorem (all four claims of the source). -/
def Statement : Prop :=
  ∀ (n : ℕ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (φ : ℝ → Matrix (Fin n) (Fin n) ℝ),
    (∀ i j, Continuous fun t => A t i j) →
    0 < T →
    (∀ t, A (t + T) = A t) →
    IsFundamental A φ →
    -- (1) monodromy identity
    (∀ t, φ (t + T) = φ t * (φ 0)⁻¹ * φ T) ∧
    -- (2) complex Floquet normal form, for every complex logarithm B of the monodromy matrix
    (∀ B : Matrix (Fin n) (Fin n) ℂ,
      exp ((T : ℂ) • B) = ((φ 0)⁻¹ * φ T).map (fun r : ℝ => (r : ℂ)) →
      ∃ P : ℝ → Matrix (Fin n) (Fin n) ℂ,
        (∀ t, P (t + T) = P t) ∧
        ∀ t, (φ t).map (fun r : ℝ => (r : ℂ)) = P t * exp ((t : ℂ) • B)) ∧
    -- (3) existence of a real R with φ⁻¹(0) φ(2T) = M² = e^{2TR}
    ((φ 0)⁻¹ * φ (2 * T) = ((φ 0)⁻¹ * φ T) ^ 2 ∧
      ∃ R : Matrix (Fin n) (Fin n) ℝ, exp ((2 * T) • R) = ((φ 0)⁻¹ * φ T) ^ 2) ∧
    -- (4) real 2T-periodic normal form, for every such R
    (∀ R : Matrix (Fin n) (Fin n) ℝ,
      exp ((2 * T) • R) = ((φ 0)⁻¹ * φ T) ^ 2 →
      ∃ Q : ℝ → Matrix (Fin n) (Fin n) ℝ,
        (∀ t, Q (t + 2 * T) = Q t) ∧
        ∀ t, φ t = Q t * exp (t • R))

/-! ## Sanity section: the hypotheses can all hold at once -/

/-- Concrete case n = 1, A ≡ 0, T = 1, φ ≡ 1: every hypothesis holds together. -/
example :
    (∀ i j, Continuous fun _ : ℝ => (0 : Matrix (Fin 1) (Fin 1) ℝ) i j) ∧
    (0 : ℝ) < 1 ∧
    (∀ t : ℝ, (fun _ : ℝ => (0 : Matrix (Fin 1) (Fin 1) ℝ)) (t + 1) =
      (fun _ : ℝ => (0 : Matrix (Fin 1) (Fin 1) ℝ)) t) ∧
    IsFundamental (fun _ => 0) (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  refine ⟨fun _ _ => continuous_const, one_pos, fun _ => rfl, ?_, ?_, ?_⟩
  · intro i j t
    simpa using hasDerivAt_const t ((1 : Matrix (Fin 1) (Fin 1) ℝ) i j)
  · intro c h
    simpa using h 0
  · intro x hx
    refine ⟨x 0, fun t => ?_⟩
    simp only [one_mulVec]
    funext i
    -- each component has derivative 0 everywhere, so it is constant
    have hd : ∀ s, HasDerivAt (fun s => x s i) 0 s := fun s => by simpa using hx i s
    exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0

/-- Concrete case n = 2, A ≡ 0, φ ≡ identity: the hypotheses also hold for n = 2. -/
example : IsFundamental (fun _ => 0) (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j t
    simpa using hasDerivAt_const t ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
  · intro c h
    simpa using h 0
  · intro x hx
    refine ⟨x 0, fun t => ?_⟩
    simp only [one_mulVec]
    funext i
    have hd : ∀ s, HasDerivAt (fun s => x s i) 0 s := fun s => by simpa using hx i s
    exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0

/-- A non-constant, genuinely periodic instance: n = 1, A(t) = cos t (period 2π),
φ(t) = e^{sin t}. Here φ′ = cos t · φ and φ(t) ≠ 0, and φ(t + 2π) = φ(t) = φ(t) φ(0)⁻¹ φ(2π)
since φ(0) = φ(2π) = 1, as claim (1) predicts. -/
example :
    (∀ t : ℝ, HasDerivAt (fun s => Real.exp (Real.sin s))
      (Real.cos t * Real.exp (Real.sin t)) t) ∧
    (∀ t : ℝ, Real.cos (t + 2 * Real.pi) = Real.cos t) ∧
    Real.exp (Real.sin 0) = 1 ∧ Real.exp (Real.sin (2 * Real.pi)) = 1 := by
  refine ⟨fun t => ?_, fun t => Real.cos_add_two_pi t, by simp, by simp⟩
  have := (Real.hasDerivAt_sin t).exp
  convert this using 1; ring

/-! ## Concrete checks of the conclusions on small cases -/

/-- n = 1, A ≡ 0, φ ≡ 1, T = 1: the monodromy matrix is 1, B = 0 has e^{T·0} = 1, and
P ≡ 1 works: φ(t) = 1 = 1 · e^{t·0}. -/
example : ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * 1) = 1 ∧
    exp ((1 : ℝ) • (0 : Matrix (Fin 1) (Fin 1) ℝ)) = 1 := by
  simp

/-- n = 2, rotation by angle t is the fundamental matrix of A ≡ [[0,-1],[1,0]] (constant, so
periodic with any T); for T = 2π the monodromy matrix is the identity, e.g. 1² = 1. -/
example : (!![Real.cos (2 * Real.pi), -Real.sin (2 * Real.pi);
              Real.sin (2 * Real.pi), Real.cos (2 * Real.pi)] : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Why claim (3) uses 2T: a real matrix such as M = −1 (n = 1) has no real logarithm
(e^{r} > 0 for real r), but its square has one: (−1)² = 1 = e^{2·1·0}, so R = 0 works for M². -/
example : ((-1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ 2 =
    exp ((2 * (1 : ℝ)) • (0 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  simp

example : ∀ r : ℝ, Real.exp r ≠ -1 := fun r h => by
  have := Real.exp_pos r; linarith

end TuriMath.FloquetTheorem.B
