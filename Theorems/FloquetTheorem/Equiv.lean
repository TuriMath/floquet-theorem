import Theorems.FloquetTheorem.A
import Theorems.FloquetTheorem.B

/-!
# Floquet's theorem: A ↔ B (Euler)

The two statements differ only in (i) continuity of `A` (as a matrix function vs entrywise),
(ii) the definition of "fundamental matrix solution" (columns form a basis of the solution subspace vs
the entrywise ODE, injectivity and spanning), and (iii) the shape of the conjunction. We show the
hypotheses of each side imply those of the other and that the conclusions agree. Neither statement is
proved on its own.
-/

open scoped Matrix

namespace TuriMath.FloquetTheorem

variable {n : ℕ}

lemma continuous_iff_entries (A : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    Continuous A ↔ ∀ i j, Continuous fun t => A t i j := by
  constructor
  · intro h i j
    exact (continuous_apply j).comp ((continuous_apply i).comp h)
  · intro h
    exact continuous_pi fun i => continuous_pi fun j => h i j

lemma mem_solutionSpace_iff (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (x : ℝ → Fin n → ℝ) :
    x ∈ _root_.TuriMath.FloquetTheorem.A.solutionSpace A ↔ B.IsSolution A x := by
  show (∀ t, HasDerivAt x (A t *ᵥ x t) t) ↔ ∀ i t, HasDerivAt (fun s => x s i) ((A t *ᵥ x t) i) t
  constructor
  · intro h i t
    exact hasDerivAt_pi.1 (h t) i
  · intro h t
    exact hasDerivAt_pi.2 fun i => h i t

lemma fund_AB (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (φ : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (h : _root_.TuriMath.FloquetTheorem.A.IsFundamental A φ) : B.IsFundamental A φ := by
  obtain ⟨hli, hsp⟩ := h
  have hcol : ∀ j, _root_.TuriMath.FloquetTheorem.A.columns φ j ∈ _root_.TuriMath.FloquetTheorem.A.solutionSpace A := fun j => by
    rw [← hsp]; exact Submodule.subset_span ⟨j, rfl⟩
  refine ⟨fun i j t => ?_, fun c hc => ?_, fun x hx => ?_⟩
  · have := ((mem_solutionSpace_iff A _).1 (hcol j)) i t
    simpa [_root_.TuriMath.FloquetTheorem.A.columns, Matrix.mulVec, dotProduct, Matrix.mul_apply] using this
  · rw [Fintype.linearIndependent_iff] at hli
    funext j
    refine hli c ?_ j
    funext t i
    have := congrFun (hc t) i
    simpa [_root_.TuriMath.FloquetTheorem.A.columns, Matrix.mulVec, dotProduct, mul_comm] using this
  · have hx' : x ∈ Submodule.span ℝ (Set.range (_root_.TuriMath.FloquetTheorem.A.columns φ)) := by
      rw [hsp]; exact (mem_solutionSpace_iff A x).2 hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hx'
    obtain ⟨c, hc⟩ := hx'
    refine ⟨c, fun t => ?_⟩
    rw [← hc]
    funext i
    simp [_root_.TuriMath.FloquetTheorem.A.columns, Matrix.mulVec, dotProduct, mul_comm]

lemma fund_BA (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (φ : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (h : B.IsFundamental A φ) : _root_.TuriMath.FloquetTheorem.A.IsFundamental A φ := by
  obtain ⟨hd, hinj, hsp⟩ := h
  have hcol : ∀ j, _root_.TuriMath.FloquetTheorem.A.columns φ j ∈ _root_.TuriMath.FloquetTheorem.A.solutionSpace A := fun j => by
    rw [mem_solutionSpace_iff]
    intro i t
    have := hd i j t
    simpa [_root_.TuriMath.FloquetTheorem.A.columns, Matrix.mulVec, dotProduct, Matrix.mul_apply] using this
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have := hinj g (fun t => by
      funext i
      have := congrFun (congrFun hg t) i
      simpa [_root_.TuriMath.FloquetTheorem.A.columns, Matrix.mulVec, dotProduct, mul_comm] using this)
    exact congrFun this
  · exact Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hcol j)
  · intro x hx
    obtain ⟨c, hc⟩ := hsp x ((mem_solutionSpace_iff A x).1 hx)
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨c, ?_⟩
    funext t i
    have := congrFun (hc t) i
    simpa [_root_.TuriMath.FloquetTheorem.A.columns, Matrix.mulVec, dotProduct, mul_comm] using this.symm

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro h n A T φ hc hT hp hf
    obtain ⟨h1, h2, h3, h4, h5⟩ := h n A T φ hT ((continuous_iff_entries A).2 hc)
      (fun t => hp t) (fund_BA A φ hf)
    exact ⟨h1, h2, ⟨h3, h4.imp fun _ h => h.symm⟩, fun R hR => h5 R hR.symm⟩
  · intro h n A T φ hT hc hp hf
    obtain ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := h n A T φ ((continuous_iff_entries A).1 hc) hT
      (fun t => hp t) (fund_AB A φ hf)
    exact ⟨h1, h2, h3, h4.imp fun _ h => h.symm, fun R hR => h5 R hR.symm⟩

end TuriMath.FloquetTheorem
