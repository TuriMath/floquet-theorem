import Mathlib
import Theorems.FloquetTheorem.A

open Filter Topology

namespace TuriMath.FloquetTheorem.Proof

lemma exp_range_nhds_one {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] :
    Set.range (NormedSpace.exp : 𝔸 → 𝔸) ∈ 𝓝 (1 : 𝔸) := by
  have h := (hasStrictFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := 𝔸)).map_nhds_eq_of_surj (by
    rw [eq_top_iff]; intro x _; exact ⟨x, rfl⟩)
  rw [NormedSpace.exp_zero] at h
  rw [← h]; exact Filter.range_mem_map

lemma exp_range_of_connected {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]
    (hc : ∀ a b : 𝔸, Commute a b)
    (f : ℂ → 𝔸) (hf : Continuous f) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (hunit : ∀ z ∈ U, IsUnit (f z)) (z0 : ℂ) (hz0 : z0 ∈ U)
    (h0 : f z0 ∈ Set.range (NormedSpace.exp : 𝔸 → 𝔸)) :
    ∀ z ∈ U, f z ∈ Set.range (NormedSpace.exp : 𝔸 → 𝔸) := by
  set G := Set.range (NormedSpace.exp : 𝔸 → 𝔸) with hG
  have hmul : ∀ a ∈ G, ∀ b ∈ G, a * b ∈ G := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨a + b, NormedSpace.exp_add_of_commute (hc _ _)⟩
  have hP : ∀ y ∈ U, ∀ᶠ z in 𝓝 y, z ∈ U ∧ (f z ∈ G ↔ f y ∈ G) := by
    intro y hy
    obtain ⟨w, hw⟩ := (hunit y hy).exists_right_inv
    have h1 : ∀ᶠ z in 𝓝 y, f z * w ∈ G := by
      have hc : Continuous fun z => f z * w := hf.mul continuous_const
      have : G ∈ 𝓝 (f y * w) := by rw [hw]; exact exp_range_nhds_one
      exact hc.continuousAt.eventually_mem this
    filter_upwards [hU.mem_nhds hy, h1] with z hzU hz
    refine ⟨hzU, ?_, ?_⟩
    · intro hfz
      obtain ⟨l, hl⟩ := hz
      obtain ⟨l', hl'⟩ := hfz
      refine ⟨-l + l', ?_⟩
      rw [NormedSpace.exp_add_of_commute (hc _ _), hl']
      have e1 : NormedSpace.exp (-l) * NormedSpace.exp l = 1 := by
        rw [← NormedSpace.exp_add_of_commute (hc _ _)]; simp
      have : f z = (f z * w) * f y := by
        calc f z = f z * (w * f y) := by rw [(hc w (f y)).eq, hw, mul_one]
          _ = _ := (mul_assoc _ _ _).symm
      rw [this, ← hl, ← mul_assoc, e1, one_mul]
    · intro hfy
      have : f z = (f z * w) * f y := by
        calc f z = f z * (w * f y) := by rw [(hc w (f y)).eq, hw, mul_one]
          _ = _ := (mul_assoc _ _ _).symm
      rw [this]; exact hmul _ hz _ hfy
  have hu : IsOpen {z | z ∈ U ∧ f z ∈ G} := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hyU, hy⟩
    filter_upwards [hP y hyU] with z hz
    exact ⟨hz.1, hz.2.mpr hy⟩
  have hv : IsOpen {z | z ∈ U ∧ f z ∉ G} := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hyU, hy⟩
    filter_upwards [hP y hyU] with z hz
    exact ⟨hz.1, fun h => hy (hz.2.mp h)⟩
  have := hUc.subset_left_of_subset_union hu hv
    (Set.disjoint_left.2 fun z hzu hzv => hzv.2 hzu.2)
    (fun z hz => by by_cases h : f z ∈ G <;> [exact Or.inl ⟨hz, h⟩; exact Or.inr ⟨hz, h⟩])
    ⟨z0, hz0, hz0, h0⟩
  intro z hz
  exact (this hz).2


open scoped Matrix Matrix.Norms.Operator

section Log
variable {n : ℕ}

lemma det_family_ne_zero_finite (M : Matrix (Fin n) (Fin n) ℂ) :
    {z : ℂ | ((1 - z) • (1 : Matrix (Fin n) (Fin n) ℂ) + z • M).det = 0}.Finite := by
  have hfin := Matrix.finite_spectrum M
  refine ((hfin.image fun w : ℂ => 1 / (1 - w))).subset ?_
  intro z hz
  simp only [Set.mem_ofPred_eq] at hz
  have hz0 : z ≠ 0 := by
    rintro rfl; simp at hz
  refine ⟨(z - 1) / z, ?_, ?_⟩
  · rw [spectrum.mem_iff]
    intro hu
    rw [Matrix.isUnit_iff_isUnit_det] at hu
    have h2 : ((1 - z) • (1 : Matrix (Fin n) (Fin n) ℂ) + z • M) =
        (-z) • (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ((z - 1) / z) - M) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Algebra.algebraMap_eq_smul_one,
        smul_eq_mul]
      field_simp
      ring
    rw [h2, Matrix.det_smul] at hz
    have : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ((z - 1) / z) - M).det = 0 := by
      rcases mul_eq_zero.1 hz with h | h
      · exact absurd (pow_eq_zero_iff'.1 h).1 (neg_ne_zero.2 hz0)
      · exact h
    rw [this] at hu
    exact not_isUnit_zero hu
  · have : (1 : ℂ) - (z - 1) / z = 1 / z := by field_simp; ring
    simp only [this]; simp

lemma exists_log (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.det ≠ 0) :
    ∃ L : Matrix (Fin n) (Fin n) ℂ, NormedSpace.exp L = M ∧ ∀ Y, Commute Y M → Commute Y L := by
  classical
  set C1 : Subalgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Subalgebra.centralizer ℂ {M} with hC1
  set Z : Subalgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Subalgebra.centralizer ℂ (C1 : Set _) with hZ
  have hMC1 : M ∈ C1 := by
    rw [hC1, Subalgebra.mem_centralizer_iff]; intro g hg; rw [Set.mem_singleton_iff.1 hg]
  have hMZ : M ∈ Z := by
    rw [hZ, Subalgebra.mem_centralizer_iff]; intro g hg
    have := (Subalgebra.mem_centralizer_iff ℂ).1 hg M rfl
    exact this.symm
  have hZC1 : ∀ x ∈ Z, x ∈ C1 := by
    intro x hx
    rw [hC1, Subalgebra.mem_centralizer_iff]; intro g hg; rw [Set.mem_singleton_iff.1 hg]
    exact (Subalgebra.mem_centralizer_iff ℂ |>.1 hx M hMC1)
  have hcomm : ∀ a b : Z, Commute a b := by
    intro a b
    apply Subtype.ext
    exact (Subalgebra.mem_centralizer_iff ℂ |>.1 a.2 b (hZC1 b b.2)).symm
  -- the family
  let F : ℂ → Matrix (Fin n) (Fin n) ℂ := fun z => (1 - z) • (1 : Matrix (Fin n) (Fin n) ℂ) + z • M
  have hFZ : ∀ z, F z ∈ Z := fun z =>
    Z.add_mem (Z.smul_mem Z.one_mem _) (Z.smul_mem hMZ _)
  let f : ℂ → Z := fun z => ⟨F z, hFZ z⟩
  have hFcont : Continuous F := by fun_prop
  have hf : Continuous f := hFcont.subtype_mk _
  have hinvZ : ∀ x : Z, x.1.det ≠ 0 → IsUnit x := by
    intro x hx
    have hxi : x.1⁻¹ ∈ Z := by
      show _ ∈ Subalgebra.centralizer ℂ (C1 : Set (Matrix (Fin n) (Fin n) ℂ))
      rw [Subalgebra.mem_centralizer_iff]; intro g hg
      have hg' := (Subalgebra.mem_centralizer_iff ℂ |>.1 x.2 g hg)
      have hu : IsUnit x.1.det := isUnit_iff_ne_zero.2 hx
      calc g * (x.1)⁻¹ = (x.1)⁻¹ * (x.1 * g) * (x.1)⁻¹ := by
            rw [← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
        _ = (x.1)⁻¹ * (g * x.1) * (x.1)⁻¹ := by rw [hg']
        _ = (x.1)⁻¹ * g := by
            rw [mul_assoc, mul_assoc, Matrix.mul_nonsing_inv _ hu, mul_one]
    refine ⟨⟨x, ⟨x.1⁻¹, hxi⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hx)
    · apply Subtype.ext
      exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hx)
  have hfin := det_family_ne_zero_finite M
  have hUeq : {z : ℂ | (F z).det ≠ 0} = {z : ℂ | (F z).det = 0}ᶜ := rfl
  have hUopen : IsOpen {z : ℂ | (F z).det ≠ 0} :=
    isOpen_compl_singleton.preimage hFcont.matrix_det
  have hUconn : IsPreconnected {z : ℂ | (F z).det ≠ 0} := by
    rw [hUeq]
    exact (hfin.countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have hZcl : IsClosed (Z : Set (Matrix (Fin n) (Fin n) ℂ)) :=
    Submodule.isClosed_of_finiteDimensional (Subalgebra.toSubmodule Z)
  have : CompleteSpace Z := hZcl.completeSpace_coe
  let _ : NormedAlgebra ℚ Z := NormedAlgebra.restrictScalars ℚ ℂ Z
  have key := exp_range_of_connected hcomm f hf _ hUopen hUconn
    (fun z hz => hinvZ (f z) hz) 0 (by simp [F]) ⟨0, by
      apply Subtype.ext; simp [f, F]⟩ 1 (by simpa [F] using hM)
  obtain ⟨ℓ, hℓ⟩ := key
  refine ⟨ℓ.1, ?_, ?_⟩
  · have := NormedSpace.map_exp (Z.val) continuous_subtype_val ℓ
    have h2 : Z.val (f 1) = M := by simp [f, F]
    rw [← h2, ← hℓ]
    exact this.symm
  · intro Y hY
    have hYC1 : Y ∈ C1 := by
      rw [hC1, Subalgebra.mem_centralizer_iff]; intro g hg
      rw [Set.mem_singleton_iff.1 hg]; exact hY.symm
    exact (Subalgebra.mem_centralizer_iff ℂ |>.1 ℓ.2 Y hYC1)

lemma toC_exp (R : Matrix (Fin n) (Fin n) ℝ) :
    A.toC (NormedSpace.exp R) = NormedSpace.exp (A.toC R) := by
  have := NormedSpace.map_exp (Complex.ofRealHom.mapMatrix (m := Fin n)) (by
    show Continuous fun M : Matrix (Fin n) (Fin n) ℝ => M.map Complex.ofReal
    fun_prop) R
  exact this

lemma exists_real_log_sq (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.det ≠ 0) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ, C ^ 2 = NormedSpace.exp R := by
  have hM : (A.toC C).det ≠ 0 := by
    have : (A.toC C).det = (C.det : ℂ) := by
      unfold A.toC
      exact (RingHom.map_det Complex.ofRealHom C).symm
    rw [this]; exact_mod_cast hC
  obtain ⟨L, hL, hLc⟩ := exists_log _ hM
  let Lb : Matrix (Fin n) (Fin n) ℂ := L.map (starRingEnd ℂ)
  have hconj : ∀ X : Matrix (Fin n) (Fin n) ℂ, NormedSpace.exp (X.map (starRingEnd ℂ)) =
      (NormedSpace.exp X).map (starRingEnd ℂ) := by
    intro X
    have := NormedSpace.map_exp ((starRingEnd ℂ).mapMatrix (m := Fin n)) (by
      show Continuous fun M : Matrix (Fin n) (Fin n) ℂ => M.map (starRingEnd ℂ)
      fun_prop) X
    exact this.symm
  have hMconj : (A.toC C).map (starRingEnd ℂ) = A.toC C := by
    ext i j; simp [A.toC]
  have hLb : NormedSpace.exp Lb = A.toC C := by
    show NormedSpace.exp (L.map _) = _
    rw [hconj, hL, hMconj]
  have hcMb : Commute Lb (A.toC C) := by
    have h1 : Commute (A.toC C) L := hLc _ (Commute.refl _)
    have := congrArg (fun X => X.map (starRingEnd ℂ)) h1.eq
    simp only [Matrix.map_mul, hMconj] at this
    exact this.symm
  have hcomm : Commute L Lb := (hLc _ hcMb).symm
  let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => 2 * (L i j).re
  have hR : A.toC R = L + Lb := by
    ext i j
    simp only [A.toC, Matrix.map_apply, Matrix.add_apply, Lb]
    simp [R, Complex.add_conj]
  refine ⟨R, ?_⟩
  have hinj : Function.Injective (A.toC : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℂ) := by
    intro X Y h
    ext i j
    have := congrFun (congrFun h i) j
    simpa [A.toC] using this
  apply hinj
  rw [toC_exp, hR, Matrix.exp_add_of_commute _ _ hcomm, hL, hLb]
  unfold A.toC
  rw [pow_two]
  exact Matrix.map_mul (f := Complex.ofRealHom)

end Log

section ODE
variable {n : ℕ}

lemma sol_unique (A' : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) (hc : Continuous A')
    (hp : Function.Periodic A' T) (x : ℝ → Fin n → ℝ) (hx : x ∈ A.solutionSpace A')
    (t0 : ℝ) (h0 : x t0 = 0) : x = 0 := by
  obtain ⟨K0, hK0⟩ := (hp.isBounded_of_continuous hT.ne' hc).exists_norm_le
  let K : NNReal := ⟨max K0 0, le_max_right _ _⟩
  have hL : ∀ t, LipschitzOnWith K (fun y : Fin n → ℝ => A' t *ᵥ y) Set.univ := by
    intro t
    refine (LipschitzWith.of_dist_le_mul fun y z => ?_).lipschitzOnWith
    rw [dist_eq_norm, dist_eq_norm, ← Matrix.mulVec_sub]
    calc ‖A' t *ᵥ (y - z)‖ ≤ ‖A' t‖ * ‖y - z‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ K * ‖y - z‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (hK0 _ ⟨t, rfl⟩).trans (le_max_left _ _)
  have h := ODE_solution_unique_univ (v := fun t y => A' t *ᵥ y) (s := fun _ => Set.univ) (K := K)
    hL (f := x) (g := 0) (t₀ := t0) (fun t => ⟨hx t, Set.mem_univ _⟩)
    (fun t => ⟨by simp, Set.mem_univ _⟩) (by simp [h0])
  exact h


lemma mulVec_eq_sum (φ : ℝ → Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    (fun t => φ t *ᵥ v) = ∑ j, v j • A.columns φ j := by
  funext t i
  simp [Matrix.mulVec, dotProduct, A.columns, Finset.sum_apply, mul_comm]

lemma mulVec_mem {A' : ℝ → Matrix (Fin n) (Fin n) ℝ} {φ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hF : A.IsFundamental A' φ) (v : Fin n → ℝ) :
    (fun t => φ t *ᵥ v) ∈ A.solutionSpace A' := by
  rw [mulVec_eq_sum, ← hF.2]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

lemma det_ne_zero (A' : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) (hc : Continuous A')
    (hp : Function.Periodic A' T) {φ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hF : A.IsFundamental A' φ)
    (t0 : ℝ) : (φ t0).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have h := sol_unique A' T hT hc hp _ (mulVec_mem hF v) t0 hv0
  apply hv
  have hsum : ∑ j, v j • A.columns φ j = 0 := by rw [← mulVec_eq_sum]; exact h
  exact Fintype.linearIndependent_iff.1 hF.1 v hsum |> funext

lemma shift_exists (A' : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ)
    (hp : Function.Periodic A' T) {φ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hF : A.IsFundamental A' φ) :
    ∃ K : Matrix (Fin n) (Fin n) ℝ, ∀ t, φ (t + T) = φ t * K := by
  have hmem : ∀ j, (fun t i => φ (t + T) i j) ∈ Submodule.span ℝ (Set.range (A.columns φ)) := by
    intro j
    rw [hF.2]
    intro t
    have hcol : A.columns φ j ∈ A.solutionSpace A' := by
      rw [← hF.2]; exact Submodule.subset_span ⟨j, rfl⟩
    have := (hcol (t + T)).comp_add_const t T
    rw [hp t] at this
    exact this
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hmem j)
  refine ⟨Matrix.of fun k j => c j k, fun t => ?_⟩
  ext i j
  have := congrFun (congrFun (hc j) t) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, A.columns] at this
  simp [Matrix.mul_apply, ← this, mul_comm]


lemma norm_form {𝔸 : Type*} [Ring 𝔸] (Φ E : ℝ → 𝔸) (τ : ℝ) (hE0 : E 0 = 1)
    (hEadd : ∀ s t, E (s + t) = E s * E t) (hEc : ∀ s t, E s * E t = E t * E s)
    (hΦ : ∀ t, Φ (t + τ) = Φ t * E τ) :
    Function.Periodic (fun t => Φ t * E (-t)) τ ∧ ∀ t, Φ t = (Φ t * E (-t)) * E t := by
  have hinv : ∀ t, E (-t) * E t = 1 := fun t => by rw [← hEadd, neg_add_cancel, hE0]
  refine ⟨fun t => ?_, fun t => ?_⟩
  · simp only
    rw [hΦ, neg_add, hEadd]
    calc Φ t * E τ * (E (-t) * E (-τ)) = Φ t * E (-t) * (E τ * E (-τ)) := by
          rw [mul_assoc, ← mul_assoc (E τ), hEc τ (-t), mul_assoc, ← mul_assoc (Φ t)]
      _ = Φ t * E (-t) := by
          rw [hEc τ (-τ), hinv, mul_one]
  · rw [mul_assoc, hinv, mul_one]

lemma expC_add (B : Matrix (Fin n) (Fin n) ℂ) (s t : ℝ) :
    NormedSpace.exp (((s + t : ℝ) : ℂ) • B) =
      NormedSpace.exp ((s : ℂ) • B) * NormedSpace.exp ((t : ℂ) • B) := by
  rw [Complex.ofReal_add, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl B).smul_left _).smul_right _)

lemma expC_comm (B : Matrix (Fin n) (Fin n) ℂ) (s t : ℝ) :
    NormedSpace.exp ((s : ℂ) • B) * NormedSpace.exp ((t : ℂ) • B) =
      NormedSpace.exp ((t : ℂ) • B) * NormedSpace.exp ((s : ℂ) • B) := by
  rw [← expC_add, ← expC_add, add_comm]

lemma expR_add (B : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • B) = NormedSpace.exp (s • B) * NormedSpace.exp (t • B) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl B).smul_left _).smul_right _)

lemma expR_comm (B : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    NormedSpace.exp (s • B) * NormedSpace.exp (t • B) =
      NormedSpace.exp (t • B) * NormedSpace.exp (s • B) := by
  rw [← expR_add, ← expR_add, add_comm]


lemma toC_mul (X Y : Matrix (Fin n) (Fin n) ℝ) : A.toC (X * Y) = A.toC X * A.toC Y := by
  unfold A.toC
  exact Matrix.map_mul (f := Complex.ofRealHom)

end ODE

end TuriMath.FloquetTheorem.Proof

namespace TuriMath.FloquetTheorem

open TuriMath.FloquetTheorem.Proof in
/-- **Floquet's theorem**, proved. -/
theorem main : A.Statement := by
  intro n A' T φ hT hc hp hF
  have hd := det_ne_zero A' T hT hc hp hF
  obtain ⟨K, hK⟩ := shift_exists A' T hp hF
  have hu : IsUnit (φ 0).det := isUnit_iff_ne_zero.2 (hd 0)
  have hKC : K = (φ 0)⁻¹ * φ T := by
    have := hK 0
    rw [zero_add] at this
    rw [this, ← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
  have h1 : ∀ t, φ (t + T) = φ t * ((φ 0)⁻¹ * φ T) := by rw [← hKC]; exact hK
  have h2 : ∀ t, φ (t + 2 * T) = φ t * ((φ 0)⁻¹ * φ T) ^ 2 := by
    intro t
    have : t + 2 * T = (t + T) + T := by ring
    rw [this, h1 (t + T), h1 t, pow_two, mul_assoc]
  have hCdet : ((φ 0)⁻¹ * φ T).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero (inv_ne_zero (hd 0)) (hd T)
  refine ⟨fun t => ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, mul_assoc]
  · intro B hB
    have hΦ : ∀ t : ℝ, A.toC (φ (t + T)) = A.toC (φ t) * NormedSpace.exp (((T : ℝ) : ℂ) • B) := by
      intro t
      rw [hB, h1, toC_mul]
    obtain ⟨hper, heq⟩ := norm_form (fun t => A.toC (φ t)) (fun t : ℝ => NormedSpace.exp ((t : ℂ) • B)) T
      (by simp) (expC_add B) (expC_comm B) hΦ
    exact ⟨fun t => A.toC (φ t) * NormedSpace.exp (((-t : ℝ) : ℂ) • B), hper, heq⟩
  · have := h2 0
    rw [zero_add] at this
    rw [this, ← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
  · obtain ⟨R', hR'⟩ := exists_real_log_sq _ hCdet
    refine ⟨((2 * T)⁻¹) • R', ?_⟩
    rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    exact hR'
  · intro R hR
    have hΦ : ∀ t : ℝ, φ (t + 2 * T) = φ t * NormedSpace.exp ((2 * T) • R) := by
      intro t; rw [h2, hR]
    obtain ⟨hper, heq⟩ := norm_form φ (fun t : ℝ => NormedSpace.exp (t • R)) (2 * T)
      (by simp) (expR_add R) (expR_comm R) hΦ
    exact ⟨fun t => φ t * NormedSpace.exp ((-t) • R), hper, heq⟩

end TuriMath.FloquetTheorem
