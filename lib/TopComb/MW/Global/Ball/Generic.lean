module

public import TopComb.PLTop.Codim
public import TopComb.PLTop.DiskCone
public import TopComb.PLTop.Bump
public import TopComb.PLTop.PolyBasic

@[expose] public section

/-!
# Generic cones (Ball package)

General position statements for the cones of the Ball Lemma, all phrased with `DimLE` (cover by
finitely many affine subspaces of bounded dimension), so no measure theory is needed.

* `TopComb.MW.DimLE.coneOver`: a cone over a set of dimension `≤ a` has dimension `≤ a + 1`.
* `TopComb.MW.coneOver_inter_subset`: if the apex avoids the covering subspaces `Q j` of `S` and the
  joins `P i ⊔ Q j` with the covering subspaces of the base `Λ`, the cone meets `S` only in `Λ`.
* `TopComb.MW.exists_mem_openFace_generic`, `TopComb.MW.exists_generic`: a point of an open face `σ`
  (resp. of the whole space) off any finite family of affine subspaces of small dimension, and
  with the cone property for given `Λ`, `S` with `dim Λ + dim S + 1 < dim σ`
  (resp. `< dim E`). The face version uses `TopComb.exists_mem_forall_not_mem`.
* `TopComb.MW.DimLE.card_le`: a simplex inside a set of dimension `≤ a` has at most `a + 1` vertices.
* `TopComb.MW.IsStrongGP.dimLE_selfInt'`: double points of a face `σ`, with the bound
  `dim σ + k − d` (the 2612.02152 lemma has only the codimension-two bound).
* `TopComb.MW.DimLE.image_of_isPLOn`, `TopComb.MW.dimLE_space`: dimension of PL images and of `|K|`.
-/

noncomputable section

open Set Finset Module TopComb

namespace TopComb.MW

section General

open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A cone over a set of dimension `≤ a` has dimension `≤ a + 1`. -/
theorem DimLE.coneOver [FiniteDimensional ℝ E] {Λ : Set E} {a : ℤ} (hΛ : DimLE Λ a) (x : E) :
    DimLE (coneOver x Λ) (a + 1) := by
  obtain ⟨n, P, hΛP, hP⟩ := hΛ
  refine ⟨n, fun i => affineSpan ℝ (insert x (P i : Set E)), ?_, fun i => ?_⟩
  · rintro w ⟨z, hz, t, -, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hΛP hz)
    exact mem_iUnion.2 ⟨i, AffineMap.lineMap_mem t (subset_affineSpan _ _ (mem_insert _ _))
      (subset_affineSpan _ _ (mem_insert_of_mem _ hi))⟩
  · have h1 := finrank_direction_affineSpan_insert_le x (P i)
    have h2 := hP i
    simp only
    omega

/-- **Cones from good apices.** If the apex avoids the subspaces `Q j` covering `S` and the joins
`P i ⊔ Q j` with the subspaces covering `Λ`, the cone over `Λ` meets `S` only in `Λ`. -/
theorem coneOver_inter_subset {Λ S : Set E} {n m : ℕ} {P : Fin n → AffineSubspace ℝ E}
    {Q : Fin m → AffineSubspace ℝ E} (hΛP : Λ ⊆ ⋃ i, (P i : Set E))
    (hSQ : S ⊆ ⋃ j, (Q j : Set E)) {x : E} (h1 : ∀ j, x ∉ Q j) (h2 : ∀ i j, x ∉ P i ⊔ Q j) :
    coneOver x Λ ∩ S ⊆ Λ := by
  rintro w ⟨⟨z, hz, t, ht, rfl⟩, hwS⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hΛP hz)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hSQ hwS)
  rcases ht.2.eq_or_lt with rfl | ht1
  · simpa using hz
  rcases ht.1.eq_or_lt with rfl | ht0
  · rw [AffineMap.lineMap_apply_zero] at hj
    exact absurd hj (h1 j)
  exact absurd (mem_of_lineMap_mem ht1.ne (le_sup_left (a := P i) (b := Q j) hi)
    (le_sup_right (a := P i) (b := Q j) hj)) (h2 i j)

/-- `exists_mem_forall_not_mem` for a finite set of affine subspaces. -/
theorem exists_mem_forall_notMem_finset {O : Set E} {W : Submodule ℝ E} {c₀ : E}
    (hO : ∀ v ∈ W, ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, c₀ + t • v ∈ O)
    (Qs : Finset (AffineSubspace ℝ E)) (hQ : ∀ Q ∈ Qs, ¬ W ≤ Q.direction) :
    ∃ c ∈ O, ∀ Q ∈ Qs, c ∉ Q := by
  obtain ⟨c, hcO, hc⟩ := exists_mem_forall_not_mem hO (fun i : Fin Qs.card => (Qs.equivFin.symm i : AffineSubspace ℝ E))
    fun i => hQ _ (Qs.equivFin.symm i).2
  refine ⟨c, hcO, fun Q hQs hcQ => hc (Qs.equivFin ⟨Q, hQs⟩) ?_⟩
  simpa using hcQ

/-- The affine subspaces that a good apex for the cone over `Λ` against `S` has to avoid. -/
def coneBad {n m : ℕ} (P : Fin n → AffineSubspace ℝ E) (Q : Fin m → AffineSubspace ℝ E) :
    Finset (AffineSubspace ℝ E) :=
  Finset.univ.image Q ∪ Finset.univ.image fun ij : Fin n × Fin m => P ij.1 ⊔ Q ij.2

theorem finrank_coneBad_le [FiniteDimensional ℝ E] {n m : ℕ} {P : Fin n → AffineSubspace ℝ E}
    {Q : Fin m → AffineSubspace ℝ E} {a b : ℤ} (hP : ∀ i, (finrank ℝ (P i).direction : ℤ) ≤ a)
    (hQ : ∀ j, (finrank ℝ (Q j).direction : ℤ) ≤ b) {D : ℤ} (hb : b < D) (hab : a + b + 1 < D) :
    ∀ R ∈ coneBad P Q, (finrank ℝ R.direction : ℤ) < D := by
  intro R hR
  rcases Finset.mem_union.1 hR with hR | hR
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hR
    exact (hQ j).trans_lt hb
  · obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.1 hR
    dsimp only
    have h := finrank_direction_sup_le (P i) (Q j)
    have := hP i
    have := hQ j
    have h' : (finrank ℝ (P i ⊔ Q j).direction : ℤ) ≤
        finrank ℝ (P i).direction + finrank ℝ (Q j).direction + 1 := by exact_mod_cast h
    omega

theorem coneOver_inter_subset_of_coneBad {Λ S : Set E} {n m : ℕ} {P : Fin n → AffineSubspace ℝ E}
    {Q : Fin m → AffineSubspace ℝ E} (hΛP : Λ ⊆ ⋃ i, (P i : Set E))
    (hSQ : S ⊆ ⋃ j, (Q j : Set E)) {x : E} (hx : ∀ R ∈ coneBad P Q, x ∉ R) :
    coneOver x Λ ∩ S ⊆ Λ ∧ x ∉ S := by
  refine ⟨coneOver_inter_subset hΛP hSQ (fun j => hx _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ _)))) fun i j => hx _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun ij : Fin n × Fin m => P ij.1 ⊔ Q ij.2)
      (Finset.mem_univ (i, j)))), fun hxS => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hSQ hxS)
  exact hx _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) hj

/-- **Generic apices in the whole space.** -/
theorem exists_generic [FiniteDimensional ℝ E] {Λ S : Set E} {a b : ℤ} (hΛ : DimLE Λ a)
    (hS : DimLE S b) (hb : b < finrank ℝ E) (hab : a + b + 1 < finrank ℝ E)
    (Qs : Finset (AffineSubspace ℝ E)) (hQs : ∀ Q ∈ Qs, finrank ℝ Q.direction < finrank ℝ E) :
    ∃ x, coneOver x Λ ∩ S ⊆ Λ ∧ x ∉ S ∧ ∀ Q ∈ Qs, x ∉ Q := by
  classical
  obtain ⟨n, P, hΛP, hP⟩ := hΛ
  obtain ⟨m, Q, hSQ, hQ⟩ := hS
  have hbad := finrank_coneBad_le hP hQ hb hab
  obtain ⟨x, -, hx⟩ := exists_mem_forall_notMem_finset (O := univ) (W := ⊤) (c₀ := 0)
    (fun v _ => ⟨1, one_pos, fun _ _ => mem_univ _⟩) (coneBad P Q ∪ Qs) fun R hR hle => by
      have h1 : finrank ℝ (⊤ : Submodule ℝ E) ≤ finrank ℝ R.direction := Submodule.finrank_mono hle
      rw [finrank_top] at h1
      rcases Finset.mem_union.1 hR with hR | hR
      · have := hbad R hR
        omega
      · have := hQs R hR
        omega
  obtain ⟨h1, h2⟩ := coneOver_inter_subset_of_coneBad hΛP hSQ fun R hR =>
    hx R (Finset.mem_union_left _ hR)
  exact ⟨x, h1, h2, fun R hR => hx R (Finset.mem_union_right _ hR)⟩

/-- **A simplex inside a set of dimension `≤ a` has at most `a + 1` vertices.** Its convex hull
is not covered by finitely many affine subspaces not containing its directions (rays from the
centroid). -/
theorem DimLE.card_le [FiniteDimensional ℝ E] {S : Set E} {a : ℤ} (hS : DimLE S a)
    {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) (hne : s.Nonempty)
    (hsub : convexHull ℝ (s : Set E) ⊆ S) : (#s : ℤ) - 1 ≤ a := by
  classical
  obtain ⟨n, P, hSP, hP⟩ := hS
  have hcard : finrank ℝ (vectorSpan ℝ (s : Set E)) = #s - 1 := by
    have h := hs.finrank_vectorSpan (n := #s - 1) (by
      rw [Fintype.card_coe]; have := hne.card_pos; omega)
    have hr : Set.range (Subtype.val : s → E) = (s : Set E) := by ext; simp
    exact hr ▸ h
  by_contra hlt
  push Not at hlt
  -- rays from the centroid stay in the convex hull
  set m : ℝ := (#s : ℝ)
  have hm : 0 < m := by simp only [m]; exact_mod_cast hne.card_pos
  set c₀ : E := ∑ v : s, m⁻¹ • (v : E)
  have hO : ∀ v ∈ vectorSpan ℝ (s : Set E), ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε,
      c₀ + t • v ∈ convexHull ℝ (s : Set E) := by
    intro v hv
    have hr : Set.range (fun v : s => (v : E)) = (s : Set E) := by ext; simp
    rw [← hr, mem_vectorSpan_iff_eq_weightedVSub] at hv
    obtain ⟨t₀, w, hw, rfl⟩ := hv
    set w' : s → ℝ := fun i => if i ∈ t₀ then w i else 0
    have hw' : ∑ i, w' i = 0 := by
      simp only [w', Finset.sum_ite_mem, Finset.univ_inter, hw]
    have hv' : t₀.weightedVSub ((↑) : s → E) w = ∑ i, w' i • (i : E) := by
      rw [Finset.weightedVSub_eq_linear_combination _ hw]
      simp only [w', ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
    set M : ℝ := ∑ i, |w' i| + 1
    have hM : 0 < M := by positivity
    refine ⟨m⁻¹ / M, by positivity, fun t ht => ?_⟩
    rw [hv', Finset.smul_sum, ← Finset.sum_add_distrib]
    have hcoef : ∀ i, 0 ≤ m⁻¹ + t * w' i := fun i => by
      have h1 : |w' i| ≤ M := by
        have := Finset.single_le_sum (fun j _ => abs_nonneg (w' j)) (Finset.mem_univ i)
        simp only [M]
        linarith
      have h2 : t * |w' i| ≤ m⁻¹ := by
        have := ht.2
        rw [lt_div_iff₀ hM] at this
        nlinarith [ht.1, abs_nonneg (w' i)]
      nlinarith [neg_abs_le (w' i), ht.1]
    have hsum : ∑ i, (m⁻¹ + t * w' i) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw', mul_zero, add_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      exact mul_inv_cancel₀ hm.ne'
    have := (convex_convexHull ℝ (s : Set E)).sum_mem (t := Finset.univ) (fun i _ => hcoef i) hsum
      fun i _ => subset_convexHull ℝ _ i.2
    convert this using 2 with i
    rw [smul_smul, add_smul]
  obtain ⟨c, hc, hcP⟩ := exists_mem_forall_not_mem hO P fun i hle => by
    have h1 : finrank ℝ (vectorSpan ℝ (s : Set E)) ≤ finrank ℝ (P i).direction :=
      Submodule.finrank_mono hle
    have := hP i
    have h2 : (#s : ℤ) - 1 = (finrank ℝ (vectorSpan ℝ (s : Set E)) : ℤ) := by
      rw [hcard]; have := hne.card_pos; omega
    omega
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hSP (hsub hc))
  exact hcP i hi

/-- Closures do not raise the dimension (affine subspaces are closed). -/
theorem DimLE.closure [FiniteDimensional ℝ E] {S : Set E} {a : ℤ} (hS : DimLE S a) :
    DimLE (_root_.closure S) a := by
  obtain ⟨n, P, hSP, hP⟩ := hS
  refine ⟨n, P, ?_, hP⟩
  exact closure_minimal hSP (isClosed_iUnion_of_finite fun i =>
    AffineSubspace.isClosed_of_finiteDimensional (P i))

/-- The affine span of an affinely independent set of `#s` points has dimension `#s − 1`. -/
theorem finrank_direction_affineSpan_le [FiniteDimensional ℝ E] {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (hne : s.Nonempty) :
    (finrank ℝ (affineSpan ℝ (s : Set E)).direction : ℤ) ≤ #s - 1 := by
  classical
  rw [direction_affineSpan]
  have h := hs.finrank_vectorSpan (n := #s - 1) (by
    rw [Fintype.card_coe]; have := hne.card_pos; omega)
  have h' : finrank ℝ (vectorSpan ℝ (s : Set E)) = #s - 1 := by
    have hr : Set.range (Subtype.val : s → E) = (s : Set E) := by ext; simp
    exact hr ▸ h
  rw [h']
  have := hne.card_pos
  omega

end General

/-! ### Generic apices in an open face -/

variable {N d : ℕ}

/-- **Generic points of an open face** off finitely many affine subspaces of dimension
`< dim σ`. -/
theorem exists_mem_openFace_forall_notMem {σ : Finset (Fin (N + 1))} (hσ : σ.Nonempty)
    (Qs : Finset (AffineSubspace ℝ (Fin (N + 1) → ℝ)))
    (hQs : ∀ Q ∈ Qs, (finrank ℝ Q.direction : ℤ) + 2 ≤ #σ) :
    ∃ c ∈ openFace σ, ∀ Q ∈ Qs, c ∉ Q := by
  refine exists_mem_forall_notMem_finset (W := faceDir σ) (c₀ := bary σ)
    (fun v hv => exists_add_smul_mem_openFace (bary_mem_openFace hσ) hv) Qs fun Q hQ hle => ?_
  have h1 : (finrank ℝ (faceDir σ) : ℤ) ≤ finrank ℝ Q.direction := by
    exact_mod_cast Submodule.finrank_mono hle
  have h2 := le_finrank_faceDir σ
  have := hQs Q hQ
  omega

open scoped Classical in
/-- **Generic apices in an open face**: off finitely many small subspaces, and with the cone
over `Λ` meeting `S` only in `Λ`, if `dim Λ + dim S + 1 < dim σ`. -/
theorem exists_mem_openFace_generic {σ : Finset (Fin (N + 1))} (hσ : σ.Nonempty)
    {Λ S : Set (Fin (N + 1) → ℝ)} {a b : ℤ} (hΛ : DimLE Λ a) (hS : DimLE S b)
    (hb : b + 2 ≤ #σ) (hab : a + b + 3 ≤ #σ) (Qs : Finset (AffineSubspace ℝ (Fin (N + 1) → ℝ)))
    (hQs : ∀ Q ∈ Qs, (finrank ℝ Q.direction : ℤ) + 2 ≤ #σ) :
    ∃ x ∈ openFace σ, coneOver x Λ ∩ S ⊆ Λ ∧ x ∉ S ∧ ∀ Q ∈ Qs, x ∉ Q := by
  classical
  obtain ⟨n, P, hΛP, hP⟩ := hΛ
  obtain ⟨m, Q, hSQ, hQ⟩ := hS
  have hbad := finrank_coneBad_le hP hQ (D := #σ - 1) (by omega) (by omega)
  obtain ⟨x, hxO, hx⟩ := exists_mem_openFace_forall_notMem hσ (coneBad P Q ∪ Qs) fun R hR => by
    rcases Finset.mem_union.1 hR with hR | hR
    · have := hbad R hR
      omega
    · exact hQs R hR
  obtain ⟨h1, h2⟩ := coneOver_inter_subset_of_coneBad hΛP hSQ fun R hR =>
    hx R (Finset.mem_union_left _ hR)
  exact ⟨x, hxO, h1, h2, fun R hR => hx R (Finset.mem_union_right _ hR)⟩

/-! ### Dimension bounds from strong general position -/

/-- **Double points of a face**: `SI(f) ∩ σ` has dimension `≤ dim σ + k − d` when all faces have
dimension `≤ k` (the proof of `IsStrongGP.dimLE_selfInt`, with the bound kept). -/
theorem IsStrongGP.dimLE_selfInt' {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : IsStrongGP K f) {k : ℕ} (hk : ∀ τ ∈ K.faces, #τ ≤ k + 1) {σ : Finset (Fin (N + 1))}
    (hσ : σ ∈ K.faces) : DimLE (selfInt K f σ) ((#σ : ℤ) - 1 + k - d) := by
  let π : (Fin 2 → Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin (N + 1) → ℝ) :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin (N + 1) → ℝ) 0).toAffineMap
  have hsub : selfInt K f σ ⊆ ⋃ τ ∈ K.faces, π '' coinSet f ![σ, τ] := by
    rintro p ⟨hp, q, hq, hqp, hfq⟩
    refine Set.mem_biUnion (x := supp q) hq.2.2 ⟨![p, q], ⟨fun j => ?_, fun i j hij => ?_,
      fun i j => ?_⟩, rfl⟩
    · fin_cases j
      · exact hp
      · exact mem_face_supp ⟨hq.1, hq.2.1⟩
    · fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij.symm (by simpa using hqp)
      · exact absurd hij (by simpa using hqp)
      · rfl
    · fin_cases i <;> fin_cases j <;> simp [hfq]
  refine DimLE.mono (DimLE.biUnion K.faces.toFinite fun τ hτ => ?_) hsub le_rfl
  have hρ : ∀ j, (![σ, τ] : Fin 2 → Finset (Fin (N + 1))) j ∈ K.faces := by
    intro j
    fin_cases j
    · exact hσ
    · exact hτ
  refine ((hf 2 _ le_rfl hρ).image π).mono subset_rfl ?_
  have hτk : (#τ : ℤ) ≤ k + 1 := by exact_mod_cast hk τ hτ
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linarith

/-- PL images do not raise the dimension. -/
theorem DimLE.image_of_isPLOn {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : IsPLOn K f)
    {S : Set (Fin (N + 1) → ℝ)} (hSK : S ⊆ K.space) {a : ℤ} (hS : DimLE S a) :
    DimLE (f '' S) a := by
  obtain ⟨T, -, hcov, haff⟩ := hf
  choose! g hg using haff
  refine DimLE.mono (DimLE.biUnion T.finite_toSet fun P _ => hS.image (g P)) ?_ le_rfl
  rintro _ ⟨x, hx, rfl⟩
  have : x ∈ ⋃ P ∈ T, convexHull ℝ (P : Set (Fin (N + 1) → ℝ)) := hcov ▸ hSK hx
  obtain ⟨P, hP, hxP⟩ := mem_iUnion₂.1 this
  exact mem_iUnion₂.2 ⟨P, hP, x, hx, (hg P hP hxP).symm⟩

/-- `|K|` has dimension `≤ k` when all faces have at most `k + 1` vertices. -/
theorem dimLE_space (K : Cx N) {k : ℕ} (hk : ∀ τ ∈ K.faces, #τ ≤ k + 1) : DimLE K.space k := by
  classical
  set e : Fin (N + 1) → Fin (N + 1) → ℝ := fun v => Pi.single v 1
  refine DimLE.mono (DimLE.biUnion K.faces.toFinite fun τ hτ =>
    dimLE_of_subset (S := face τ) (P := affineSpan ℝ ((τ.image e : Finset _) : Set _)) ?_ ?_)
    ?_ le_rfl
  · rw [face_eq_convexHull, ← Finset.coe_image]
    exact convexHull_subset_affineSpan _
  · rw [direction_affineSpan]
    have hne := K.nonempty_of_mem τ hτ
    have h := finrank_vectorSpan_image_finset_le (k := ℝ) e τ (n := #τ - 1)
      (by have := hne.card_pos; omega)
    have := hk τ hτ
    have := hne.card_pos
    have h' : (finrank ℝ (vectorSpan ℝ ((τ.image e : Finset _) : Set (Fin (N + 1) → ℝ))) : ℤ) ≤
        (#τ - 1 : ℕ) := by exact_mod_cast h
    omega
  · intro x hx
    exact mem_iUnion₂.2 ⟨supp x, hx.2.2, mem_face_supp ⟨hx.1, hx.2.1⟩⟩

end TopComb.MW
