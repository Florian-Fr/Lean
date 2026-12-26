module

public import TopComb.Laplacian.MatrixTree
public import TopComb.Laplacian.Simplex
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Kalai's generalization of Cayley's formula

For a finite set `α` with `N` elements and `d ≥ 1`,

`∑_T |H̃_{d-1}(T; ℤ)|² = N ^ C(N - 2, d)`   (`sum_sq_card_redHom_simplex`),

where the sum is over the `d`-dimensional complexes `T` on the vertex set `α` that contain all faces
of dimension at most `d - 1`, have finite `H̃_{d-1}(T; ℤ)`, and have no nonzero `d`-cycles: these
are the spanning trees of the simplex in dimension `d`. For `d = 1` the homology groups are trivial
and this is Cayley's formula for the number of trees on `N` vertices. In the statement `d = k + 1`.

The theorem is due to G. Kalai, *Enumeration of ℚ-acyclic simplicial complexes*, Israel J. Math. 45
(1983). As in Kalai's proof it follows from the matrix tree theorem for the set `U` of the
`(d-1)`-faces that contain a fixed vertex `v₀`. The reduced Laplacian is `1 + K`, where
`K² = (N - 1) K` by the formula for the Laplacian of the simplex, so that its eigenvalues are `1`
and `N`, and the multiplicity of `N` is determined by the trace (`det_reducedLaplacian_simplex`). -/

@[expose] public section

noncomputable section

open Finset Matrix

namespace TopComb.Laplacian

open SetChain

variable {α : Type*} [LinearOrder α]

/-- The coefficient of `s` in the boundary of `insert v s`. -/
theorem bdFace_insert (R : Type*) [CommRing R] {s : Finset α} {v : α} (hv : v ∉ s) :
    bdFace R (insert v s) s = sgn R (insert v s) v := by
  rw [bdFace_apply, Finset.sum_eq_single v]
  · rw [ite_eq_left (Finset.erase_insert hv)]
  · intro u hu huv
    refine ite_eq_right fun h => ?_
    have hus : u ∈ s := (Finset.mem_insert.1 hu).resolve_left huv
    rw [← h] at hus
    exact Finset.notMem_erase u _ hus
  · exact fun h => absurd (Finset.mem_insert_self v s) h

variable [Fintype α]

/-- The coefficient of `s` in a sum of boundaries. -/
theorem sum_bdFace_mul (R : Type*) [CommRing R] (F : Finset α → R) (s : Finset α) :
    ∑ t, bdFace R t s * F t = ∑ v ∈ sᶜ, sgn R (insert v s) v * F (insert v s) := by
  simp_rw [bdFace_apply, Finset.sum_mul]
  rw [sum_sum_mem_eq (fun t v => (if t.erase v = s then sgn R t v else 0) * F t),
    Finset.sum_eq_single s]
  · refine Finset.sum_congr rfl fun v hv => ?_
    rw [ite_eq_left (Finset.erase_insert (Finset.mem_compl.1 hv))]
  · intro r _ hr
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [Finset.erase_insert (Finset.mem_compl.1 hv), ite_eq_right hr, zero_mul]
  · simp

/-- The boundary of a chain, as a function. -/
theorem bd_apply_eq (c : Finset α →₀ ℤ) (s : Finset α) :
    bd ℤ c s = ∑ v ∈ sᶜ, sgn ℤ (insert v s) v * c (insert v s) := by
  rw [bd_eq_sum (T := univ) fun _ _ => Finset.mem_univ _, Finsupp.finsetSum_apply,
    ← sum_bdFace_mul]
  exact Finset.sum_congr rfl fun t _ => by rw [Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem sum_bdFace_mul' (φ : Finset α → ℝ) (t : Finset α) :
    ∑ s, bdFace ℝ t s * φ s = cobd φ t := by
  simp_rw [bdFace_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

/-! ### The faces that contain a fixed vertex -/

/-- The faces with `k + 1` vertices of the simplex that contain `v₀`. -/
def starFaces (v₀ : α) (k : ℕ) : Finset (Finset α) := univ.filter fun s => #s = k + 1 ∧ v₀ ∈ s

theorem mem_starFaces {v₀ : α} {k : ℕ} {s : Finset α} :
    s ∈ starFaces v₀ k ↔ #s = k + 1 ∧ v₀ ∈ s := by simp [starFaces]

/-- There are no nonzero cycles on the faces that contain `v₀`. -/
theorem eq_zero_of_starFaces {v₀ : α} {k : ℕ} {z : Finset α →₀ ℤ}
    (hz : ∀ s, z s ≠ 0 → s ∈ starFaces v₀ k) (hbd : bd ℤ z = 0) : z = 0 := by
  ext s
  by_contra hs
  have h1 := (mem_starFaces.1 (hz s hs)).2
  have h2 := bd_apply_eq z (s.erase v₀)
  rw [hbd, Finset.sum_eq_single v₀, Finset.insert_erase h1] at h2
  · have h3 : sgn ℤ s v₀ * (sgn ℤ s v₀ * z s) = 0 := by rw [← h2]; simp
    rw [← mul_assoc, sgn_sq, one_mul] at h3
    exact hs h3
  · intro v _ hv
    have h3 : z (insert v (s.erase v₀)) = 0 := by
      by_contra h
      have h4 := (mem_starFaces.1 (hz _ h)).2
      rcases Finset.mem_insert.1 h4 with h5 | h5
      · exact hv h5.symm
      · exact Finset.notMem_erase _ _ h5
    rw [h3, mul_zero]
  · intro h
    exact absurd (Finset.mem_compl.2 (Finset.notMem_erase v₀ s)) h

/-- The boundaries of the faces that contain `v₀` generate the group of all boundaries. -/
theorem relTorsion_starFaces (v₀ : α) (k : ℕ) :
    relTorsion (Set.univ : Set (Finset α)) (starFaces v₀ k) k = 1 := by
  rw [relTorsion, AddSubgroup.relIndex_eq_one]
  rintro _ ⟨c, hc, rfl⟩
  have hmem : ∀ (s : Finset α), s ∈ starFaces v₀ k → bdFace ℤ s ∈
      boundaryGroup (starFaces v₀ k : Set (Finset α)) := fun s hs =>
    ⟨Finsupp.single s 1, Finsupp.single_mem_supported ℤ 1 hs, bd_single_one ℤ s⟩
  change bd ℤ c ∈ _
  rw [bd_eq_sum (T := univ.filter fun s => #s = k + 1) (c := c) fun s hs => by
    simpa using ((supp_iff ℤ).1 hc s hs).2]
  refine sum_mem fun s hs => zsmul_mem ?_ _
  have hsc : #s = k + 1 := by simpa using hs
  by_cases hv : v₀ ∈ s
  · exact hmem s (mem_starFaces.2 ⟨hsc, hv⟩)
  · have h1 := bd_bdFace ℤ (insert v₀ s)
    rw [bdFace, Finset.sum_insert hv, Finset.erase_insert hv, map_add, map_smul, bd_single_one,
      map_sum] at h1
    have h2 : ∑ v ∈ s, bd ℤ (sgn ℤ (insert v₀ s) v • Finsupp.single ((insert v₀ s).erase v) 1) ∈
        boundaryGroup (starFaces v₀ k : Set (Finset α)) := by
      refine sum_mem fun v hvs => ?_
      rw [map_smul, bd_single_one]
      refine zsmul_mem (hmem _ (mem_starFaces.2 ⟨?_, ?_⟩)) _
      · rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hvs),
          Finset.card_insert_of_notMem hv, hsc]
        rfl
      · exact Finset.mem_erase.2 ⟨fun h => hv (h ▸ hvs), Finset.mem_insert_self _ _⟩
    have h3 : bdFace ℤ s = -(sgn ℤ (insert v₀ s) v₀ • ∑ v ∈ s, bd ℤ (sgn ℤ (insert v₀ s) v •
        Finsupp.single ((insert v₀ s).erase v) 1)) := by
      rw [← neg_eq_of_add_eq_zero_right h1, smul_neg, neg_neg, smul_smul, sgn_sq, one_smul]
    rw [h3]
    exact neg_mem (zsmul_mem h2 _)

/-! ### The determinant of the reduced Laplacian -/

/-- The rows of the reduced Laplacian: the faces with `k + 1` vertices that do not contain `v₀`. -/
abbrev cofaces (v₀ : α) (k : ℕ) : Finset (Finset α) :=
  facesFin (Set.univ : Set (Finset α)) (k + 1) \ starFaces v₀ k

theorem mem_cofaces {v₀ : α} {k : ℕ} {s : Finset α} :
    s ∈ cofaces v₀ k ↔ #s = k + 1 ∧ v₀ ∉ s := by
  rw [cofaces, Finset.mem_sdiff, mem_facesFin, mem_starFaces]
  simp only [Set.mem_univ, true_and]
  tauto

theorem card_cofaces (v₀ : α) (k : ℕ) :
    #(cofaces v₀ k) = (Fintype.card α - 1).choose (k + 1) := by
  have h1 : cofaces v₀ k = (univ.erase v₀).powersetCard (k + 1) := by
    ext s
    rw [mem_cofaces, Finset.mem_powersetCard, Finset.subset_erase]
    simp [and_comm]
  rw [h1, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ]

/-- The extension of a function on the rows by zero. -/
def extendRows {v₀ : α} {k : ℕ} (y : cofaces v₀ k → ℝ) (s : Finset α) : ℝ :=
  if h : s ∈ cofaces v₀ k then y ⟨s, h⟩ else 0

theorem extendRows_coe {v₀ : α} {k : ℕ} (y : cofaces v₀ k → ℝ) (s : cofaces v₀ k) :
    extendRows y s = y s := by
  rw [extendRows, dite_eq_left s.2]

theorem extendRows_eq_zero {v₀ : α} {k : ℕ} (y : cofaces v₀ k → ℝ) {s : Finset α}
    (hs : s ∉ cofaces v₀ k) : extendRows y s = 0 := dite_eq_right hs

/-- The reduced Laplacian of the simplex for the faces that contain `v₀`. -/
abbrev simplexReducedLaplacian (v₀ : α) (k : ℕ) :
    Matrix (cofaces v₀ k) (cofaces v₀ k) ℝ :=
  reducedLaplacian ℝ (Set.univ : Set (Finset α)) (starFaces v₀ k) k fun _ => 1

/-- The vertex weights `1`, except for `v₀`, which has the weight `0`. -/
def awayWeight (v₀ : α) (v : α) : ℝ := if v = v₀ then 0 else 1

/-- The reduced Laplacian is `1 + K`, where `K` is the up-Laplacian of the simplex on the vertices
different from `v₀`. -/
theorem simplexReducedLaplacian_mulVec (v₀ : α) (k : ℕ) (y : cofaces v₀ k → ℝ)
    (s : cofaces v₀ k) : (simplexReducedLaplacian v₀ k *ᵥ y) s =
      y s + vertexAdj (awayWeight v₀) (cobd (extendRows y)) s := by
  have hs := mem_cofaces.1 s.2
  have h1 : (simplexReducedLaplacian v₀ k *ᵥ y) s =
      ∑ t ∈ facesFin (Set.univ : Set (Finset α)) (k + 2),
        bdFace ℝ t (s : Finset α) * cobd (extendRows y) t := by
    rw [mulVec, dotProduct]
    simp only [reducedLaplacian, Matrix.of_apply, one_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← sum_bdFace_mul', Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (cofaces v₀ k)),
      ← Finset.sum_coe_sort (cofaces v₀ k)]
    · exact Finset.sum_congr rfl fun r _ => by rw [extendRows_coe, mul_assoc]
    · intro r _ hr
      rw [extendRows_eq_zero y hr, mul_zero, mul_zero]
  have h2 : ∑ t ∈ facesFin (Set.univ : Set (Finset α)) (k + 2),
      bdFace ℝ t (s : Finset α) * cobd (extendRows y) t =
      ∑ t, bdFace ℝ t (s : Finset α) * cobd (extendRows y) t := by
    refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
    have h3 : #t ≠ k + 2 := fun h => ht (mem_facesFin.2 ⟨Set.mem_univ _, h⟩)
    rw [show cobd (extendRows y) t = 0 from Finset.sum_eq_zero fun v hv => ?_, mul_zero]
    rw [extendRows_eq_zero y fun h => ?_, mul_zero]
    have h4 := (mem_cofaces.1 h).1
    rw [Finset.card_erase_of_mem hv] at h4
    omega
  have hv₀ : v₀ ∈ (s : Finset α)ᶜ := Finset.mem_compl.2 hs.2
  have h3 : cobd (extendRows y) (insert v₀ (s : Finset α)) =
      sgn ℝ (insert v₀ (s : Finset α)) v₀ * y s := by
    rw [cobd, Finset.sum_insert hs.2, Finset.erase_insert hs.2, extendRows_coe,
      Finset.sum_eq_zero, add_zero]
    intro v hv
    rw [extendRows_eq_zero y fun h => (mem_cofaces.1 h).2 ?_, mul_zero]
    exact Finset.mem_erase.2 ⟨fun h => hs.2 (h ▸ hv), Finset.mem_insert_self _ _⟩
  rw [h1, h2, sum_bdFace_mul, vertexAdj, ← Finset.add_sum_erase _ _ hv₀,
    ← Finset.add_sum_erase _ (fun v => sgn ℝ (insert v (s : Finset α)) v *
      (awayWeight v₀ v * cobd (extendRows y) (insert v (s : Finset α)))) hv₀, h3, ← mul_assoc,
    sgn_sq, one_mul]
  congr 1
  rw [awayWeight, ite_eq_left rfl, zero_mul, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [awayWeight, ite_eq_right (Finset.ne_of_mem_erase hv), one_mul]

/-- The eigenvalues of the reduced Laplacian of the simplex are `1` and `N`. -/
theorem eigenvalue_simplexReducedLaplacian {v₀ : α} {k : ℕ} {y : cofaces v₀ k → ℝ} {ν : ℝ}
    (hy : simplexReducedLaplacian v₀ k *ᵥ y = ν • y) (h0 : y ≠ 0) :
    ν = 1 ∨ ν = Fintype.card α := by
  set a := awayWeight v₀ with ha
  have hsum : ∑ v, a v = (Fintype.card α : ℝ) - 1 := by
    have h1 : ∀ v, a v = 1 - if v = v₀ then 1 else 0 := fun v => by
      rw [ha, awayWeight]; split_ifs <;> norm_num
    simp [h1]
  -- `K y = (ν - 1) y`
  have h1 : ∀ s : cofaces v₀ k, vertexAdj a (cobd (extendRows y)) s = (ν - 1) * y s := fun s => by
    have h2 := simplexReducedLaplacian_mulVec v₀ k y s
    rw [hy, Pi.smul_apply, smul_eq_mul] at h2
    linarith
  -- the coboundary of `K y` is `(N - 1) δ y`
  have h2 : ∀ t : Finset α, v₀ ∉ t → #t = k + 2 →
      cobd (vertexAdj a (cobd (extendRows y))) t = (ν - 1) * cobd (extendRows y) t := by
    intro t ht hc
    rw [cobd, cobd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have h3 : t.erase v ∈ cofaces v₀ k := mem_cofaces.2
      ⟨by rw [Finset.card_erase_of_mem hv, hc]; rfl, fun h => ht (Finset.mem_of_mem_erase h)⟩
    rw [h1 ⟨_, h3⟩, extendRows, dite_eq_left h3]
    ring
  have h3 : ∀ t : Finset α, v₀ ∉ t → #t = k + 2 →
      (ν - 1) * cobd (extendRows y) t = (Fintype.card α - 1) * cobd (extendRows y) t := by
    intro t ht hc
    rw [← h2 t ht hc, ← hsum, ← cobd_vertexAdj_add a (cobd (extendRows y)) t]
    have h4 : vertexAdj a (cobd (cobd (extendRows y))) t = 0 :=
      Finset.sum_eq_zero fun v _ => by rw [cobd_cobd, mul_zero, mul_zero]
    rw [h4, add_zero]
  obtain ⟨s, hs⟩ := Function.ne_iff.1 h0
  have h4 : (ν - 1) * ((ν - 1) * y s) = (Fintype.card α - 1) * ((ν - 1) * y s) := by
    rw [← h1 s, vertexAdj, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    by_cases hvv : v = v₀
    · rw [ha, awayWeight, ite_eq_left hvv]; ring
    · have h5 := h3 (insert v (s : Finset α)) (by
        rw [Finset.mem_insert, not_or]
        exact ⟨Ne.symm hvv, (mem_cofaces.1 s.2).2⟩) (by
        rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hv), (mem_cofaces.1 s.2).1])
      linear_combination (sgn ℝ (insert v (s : Finset α)) v * a v) * h5
  have h5 : (ν - 1) * (ν - Fintype.card α) * y s = 0 := by linear_combination h4
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h5).resolve_right hs) with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- The trace of the reduced Laplacian of the simplex. -/
theorem trace_simplexReducedLaplacian (v₀ : α) (k : ℕ) :
    (simplexReducedLaplacian v₀ k).trace =
      (Fintype.card α - 1).choose (k + 1) * ((Fintype.card α : ℝ) - (k + 1)) := by
  rw [Matrix.trace, ← card_cofaces v₀ k, ← nsmul_eq_mul, ← Fintype.card_coe, ← Finset.card_univ,
    ← Finset.sum_const]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs := (mem_cofaces.1 s.2).1
  have h1 : ∑ t ∈ facesFin (Set.univ : Set (Finset α)) (k + 2),
      1 * (bdFace ℝ t (s : Finset α) * bdFace ℝ t (s : Finset α)) =
      ∑ t, bdFace ℝ t (s : Finset α) * bdFace ℝ t (s : Finset α) := by
    simp only [one_mul]
    refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
    rw [bdFace_apply, Finset.sum_eq_zero, zero_mul]
    intro v hv
    refine ite_eq_right fun h => ht (mem_facesFin.2 ⟨Set.mem_univ _, ?_⟩)
    rw [← Finset.card_erase_add_one hv, h, hs]
  refine h1.trans ?_
  rw [sum_bdFace_mul ℝ (fun t => bdFace ℝ t (s : Finset α))]
  rw [Finset.sum_congr rfl fun v hv => by
    rw [bdFace_insert ℝ (Finset.mem_compl.1 hv), sgn_sq], Finset.sum_const, Finset.card_compl, hs,
    nsmul_eq_mul, mul_one, Nat.cast_sub (hs ▸ Finset.card_le_univ _)]
  push_cast
  ring

/-- **The determinant of the reduced Laplacian of the simplex** with `N` vertices, for the faces
that contain a fixed vertex, is `N ^ C(N - 2, d)`, where `d = k + 1`. -/
theorem det_reducedLaplacian_simplex (v₀ : α) (k : ℕ) :
    (simplexReducedLaplacian v₀ k).det =
      (Fintype.card α : ℝ) ^ (Fintype.card α - 2).choose (k + 1) := by
  classical
  have hM : (simplexReducedLaplacian v₀ k).IsHermitian := by
    ext s s'
    simp only [conjTranspose_apply, reducedLaplacian, Matrix.of_apply, star_trivial]
    exact Finset.sum_congr rfl fun t _ => by ring
  set N : ℝ := (Fintype.card α : ℝ) with hN
  have h1 : ∀ i, hM.eigenvalues i = 1 ∨ hM.eigenvalues i = N := fun i => by
    refine eigenvalue_simplexReducedLaplacian (hM.mulVec_eigenvectorBasis i) fun h => ?_
    have h2 := hM.eigenvectorBasis.orthonormal.ne_zero i
    exact h2 (by ext s; exact congrFun h s)
  set r := #(univ.filter fun i => hM.eigenvalues i = N) with hr
  have h2 : (simplexReducedLaplacian v₀ k).det = N ^ r := by
    rw [hM.det_eq_prod_eigenvalues, hr, ← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [h]; rfl
    · rw [(h1 i).resolve_right h]; rfl
  have h3 : (simplexReducedLaplacian v₀ k).trace = #(cofaces v₀ k) + r * (N - 1) := by
    rw [hM.trace_eq_sum_eigenvalues, hr, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter,
      ← Fintype.card_coe, ← Finset.card_univ, Finset.card_eq_sum_ones, Nat.cast_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [h]; simp
    · rw [(h1 i).resolve_right h]; simp
  rw [trace_simplexReducedLaplacian, card_cofaces] at h3
  have hN1 : 1 ≤ Fintype.card α := Fintype.card_pos_iff.2 ⟨v₀⟩
  rcases hN1.eq_or_lt with h4 | h4
  · -- one vertex: there are no rows
    have h5 : IsEmpty (cofaces v₀ k) := by
      rw [← Fintype.card_eq_zero_iff, Fintype.card_coe, card_cofaces, ← h4]
      simp
    rw [Matrix.det_isEmpty, ← h4]
    simp
  · have h5 : r = (Fintype.card α - 2).choose (k + 1) := by
      have h6 := Nat.choose_mul_succ_eq (Fintype.card α - 2) (k + 1)
      have h7 : Fintype.card α - 2 + 1 = Fintype.card α - 1 := by omega
      rw [h7] at h6
      have h8 : (N - 1) * r = (N - 1) * ((Fintype.card α - 2).choose (k + 1) : ℕ) := by
        have h9 : ((Fintype.card α - 2).choose (k + 1) : ℝ) * (N - 1) =
            (Fintype.card α - 1).choose (k + 1) * (N - 1 - (k + 1)) := by
          rcases le_or_gt (k + 1) (Fintype.card α - 1) with h10 | h10
          · have h11 := congrArg (Nat.cast : ℕ → ℝ) h6
            push_cast [Nat.cast_sub h10, Nat.cast_sub hN1] at h11
            exact h11
          · rw [Nat.choose_eq_zero_of_lt h10, Nat.choose_eq_zero_of_lt (by omega)]
            simp
        linarith
      have h9 : N - 1 ≠ 0 := by
        have : (1 : ℝ) < N := by rw [hN]; exact_mod_cast h4
        linarith
      exact_mod_cast mul_left_cancel₀ h9 h8
    rw [h2, h5]

/-- **Kalai's formula** (G. Kalai, *Enumeration of ℚ-acyclic simplicial complexes*, 1983), with
`d = k + 1`: for a set `α` with `N ≥ 1` elements,
`∑_T |H̃_{d-1}(T; ℤ)|² = N ^ C(N - 2, d)`, where the sum is over the `d`-dimensional spanning trees
`T` of the simplex with the vertex set `α`. A tree `T` is given by its faces of dimension `d`, and
`skeletonWith` adds all faces of smaller dimension. -/
theorem sum_sq_card_redHom_simplex [Nonempty α] (k : ℕ) :
    ∑ T ∈ spanningTrees (Set.univ : Set (Finset α)) k,
      Nat.card (RedHom ℤ (skeletonWith Set.univ T k) k) ^ 2 =
        Fintype.card α ^ (Fintype.card α - 2).choose (k + 1) := by
  obtain ⟨v₀⟩ := ‹Nonempty α›
  have h1 := det_reducedLaplacian ℝ (S := (Set.univ : Set (Finset α))) isLowerSet_univ (k := k)
    (U := starFaces v₀ k) (fun u hu => ⟨Set.mem_univ _, (mem_starFaces.1 hu).1⟩)
    (fun z hz hbd => eq_zero_of_starFaces hz hbd) fun _ => 1
  rw [det_reducedLaplacian_simplex, relTorsion_starFaces] at h1
  simp only [Finset.prod_const_one, one_mul, Nat.cast_one, one_pow] at h1
  exact_mod_cast h1.symm

end TopComb.Laplacian
