module

public import TopComb.FairDivision.Pseudomanifold

@[expose] public section

/-!
# Bapat's colorful Sperner lemma, with the count of `(d+1)!`

Let `T` be a finite triangulation of the standard simplex `Δ_d ⊂ ℝ^{d+1}` and let
`c₀, …, c_d` be `d + 1` Sperner labelings of `T`. Bapat's theorem (R. B. Bapat, *A constructive
proof of a permutation-based generalization of Sperner's lemma*, Math. Programming 44 (1989))
gives at least `(d+1)!` pairs of a facet `σ` and an ordering `v₀, …, v_d` of its vertices such
that `{c₀(v₀), …, c_d(v_d)}` is the set of all colors (`factorial_le_ncard_colorful`).

The proof is the oriented one. An ordering `w` of a facet has the sign `ε(w)` of the determinant
of its vertex coordinates. For a map `g` from the vertices to `ℝ^{d+1}` with constant coordinate
sum `s` and `g(v)_a = 0` whenever `v_a = 0`,
`∑_w ε(w) det[g(w₀), …, g(w_d)] = (d+1)! s^{d+1}` (`sum_sign_mul_det`): replace the first column
by the sum of all columns, expand, pair the two facets on an interior ridge (their apexes lie on
opposite sides of the ridge), and recurse on the triangulation of the facet `x₀ = 0`. Applied to
the sums `g_S = ∑_{j ∈ S} e_{c_j}` over subsets `S` of the labelings, inclusion–exclusion over
`S` turns these determinants into `(d+1)!` times the signed count of colorful orderings, so that
this count is `∑_S (-1)^{d+1-|S|} |S|^{d+1} = (d+1)!` (`sum_sign_mul_colorDet`). Each colorful
ordering contributes `±1`. This signed form is the version of Bapat's theorem stated by Meunier and Su
(arXiv:1801.02044, §4).
-/

noncomputable section

-- The fair-division library uses Mathlib's set-valued standard simplex.
-- Mathlib deprecates `stdSimplex` for the bundled `StdSimplex`, which has a different type.
set_option linter.deprecated false

open Set Finset Matrix Geometry
open scoped BigOperators

namespace TopComb.FairDivision

section Algebra

/-- **Inclusion–exclusion for surjections.** The alternating sum over subsets `S` of the sums
over maps into `S` is the sum over permutations. -/
theorem sum_powerset_sum_piFinset {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (F : (α → α) → R) :
    ∑ S ∈ (Finset.univ : Finset α).powerset, (-1 : R) ^ (Fintype.card α - S.card) *
      ∑ φ ∈ Fintype.piFinset (fun _ => S), F φ = ∑ σ : Equiv.Perm α, F σ := by
  -- the alternating sum over the supersets of a set
  have hsup : ∀ A : Finset α,
      ∑ S ∈ (Finset.univ : Finset α).powerset with A ⊆ S, (-1 : R) ^ (Fintype.card α - S.card) =
        if A = Finset.univ then 1 else 0 := by
    intro A
    have h := congrArg (Int.cast : ℤ → R) (Finset.sum_powerset_neg_one_pow_card (x := Aᶜ))
    push_cast at h
    have h' : ∑ S ∈ (Finset.univ : Finset α).powerset with A ⊆ S,
        (-1 : R) ^ (Fintype.card α - S.card) = ∑ U ∈ Aᶜ.powerset, (-1 : R) ^ U.card := by
      refine Finset.sum_nbij' (fun S => Sᶜ) (fun U => Uᶜ) ?_ ?_ ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS
        simpa using Finset.compl_subset_compl.mpr hS.2
      · intro U hU
        simp only [Finset.mem_powerset] at hU
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
        simpa using Finset.compl_subset_compl.mpr hU
      · intro S _; simp
      · intro U _; simp
      · intro S _
        rw [Finset.card_compl]
    rw [h', h]
    by_cases hA : A = Finset.univ
    · simp [hA]
    · rw [if_neg hA, if_neg (fun h0 => hA (Finset.compl_eq_empty_iff A |>.mp h0))]
  calc ∑ S ∈ (Finset.univ : Finset α).powerset, (-1 : R) ^ (Fintype.card α - S.card) *
        ∑ φ ∈ Fintype.piFinset (fun _ => S), F φ
      = ∑ S ∈ (Finset.univ : Finset α).powerset, ∑ φ : α → α,
          if Finset.univ.image φ ⊆ S then (-1 : R) ^ (Fintype.card α - S.card) * F φ else 0 := by
        refine Finset.sum_congr rfl (fun S _ => ?_)
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext φ
        simp [Fintype.mem_piFinset, Finset.image_subset_iff]
    _ = ∑ φ : α → α, F φ * ∑ S ∈ (Finset.univ : Finset α).powerset with
          Finset.univ.image φ ⊆ S, (-1 : R) ^ (Fintype.card α - S.card) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun φ _ => ?_)
        rw [Finset.mul_sum, Finset.sum_filter]
        exact Finset.sum_congr rfl (fun S _ => by split_ifs <;> ring)
    _ = ∑ φ ∈ (Finset.univ : Finset (α → α)) with Finset.univ.image φ = Finset.univ, F φ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun φ _ => ?_)
        rw [hsup]
        split_ifs <;> simp
    _ = ∑ σ : Equiv.Perm α, F σ := by
        have hbij : ∀ φ : α → α, Finset.univ.image φ = Finset.univ ↔ Function.Bijective φ := by
          intro φ
          rw [← Finite.injective_iff_bijective, Finite.injective_iff_surjective,
            ← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ,
            Set.range_eq_univ]
        symm
        refine Finset.sum_bij' (fun σ _ => ⇑σ)
          (fun φ hφ => Equiv.ofBijective φ ((hbij φ).mp (Finset.mem_filter.mp hφ).2)) ?_ ?_ ?_ ?_ ?_
        · intro σ _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (hbij σ).mpr σ.bijective
        · intro _ _; exact Finset.mem_univ _
        · intro σ _; ext; rfl
        · intro φ _; rfl
        · intro σ _; rfl

/-- `∑_S (-1)^{m-|S|} |S|^m = m!`: the number of surjections of an `m`-element set onto
itself. -/
theorem sum_powerset_neg_one_pow_mul_card_pow {α : Type*} [Fintype α] [DecidableEq α] :
    ∑ S ∈ (Finset.univ : Finset α).powerset,
      (-1 : ℝ) ^ (Fintype.card α - S.card) * (S.card : ℝ) ^ Fintype.card α =
      (Fintype.card α).factorial := by
  have h := sum_powerset_sum_piFinset (α := α) (R := ℝ) (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_perm,
    Fintype.card_piFinset, Finset.prod_const] at h
  rw [← h]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  push_cast
  ring

end Algebra

section Orderings

variable {n : ℕ}

/-- The orderings of the facets of `T`: injective tuples of `n + 1` points whose image is a
face. -/
def facetOrderings (T : SimplicialComplex ℝ (Fin (n + 1) → ℝ)) :
    Set (Fin (n + 1) → Fin (n + 1) → ℝ) :=
  {w | Function.Injective w ∧ Finset.univ.image w ∈ T.faces}

/-- The sign of an ordered tuple of points: the sign of the determinant of their coordinates. -/
def orientation (w : Fin (n + 1) → Fin (n + 1) → ℝ) : ℝ :=
  (SignType.sign (Matrix.of w).det : ℝ)

theorem mem_vertices_of_mem_face {T : SimplicialComplex ℝ (Fin (n + 1) → ℝ)}
    {s : Finset (Fin (n + 1) → ℝ)} (hs : s ∈ T.faces) {v : Fin (n + 1) → ℝ} (hv : v ∈ s) :
    v ∈ T.vertices :=
  SimplicialComplex.mem_vertices.mpr
    (T.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v))

theorem finite_facetOrderings {T : SimplicialComplex ℝ (Fin (n + 1) → ℝ)}
    (hfin : T.faces.Finite) : (facetOrderings T).Finite := by
  have hV : (⋃ s ∈ T.faces, (s : Set (Fin (n + 1) → ℝ))).Finite :=
    hfin.biUnion (fun s _ => s.finite_toSet)
  refine (Set.Finite.pi' (t := fun _ => ⋃ s ∈ T.faces, (s : Set (Fin (n + 1) → ℝ)))
    (fun _ => hV)).subset ?_
  rintro w ⟨-, hw⟩ i
  exact Set.mem_biUnion hw (by simp)

/-- The finite set of facet orderings. -/
def facetOrderingsFinset (T : SimplicialComplex ℝ (Fin (n + 1) → ℝ)) (hfin : T.faces.Finite) :
    Finset (Fin (n + 1) → Fin (n + 1) → ℝ) :=
  (finite_facetOrderings hfin).toFinset

theorem mem_facetOrderingsFinset {T : SimplicialComplex ℝ (Fin (n + 1) → ℝ)}
    {hfin : T.faces.Finite} {w : Fin (n + 1) → Fin (n + 1) → ℝ} :
    w ∈ facetOrderingsFinset T hfin ↔
      Function.Injective w ∧ Finset.univ.image w ∈ T.faces := by
  simp [facetOrderingsFinset, facetOrderings]

theorem image_comp_perm {β : Type*} [DecidableEq β] (w : Fin (n + 1) → β)
    (τ : Equiv.Perm (Fin (n + 1))) :
    Finset.univ.image (w ∘ τ) = Finset.univ.image w := by
  rw [← Finset.image_image, Finset.image_univ_equiv]

/-- Reordering the vertices permutes the facet orderings. -/
theorem sum_facetOrderings_comp_perm {T : SimplicialComplex ℝ (Fin (n + 1) → ℝ)}
    (hfin : T.faces.Finite) (τ : Equiv.Perm (Fin (n + 1)))
    (F : (Fin (n + 1) → Fin (n + 1) → ℝ) → ℝ) :
    ∑ w ∈ facetOrderingsFinset T hfin, F (w ∘ τ) = ∑ w ∈ facetOrderingsFinset T hfin, F w := by
  refine Finset.sum_nbij' (· ∘ τ) (· ∘ ⇑τ⁻¹) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro w hw
    rw [mem_facetOrderingsFinset] at hw ⊢
    exact ⟨hw.1.comp τ.injective, by rw [image_comp_perm]; exact hw.2⟩
  · intro w hw
    rw [mem_facetOrderingsFinset] at hw ⊢
    exact ⟨hw.1.comp (τ⁻¹).injective, by rw [image_comp_perm]; exact hw.2⟩
  · intro w _; ext1 i; simp
  · intro w _; ext1 i; simp

theorem det_comp_perm (w : Fin (n + 1) → Fin (n + 1) → ℝ) (τ : Equiv.Perm (Fin (n + 1))) :
    (Matrix.of (w ∘ τ)).det = (Equiv.Perm.sign τ : ℝ) * (Matrix.of w).det := by
  have := Matrix.det_permute τ (Matrix.of w)
  rw [← this]
  rfl

theorem orientation_comp_perm (w : Fin (n + 1) → Fin (n + 1) → ℝ)
    (τ : Equiv.Perm (Fin (n + 1))) :
    orientation (w ∘ τ) = (Equiv.Perm.sign τ : ℝ) * orientation w := by
  unfold orientation
  rw [det_comp_perm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h, Left.sign_neg]

theorem det_ne_zero_of_mem_facetOrderings {T : SimplicialComplex ℝ (Fin (n + 1) → ℝ)}
    (hspace : T.space = stdSimplex ℝ (Fin (n + 1))) {w : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hw : w ∈ facetOrderings T) : (Matrix.of w).det ≠ 0 := by
  classical
  obtain ⟨hinj, hface⟩ := hw
  have hli := linearIndependent_face hspace hface
  let f : Fin (n + 1) → (Finset.univ.image w : Finset _) :=
    fun k => ⟨w k, Finset.mem_image_of_mem w (Finset.mem_univ k)⟩
  have hf : Function.Injective f := fun a b h => hinj (congrArg Subtype.val h)
  have hli' : LinearIndependent ℝ w := hli.comp f hf
  have hunit : IsUnit (Matrix.of w) := Matrix.linearIndependent_row_iff_isUnit.mp hli'
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero

theorem orientation_mul_self {T : SimplicialComplex ℝ (Fin (n + 1) → ℝ)}
    (hspace : T.space = stdSimplex ℝ (Fin (n + 1))) {w : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hw : w ∈ facetOrderings T) : orientation w * orientation w = 1 := by
  unfold orientation
  rcases lt_or_gt_of_ne (det_ne_zero_of_mem_facetOrderings hspace hw) with h | h
  · simp [sign_neg h]
  · simp [sign_pos h]

theorem abs_orientation_le (w : Fin (n + 1) → Fin (n + 1) → ℝ) : |orientation w| ≤ 1 := by
  unfold orientation
  rcases lt_trichotomy (Matrix.of w).det 0 with h | h | h
  · simp [sign_neg h]
  · simp [h]
  · simp [sign_pos h]

end Orderings

section Ridge

variable {n : ℕ} {T : SimplicialComplex ℝ (Fin (n + 2) → ℝ)}

theorem image_cons {β : Type*} [DecidableEq β] (x : β) (r : Fin (n + 1) → β) :
    Finset.univ.image (Fin.cons x r : Fin (n + 2) → β) = insert x (Finset.univ.image r) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Fin.exists_fin_succ,
    Fin.cons_zero, Fin.cons_succ]
  exact or_congr eq_comm Iff.rfl

/-- The determinant of `(x, r₀, …, r_n)` as a linear function of the first row `x`. -/
def firstRowDet (r : Fin (n + 1) → Fin (n + 2) → ℝ) : (Fin (n + 2) → ℝ) →ₗ[ℝ] ℝ :=
  (Matrix.detRowAlternating (n := Fin (n + 2)) (R := ℝ)).toMultilinearMap.toLinearMap
    (Fin.cons 0 r) 0

theorem firstRowDet_apply (r : Fin (n + 1) → Fin (n + 2) → ℝ) (x : Fin (n + 2) → ℝ) :
    firstRowDet r x = (Matrix.of (Fin.cons x r : Fin (n + 2) → Fin (n + 2) → ℝ)).det := by
  simp only [firstRowDet, MultilinearMap.toLinearMap_apply, Fin.update_cons_zero]
  rfl

theorem firstRowDet_self (r : Fin (n + 1) → Fin (n + 2) → ℝ) (k : Fin (n + 1)) :
    firstRowDet r (r k) = 0 := by
  rw [firstRowDet_apply]
  refine Matrix.det_zero_of_row_eq (i := 0) (j := k.succ) (Fin.succ_ne_zero k).symm ?_
  show (Fin.cons (r k) r : Fin (n + 2) → Fin (n + 2) → ℝ) 0 =
    (Fin.cons (r k) r : Fin (n + 2) → Fin (n + 2) → ℝ) k.succ
  simp

theorem cons_mem_facetOrderings {r : Fin (n + 1) → Fin (n + 2) → ℝ} {x : Fin (n + 2) → ℝ} :
    (Fin.cons x r : Fin (n + 2) → Fin (n + 2) → ℝ) ∈ facetOrderings T ↔
      x ∉ Finset.univ.image r ∧ Function.Injective r ∧
        insert x (Finset.univ.image r) ∈ T.faces := by
  simp only [facetOrderings, Set.mem_setOf_eq, Fin.cons_injective_iff, image_cons,
    Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range, and_assoc]

theorem ridge_mem_faces {r : Fin (n + 1) → Fin (n + 2) → ℝ} {x : Fin (n + 2) → ℝ}
    (hx : (Fin.cons x r : Fin (n + 2) → Fin (n + 2) → ℝ) ∈ facetOrderings T) :
    Finset.univ.image r ∈ T.faces ∧ (Finset.univ.image r).card = n + 1 := by
  obtain ⟨-, hr, hface⟩ := cons_mem_facetOrderings.mp hx
  refine ⟨T.down_closed hface (Finset.subset_insert _ _) (Finset.univ_nonempty.image r), ?_⟩
  rw [Finset.card_image_of_injective _ hr, Finset.card_univ, Fintype.card_fin]

/-- **Two facets on a ridge have opposite orientations.** -/
theorem det_cons_mul_det_cons_neg (hspace : T.space = stdSimplex ℝ (Fin (n + 2)))
    {r : Fin (n + 1) → Fin (n + 2) → ℝ} {x y : Fin (n + 2) → ℝ} (hxy : x ≠ y)
    (hx : (Fin.cons x r : Fin (n + 2) → Fin (n + 2) → ℝ) ∈ facetOrderings T)
    (hy : (Fin.cons y r : Fin (n + 2) → Fin (n + 2) → ℝ) ∈ facetOrderings T) :
    (Matrix.of (Fin.cons x r : Fin (n + 2) → Fin (n + 2) → ℝ)).det *
      (Matrix.of (Fin.cons y r : Fin (n + 2) → Fin (n + 2) → ℝ)).det < 0 := by
  have hx0 := det_ne_zero_of_mem_facetOrderings hspace hx
  have hy0 := det_ne_zero_of_mem_facetOrderings hspace hy
  obtain ⟨hxρ, hr, hxface⟩ := cons_mem_facetOrderings.mp hx
  obtain ⟨hyρ, -, hyface⟩ := cons_mem_facetOrderings.mp hy
  obtain ⟨hρ, hρcard⟩ := ridge_mem_faces hx
  set ρ := Finset.univ.image r with hρdef
  have hcard : ∀ z ∉ ρ, (insert z ρ).card = n + 2 := fun z hz => by
    rw [Finset.card_insert_of_notMem hz, hρcard]
  have hχρ : ∀ v ∈ ρ, firstRowDet r v = 0 := by
    intro v hv
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hv
    exact firstRowDet_self r k
  have key : ∀ χ : (Fin (n + 2) → ℝ) →ₗ[ℝ] ℝ, (∀ v ∈ ρ, χ v = 0) → 0 < χ x → 0 < χ y → False := by
    intro χ hχ hχx hχy
    have heq := eq_of_same_side hspace hρ hρcard
      ⟨hxface, Finset.subset_insert _ _, hcard x hxρ⟩
      ⟨hyface, Finset.subset_insert _ _, hcard y hyρ⟩
      χ hχ ⟨x, Finset.mem_insert_self _ _, hxρ, hχx⟩ ⟨y, Finset.mem_insert_self _ _, hyρ, hχy⟩
    have hxmem : x ∈ insert y ρ := heq ▸ Finset.mem_insert_self x ρ
    rcases Finset.mem_insert.mp hxmem with h | h
    · exact hxy h
    · exact hxρ h
  rw [← firstRowDet_apply] at hx0 hy0
  rw [← firstRowDet_apply, ← firstRowDet_apply]
  by_contra hle
  push Not at hle
  rcases lt_or_gt_of_ne hx0 with hxn | hxp
  · have hyn : firstRowDet r y < 0 := by
      rcases lt_or_gt_of_ne hy0 with h | h
      · exact h
      · nlinarith
    exact key (-firstRowDet r) (fun v hv => by simp [hχρ v hv]) (by simpa using hxn)
      (by simpa using hyn)
  · have hyp : 0 < firstRowDet r y := by
      rcases lt_or_gt_of_ne hy0 with h | h
      · nlinarith
      · exact h
    exact key (firstRowDet r) hχρ hxp hyp

/-- **At most two facets on a ridge**, in the form used for the pairing. -/
theorem eq_of_three_apexes (hspace : T.space = stdSimplex ℝ (Fin (n + 2)))
    {r : Fin (n + 1) → Fin (n + 2) → ℝ} {x y z : Fin (n + 2) → ℝ}
    (hx : (Fin.cons x r : Fin (n + 2) → Fin (n + 2) → ℝ) ∈ facetOrderings T)
    (hy : (Fin.cons y r : Fin (n + 2) → Fin (n + 2) → ℝ) ∈ facetOrderings T)
    (hz : (Fin.cons z r : Fin (n + 2) → Fin (n + 2) → ℝ) ∈ facetOrderings T)
    (hxy : x ≠ y) (hyz : y ≠ z) : x = z := by
  by_contra hxz
  have h1 := det_cons_mul_det_cons_neg hspace hxy hx hy
  have h2 := det_cons_mul_det_cons_neg hspace hyz hy hz
  have h3 := det_cons_mul_det_cons_neg hspace hxz hx hz
  set a := (Matrix.of (Fin.cons x r : Fin (n + 2) → Fin (n + 2) → ℝ)).det
  set b := (Matrix.of (Fin.cons y r : Fin (n + 2) → Fin (n + 2) → ℝ)).det
  set c := (Matrix.of (Fin.cons z r : Fin (n + 2) → Fin (n + 2) → ℝ)).det
  have h12 : 0 < (a * b) * (b * c) := mul_pos_of_neg_of_neg h1 h2
  have h123 : (a * b) * (b * c) * (a * c) < 0 := mul_neg_of_pos_of_neg h12 h3
  have hsq : 0 ≤ (a * b) * (b * c) * (a * c) := by
    have : (a * b) * (b * c) * (a * c) = (a * b * c) ^ 2 := by ring
    rw [this]; positivity
  linarith

/-- **A ridge in only one facet is a boundary ridge.** -/
theorem isBoundaryRidge_of_unique {r : Fin (n + 1) → Fin (n + 2) → ℝ} {x : Fin (n + 2) → ℝ}
    (hx : (Fin.cons x r : Fin (n + 2) → Fin (n + 2) → ℝ) ∈ facetOrderings T)
    (huniq : ∀ y, (Fin.cons y r : Fin (n + 2) → Fin (n + 2) → ℝ) ∈ facetOrderings T → y = x) :
    T.toPreAbstractSimplicialComplex.IsBoundaryRidge (n + 1) (Finset.univ.image r) := by
  obtain ⟨hρ, hρcard⟩ := ridge_mem_faces hx
  obtain ⟨hxρ, hr, hxface⟩ := cons_mem_facetOrderings.mp hx
  refine PreAbstractSimplicialComplex.isBoundaryRidge_iff.mpr
    ⟨PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨hρ, hρcard⟩,
      Set.encard_eq_one.mpr ⟨insert x (Finset.univ.image r), ?_⟩⟩
  ext σ
  rw [PreAbstractSimplicialComplex.mem_incidentFacets_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hσ, hρσ, hσcard⟩
    change σ ∈ T.faces at hσ
    obtain ⟨a, ha, rfl⟩ := exists_apex hρσ (by omega)
    have hmem : (Fin.cons a r : Fin (n + 2) → Fin (n + 2) → ℝ) ∈ facetOrderings T :=
      cons_mem_facetOrderings.mpr ⟨ha, hr, hσ⟩
    rw [huniq a hmem]
  · rintro rfl
    refine ⟨hxface, Finset.subset_insert _ _, ?_⟩
    rw [Finset.card_insert_of_notMem hxρ, hρcard]

/-- On the facet `x₀ = 0`, the determinant of a facet ordering `(x, r)` is `x₀` times the
determinant of the ridge in the coordinates of that facet. -/
theorem det_cons_of_coord_zero {r : Fin (n + 1) → Fin (n + 2) → ℝ} (hr : ∀ k, r k 0 = 0)
    (x : Fin (n + 2) → ℝ) :
    (Matrix.of (Fin.cons x r : Fin (n + 2) → Fin (n + 2) → ℝ)).det =
      x 0 * (Matrix.of fun k => coordDrop n 0 (r k)).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hz : ∑ i : Fin (n + 1), (-1 : ℝ) ^ (i.succ : ℕ) *
      Matrix.of (Fin.cons x r : Fin (n + 2) → Fin (n + 2) → ℝ) i.succ 0 *
      ((Matrix.of (Fin.cons x r : Fin (n + 2) → Fin (n + 2) → ℝ)).submatrix i.succ.succAbove
        Fin.succ).det = 0 :=
    Finset.sum_eq_zero (fun i _ => by simp [hr i])
  rw [hz, add_zero]
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.of_apply, Fin.cons_zero,
    Fin.succAbove_zero]
  congr 2

theorem coord_pos_of_cons (hspace : T.space = stdSimplex ℝ (Fin (n + 2)))
    {r : Fin (n + 1) → Fin (n + 2) → ℝ} (hr : ∀ k, r k 0 = 0) {x : Fin (n + 2) → ℝ}
    (hx : (Fin.cons x r : Fin (n + 2) → Fin (n + 2) → ℝ) ∈ facetOrderings T) : 0 < x 0 := by
  have h0 := det_ne_zero_of_mem_facetOrderings hspace hx
  rw [det_cons_of_coord_zero hr] at h0
  have hface := (cons_mem_facetOrderings.mp hx).2.2
  have hnn := (mem_stdSimplex_of_mem_face hspace hface (Finset.mem_insert_self x _)).1 0
  exact lt_of_le_of_ne hnn (fun h => h0 (by rw [← h, zero_mul]))

/-- A ridge on the facet `x₀ = 0` has only one apex. -/
theorem eq_of_coord_zero (hspace : T.space = stdSimplex ℝ (Fin (n + 2)))
    {r : Fin (n + 1) → Fin (n + 2) → ℝ} (hr : ∀ k, r k 0 = 0) {x y : Fin (n + 2) → ℝ}
    (hx : (Fin.cons x r : Fin (n + 2) → Fin (n + 2) → ℝ) ∈ facetOrderings T)
    (hy : (Fin.cons y r : Fin (n + 2) → Fin (n + 2) → ℝ) ∈ facetOrderings T) : y = x := by
  by_contra hne
  have h := det_cons_mul_det_cons_neg hspace (Ne.symm hne) hx hy
  rw [det_cons_of_coord_zero hr, det_cons_of_coord_zero hr] at h
  have hx0 := coord_pos_of_cons hspace hr hx
  have hy0 := coord_pos_of_cons hspace hr hy
  have : 0 ≤ x 0 * (Matrix.of fun k => coordDrop n 0 (r k)).det *
      (y 0 * (Matrix.of fun k => coordDrop n 0 (r k)).det) := by
    have e : x 0 * (Matrix.of fun k => coordDrop n 0 (r k)).det *
        (y 0 * (Matrix.of fun k => coordDrop n 0 (r k)).det) =
        (x 0 * y 0) * (Matrix.of fun k => coordDrop n 0 (r k)).det ^ 2 := by ring
    rw [e]; positivity
  linarith

end Ridge

section Stokes

variable {n : ℕ}

/-- The determinant of the coordinates `1, …, n + 1` of `g` along a tuple of `n + 1` points. -/
def tailDet (g : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ) (r : Fin (n + 1) → Fin (n + 2) → ℝ) : ℝ :=
  (Matrix.of fun k a => g (r k) a.succ).det

/-- Replacing the first column by the sum of all columns and expanding along it. -/
theorem det_eq_sum_tailDet (g : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ)
    (w : Fin (n + 2) → Fin (n + 2) → ℝ) (s : ℝ) (hs : ∀ k, ∑ a, g (w k) a = s) :
    (Matrix.of fun k => g (w k)).det =
      s * ∑ j : Fin (n + 2), (-1 : ℝ) ^ (j : ℕ) * tailDet g (w ∘ j.succAbove) := by
  set M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := Matrix.of fun k => g (w k) with hM
  have h1 := Matrix.det_updateRow_sum Mᵀ 0 (fun _ => (1 : ℝ))
  have hrow : (∑ k, (fun _ => (1 : ℝ)) k • Mᵀ k) = fun _ => s := by
    ext i
    simp only [one_smul]
    show (∑ x : Fin (n + 2), ((fun j => g (w j) x) : Fin (n + 2) → ℝ)) i = s
    rw [Finset.sum_apply]
    exact hs i
  rw [hrow, one_smul, Matrix.det_transpose] at h1
  rw [← h1, Matrix.det_succ_row_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hsub : (Mᵀ.updateRow 0 (fun _ => s)).submatrix Fin.succ j.succAbove =
      (Matrix.of fun k a => g ((w ∘ j.succAbove) k) a.succ)ᵀ := by
    ext a k
    simp [hM]
  rw [hsub, Matrix.det_transpose, Matrix.updateRow_self]
  unfold tailDet
  ring

theorem sign_add_sign_of_mul_neg {a b : ℝ} (h : a * b < 0) :
    (SignType.sign a : ℝ) + (SignType.sign b : ℝ) = 0 := by
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul h.ne) with ha | ha
  · have hb : 0 < b := by nlinarith
    simp [sign_neg ha, sign_pos hb]
  · have hb : b < 0 := by nlinarith
    simp [sign_neg hb, sign_pos ha]

variable {T : SimplicialComplex ℝ (Fin (n + 2) → ℝ)}

/-- Each term of the expansion contributes the same after reordering the vertices. -/
theorem sum_tailDet_succAbove (hfin : T.faces.Finite) (g : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ)
    (j : Fin (n + 2)) :
    ∑ w ∈ facetOrderingsFinset T hfin,
        orientation w * ((-1 : ℝ) ^ (j : ℕ) * tailDet g (w ∘ j.succAbove)) =
      ∑ w ∈ facetOrderingsFinset T hfin, orientation w * tailDet g (Fin.tail w) := by
  rw [← sum_facetOrderings_comp_perm hfin j.cycleRange]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  have h1 : (w ∘ j.cycleRange) ∘ j.succAbove = Fin.tail w := by
    ext1 k
    simp [Fin.cycleRange_succAbove, Fin.tail]
  rw [h1, orientation_comp_perm, Fin.sign_cycleRange]
  have h2 : ((-1 : ℝ) ^ (j : ℕ)) * ((-1 : ℝ) ^ (j : ℕ)) = 1 := by
    rw [← mul_pow]; simp
  push_cast
  linear_combination (orientation w * tailDet g (Fin.tail w)) * h2

/-- **Interior ridges cancel.** In the sum over facet orderings, the orderings whose last
`n + 1` vertices span a ridge not in the facet `x₀ = 0` contribute nothing: an interior ridge
lies in two facets of opposite orientations, and a boundary ridge in another facet `x_c = 0` makes
the coordinate `c` of `g` vanish. -/
theorem sum_tailDet_eq_sum_filter (hfin : T.faces.Finite)
    (hspace : T.space = stdSimplex ℝ (Fin (n + 2))) (g : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ)
    (hsupp : ∀ v ∈ T.vertices, ∀ a, v a = 0 → g v a = 0) :
    ∑ w ∈ facetOrderingsFinset T hfin, orientation w * tailDet g (Fin.tail w) =
      ∑ w ∈ facetOrderingsFinset T hfin with ∀ k : Fin (n + 1), w k.succ 0 = 0,
        orientation w * tailDet g (Fin.tail w) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (facetOrderingsFinset T hfin)
    (fun w => ∀ k : Fin (n + 1), w k.succ 0 = 0), add_eq_left]
  set f : (Fin (n + 2) → Fin (n + 2) → ℝ) → ℝ := fun w => orientation w * tailDet g (Fin.tail w)
    with hf
  -- the other apex of the ridge, if any
  let P : (Fin (n + 2) → Fin (n + 2) → ℝ) → Prop := fun w =>
    ∃ y, y ≠ w 0 ∧ (Fin.cons y (Fin.tail w) : Fin (n + 2) → Fin (n + 2) → ℝ) ∈ facetOrderings T
  let ι : (Fin (n + 2) → Fin (n + 2) → ℝ) → (Fin (n + 2) → Fin (n + 2) → ℝ) := fun w =>
    if h : P w then Fin.cons h.choose (Fin.tail w) else w
  have hself : ∀ w ∈ facetOrderingsFinset T hfin,
      (Fin.cons (w 0) (Fin.tail w) : Fin (n + 2) → Fin (n + 2) → ℝ) ∈ facetOrderings T := by
    intro w hw
    rw [Fin.cons_self_tail]
    exact mem_facetOrderingsFinset.mp hw
  have hzero : ∀ w ∈ (facetOrderingsFinset T hfin).filter
      (fun w => ¬ ∀ k : Fin (n + 1), w k.succ 0 = 0), ¬ P w → f w = 0 := by
    intro w hw hP
    obtain ⟨hwW, hB⟩ := Finset.mem_filter.mp hw
    have huniq : ∀ y, (Fin.cons y (Fin.tail w) : Fin (n + 2) → Fin (n + 2) → ℝ) ∈
        facetOrderings T → y = w 0 := fun y hy => by
      by_contra hne
      exact hP ⟨y, hne, hy⟩
    obtain ⟨c, hc⟩ := exists_coord_eq_zero_of_isBoundaryRidge hfin hspace
      (isBoundaryRidge_of_unique (hself w hwW) huniq)
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hB (fun k => hc _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.mpr hc0
    have hface := (mem_facetOrderingsFinset.mp hwW).2
    simp only [hf, tailDet]
    rw [Matrix.det_eq_zero_of_column_eq_zero a (fun k => ?_), mul_zero]
    simp only [Matrix.of_apply]
    exact hsupp _ (mem_vertices_of_mem_face hface (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      _ (hc _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  have hother : ∀ w ∈ facetOrderingsFinset T hfin, ∀ h : P w,
      ι w = Fin.cons h.choose (Fin.tail w) :=
    fun w _ h => dif_pos h
  refine Finset.sum_involution (fun w _ => ι w) ?_ ?_ ?_ ?_
  · intro w hw
    have hwW := (Finset.mem_filter.mp hw).1
    by_cases hP : P w
    · rw [hother w hwW hP]
      obtain ⟨hne, hmem⟩ := hP.choose_spec
      have hneg := det_cons_mul_det_cons_neg hspace (Ne.symm hne) (hself w hwW) hmem
      simp only [Fin.tail_cons, orientation]
      rw [Fin.cons_self_tail] at hneg
      linear_combination (tailDet g (Fin.tail w)) * sign_add_sign_of_mul_neg hneg
    · have h0 := hzero w hw hP
      simp only [hf] at h0
      simp only [ι, dif_neg hP, h0, add_zero]
  · intro w hw hfw
    have hwW := (Finset.mem_filter.mp hw).1
    by_cases hP : P w
    · rw [hother w hwW hP]
      intro heq
      have := congrFun heq 0
      rw [Fin.cons_zero] at this
      exact hP.choose_spec.1 this
    · exact absurd (hzero w hw hP) hfw
  · intro w hw
    obtain ⟨hwW, hB⟩ := Finset.mem_filter.mp hw
    by_cases hP : P w
    · rw [hother w hwW hP]
      refine Finset.mem_filter.mpr ⟨mem_facetOrderingsFinset.mpr hP.choose_spec.2, ?_⟩
      simpa only [Fin.cons_succ, Fin.tail] using hB
    · simp only [ι, dif_neg hP]
      exact hw
  · intro w hw
    have hwW := (Finset.mem_filter.mp hw).1
    by_cases hP : P w
    · have hιW : ι w ∈ facetOrderingsFinset T hfin := by
        rw [hother w hwW hP]
        exact mem_facetOrderingsFinset.mpr hP.choose_spec.2
      have hP' : P (ι w) := by
        refine ⟨w 0, ?_, ?_⟩
        · rw [hother w hwW hP, Fin.cons_zero]
          exact Ne.symm hP.choose_spec.1
        · rw [hother w hwW hP, Fin.tail_cons]
          exact hself w hwW
      change ι (ι w) = w
      rw [hother _ hιW hP']
      obtain ⟨hne', hmem'⟩ := hP'.choose_spec
      generalize hP'.choose = z at hne' hmem' ⊢
      have htail : Fin.tail (ι w) = Fin.tail w := by rw [hother w hwW hP, Fin.tail_cons]
      have h0 : ι w 0 = hP.choose := by rw [hother w hwW hP, Fin.cons_zero]
      rw [htail] at hmem' ⊢
      rw [h0] at hne'
      have := eq_of_three_apexes hspace (hself w hwW) hP.choose_spec.2 hmem'
        (Ne.symm hP.choose_spec.1) (Ne.symm hne')
      rw [← this, Fin.cons_self_tail]
    · change ι (ι w) = w
      simp only [ι, dif_neg hP]

/-- **The boundary term.** The facet orderings whose ridge `w₁, …, w_{n+1}` lies in the facet
`x₀ = 0` correspond to the facet orderings of the triangulation induced on that facet, with the
same orientation. -/
theorem sum_filter_eq_sum_facetBoundaryComplex (hfin : T.faces.Finite)
    (hspace : T.space = stdSimplex ℝ (Fin (n + 2))) (g : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ) :
    ∑ w ∈ facetOrderingsFinset T hfin with ∀ k : Fin (n + 1), w k.succ 0 = 0,
        orientation w * tailDet g (Fin.tail w) =
      ∑ r ∈ facetOrderingsFinset (facetBoundaryComplex T 0) (finite_facetBoundaryComplex hfin 0),
        orientation r *
          (Matrix.of fun k (a : Fin (n + 1)) => g (coordLift n 0 (r k)) a.succ).det := by
  classical
  have hself : ∀ w ∈ facetOrderingsFinset T hfin,
      (Fin.cons (w 0) (Fin.tail w) : Fin (n + 2) → Fin (n + 2) → ℝ) ∈ facetOrderings T := by
    intro w hw
    rw [Fin.cons_self_tail]
    exact mem_facetOrderingsFinset.mp hw
  refine Finset.sum_bij (fun w _ => fun k => coordDrop n 0 (w k.succ)) ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨hwW, hB⟩ := Finset.mem_filter.mp hw
    have hx := hself w hwW
    obtain ⟨-, hr, -⟩ := cons_mem_facetOrderings.mp hx
    obtain ⟨hρ, -⟩ := ridge_mem_faces hx
    refine mem_facetOrderingsFinset.mpr ⟨fun a b hab => hr ?_, ?_⟩
    · have ha := coordLift_coordDrop (hB a)
      have hb := coordLift_coordDrop (hB b)
      change Fin.tail w a = Fin.tail w b
      simp only [Fin.tail]
      rw [← ha, ← hb]
      exact congrArg (coordLift n 0) hab
    · refine mem_facetBoundaryComplex_iff.mpr ⟨Finset.univ.image (Fin.tail w), hρ,
        Finset.univ_nonempty.image _, ⟨Finset.univ.image (Fin.tail w),
          isBoundaryRidge_of_unique hx (fun y hy => eq_of_coord_zero hspace hB hx hy), ?_,
          subset_rfl⟩, ?_⟩
      · intro v hv
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hv
        exact hB k
      · rw [Finset.image_image]
        rfl
  · intro w₁ hw₁ w₂ hw₂ heq
    obtain ⟨hw₁W, hB₁⟩ := Finset.mem_filter.mp hw₁
    obtain ⟨hw₂W, hB₂⟩ := Finset.mem_filter.mp hw₂
    have htail : Fin.tail w₁ = Fin.tail w₂ := by
      ext1 k
      have h := congrFun heq k
      rw [Fin.tail, Fin.tail, ← coordLift_coordDrop (hB₁ k), ← coordLift_coordDrop (hB₂ k), h]
    have hx₂ := hself w₂ hw₂W
    rw [← htail] at hx₂
    have h0 := eq_of_coord_zero hspace hB₁ (hself w₁ hw₁W) hx₂
    rw [← Fin.cons_self_tail w₁, ← Fin.cons_self_tail w₂, ← htail, h0]
  · intro r hr
    obtain ⟨hrinj, hface⟩ := mem_facetOrderingsFinset.mp hr
    obtain ⟨τ, hτ, -, ⟨ρ, hρb, hρ0, hτρ⟩, himg⟩ := mem_facetBoundaryComplex_iff.mp hface
    set r' : Fin (n + 1) → Fin (n + 2) → ℝ := fun k => coordLift n 0 (r k) with hr'
    have hr'inj : Function.Injective r' := fun a b hab => hrinj (by
      have := congrArg (coordDrop n 0) hab
      simpa [hr'] using this)
    have hτeq : Finset.univ.image r' = τ := by
      rw [← image_coordDrop_image_coordLift (fun v hv => hρ0 v (hτρ hv)), himg,
        Finset.image_image]
      rfl
    obtain ⟨hρr, hF⟩ := PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hρb
    obtain ⟨-, hρcard⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hρr
    have hτcard : τ.card = n + 1 := by
      rw [← hτeq, Finset.card_image_of_injective _ hr'inj, Finset.card_univ, Fintype.card_fin]
    have hτρ' : τ = ρ := Finset.eq_of_subset_of_card_le hτρ (by omega)
    obtain ⟨σ, hσ⟩ := Set.encard_eq_one.mp hF
    obtain ⟨hσT, hρσ, hσcard⟩ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp
      (hσ ▸ Set.mem_singleton σ)
    change σ ∈ T.faces at hσT
    obtain ⟨x, hxρ, rfl⟩ := exists_apex hρσ (by omega)
    rw [← hτρ', ← hτeq] at hxρ hσT
    have hmem : (Fin.cons x r' : Fin (n + 2) → Fin (n + 2) → ℝ) ∈ facetOrderings T :=
      cons_mem_facetOrderings.mpr ⟨hxρ, hr'inj, hσT⟩
    refine ⟨Fin.cons x r', Finset.mem_filter.mpr ⟨mem_facetOrderingsFinset.mpr hmem, ?_⟩, ?_⟩
    · intro k
      simp [hr', coordLift_self]
    · ext1 k
      simp [hr']
  · intro w hw
    obtain ⟨hwW, hB⟩ := Finset.mem_filter.mp hw
    have hx := hself w hwW
    have hpos := coord_pos_of_cons hspace hB hx
    have hdet : (Matrix.of w).det = w 0 0 * (Matrix.of fun k => coordDrop n 0 (w k.succ)).det := by
      conv_lhs => rw [← Fin.cons_self_tail w]
      exact det_cons_of_coord_zero hB (w 0)
    have hg : ∀ k : Fin (n + 1), coordLift n 0 (coordDrop n 0 (w k.succ)) = w k.succ :=
      fun k => coordLift_coordDrop (hB k)
    simp only [orientation, hdet, tailDet, hg, sign_mul, sign_pos hpos, one_mul, Fin.tail]

/-- The hypotheses of the Stokes formula pass to the facet `x₀ = 0`, for the coordinates
`1, …, n + 1` of `g`. -/
theorem isSupported_facet {T : SimplicialComplex ℝ (Fin (n + 2) → ℝ)}
    (g : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ) (s : ℝ)
    (hsupp : ∀ v ∈ T.vertices, ∀ a, v a = 0 → g v a = 0)
    (hsum : ∀ v ∈ T.vertices, ∑ a, g v a = s) {y : Fin (n + 1) → ℝ}
    (hy : y ∈ (facetBoundaryComplex T 0).vertices) :
    (∀ a : Fin (n + 1), y a = 0 → g (coordLift n 0 y) a.succ = 0) ∧
      ∑ a : Fin (n + 1), g (coordLift n 0 y) a.succ = s := by
  rw [SimplicialComplex.mem_vertices, mem_facetBoundaryComplex_iff] at hy
  obtain ⟨τ, hτ, ⟨v, hv⟩, ⟨ρ, -, hρ0, hτρ⟩, himg⟩ := hy
  have hv0 : v 0 = 0 := hρ0 v (hτρ hv)
  have hyv : coordLift n 0 y = v := by
    have : coordDrop n 0 v = y := by
      have := Finset.mem_image_of_mem (coordDrop n 0) hv
      rw [himg] at this
      exact Finset.mem_singleton.mp this
    rw [← this, coordLift_coordDrop hv0]
  have hvV := mem_vertices_of_mem_face hτ hv
  rw [hyv]
  refine ⟨fun a ha => hsupp v hvV a.succ ?_, ?_⟩
  · rw [← hyv, ← Fin.succAbove_zero, coordLift_succAbove]
    exact ha
  · have h := hsum v hvV
    rw [Fin.sum_univ_succ, hsupp v hvV 0 hv0, zero_add] at h
    exact h

end Stokes

section Main

/-- `stdSimplex ℝ (Fin 1)` is the single point `1`. -/
theorem eq_one_of_mem_stdSimplex_fin_one {v : Fin 1 → ℝ} (hv : v ∈ stdSimplex ℝ (Fin 1)) :
    v = fun _ => 1 := by
  have h := hv.2
  rw [Fin.sum_univ_one] at h
  ext i
  rw [Subsingleton.elim i 0, h]

/-- **Combinatorial Stokes formula** (oriented Sperner lemma for vector labels). Let `g` map the
vertices of a triangulation `T` of the standard simplex to vectors with coordinate sum `s` and
with `g(v)_a = 0` whenever `v_a = 0`. Then the sum over all facet orderings `w` of the
orientation of `w` times `det[g(w₀), …, g(w_n)]` is `(n + 1)! s^{n+1}`. -/
theorem sum_sign_mul_det : ∀ (n : ℕ) (T : SimplicialComplex ℝ (Fin (n + 1) → ℝ))
    (hfin : T.faces.Finite), T.space = stdSimplex ℝ (Fin (n + 1)) →
    ∀ (g : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (s : ℝ),
    (∀ v ∈ T.vertices, ∀ a, v a = 0 → g v a = 0) → (∀ v ∈ T.vertices, ∑ a, g v a = s) →
    ∑ w ∈ facetOrderingsFinset T hfin, orientation w * (Matrix.of fun k => g (w k)).det =
      (n + 1).factorial * s ^ (n + 1)
  | 0, T, hfin, hspace, g, s, _, hsum => by
    classical
    set e : Fin 1 → ℝ := fun _ => 1 with he
    have heΔ : e ∈ stdSimplex ℝ (Fin 1) := by
      refine ⟨fun _ => zero_le_one, ?_⟩
      simp [he]
    obtain ⟨t, ht, -⟩ := T.mem_space_iff.mp (hspace ▸ heΔ)
    obtain ⟨v, hv⟩ := T.nonempty_of_mem_faces ht
    have hve : v = e := eq_one_of_mem_stdSimplex_fin_one (mem_stdSimplex_of_mem_face hspace ht hv)
    subst hve
    have heV := mem_vertices_of_mem_face ht hv
    have hW : facetOrderingsFinset T hfin = {fun _ => e} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun w hw => ?_⟩
      · refine mem_facetOrderingsFinset.mpr ⟨fun a b _ => Subsingleton.elim (α := Fin 1) a b, ?_⟩
        have : Finset.univ.image (fun _ : Fin 1 => e) = {e} := by
          ext x; simp
        rw [this]
        exact SimplicialComplex.mem_vertices.mp heV
      · obtain ⟨-, hface⟩ := mem_facetOrderingsFinset.mp hw
        ext1 i
        exact eq_one_of_mem_stdSimplex_fin_one (mem_stdSimplex_of_mem_face hspace hface
          (Finset.mem_image_of_mem w (Finset.mem_univ i)))
    rw [hW, Finset.sum_singleton]
    have h1 := hsum e heV
    rw [Fin.sum_univ_one] at h1
    simpa [orientation, Matrix.det_fin_one, he] using h1
  | n + 1, T, hfin, hspace, g, s, hsupp, hsum => by
    have hspace' : (facetBoundaryComplex T 0).space = stdSimplex ℝ (Fin (n + 1)) :=
      (space_facetBoundaryComplex hfin hspace 0).trans (geometry_stdSimplex_eq n)
    have ih := sum_sign_mul_det n (facetBoundaryComplex T 0) (finite_facetBoundaryComplex hfin 0)
      hspace' (fun y (a : Fin (n + 1)) => g (coordLift n 0 y) a.succ) s
      (fun y hy => (isSupported_facet g s hsupp hsum hy).1)
      (fun y hy => (isSupported_facet g s hsupp hsum hy).2)
    have hexp : ∀ w ∈ facetOrderingsFinset T hfin,
        orientation w * (Matrix.of fun k => g (w k)).det = s * ∑ j : Fin (n + 2),
          orientation w * ((-1 : ℝ) ^ (j : ℕ) * tailDet g (w ∘ j.succAbove)) := by
      intro w hw
      have hface := (mem_facetOrderingsFinset.mp hw).2
      rw [det_eq_sum_tailDet g w s (fun k => hsum _ (mem_vertices_of_mem_face hface
        (Finset.mem_image_of_mem w (Finset.mem_univ k)))), Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [Finset.sum_congr rfl hexp, ← Finset.mul_sum, Finset.sum_comm]
    simp only [sum_tailDet_succAbove hfin g, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [sum_tailDet_eq_sum_filter hfin hspace g hsupp,
      sum_filter_eq_sum_facetBoundaryComplex hfin hspace g, ih,
      show (n + 1 + 1).factorial = (n + 2) * (n + 1).factorial from Nat.factorial_succ (n + 1)]
    push_cast
    ring

end Main

section Colorful

variable {n : ℕ}

/-- The color determinant of an ordering `w` for the labelings `c₀, …, c_n`: the determinant of
the matrix with rows `e_{c_j(w_j)}`, which is the sign of `j ↦ c_j(w_j)` if this is a
permutation and `0` otherwise. -/
def colorDet (c : Fin (n + 1) → (Fin (n + 1) → ℝ) → Fin (n + 1))
    (w : Fin (n + 1) → Fin (n + 1) → ℝ) : ℝ :=
  (Matrix.of fun j => (Pi.single (c j (w j)) 1 : Fin (n + 1) → ℝ)).det

/-- The sum of the color vectors `e_{c_j(v)}` over the labelings `j ∈ S`. -/
def colorSum (c : Fin (n + 1) → (Fin (n + 1) → ℝ) → Fin (n + 1)) (S : Finset (Fin (n + 1)))
    (v : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  ∑ j ∈ S, Pi.single (c j v) 1

/-- **Inclusion–exclusion for the color determinants.** -/
theorem sum_powerset_det_colorSum (c : Fin (n + 1) → (Fin (n + 1) → ℝ) → Fin (n + 1))
    (w : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powerset,
        (-1 : ℝ) ^ (n + 1 - S.card) * (Matrix.of fun k => colorSum c S (w k)).det =
      ∑ σ : Equiv.Perm (Fin (n + 1)), (Equiv.Perm.sign σ : ℝ) * colorDet c (w ∘ ⇑σ⁻¹) := by
  have hexp : ∀ S : Finset (Fin (n + 1)), (Matrix.of fun k => colorSum c S (w k)).det =
      ∑ φ ∈ Fintype.piFinset (fun _ : Fin (n + 1) => S),
        (Matrix.of fun k => (Pi.single (c (φ k) (w k)) 1 : Fin (n + 1) → ℝ)).det := by
    intro S
    exact (Matrix.detRowAlternating (n := Fin (n + 1)) (R := ℝ)).toMultilinearMap.map_sum_finset
      (fun k j => (Pi.single (c j (w k)) 1 : Fin (n + 1) → ℝ)) (fun _ => S)
  simp only [hexp]
  have h := sum_powerset_sum_piFinset (α := Fin (n + 1)) (R := ℝ)
    (fun φ => (Matrix.of fun k => (Pi.single (c (φ k) (w k)) 1 : Fin (n + 1) → ℝ)).det)
  rw [Fintype.card_fin] at h
  rw [h]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [colorDet, ← Matrix.det_permute σ]
  congr 1
  ext k a
  simp

theorem colorDet_eq_zero {c : Fin (n + 1) → (Fin (n + 1) → ℝ) → Fin (n + 1)}
    {w : Fin (n + 1) → Fin (n + 1) → ℝ} (h : ¬ Function.Bijective fun j => c j (w j)) :
    colorDet c w = 0 := by
  rw [← Finite.injective_iff_bijective] at h
  simp only [Function.Injective, not_forall] at h
  obtain ⟨i, j, hij, hne⟩ := h
  refine Matrix.det_zero_of_row_eq hne ?_
  show (Pi.single (c i (w i)) 1 : Fin (n + 1) → ℝ) = Pi.single (c j (w j)) 1
  rw [hij]

theorem abs_colorDet_le (c : Fin (n + 1) → (Fin (n + 1) → ℝ) → Fin (n + 1))
    (w : Fin (n + 1) → Fin (n + 1) → ℝ) : |colorDet c w| ≤ 1 := by
  by_cases h : Function.Bijective fun j => c j (w j)
  · have hperm : (Matrix.of fun j => (Pi.single (c j (w j)) 1 : Fin (n + 1) → ℝ)) =
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).submatrix (Equiv.ofBijective _ h) id := by
      ext j a
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [colorDet, hperm, Matrix.det_permute, Matrix.det_one, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.ofBijective _ h)) with h1 | h1 <;>
      simp [h1]
  · rw [colorDet_eq_zero h, abs_zero]
    exact zero_le_one

/-- **Bapat's theorem, oriented form.** For `n + 1` Sperner labelings `c₀, …, c_n` of a
triangulation of the standard simplex, the sum over the facet orderings `w` of the orientation of
`w` times the sign of the color permutation `j ↦ c_j(w_j)` (zero if it is not a permutation) is
`(n + 1)!`. -/
theorem sum_sign_mul_colorDet {T : SimplicialComplex ℝ (Fin (n + 1) → ℝ)}
    (hfin : T.faces.Finite) (hspace : T.space = stdSimplex ℝ (Fin (n + 1)))
    (c : Fin (n + 1) → (Fin (n + 1) → ℝ) → Fin (n + 1)) (hc : ∀ j, IsSpernerLabeling T (c j)) :
    ∑ w ∈ facetOrderingsFinset T hfin, orientation w * colorDet c w = (n + 1).factorial := by
  classical
  set W := facetOrderingsFinset T hfin
  -- the Stokes formula for each subset of labelings
  have hS : ∀ S : Finset (Fin (n + 1)),
      ∑ w ∈ W, orientation w * (Matrix.of fun k => colorSum c S (w k)).det =
        (n + 1).factorial * (S.card : ℝ) ^ (n + 1) := by
    intro S
    refine sum_sign_mul_det n T hfin hspace (colorSum c S) S.card (fun v hv a ha => ?_)
      (fun v _ => ?_)
    · simp only [colorSum, Finset.sum_apply]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have hpos := hc j v hv
      have hne : a ≠ c j v := fun h => by rw [← h, ha] at hpos; exact lt_irrefl 0 hpos
      exact Pi.single_eq_of_ne hne 1
    · simp only [colorSum]
      calc ∑ a, (∑ j ∈ S, (Pi.single (c j v) 1 : Fin (n + 1) → ℝ)) a
          = ∑ a, ∑ j ∈ S, (Pi.single (c j v) 1 : Fin (n + 1) → ℝ) a :=
            Finset.sum_congr rfl (fun a _ => Finset.sum_apply a S _)
        _ = ∑ j ∈ S, ∑ a, (Pi.single (c j v) 1 : Fin (n + 1) → ℝ) a := Finset.sum_comm
        _ = S.card := by simp
  have hfact : (n + 1).factorial * ∑ w ∈ W, orientation w * colorDet c w =
      (n + 1).factorial * (n + 1).factorial := by
    calc (n + 1).factorial * ∑ w ∈ W, orientation w * colorDet c w
        = ∑ σ : Equiv.Perm (Fin (n + 1)), ∑ w ∈ W, orientation (w ∘ ⇑σ⁻¹) *
            colorDet c (w ∘ ⇑σ⁻¹) := by
          rw [Finset.sum_congr rfl (fun σ _ => sum_facetOrderings_comp_perm hfin σ⁻¹
            (fun w => orientation w * colorDet c w)), Finset.sum_const, Finset.card_univ,
            Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ w ∈ W, orientation w * ∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powerset,
            (-1 : ℝ) ^ (n + 1 - S.card) * (Matrix.of fun k => colorSum c S (w k)).det := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun w _ => ?_)
          rw [sum_powerset_det_colorSum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun σ _ => ?_)
          rw [orientation_comp_perm, Equiv.Perm.sign_inv]
          ring
      _ = ∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powerset, (-1 : ℝ) ^ (n + 1 - S.card) *
            ∑ w ∈ W, orientation w * (Matrix.of fun k => colorSum c S (w k)).det := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun S _ => Finset.sum_congr rfl (fun w _ => by ring))
      _ = (n + 1).factorial * ∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powerset,
            (-1 : ℝ) ^ (Fintype.card (Fin (n + 1)) - S.card) *
              (S.card : ℝ) ^ Fintype.card (Fin (n + 1)) := by
          simp only [hS, Finset.mul_sum, Fintype.card_fin]
          refine Finset.sum_congr rfl (fun S _ => by ring)
      _ = (n + 1).factorial * (n + 1).factorial := by
          rw [sum_powerset_neg_one_pow_mul_card_pow, Fintype.card_fin]
  have hpos : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  exact mul_left_cancel₀ hpos.ne' hfact

/-- **Bapat's count.** For `n + 1` Sperner labelings `c₀, …, c_n` of a finite triangulation `T`
of the standard simplex `Δ_n`, there are at least `(n + 1)!` pairs of a facet `σ` of `T` and an
ordering `v₀, …, v_n` of its vertices such that `{c₀(v₀), …, c_n(v_n)}` is the set of all
colors. -/
theorem factorial_le_ncard_colorful {T : SimplicialComplex ℝ (Fin (n + 1) → ℝ)}
    (hfin : T.faces.Finite) (hspace : T.space = stdSimplex ℝ (Fin (n + 1)))
    (c : Fin (n + 1) → (Fin (n + 1) → ℝ) → Fin (n + 1)) (hc : ∀ j, IsSpernerLabeling T (c j)) :
    (n + 1).factorial ≤ {p : Finset (Fin (n + 1) → ℝ) × (Fin (n + 1) → Fin (n + 1) → ℝ) |
      p.1 ∈ T.faces ∧ p.1.card = n + 1 ∧ Finset.univ.image p.2 = p.1 ∧
        Finset.univ.image (fun j => c j (p.2 j)) = Finset.univ}.ncard := by
  classical
  set W := facetOrderingsFinset T hfin
  set B := W.filter (fun w => Function.Bijective fun j => c j (w j))
  have hbij : ∀ w : Fin (n + 1) → Fin (n + 1) → ℝ,
      Finset.univ.image (fun j => c j (w j)) = Finset.univ ↔
        Function.Bijective fun j => c j (w j) := by
    intro w
    rw [← Finite.injective_iff_bijective, Finite.injective_iff_surjective,
      ← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.range_eq_univ]
  have hset : {p : Finset (Fin (n + 1) → ℝ) × (Fin (n + 1) → Fin (n + 1) → ℝ) |
      p.1 ∈ T.faces ∧ p.1.card = n + 1 ∧ Finset.univ.image p.2 = p.1 ∧
        Finset.univ.image (fun j => c j (p.2 j)) = Finset.univ} =
      (fun w => (Finset.univ.image w, w)) '' (B : Set (Fin (n + 1) → Fin (n + 1) → ℝ)) := by
    ext ⟨σ, v⟩
    simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, B, W, Finset.mem_filter,
      mem_facetOrderingsFinset, Prod.mk.injEq]
    constructor
    · rintro ⟨hσ, hcard, himg, hcol⟩
      refine ⟨v, ⟨⟨?_, himg ▸ hσ⟩, (hbij v).mp hcol⟩, himg, rfl⟩
      have h := hcard
      rw [← himg] at h
      have hinj : Set.InjOn v (Finset.univ : Finset (Fin (n + 1))) :=
        Finset.card_image_iff.mp (by rw [h, Finset.card_univ, Fintype.card_fin])
      exact fun a b hab => hinj (Finset.mem_coe.mpr (Finset.mem_univ a))
        (Finset.mem_coe.mpr (Finset.mem_univ b)) hab
    · rintro ⟨w, ⟨⟨hinj, hface⟩, hcol⟩, rfl, rfl⟩
      refine ⟨hface, ?_, rfl, (hbij w).mpr hcol⟩
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  rw [hset, Set.ncard_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
    Set.ncard_coe_finset]
  have hsum := sum_sign_mul_colorDet hfin hspace c hc
  rw [← Finset.sum_filter_add_sum_filter_not W (fun w => Function.Bijective fun j => c j (w j))]
    at hsum
  have hzero : ∑ w ∈ W with ¬ Function.Bijective fun j => c j (w j),
      orientation w * colorDet c w = 0 :=
    Finset.sum_eq_zero (fun w hw => by
      rw [colorDet_eq_zero (Finset.mem_filter.mp hw).2, mul_zero])
  rw [hzero, add_zero] at hsum
  have hle : ∑ w ∈ B, orientation w * colorDet c w ≤ B.card := by
    have : ∀ w ∈ B, orientation w * colorDet c w ≤ 1 := fun w _ => by
      have h1 := abs_orientation_le w
      have h2 := abs_colorDet_le c w
      calc orientation w * colorDet c w ≤ |orientation w * colorDet c w| := le_abs_self _
        _ = |orientation w| * |colorDet c w| := abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    simpa using Finset.sum_le_sum this
  have : ((n + 1).factorial : ℝ) ≤ B.card := hsum ▸ hle
  exact_mod_cast this

/-- **Bapat's colorful Sperner lemma.** For `n + 1` Sperner labelings `c₀, …, c_n` of a finite
triangulation of the standard simplex, some facet has an ordering `v₀, …, v_n` of its vertices
such that `{c₀(v₀), …, c_n(v_n)}` is the set of all colors. -/
theorem exists_colorful_facet {T : SimplicialComplex ℝ (Fin (n + 1) → ℝ)}
    (hfin : T.faces.Finite) (hspace : T.space = stdSimplex ℝ (Fin (n + 1)))
    (c : Fin (n + 1) → (Fin (n + 1) → ℝ) → Fin (n + 1)) (hc : ∀ j, IsSpernerLabeling T (c j)) :
    ∃ σ ∈ T.faces, σ.card = n + 1 ∧ ∃ v : Fin (n + 1) → Fin (n + 1) → ℝ,
      Finset.univ.image v = σ ∧ Finset.univ.image (fun j => c j (v j)) = Finset.univ := by
  have h := factorial_le_ncard_colorful hfin hspace c hc
  obtain ⟨⟨σ, v⟩, hσ, hcard, himg, hcol⟩ :=
    Set.nonempty_of_ncard_ne_zero (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (Nat.factorial_pos _) h))
  exact ⟨σ, hσ, hcard, v, himg, hcol⟩

end Colorful

end TopComb.FairDivision
