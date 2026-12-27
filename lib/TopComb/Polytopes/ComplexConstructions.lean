module

public import TopComb.Polytopes.ComplexFacePosets
public import TopComb.Polytopes.PiecewiseLinearEquivalence
public import TopComb.Polytopes.PiFaces
public import TopComb.Polytopes.ProjectiveEquivalence

/-!
# Constructions of polyhedral complexes

* `TopComb.Polytopes.faceComplexOrderIso`: the face poset of the complex of the faces of a polytope
  `P` (`TopComb.Polytopes.faceComplex`) is the face lattice of `P`.
* `TopComb.Polytopes.properFaceComplex`: **the boundary complex**: the proper faces of `P`. Its
  underlying set is the relative boundary (`TopComb.Polytopes.sUnion_cells_properFaceComplex`) and
  its face poset is the face lattice without `P` (`TopComb.Polytopes.properFaceComplexOrderIso`).
* `TopComb.GeometricPolyhedralComplex.restrict`: **the subcomplex** with a given set of cells;
  `TopComb.GeometricPolyhedralComplex.exists_cells_eq_iff`: the sets of cells of subcomplexes.
* `TopComb.GeometricPolyhedralComplex.generated`: **a family of polytopes in which any two members
  meet in a common face generates a complex**, which consists of the nonempty faces of the members.
  `TopComb.Polytopes.convexHull_inter_of_separated` is a criterion for the hypothesis: the finite
  sets of vertices of two members are separated by a hyperplane that contains only common vertices.
* `TopComb.GeometricPolyhedralComplex.pi`: **the product** of finitely many complexes.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Section 5.1.
-/

@[expose] public section

open Set Convex TopComb.Polytopes

namespace TopComb.Polytopes

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {P : Set E} {Q : Set F}

/-! ### The complexes of a polytope and of its boundary -/

/-- The complex of the faces of a polytope is finite. -/
theorem finite_cells_faceComplex (hP : IsPolytope P) : (faceComplex hP).cells.Finite :=
  hP.finite_faces.subset fun _ h => h.1

/-- **The face poset of the complex of the faces of `P` is the face lattice of `P`.** -/
def faceComplexOrderIso (hP : IsPolytope P) : (faceComplex hP).FacePoset ≃o FaceLattice P where
  toFun G := ⟨G.1, G.2.elim (fun h => h.symm ▸ isFace_empty P) fun h => h.1⟩
  invFun G := ⟨G.1, G.1.eq_empty_or_nonempty.imp_right fun h => ⟨G.2, h⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp] theorem coe_faceComplexOrderIso (hP : IsPolytope P) (G : (faceComplex hP).FacePoset) :
    (faceComplexOrderIso hP G).1 = G.1 := rfl

/-- The complexes of two polytopes are combinatorially equivalent if and only if the face lattices
are isomorphic. -/
theorem combinatoriallyEquivalent_faceComplex_iff (hP : IsPolytope P) (hQ : IsPolytope Q) :
    (faceComplex hP).CombinatoriallyEquivalent (faceComplex hQ) ↔
      Nonempty (FaceLattice P ≃o FaceLattice Q) :=
  ⟨fun ⟨e⟩ => ⟨(faceComplexOrderIso hP).symm.trans (e.trans (faceComplexOrderIso hQ))⟩,
    fun ⟨e⟩ => ⟨(faceComplexOrderIso hP).trans (e.trans (faceComplexOrderIso hQ).symm)⟩⟩

/-- The dimension of the complex of the faces of a polytope is the dimension of the polytope. -/
theorem dim_faceComplex (hP : IsPolytope P) : (faceComplex hP).dim = affineDim P := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · rw [affineDim_empty, ← Nat.le_zero]
    refine GeometricPolyhedralComplex.dim_le fun G hG => ?_
    rw [mem_cells_faceComplex] at hG
    exact (hG.2.ne_empty (subset_empty_iff.1 hG.1.subset)).elim
  · exact (GeometricPolyhedralComplex.dim_le fun G hG =>
      affineDim_mono ((mem_cells_faceComplex hP).1 hG).1.subset).antisymm
      (GeometricPolyhedralComplex.affineDim_le_dim (Γ := faceComplex hP) ⟨isFace_self P, hne⟩)

/-- **The boundary complex**: the nonempty proper faces of a polytope form a polyhedral complex. -/
def properFaceComplex (hP : IsPolytope P) : GeometricPolyhedralComplex E where
  cells := {G | IsFace P G ∧ G.Nonempty ∧ G ≠ P}
  nonempty h := h.2.1
  isPolytope h := hP.of_isFace h.1
  mem_of_isFace h hG hne :=
    ⟨h.1.trans hP hG, hne, fun h' => h.2.2 (h.1.subset.antisymm (h' ▸ hG.subset))⟩
  isFace_inter h h' := isFace_of_subset (h.1.inter h'.1) h.1 inter_subset_left

theorem mem_cells_properFaceComplex (hP : IsPolytope P) {G : Set E} :
    G ∈ (properFaceComplex hP).cells ↔ IsFace P G ∧ G.Nonempty ∧ G ≠ P := Iff.rfl

theorem cells_properFaceComplex_subset (hP : IsPolytope P) :
    (properFaceComplex hP).cells ⊆ (faceComplex hP).cells := fun _ h => ⟨h.1, h.2.1⟩

theorem finite_cells_properFaceComplex (hP : IsPolytope P) :
    (properFaceComplex hP).cells.Finite :=
  (finite_cells_faceComplex hP).subset (cells_properFaceComplex_subset hP)

/-- **The underlying set of the boundary complex is the relative boundary** `P \ relint P`. -/
theorem sUnion_cells_properFaceComplex (hP : IsPolytope P) :
    ⋃₀ (properFaceComplex hP).cells = P \ intrinsicInterior ℝ P := by
  ext x
  constructor
  · rintro ⟨G, ⟨hG, -, hGP⟩, hx⟩
    exact ⟨hG.subset hx, fun h => hGP ((mem_intrinsicInterior_iff hP (hG.subset hx)).1 h G hG hx)⟩
  · rintro ⟨hx, h⟩
    rw [mem_intrinsicInterior_iff hP hx] at h
    push Not at h
    obtain ⟨G, hG, hxG, hGP⟩ := h
    exact ⟨G, ⟨hG, ⟨x, hxG⟩, hGP⟩, hxG⟩

/-- **The face poset of the boundary complex of a nonempty polytope is its face lattice without the
greatest element.** -/
def properFaceComplexOrderIso (hP : IsPolytope P) (hne : P.Nonempty) :
    (properFaceComplex hP).FacePoset ≃o Set.Iio (⊤ : FaceLattice P) where
  toFun G := ⟨⟨G.1, G.2.elim (fun h => h.symm ▸ isFace_empty P) fun h => h.1⟩,
    by
      refine mem_Iio.2 (lt_top_iff_ne_top.2 fun h => ?_)
      have h1 : G.1 = P := congrArg (fun F : FaceLattice P => F.1) h
      exact G.2.elim (fun h' => hne.ne_empty (h1.symm.trans h')) fun h' => h'.2.2 h1⟩
  invFun G := ⟨G.1.1, G.1.1.eq_empty_or_nonempty.imp_right fun h =>
    ⟨G.1.2, h, fun h' => (lt_top_iff_ne_top.1 G.2) (Subtype.ext h')⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp] theorem coe_properFaceComplexOrderIso (hP : IsPolytope P) (hne : P.Nonempty)
    (G : (properFaceComplex hP).FacePoset) :
    (properFaceComplexOrderIso hP hne G).1.1 = G.1 := rfl

/-! ### A criterion for the intersection of two polytopes -/

/-- **Two finite sets of points that are separated by a hyperplane which contains only common
points**: the convex hulls meet in the convex hull of the common points, a face of both. -/
theorem convexHull_inter_of_separated {S T : Set E} (hS : S.Finite) (ℓ : E →ᵃ[ℝ] ℝ)
    (h0 : ∀ x ∈ S, 0 ≤ ℓ x) (h1 : ∀ x ∈ T, ℓ x ≤ 0) (h2 : ∀ x ∈ S, ℓ x = 0 → x ∈ T) :
    convexHull ℝ S ∩ convexHull ℝ T = convexHull ℝ (S ∩ T) ∧
      IsFace (convexHull ℝ S) (convexHull ℝ (S ∩ T)) := by
  have hP : IsPolytope (convexHull ℝ S) := by
    rw [← hS.coe_toFinset]
    exact isPolytope_convexHull_finset _
  have hS' : ∀ x ∈ convexHull ℝ S, 0 ≤ ℓ x :=
    convexHull_min (t := ℓ ⁻¹' Ici 0) h0 ((convex_Ici (0 : ℝ)).affine_preimage ℓ)
  have hT' : ∀ x ∈ convexHull ℝ T, ℓ x ≤ 0 :=
    convexHull_min (t := ℓ ⁻¹' Iic 0) h1 ((convex_Iic (0 : ℝ)).affine_preimage ℓ)
  have hF : IsFace (convexHull ℝ S) {x ∈ convexHull ℝ S | ℓ x = 0} := by
    have := isFace_setOf_affineMap_eq_zero (P := convexHull ℝ S) (-ℓ)
      fun x hx => neg_nonpos.2 (hS' x hx)
    simpa using this
  have hle : {x ∈ convexHull ℝ S | ℓ x = 0} ⊆ convexHull ℝ (S ∩ T) := by
    rw [hF.eq_convexHull_extremePoints hP]
    refine convexHull_mono fun x hx => ?_
    have hxS := extremePoints_convexHull_subset hx.1
    exact ⟨hxS, h2 x hxS hx.2.2⟩
  have hge : convexHull ℝ (S ∩ T) ⊆ {x ∈ convexHull ℝ S | ℓ x = 0} := fun x hx =>
    ⟨convexHull_mono inter_subset_left hx, (hT' x (convexHull_mono inter_subset_right hx)).antisymm
      (hS' x (convexHull_mono inter_subset_left hx))⟩
  rw [hle.antisymm hge] at hF
  refine ⟨Subset.antisymm ?_ ?_, hF⟩
  · rintro x ⟨hx, hx'⟩
    exact hle ⟨hx, (hT' x hx').antisymm (hS' x hx)⟩
  · exact subset_inter (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right)

end TopComb.Polytopes

namespace TopComb.GeometricPolyhedralComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Γ : GeometricPolyhedralComplex E}

/-! ### Subcomplexes -/

/-- **The subcomplex** with the cells in `S`, a set that contains the nonempty faces of its members.
-/
def restrict (Γ : GeometricPolyhedralComplex E) (S : Set (Set E)) (hS : S ⊆ Γ.cells)
    (h : ∀ P ∈ S, ∀ G, IsFace P G → G.Nonempty → G ∈ S) : GeometricPolyhedralComplex E where
  cells := S
  nonempty hP := Γ.nonempty (hS hP)
  isPolytope hP := Γ.isPolytope (hS hP)
  mem_of_isFace hP hG hne := h _ hP _ hG hne
  isFace_inter hP hQ := Γ.isFace_inter (hS hP) (hS hQ)

@[simp] theorem cells_restrict {S : Set (Set E)} (hS : S ⊆ Γ.cells)
    (h : ∀ P ∈ S, ∀ G, IsFace P G → G.Nonempty → G ∈ S) : (Γ.restrict S hS h).cells = S := rfl

/-- A set of cells is the set of cells of a subcomplex if and only if it contains the nonempty faces
of its members. -/
theorem exists_cells_eq_iff {S : Set (Set E)} (hS : S ⊆ Γ.cells) :
    (∃ Δ : GeometricPolyhedralComplex E, Δ.cells = S) ↔
      ∀ P ∈ S, ∀ G, IsFace P G → G.Nonempty → G ∈ S :=
  ⟨fun ⟨Δ, hΔ⟩ _ hP _ hG hne => hΔ ▸ Δ.mem_of_isFace (hΔ ▸ hP) hG hne,
    fun h => ⟨Γ.restrict S hS h, rfl⟩⟩

/-- **The face poset has a greatest element if and only if the complex consists of the faces of one
polytope.** -/
theorem exists_isTop_facePoset_iff [FiniteDimensional ℝ E] :
    (∃ G : Γ.FacePoset, IsTop G) ↔ ∃ (P : Set E) (hP : IsPolytope P), Γ = faceComplex hP := by
  constructor
  · rintro ⟨G, hG⟩
    refine ⟨G.1, G.isPolytope, ext_cells fun P => ⟨fun hP => ?_, fun hP => ?_⟩⟩
    · exact ⟨FacePoset.isFace_of_le (hG (.ofCell ⟨P, hP⟩)), Γ.nonempty hP⟩
    · exact (G.mem_of_isFace hP.1).resolve_left hP.2.ne_empty
  · rintro ⟨P, hP, rfl⟩
    exact ⟨(faceComplexOrderIso hP).symm ⊤, fun G =>
      (faceComplexOrderIso hP).le_symm_apply.2 le_top⟩

/-! ### Complexes generated by polytopes -/

section Generated

variable [FiniteDimensional ℝ E] {𝒜 : Set (Set E)}

/-- **The complex generated by a family of polytopes** in which any two members meet in a common
face: the nonempty faces of the members. -/
def generated (𝒜 : Set (Set E)) (h𝒜 : ∀ P ∈ 𝒜, IsPolytope P)
    (hinter : ∀ P ∈ 𝒜, ∀ Q ∈ 𝒜, IsFace P (P ∩ Q)) : GeometricPolyhedralComplex E where
  cells := {F | F.Nonempty ∧ ∃ P ∈ 𝒜, IsFace P F}
  nonempty h := h.1
  isPolytope := fun ⟨_, P, hP, hF⟩ => (h𝒜 P hP).of_isFace hF
  mem_of_isFace := fun ⟨_, P, hP, hF⟩ hG hne => ⟨hne, P, hP, hF.trans (h𝒜 P hP) hG⟩
  isFace_inter := by
    rintro F G ⟨-, P, hP, hF⟩ ⟨-, Q, hQ, hG⟩
    have hR := hinter P hP Q hQ
    have hR' : IsFace Q (P ∩ Q) := inter_comm Q P ▸ hinter Q hQ P hP
    have h1 : IsFace (P ∩ Q) (F ∩ (P ∩ Q)) :=
      Polytopes.isFace_of_subset (hF.inter hR) hR inter_subset_right
    have h2 : IsFace (P ∩ Q) (G ∩ (P ∩ Q)) :=
      Polytopes.isFace_of_subset (hG.inter hR') hR' inter_subset_right
    have h3 : F ∩ (P ∩ Q) ∩ (G ∩ (P ∩ Q)) = F ∩ G := by
      ext x
      exact ⟨fun h => ⟨h.1.1, h.2.1⟩,
        fun h => ⟨⟨h.1, hF.subset h.1, hG.subset h.2⟩, h.2, hF.subset h.1, hG.subset h.2⟩⟩
    exact Polytopes.isFace_of_subset (hR.trans (h𝒜 P hP) (h3 ▸ h1.inter h2)) hF inter_subset_left

variable {h𝒜 : ∀ P ∈ 𝒜, IsPolytope P} {hinter : ∀ P ∈ 𝒜, ∀ Q ∈ 𝒜, IsFace P (P ∩ Q)}

theorem mem_cells_generated {F : Set E} :
    F ∈ (generated 𝒜 h𝒜 hinter).cells ↔ F.Nonempty ∧ ∃ P ∈ 𝒜, IsFace P F := Iff.rfl

theorem mem_cells_generated_of_mem {P : Set E} (hP : P ∈ 𝒜) (hne : P.Nonempty) :
    P ∈ (generated 𝒜 h𝒜 hinter).cells := ⟨hne, P, hP, isFace_self P⟩

/-- The underlying set is the union of the family. -/
theorem sUnion_cells_generated : ⋃₀ (generated 𝒜 h𝒜 hinter).cells = ⋃₀ 𝒜 := by
  ext x
  constructor
  · rintro ⟨F, ⟨-, P, hP, hF⟩, hx⟩
    exact ⟨P, hP, hF.subset hx⟩
  · rintro ⟨P, hP, hx⟩
    exact ⟨P, mem_cells_generated_of_mem hP ⟨x, hx⟩, hx⟩

/-- A finite family generates a finite complex. -/
theorem finite_cells_generated (hfin : 𝒜.Finite) : (generated 𝒜 h𝒜 hinter).cells.Finite :=
  (hfin.biUnion fun P hP => (h𝒜 P hP).finite_faces).subset fun _ ⟨_, P, hP, hF⟩ =>
    mem_iUnion₂.2 ⟨P, hP, hF⟩

/-- If all members of the family have dimension `d`, then the complex is pure of dimension `d`. -/
theorem isPureOfDim_generated {d : ℕ} (hd : ∀ P ∈ 𝒜, affineDim P = d) :
    (generated 𝒜 h𝒜 hinter).IsPureOfDim d := fun _ ⟨hne, P, hP, hF⟩ =>
  ⟨P, mem_cells_generated_of_mem hP (hne.mono hF.subset), hF.subset, hd P hP⟩

/-- A cell of dimension `d` of a complex that is generated by polytopes of dimension `d` belongs to
the family. -/
theorem mem_of_affineDim_eq {d : ℕ} (hd : ∀ P ∈ 𝒜, affineDim P = d) {F : Set E}
    (hF : F ∈ (generated 𝒜 h𝒜 hinter).cells) (hFd : affineDim F = d) : F ∈ 𝒜 := by
  obtain ⟨hne, P, hP, hFP⟩ := hF
  by_contra h
  have := affineDim_lt_of_isFace_ne (h𝒜 P hP).convex hFP hne fun h' => h (h' ▸ hP)
  rw [hd P hP] at this
  omega

/-- A complex is generated by every set of cells such that each cell lies in one of them. -/
theorem generated_eq {Γ : GeometricPolyhedralComplex E} (h𝒜Γ : 𝒜 ⊆ Γ.cells)
    (h : ∀ P ∈ Γ.cells, ∃ Q ∈ 𝒜, P ⊆ Q) :
    generated 𝒜 (fun _ hP => Γ.isPolytope (h𝒜Γ hP))
      (fun _ hP _ hQ => Γ.isFace_inter (h𝒜Γ hP) (h𝒜Γ hQ)) = Γ := by
  refine ext_cells fun P => ⟨fun ⟨hne, Q, hQ, hP⟩ => Γ.mem_of_isFace (h𝒜Γ hQ) hP hne, fun hP => ?_⟩
  obtain ⟨Q, hQ, hPQ⟩ := h P hP
  exact ⟨Γ.nonempty hP, Q, hQ, isFace_of_subset hP (h𝒜Γ hQ) hPQ⟩

end Generated

/-! ### Products -/

section Pi

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] {Γ : ∀ i, GeometricPolyhedralComplex (E i)}

/-- **The product of finitely many complexes**: the products of cells. -/
def pi (Γ : ∀ i, GeometricPolyhedralComplex (E i)) : GeometricPolyhedralComplex (∀ i, E i) where
  cells := {K | ∃ P : ∀ i, Set (E i), (∀ i, P i ∈ (Γ i).cells) ∧ K = univ.pi P}
  nonempty := by
    rintro _ ⟨P, hP, rfl⟩
    exact univ_pi_nonempty_iff.2 fun i => (Γ i).nonempty (hP i)
  isPolytope := by
    rintro _ ⟨P, hP, rfl⟩
    exact isPolytope_pi fun i => (Γ i).isPolytope (hP i)
  mem_of_isFace := by
    rintro _ K ⟨P, hP, rfl⟩ hK hne
    obtain ⟨G, hG, rfl⟩ := (isFace_pi_iff hne).1 hK
    exact ⟨G, fun i => (Γ i).mem_of_isFace (hP i) (hG i).1 (hG i).2, rfl⟩
  isFace_inter := by
    rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    rw [← pi_inter_distrib]
    exact isFace_pi fun i => (Γ i).isFace_inter (hP i) (hQ i)

theorem mem_cells_pi {K : Set (∀ i, E i)} :
    K ∈ (pi Γ).cells ↔ ∃ P : ∀ i, Set (E i), (∀ i, P i ∈ (Γ i).cells) ∧ K = univ.pi P := Iff.rfl

/-- The underlying set of a product is the product of the underlying sets. -/
theorem sUnion_cells_pi : ⋃₀ (pi Γ).cells = univ.pi fun i => ⋃₀ (Γ i).cells := by
  ext x
  constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩, hx⟩ i hi
    exact ⟨P i, hP i, hx i hi⟩
  · intro hx
    choose P hP hx using fun i => hx i (mem_univ i)
    exact ⟨_, ⟨P, hP, rfl⟩, fun i _ => hx i⟩

/-- A product of finite complexes is finite. -/
theorem finite_cells_pi (h : ∀ i, (Γ i).cells.Finite) : (pi Γ).cells.Finite := by
  refine ((Finite.pi' h).image fun P => univ.pi P).subset ?_
  rintro _ ⟨P, hP, rfl⟩
  exact ⟨P, hP, rfl⟩

/-- The vertices of a product are the points whose coordinates are vertices. -/
theorem vertices_pi [∀ i, FiniteDimensional ℝ (E i)] :
    (pi Γ).vertices = univ.pi fun i => (Γ i).vertices := by
  ext x
  rw [mem_vertices_iff]
  constructor
  · rintro ⟨P, hP, h⟩ i -
    have h1 : (univ.pi P).Nonempty := ⟨x, h ▸ mem_singleton x⟩
    have h2 : P i = {x i} := by
      rw [← eval_image_univ_pi (i := i) h1, ← h, image_singleton]
    exact mem_vertices_iff.2 (h2 ▸ hP i)
  · intro hx
    exact ⟨fun i => {x i}, fun i => mem_vertices_iff.1 (hx i (mem_univ i)),
      (univ_pi_singleton x).symm⟩

/-- A product of pure complexes is pure, and the dimensions are added. -/
theorem isPureOfDim_pi [∀ i, FiniteDimensional ℝ (E i)] {d : ι → ℕ}
    (h : ∀ i, (Γ i).IsPureOfDim (d i)) : (pi Γ).IsPureOfDim (∑ i, d i) := by
  rintro _ ⟨P, hP, rfl⟩
  choose Q hQ hPQ hd using fun i => h i (P i) (hP i)
  refine ⟨_, ⟨Q, hQ, rfl⟩, pi_mono fun i _ => hPQ i, ?_⟩
  rw [affineDim_pi fun i => (Γ i).nonempty (hQ i)]
  exact Finset.sum_congr rfl fun i _ => hd i

end Pi

end TopComb.GeometricPolyhedralComplex
