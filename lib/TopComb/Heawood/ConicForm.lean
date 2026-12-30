module

public import TopComb.Heawood.ConicRank

/-!
# The rank inequality for bilinear forms on the cycles of a robustly conic complex

Let `K` be a finite simplicial complex, given as a family of faces that is closed under subsets, and
let `F` be a field of characteristic two.  Faces are graded by their numbers of vertices, and
`TopComb.Heawood.cycleSpace F K d` is the space `Z_d(K)` of augmented cycles on the faces with `d`
vertices. A symmetric bilinear form `B` on `Z_d(K)` has the intersection properties
(`TopComb.Heawood.IsIntersectionForm`) if

* `B(∂A, ∂C) = 0` for disjoint faces `A` and `C` with `d + 1` vertices;
* for every face `J` with `2d + 1` vertices and every `v ∈ J` the sum of the values
  `B(∂(v ∪ A), ∂(v ∪ C))` over all unordered pairs of disjoint sets with `d` elements and
  `A ∪ C = J \ {v}` is one.

The main result is `TopComb.Heawood.rank_conicForm`. If `K` is robustly `D`-conic, `T` is a face of
`K`, possibly empty, `1 ≤ d` and `d + |T| ≤ D`, and `H` is the link of `T`, then every such form on
`Z_d(H)` satisfies `rank B ≥ a_d f_{d-1}(H) - b_d f_{d-2}(H)`. Here `a_1 = 1`, `b_1 = 2`,
`Γ_d = 2 d² (2d-2 choose d-1)²`, `a_d = d a_{d-1} / Γ_d` and `b_d = 2 + (d-1) b_{d-1} / Γ_d`, which
are `TopComb.ExteriorRank.coeffA` and `TopComb.ExteriorRank.coeffB`, and
`TopComb.ExteriorRank.faceCount H d` is the number `f_{d-1}(H)` of faces with `d` vertices.
-/

@[expose] public section

noncomputable section
open Finset Finsupp TopComb.SetChain TopComb.ExteriorRank TopComb.ExteriorRank.Ambient Matrix
open scoped BigOperators Classical

namespace TopComb.Heawood

/-- The pairs `{A, C}` of disjoint sets with `d` elements and union `U`, if `U` has `2d`
elements. -/
def splittings {α : Type*} [DecidableEq α] (U : Finset α) (d : ℕ) : Finset (Sym2 (Finset α)) :=
  (U.powersetCard d).image fun A => s(A, U \ A)

theorem mk_mem_splittings {α : Type*} [DecidableEq α] {U : Finset α} {d : ℕ}
    (hU : U.card = 2 * d) (A C : Finset α) :
    s(A, C) ∈ splittings U d ↔ Disjoint A C ∧ A ∪ C = U ∧ A.card = d ∧ C.card = d := by
  have key : ∀ A C : Finset α, A ∈ U.powersetCard d → C = U \ A →
      Disjoint A C ∧ A ∪ C = U ∧ A.card = d ∧ C.card = d := by
    rintro A C hA rfl
    obtain ⟨hAU, hAc⟩ := Finset.mem_powersetCard.1 hA
    exact ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hAU, hAc,
      by rw [Finset.card_sdiff_of_subset hAU]; omega⟩
  simp only [splittings, Finset.mem_image, Sym2.eq_iff]
  constructor
  · rintro ⟨B, hB, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact key _ _ hB rfl
    · obtain ⟨h1, h2, h3, h4⟩ := key _ _ hB rfl
      exact ⟨h1.symm, by rw [Finset.union_comm]; exact h2, h4, h3⟩
  · rintro ⟨h1, rfl, h3, h4⟩
    exact ⟨A, Finset.mem_powersetCard.2 ⟨Finset.subset_union_left, h3⟩,
      Or.inl ⟨rfl, Finset.union_sdiff_cancel_left h1⟩⟩

/-- A sum over the unordered splittings of a set `U` with `2d` elements is the sum over the members
that contain a fixed element `b` of `U`. -/
theorem sum_splittings {α M : Type*} [DecidableEq α] [AddCommMonoid M] {U : Finset α}
    {d : ℕ} (hU : U.card = 2 * d) {b : α} (hb : b ∈ U)
    (g : {f : Finset α → Finset α → M // ∀ A C, f A C = f C A}) :
    ∑ p ∈ splittings U d, Sym2.lift g p = ∑ A ∈ U.powersetCard d with b ∈ A, g.1 A (U \ A) := by
  symm
  refine Finset.sum_bij (fun A _ => s(A, U \ A)) ?_ ?_ ?_ ?_
  · intro A hA
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.1 hA).1
  · intro A hA A' hA' h
    rcases Sym2.eq_iff.1 h with h | h
    · exact h.1
    · have h1 := (Finset.mem_filter.1 hA).2
      rw [h.1] at h1
      exact absurd (Finset.mem_filter.1 hA').2 (Finset.mem_sdiff.1 h1).2
  · intro p hp
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨hAU, hAc⟩ := Finset.mem_powersetCard.1 hA
    by_cases hbA : b ∈ A
    · exact ⟨A, Finset.mem_filter.2 ⟨hA, hbA⟩, rfl⟩
    · refine ⟨U \ A, Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.sdiff_subset, ?_⟩,
        Finset.mem_sdiff.2 ⟨hb, hbA⟩⟩, ?_⟩
      · rw [Finset.card_sdiff_of_subset hAU]; omega
      · simp only [Finset.sdiff_sdiff_eq_self hAU]
        exact Sym2.eq_swap
  · intro A _
    rfl

section Forms

variable {α : Type*} [LinearOrder α] (F : Type*) [Field F]

/-- The space `Z_d(K)` of augmented simplicial cycles on the faces with `d` vertices. -/
def cycleSpace (K : Set (Finset α)) (d : ℕ) : Submodule F (Finset α →₀ F) :=
  Finsupp.supported F F (faces K d) ⊓ LinearMap.ker (bd F)

theorem cycleSpace_succ (K : Set (Finset α)) (d : ℕ) :
    cycleSpace F K (d + 1) = cycles F K d := rfl

variable {F} in
theorem bdFace_mem_cycleSpace {K : Set (Finset α)} (hK : ∀ s ∈ K, ∀ t ⊆ s, t ∈ K) {d : ℕ}
    {A : Finset α} (hA : A ∈ K) (hc : A.card = d + 1) : bdFace F A ∈ cycleSpace F K d := by
  rw [← bd_single_one]
  exact ⟨supp_bd F hK (Finsupp.single_mem_supported F 1 ⟨hA, hc⟩), bd_bd F _⟩

/-- The boundary of a set `A` as an element of `Z_d(K)`, and zero if it does not belong to it.
It belongs to it if `A` is a face with `d + 1` vertices. -/
def faceBoundary (K : Set (Finset α)) (d : ℕ) (A : Finset α) : cycleSpace F K d :=
  if h : bdFace F A ∈ cycleSpace F K d then ⟨bdFace F A, h⟩ else 0

variable {F}

theorem coe_faceBoundary {K : Set (Finset α)} (hK : ∀ s ∈ K, ∀ t ⊆ s, t ∈ K) {d : ℕ}
    {A : Finset α} (hA : A ∈ K) (hc : A.card = d + 1) :
    (faceBoundary F K d A : Finset α →₀ F) = bdFace F A := by
  rw [faceBoundary, dite_eq_left (bdFace_mem_cycleSpace hK hA hc)]

/-- The two properties of intersection forms on the space `Z_d(K)`, for symmetric forms:
boundaries of disjoint faces are orthogonal, and for every face `J` with `2d + 1` vertices and every
`v ∈ J` the values on the pairs of boundaries of `v ∪ A` and `v ∪ C`, for the unordered pairs of
disjoint sets with `d` elements and `A ∪ C = J \ {v}`, have the sum one. -/
structure IsIntersectionForm (K : Set (Finset α)) (d : ℕ)
    (B : LinearMap.BilinForm F (cycleSpace F K d)) : Prop where
  symm : ∀ x y, B x y = B y x
  disjoint : ∀ A ∈ K, ∀ C ∈ K, A.card = d + 1 → C.card = d + 1 → Disjoint A C →
    B (faceBoundary F K d A) (faceBoundary F K d C) = 0
  splitting : ∀ J ∈ K, J.card = 2 * d + 1 → ∀ v ∈ J,
    ∑ p ∈ splittings (J.erase v) d,
      Sym2.lift ⟨fun A C => B (faceBoundary F K d (insert v A)) (faceBoundary F K d (insert v C)),
        fun _ _ => symm _ _⟩ p = 1

end Forms

section Coordinates

universe u
variable {α F : Type u} [Fintype α] [LinearOrder α] [Field F]

/-- The cycles, as functions on the faces with `d` vertices, are the kernel of the boundary
matrix. -/
def cycleSpaceEquiv {K : Set (Finset α)} (hK : ∀ s ∈ K, ∀ t ⊆ s, t ∈ K) (d : ℕ) :
    cycleSpace F K d ≃ₗ[F] LinearMap.ker (boundaryMatrix (F := F) K d).mulVecLin where
  toFun z := ⟨fun P => (z : Finset α →₀ F) P.val, restrict_chain_closed _ z.2.1 z.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨chainEquiv.symm (extendRow y.1), (chainDegree_iff _ _ _).1 fun s hs => by
      by_contra h
      exact hs (by simp [extendRow, h]), by
    have h := extendRow_boundary_zero hK y.1 (LinearMap.mem_ker.1 y.2)
    exact (chainEquiv (F := F) (α := α)).injective (h.trans (map_zero _).symm)⟩
  left_inv z := by
    refine Subtype.ext (Finsupp.ext fun s => ?_)
    rw [chainEquiv_symm_apply]
    by_cases hs : s ∈ K ∧ s.card = d
    · simp [extendRow, hs]
    · have hz : (z : Finset α →₀ F) s = 0 := by
        by_contra h
        exact hs ((supp_iff F).1 z.2.1 s h)
      simp [extendRow, hs, hz]
  right_inv y := by
    refine Subtype.ext (funext fun P => ?_)
    change (chainEquiv.symm (extendRow y.1) : Finset α →₀ F) P.val = _
    rw [chainEquiv_symm_apply, extendRow_face]

/-- The canonical basis of the space of cycles. -/
def cycleSpaceBasis {K : Set (Finset α)} (hK : ∀ s ∈ K, ∀ t ⊆ s, t ∈ K) (d : ℕ) :
    Module.Basis (Fin (cycleDim (F := F) K d)) F (cycleSpace F K d) :=
  (cycleBasis (F := F) K d).map (cycleSpaceEquiv hK d).symm

theorem repr_faceBoundary {K : Set (Finset α)} (hK : ∀ s ∈ K, ∀ t ⊆ s, t ∈ K) {d : ℕ}
    (A : Face K (d + 1)) :
    ⇑((cycleSpaceBasis (F := F) hK d).repr (faceBoundary F K d A.val)) =
      canonicalBoundaryCoords K d hK A := by
  have h : cycleSpaceEquiv hK d (faceBoundary F K d A.val) =
      ⟨boundaryVector A, boundaryVector_closed K d hK A⟩ := by
    refine Subtype.ext (funext fun P => ?_)
    change (faceBoundary F K d A.val : Finset α →₀ F) P.val = _
    rw [coe_faceBoundary hK A.2.1 A.2.2]
    rfl
  unfold canonicalBoundaryCoords
  rw [← h]
  rfl

theorem dotProduct_coords {K : Set (Finset α)} (hK : ∀ s ∈ K, ∀ t ⊆ s, t ∈ K) {d : ℕ}
    (B : LinearMap.BilinForm F (cycleSpace F K d)) (A C : Face K (d + 1)) :
    dotProduct (canonicalBoundaryCoords K d hK A)
        (LinearMap.BilinForm.toMatrix (cycleSpaceBasis hK d) B *ᵥ
          canonicalBoundaryCoords K d hK C) =
      B (faceBoundary F K d A.val) (faceBoundary F K d C.val) := by
  rw [← repr_faceBoundary hK A, ← repr_faceBoundary hK C,
    LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
  simp only [← Module.Basis.equivFun_apply, LinearEquiv.symm_apply_apply]

/-- The rank of the matrix of a symmetric form is at most the rank of the form. -/
theorem rank_toMatrix_le {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype ι]
    [DecidableEq ι]
    (b : Module.Basis ι F V) (B : LinearMap.BilinForm F V)
    (hB : ∀ x y, B x y = B y x) :
    (LinearMap.BilinForm.toMatrix b B).rank ≤ Module.finrank F (LinearMap.range B) := by
  have : Module.Finite F V := Module.Finite.of_basis b
  let ev : Module.Dual F V →ₗ[F] (ι → F) := LinearMap.pi fun i => LinearMap.applyₗ (b i)
  have h : (LinearMap.BilinForm.toMatrix b B).mulVecLin =
      (ev ∘ₗ B) ∘ₗ b.equivFun.symm.toLinearMap := by
    refine LinearMap.ext fun x => funext fun i => ?_
    have h1 : (LinearMap.BilinForm.toMatrix b B).mulVecLin x i =
        ∑ j, B (b i) (b j) * x j := by
      simp [Matrix.mulVec, dotProduct, LinearMap.BilinForm.toMatrix_apply]
    rw [h1]
    change _ = B (b.equivFun.symm x) (b i)
    rw [hB, Module.Basis.equivFun_symm_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
  rw [Matrix.rank, h]
  refine (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans ?_
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

/-- The coordinates of a bilinear form with the intersection properties. -/
def IsIntersectionForm.cycleForm {K : Set (Finset α)} (hK : ∀ s ∈ K, ∀ t ⊆ s, t ∈ K) {d : ℕ}
    (hd : 0 < d) {B : LinearMap.BilinForm F (cycleSpace F K d)} (hB : IsIntersectionForm K d B) :
    CycleForm (F := F) K d where
  k := cycleDim (F := F) K d
  T := canonicalCycleMatrix K d
  B := LinearMap.BilinForm.toMatrix (cycleSpaceBasis hK d) B
  R := canonicalBoundaryCoords K d hK
  injective_T := canonicalCycleMatrix_injective K d
  range_T := canonicalCycleMatrix_range K d
  boundary_R := canonicalBoundaryCoords_spec K d hK
  symmetric_B := by
    ext i j
    simp only [Matrix.transpose_apply, LinearMap.BilinForm.toMatrix_apply]
    exact hB.symm _ _
  C1 A C h := by
    rw [dotProduct_coords hK]
    exact hB.disjoint _ A.2.1 _ C.2.1 A.2.2 C.2.2 h
  C2 J hJ v b hv hvK hb := by
    have hU : (insert v J).erase v = J := Finset.erase_insert hv
    have h := hB.splitting (insert v J) hvK (by rw [Finset.card_insert_of_notMem hv, hJ]) v
      (Finset.mem_insert_self v J)
    rw [hU, sum_splittings hJ hb] at h
    rw [← h]
    refine Finset.sum_bij (fun A _ => A.val) ?_ ?_ ?_ ?_
    · intro A _
      exact Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2
        ⟨A.2.1, by have := A.2.2.1; omega⟩, A.2.2.2⟩
    · intro A _ A' _ h
      exact Subtype.ext h
    · intro A hA
      obtain ⟨hA, hbA⟩ := Finset.mem_filter.1 hA
      obtain ⟨hA1, hA2⟩ := Finset.mem_powersetCard.1 hA
      exact ⟨⟨A, hA1, by omega, hbA⟩, Finset.mem_univ _, rfl⟩
    · intro A _
      have hAc : A.val.card = d := by have := A.2.2.1; omega
      have hA : insert v A.val ∈ K ∧ (insert v A.val).card = d + 1 :=
        ⟨hK _ hvK _ (Finset.insert_subset_insert v A.2.1), by
          rw [Finset.card_insert_of_notMem fun h => hv (A.2.1 h), hAc]⟩
      have hC : insert v (J \ A.val) ∈ K ∧ (insert v (J \ A.val)).card = d + 1 :=
        ⟨hK _ hvK _ (Finset.insert_subset_insert v Finset.sdiff_subset), by
          rw [Finset.card_insert_of_notMem fun h => hv (Finset.mem_sdiff.1 h).1,
            Finset.card_sdiff_of_subset A.2.1]
          omega⟩
      have := dotProduct_coords hK B ⟨_, hA⟩ ⟨_, hC⟩
      refine Eq.trans ?_ this
      simp only [rawCoords, dite_eq_left hA, dite_eq_left hC]

theorem IsIntersectionForm.rank_cycleForm_le {K : Set (Finset α)}
    (hK : ∀ s ∈ K, ∀ t ⊆ s, t ∈ K) {d : ℕ} (hd : 0 < d)
    {B : LinearMap.BilinForm F (cycleSpace F K d)} (hB : IsIntersectionForm K d B) :
    (hB.cycleForm hK hd).B.rank ≤ Module.finrank F (LinearMap.range B) := by
  have h : (hB.cycleForm hK hd).B = LinearMap.BilinForm.toMatrix (cycleSpaceBasis hK d) B := rfl
  have h' := rank_toMatrix_le (V := cycleSpace F K d) (cycleSpaceBasis hK d) B
  rw [h]
  exact h' hB.symm

/-- The rank inequality for forms with coordinates, for vertices and scalars in the same
universe. -/
theorem cycleForm_rank_le [CharP F 2] {K H : Set (Finset α)} (hK : ∀ s ∈ K, ∀ t ⊆ s, t ∈ K)
    {D : ℕ} (h : RobustlyConic K D) {T : Finset α} (hH : H = Link K T) {d : ℕ} (hd : 1 ≤ d)
    (hT : d + T.card ≤ D) (P : CycleForm (F := F) H d) {n : ℕ} (hP : P.B.rank ≤ n) :
    coeffA d * (faceCount H d : ℝ) - coeffB d * (faceCount H (d - 1) : ℝ) ≤ (n : ℝ) := by
  subst hH
  have h1 := cycleForm_rank hK h d hd T (by omega) F P
  have h2 : (P.B.rank : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hP
  exact h1.trans h2

end Coordinates

section Transport

variable {α β F : Type*} [LinearOrder α] [LinearOrder β] [Field F]

/-- The image of a family of faces under a bijection of the vertices. -/
def relabel (e : α ≃ β) (K : Set (Finset α)) : Set (Finset β) :=
  {s | s.map e.symm.toEmbedding ∈ K}

omit [LinearOrder α] [LinearOrder β] in
theorem map_symm_map (e : α ≃ β) (s : Finset α) :
    (s.map e.toEmbedding).map e.symm.toEmbedding = s := by
  ext; simp

omit [LinearOrder α] [LinearOrder β] in
theorem map_map_symm (e : α ≃ β) (s : Finset β) :
    (s.map e.symm.toEmbedding).map e.toEmbedding = s := by
  ext; simp

omit [LinearOrder α] [LinearOrder β] in
theorem map_mem_relabel (e : α ≃ β) (K : Set (Finset α)) (s : Finset α) :
    s.map e.toEmbedding ∈ relabel e K ↔ s ∈ K := by
  rw [relabel, Set.mem_ofPred_eq, map_symm_map]

omit [LinearOrder α] [LinearOrder β] in
theorem relabel_down (e : α ≃ β) {K : Set (Finset α)} (hK : ∀ s ∈ K, ∀ t ⊆ s, t ∈ K) :
    ∀ s ∈ relabel e K, ∀ t ⊆ s, t ∈ relabel e K :=
  fun _ hs _ ht => hK _ hs _ (Finset.map_subset_map.2 ht)

theorem relabel_link (e : α ≃ β) (K : Set (Finset α)) (T : Finset α) :
    Link (relabel e K) (T.map e.toEmbedding) = relabel e (Link K T) := by
  ext s
  obtain ⟨s, rfl⟩ : ∃ t : Finset α, t.map e.toEmbedding = s := ⟨_, map_map_symm e s⟩
  rw [map_mem_relabel]
  change Disjoint (T.map _) (s.map _) ∧ T.map _ ∪ s.map _ ∈ relabel e K ↔ _
  rw [Finset.disjoint_map, ← Finset.map_union, map_mem_relabel]
  rfl

theorem RobustlyConic.relabel (e : α ≃ β) {K : Set (Finset α)} {D : ℕ} (h : RobustlyConic K D) :
    RobustlyConic (relabel e K) D := by
  intro U hU
  obtain ⟨A, hA, hAU⟩ := h (U.map e.symm.toEmbedding) (by rwa [Finset.card_map])
  refine ⟨A.map e.toEmbedding, by rwa [Finset.card_map], fun v hv => ?_⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hv
  refine ⟨fun h' => (hAU a ha).1 (Finset.mem_map.2 ⟨_, h', by simp⟩), fun s hs hsU => ?_⟩
  have := (hAU a ha).2 _ hs (Finset.map_subset_map.2 hsU)
  change (insert (e a) s).map e.symm.toEmbedding ∈ K
  rw [Finset.map_insert]
  simpa using this

omit [LinearOrder α] [LinearOrder β] in
theorem faceCount_relabel [Fintype α] [Fintype β] (e : α ≃ β) (K : Set (Finset α)) (n : ℕ) :
    faceCount (relabel e K) n = faceCount K n := by
  refine Fintype.card_congr ⟨fun s => ⟨s.1.map e.symm.toEmbedding, s.2.1, ?_⟩,
    fun s => ⟨s.1.map e.toEmbedding, (map_mem_relabel e K _).2 s.2.1, ?_⟩,
    fun s => Subtype.ext (map_map_symm e _), fun s => Subtype.ext (map_symm_map e _)⟩
  · rw [Finset.card_map, s.2.2]
  · rw [Finset.card_map, s.2.2]

/-- The bijection of chains that is induced by a bijection of the vertices. -/
def relabelChain (F : Type*) [Field F] (e : α ≃ β) : (Finset α →₀ F) ≃ₗ[F] (Finset β →₀ F) :=
  Finsupp.domLCongr (Equiv.finsetCongr e)

variable [CharP F 2]

theorem relabelChain_bdFace (e : α ≃ β) (s : Finset α) :
    relabelChain F e (bdFace F s) = bdFace F (s.map e.toEmbedding) := by
  have h1 : ∀ (γ : Type _) [LinearOrder γ] (t : Finset γ),
      bdFace F t = ∑ v ∈ t, single (t.erase v) (1 : F) := fun γ _ t =>
    Finset.sum_congr rfl fun v _ => by rw [charTwo_sgn, one_smul]
  have h2 : ∀ (γ : Type _) [LinearOrder γ] (t : Finset γ),
      bdFace F t = ∑ v ∈ t, single (t.erase v) (1 : F) := fun γ _ t =>
    Finset.sum_congr rfl fun v _ => by rw [charTwo_sgn, one_smul]
  rw [h1 α, h2 β, map_sum, Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [relabelChain, Finsupp.domLCongr_single, Equiv.finsetCongr_apply]
  congr 1
  exact Finset.map_erase _ _ _

theorem relabelChain_bd (e : α ≃ β) (z : Finset α →₀ F) :
    relabelChain F e (bd F z) = bd F (relabelChain F e z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single s a =>
    rw [bd_single, map_smul, relabelChain_bdFace, relabelChain, Finsupp.domLCongr_single,
      bd_single, Equiv.finsetCongr_apply]

theorem relabelChain_mem (e : α ≃ β) (K : Set (Finset α)) (d : ℕ) (z : Finset α →₀ F) :
    relabelChain F e z ∈ cycleSpace F (relabel e K) d ↔ z ∈ cycleSpace F K d := by
  have hb : bd F (relabelChain F e z) = 0 ↔ bd F z = 0 := by
    rw [← relabelChain_bd, LinearEquiv.map_eq_zero_iff]
  have hs : supp F (relabel e K) d (relabelChain F e z) ↔ supp F K d z := by
    rw [supp_iff, supp_iff]
    have h : ∀ s : Finset α, relabelChain F e z (s.map e.toEmbedding) = z s := fun s => by
      change z ((Equiv.finsetCongr e).symm (s.map e.toEmbedding)) = z s
      congr 1
      exact map_symm_map e s
    constructor
    · intro H s hs
      have := H (s.map e.toEmbedding) (by rwa [h])
      rwa [map_mem_relabel, Finset.card_map] at this
    · intro H s hs
      obtain ⟨s, rfl⟩ : ∃ t : Finset α, t.map e.toEmbedding = s := ⟨_, map_map_symm e s⟩
      rw [h] at hs
      rw [map_mem_relabel, Finset.card_map]
      exact H s hs
  exact and_congr hs hb

/-- The bijection of the spaces of cycles that is induced by a bijection of the vertices. -/
def relabelCycles (F : Type*) [Field F] [CharP F 2] (e : α ≃ β) (K : Set (Finset α)) (d : ℕ) :
    cycleSpace F K d ≃ₗ[F] cycleSpace F (relabel e K) d :=
  (relabelChain F e).ofSubmodules _ _ (by
    ext z
    obtain ⟨z, rfl⟩ := (relabelChain F e).surjective z
    rw [relabelChain_mem, Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, hyz⟩
      rwa [← (relabelChain F e).injective hyz]
    · exact fun hz => ⟨z, hz, rfl⟩)

theorem relabelCycles_faceBoundary (e : α ≃ β) (K : Set (Finset α)) (d : ℕ) (A : Finset α) :
    relabelCycles F e K d (faceBoundary F K d A) =
      faceBoundary F (relabel e K) d (A.map e.toEmbedding) := by
  refine Subtype.ext ?_
  change relabelChain F e (faceBoundary F K d A) = _
  have h := relabelChain_mem (F := F) e K d (bdFace F A)
  rw [relabelChain_bdFace] at h
  by_cases hA : bdFace F A ∈ cycleSpace F K d
  · rw [faceBoundary, faceBoundary, dite_eq_left hA, dite_eq_left (h.2 hA)]
    exact relabelChain_bdFace e A
  · rw [faceBoundary, faceBoundary, dite_eq_right hA, dite_eq_right (mt h.1 hA)]
    exact map_zero _

theorem relabelCycles_symm_faceBoundary (e : α ≃ β) (K : Set (Finset α)) (d : ℕ) (A : Finset α) :
    (relabelCycles F e K d).symm (faceBoundary F (relabel e K) d (A.map e.toEmbedding)) =
      faceBoundary F K d A := by
  rw [← relabelCycles_faceBoundary, LinearEquiv.symm_apply_apply]

theorem IsIntersectionForm.relabel (e : α ≃ β) {K : Set (Finset α)} {d : ℕ}
    {B : LinearMap.BilinForm F (cycleSpace F K d)} (hB : IsIntersectionForm K d B) :
    IsIntersectionForm (relabel e K) d
      (LinearMap.BilinForm.congr (relabelCycles F e K d) B) where
  symm x y := hB.symm _ _
  disjoint A hA C hC hAc hCc h := by
    obtain ⟨A, rfl⟩ : ∃ t : Finset α, t.map e.toEmbedding = A := ⟨_, map_map_symm e A⟩
    obtain ⟨C, rfl⟩ : ∃ t : Finset α, t.map e.toEmbedding = C := ⟨_, map_map_symm e C⟩
    rw [LinearMap.BilinForm.congr_apply, relabelCycles_symm_faceBoundary,
      relabelCycles_symm_faceBoundary]
    rw [map_mem_relabel] at hA hC
    rw [Finset.card_map] at hAc hCc
    exact hB.disjoint A hA C hC hAc hCc ((Finset.disjoint_map _).1 h)
  splitting J hJ hJc v hv := by
    obtain ⟨J, rfl⟩ : ∃ t : Finset α, t.map e.toEmbedding = J := ⟨_, map_map_symm e J⟩
    obtain ⟨v, hvJ, rfl⟩ := Finset.mem_map.1 hv
    rw [map_mem_relabel] at hJ
    rw [Finset.card_map] at hJc
    have h := hB.splitting J hJ hJc v hvJ
    have hc : (J.erase v).card = 2 * d := by rw [Finset.card_erase_of_mem hvJ]; omega
    have he : (J.map e.toEmbedding).erase (e.toEmbedding v) = (J.erase v).map e.toEmbedding :=
      (Finset.map_erase _ _ _).symm
    rw [he, ← h]
    symm
    refine Finset.sum_bij (fun p _ => p.map (Finset.map e.toEmbedding)) ?_ ?_ ?_ ?_
    · intro p hp
      induction p with
      | _ A C =>
      rw [Sym2.map_mk, mk_mem_splittings (by rw [Finset.card_map, hc]), Finset.disjoint_map,
        ← Finset.map_union, Finset.card_map, Finset.card_map, Finset.map_inj]
      exact (mk_mem_splittings hc A C).1 hp
    · intro p _ q _ hpq
      exact Sym2.map.injective (Finset.map_injective _) hpq
    · intro p hp
      induction p with
      | _ A C =>
      obtain ⟨A, rfl⟩ : ∃ t : Finset α, t.map e.toEmbedding = A := ⟨_, map_map_symm e A⟩
      obtain ⟨C, rfl⟩ : ∃ t : Finset α, t.map e.toEmbedding = C := ⟨_, map_map_symm e C⟩
      rw [mk_mem_splittings (by rw [Finset.card_map, hc]), Finset.disjoint_map,
        ← Finset.map_union, Finset.card_map, Finset.card_map, Finset.map_inj] at hp
      exact ⟨s(A, C), (mk_mem_splittings hc A C).2 hp, rfl⟩
    · intro p _
      induction p with
      | _ A C =>
      simp only [Sym2.map_mk, Sym2.lift_mk, LinearMap.BilinForm.congr_apply]
      have hi : ∀ A : Finset α, insert (e.toEmbedding v) (A.map e.toEmbedding) =
          (insert v A).map e.toEmbedding := fun A => (Finset.map_insert _ _ _).symm
      rw [hi, hi, relabelCycles_symm_faceBoundary, relabelCycles_symm_faceBoundary]

end Transport

/-- **The rank inequality for robustly conic complexes.**  Let `D ≥ 1`, let `K` be a robustly
`D`-conic complex, let `T` be a face of `K`, possibly empty, and let `1 ≤ d` and `d + |T| ≤ D`.  Let
`H` be the link of `T` in `K`, and let `F` be a field of characteristic two.  Every symmetric
bilinear form `B` on `Z_d(H)` that has the two intersection properties satisfies
`rank B ≥ a_d f_{d-1}(H) - b_d f_{d-2}(H)`. -/
theorem rank_conicForm {α F : Type*} [Fintype α] [LinearOrder α] [Field F] [CharP F 2]
    {K : Set (Finset α)} (hK : ∀ s ∈ K, ∀ t ⊆ s, t ∈ K) {D : ℕ} (h : RobustlyConic K D)
    {T : Finset α} {d : ℕ} (hd : 1 ≤ d) (hT : d + T.card ≤ D)
    (B : LinearMap.BilinForm F (cycleSpace F (Link K T) d))
    (hB : IsIntersectionForm (Link K T) d B) :
    coeffA d * (faceCount (Link K T) d : ℝ) - coeffB d * (faceCount (Link K T) (d - 1) : ℝ) ≤
      (Module.finrank F (LinearMap.range B) : ℝ) := by
  let e : α ≃ ULift (Fin (Fintype.card α)) := (Fintype.equivFin α).trans Equiv.ulift.symm
  have : LinearOrder (ULift (Fin (Fintype.card α))) := inferInstance
  have hH : ∀ s ∈ relabel e (Link K T), ∀ t ⊆ s, t ∈ relabel e (Link K T) :=
    relabel_down e (link_down K T hK)
  have key := cycleForm_rank_le (relabel_down e hK) (h.relabel e) (relabel_link e K T).symm hd
    (by rwa [Finset.card_map]) ((hB.relabel e).cycleForm hH hd)
    ((hB.relabel e).rank_cycleForm_le hH hd)
  rw [faceCount_relabel, faceCount_relabel] at key
  refine key.trans (le_of_eq (congrArg Nat.cast ?_))
  have hr : LinearMap.range (LinearMap.BilinForm.congr (relabelCycles F e (Link K T) d) B) =
      (LinearMap.range B).map (relabelCycles F e (Link K T) d).dualMap.symm.toLinearMap := by
    ext f
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨(relabelCycles F e (Link K T) d).symm x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨relabelCycles F e (Link K T) d x, LinearMap.ext fun y => ?_⟩
      change B ((relabelCycles F e (Link K T) d).symm (relabelCycles F e (Link K T) d x)) _ = _
      rw [LinearEquiv.symm_apply_apply]
      rfl
  rw [hr, LinearEquiv.finrank_map_eq]

/-- The rank inequality for the empty face `T`: a form with the two intersection properties on the
cycles with `d ≤ D` vertices of a robustly `D`-conic complex `K` has rank at least
`a_d f_{d-1}(K) - b_d f_{d-2}(K)`. -/
theorem rank_conicForm_self {α F : Type*} [Fintype α] [LinearOrder α] [Field F] [CharP F 2]
    {K : Set (Finset α)} (hK : ∀ s ∈ K, ∀ t ⊆ s, t ∈ K) {D : ℕ} (h : RobustlyConic K D)
    {d : ℕ} (hd : 1 ≤ d) (hdD : d ≤ D) (B : LinearMap.BilinForm F (cycleSpace F K d))
    (hB : IsIntersectionForm K d B) :
    coeffA d * (faceCount K d : ℝ) - coeffB d * (faceCount K (d - 1) : ℝ) ≤
      (Module.finrank F (LinearMap.range B) : ℝ) := by
  have key : ∀ H : Set (Finset α), Link K ∅ = H →
      ∀ B : LinearMap.BilinForm F (cycleSpace F H d), IsIntersectionForm H d B →
      coeffA d * (faceCount H d : ℝ) - coeffB d * (faceCount H (d - 1) : ℝ) ≤
        (Module.finrank F (LinearMap.range B) : ℝ) := by
    rintro _ rfl B hB
    exact rank_conicForm hK h hd (by simpa using hdD) B hB
  exact key K (by ext s; simp [Link]) B hB

/-- The constants for `d = 2` are `a_2 = 1/16` and `b_2 = 33/16`. -/
theorem coeff_two : coeffA 2 = 1 / 16 ∧ coeffB 2 = 33 / 16 := by
  constructor <;> norm_num [coeffA, coeffB, gamma]

end TopComb.Heawood
