module

public import TopComb.HW.FKTWeberGP
public import TopComb.MW.PLB.GenPos

@[expose] public section

/-!
# Step B of Weber's theorem: faces that meet `σ` cleanly miss the double points (W4)

A face `T` of `L` that precedes `τ = σ^q`, or is disjoint from `σ = σ^p`, meets `σ` cleanly, and `f`
is injective on `|L|`; so `f(T) ∩ f(σ) ∩ f(τ) ⊆ f(σ ∩ τ)` (`image_inter_inter_subset`). This is
the reason for the disjointness in (vi), (vii) of the proof of Weber's Lemma 5 ([We67, §6]).

* `image_inter_inter_subset`, `image_inter_subset_boundary_left`,
  `image_inter_subset_boundary_right`, `clean_of_disjoint`, `not_subset_of_rank_lt`,
  `not_subset_of_disjoint`, `prop7_face_hyps`: the faces of `Q` and the faces not adjacent to `σ`
  in the situation of `WeberProp7Stmt`.
* `disjoint_image_outerSlice`: `f(σ ∩ τ)` misses the image of the outer slice.
* `disjoint_link_of_inter`, `disjoint_union_of_inter`: `Y = (C₁ ∪ C₂) ∩ S` and
  `X = C₁ ∪ C₂ ∪ C₃` miss `f(T)`.
-/

noncomputable section

open Set Finset Geometry

namespace TopComb.HW

variable {N d : ℕ}

/-! ### Faces of `Q` and faces not adjacent to `σ` -/

/-- `face (σ ∩ τ) = face σ ∩ face τ`. -/
theorem face_inter (σ τ : Finset (Fin (N + 1))) : face (σ ∩ τ) = face σ ∩ face τ := by
  ext x
  exact ⟨fun h => ⟨⟨h.1, h.2.trans Finset.inter_subset_left⟩,
      ⟨h.1, h.2.trans Finset.inter_subset_right⟩⟩,
    fun h => ⟨h.1.1, Finset.subset_inter h.1.2 h.2.2⟩⟩

/-- The common points of `face σ` and `face U` lie in the facets of `σ` when `σ ⊄ U`. -/
theorem face_inter_subset_boundary {σ U : Finset (Fin (N + 1))} (h : ¬ σ ⊆ U) :
    face σ ∩ face U ⊆ ⋃ i ∈ σ, face (σ.erase i) := by
  obtain ⟨i, hiσ, hiU⟩ := Finset.not_subset.1 h
  rintro x ⟨hxσ, hxU⟩
  refine mem_biUnion hiσ ⟨hxσ.1, fun j hj => Finset.mem_erase.2 ⟨?_, hxσ.2 hj⟩⟩
  rintro rfl
  exact hiU (hxU.2 hj)

/-- The images of two faces of `L` meet in the image of their common points (`f` injective on
`|L|`). -/
theorem image_face_inter_image_face_subset {S : Set (Finset (Fin (N + 1)))}
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hfS : InjOn f (spaceOf S)) {T τ : Finset (Fin (N + 1))}
    (hT : T ∈ S) (hτ : τ ∈ S) : f '' face T ∩ f '' face τ ⊆ f '' (face T ∩ face τ) := by
  rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
  have hxy : y = x := hfS (mem_iUnion₂.2 ⟨τ, hτ, hy⟩) (mem_iUnion₂.2 ⟨T, hT, hx⟩) hyx
  subst hxy
  exact ⟨y, ⟨hx, hy⟩, rfl⟩

/-- **The triple points over a clean face lie over the common face.** If `f` is injective on
`|L|`, `T, τ` are faces of `L` and `T` meets `σ` cleanly, then
`f(T) ∩ f(σ) ∩ f(τ) ⊆ f(σ ∩ τ)`. -/
theorem image_inter_inter_subset {S : Set (Finset (Fin (N + 1)))}
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hfS : InjOn f (spaceOf S))
    {σ τ T : Finset (Fin (N + 1))} (hτ : τ ∈ S) (hT : T ∈ S) (hcl : Clean f σ T) :
    f '' face T ∩ f '' face σ ∩ f '' face τ ⊆ f '' face (σ ∩ τ) := by
  rintro _ ⟨⟨hyT, hyσ⟩, ⟨x, hx, rfl⟩⟩
  obtain ⟨z, hz, hzx⟩ := hcl ⟨hyσ, hyT⟩
  have hzT : z ∈ face T := ⟨hz.1, hz.2.trans Finset.inter_subset_right⟩
  have hzx' : z = x := hfS (mem_iUnion₂.2 ⟨T, hT, hzT⟩) (mem_iUnion₂.2 ⟨τ, hτ, hx⟩) hzx
  subst hzx'
  exact ⟨z, (face_inter σ τ).symm ▸ ⟨⟨hz.1, hz.2.trans Finset.inter_subset_left⟩, hx⟩, rfl⟩

/-- For faces `T, τ` of `L` with `τ ⊄ T`, `f(T) ∩ f(τ)` lies in the images of the facets of
`τ`. -/
theorem image_inter_subset_boundary_right {S : Set (Finset (Fin (N + 1)))}
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hfS : InjOn f (spaceOf S)) {τ T : Finset (Fin (N + 1))}
    (hτ : τ ∈ S) (hT : T ∈ S) (hτT : ¬ τ ⊆ T) :
    f '' face T ∩ f '' face τ ⊆ ⋃ i ∈ τ, f '' face (τ.erase i) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := image_face_inter_image_face_subset hfS hT hτ hy
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (face_inter_subset_boundary hτT ⟨hx.2, hx.1⟩)
  exact mem_biUnion hi ⟨x, hxi, rfl⟩

/-- If `T` meets `σ` cleanly and `σ ⊄ T`, then `f(T) ∩ f(σ)` lies in the images of the facets of
`σ`. -/
theorem image_inter_subset_boundary_left {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {σ T : Finset (Fin (N + 1))} (hcl : Clean f σ T) (hσT : ¬ σ ⊆ T) :
    f '' face T ∩ f '' face σ ⊆ ⋃ i ∈ σ, f '' face (σ.erase i) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hcl ⟨hy.2, hy.1⟩
  rw [face_inter] at hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (face_inter_subset_boundary hσT hx)
  exact mem_biUnion hi ⟨x, hxi, rfl⟩

/-- Under Weber's invariant, faces disjoint from `σ` meet `σ` cleanly. -/
theorem clean_of_disjoint {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : WInv K f)
    {σ T : Finset (Fin (N + 1))} (hσK : σ ∈ K.faces) (hTK : T ∈ K.faces) (h : Disjoint σ T) :
    Clean f σ T := fun _ hy =>
  absurd hy.2 (Set.disjoint_left.1 (hf.2.2 σ hσK T hTK h) hy.1)

/-- A face of `L` that precedes `τ` in the order `rank` does not contain `τ`. -/
theorem not_subset_of_rank_lt {S : Set (Finset (Fin (N + 1)))}
    {rank : Finset (Fin (N + 1)) → ℕ} (hmono : ∀ τ ∈ S, ∀ τ' ∈ S, τ' ⊂ τ → rank τ' < rank τ)
    {τ T : Finset (Fin (N + 1))} (hτ : τ ∈ S) (hT : T ∈ S) (hlt : rank T < rank τ) :
    ¬ τ ⊆ T := by
  intro hτT
  rcases hτT.eq_or_ssubset with rfl | hss
  · exact lt_irrefl _ hlt
  · exact lt_asymm hlt (hmono T hT τ hτ hss)

/-- A face disjoint from `σ` does not contain a face `τ` that meets `σ`. -/
theorem not_subset_of_disjoint {σ τ T : Finset (Fin (N + 1))} (hστ : (σ ∩ τ).Nonempty)
    (h : Disjoint σ T) : ¬ τ ⊆ T := by
  intro hτT
  obtain ⟨i, hi⟩ := hστ
  exact Finset.disjoint_left.1 h (Finset.mem_inter.1 hi).1 (hτT (Finset.mem_inter.1 hi).2)

/-- A new face `σ ∉ S` is not contained in a face of `L` (`S` closed under faces). -/
theorem not_subset_of_notMem {S : Set (Finset (Fin (N + 1)))} {σ T : Finset (Fin (N + 1))}
    (hσS : σ ∉ S) (hdown : ∀ τ ∈ S, ∀ τ' ⊆ τ, τ'.Nonempty → τ' ∈ S) (hσ : σ.Nonempty)
    (hT : T ∈ S) : ¬ σ ⊆ T := fun h => hσS (hdown T hT σ h hσ)

/-! ### The common face misses the outer slice -/

/-- The outer slice from a point `b` of a convex set `F` through a set `Λ` missing `F` misses
`F`. -/
theorem disjoint_outerSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T Λ F : Set E} {b : E} {φ : E → ℝ} (hF : Convex ℝ F) (hb : b ∈ F) (hΛ : Disjoint Λ F) :
    Disjoint (outerSlice T b Λ φ) F := by
  rw [Set.disjoint_left]
  rintro x ⟨-, -, t, ht, hxΛ⟩ hxF
  exact Set.disjoint_left.1 hΛ hxΛ (hF.lineMap_mem hb hxF ⟨ht.1.le, ht.2⟩)

/-- **The image of the outer slice `τ₂` misses the image of the common face.** For `ρ ⊆ τ`,
`b ∈ face ρ`, `f` injective on `face τ` and `Λ` mapped into a set `S` that misses `f(ρ)`. -/
theorem disjoint_image_outerSlice {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {τ ρ : Finset (Fin (N + 1))} (hinj : InjOn f (face τ)) (hρτ : ρ ⊆ τ)
    {b : Fin (N + 1) → ℝ} (hb : b ∈ face ρ) {Λ : Set (Fin (N + 1) → ℝ)} {Sph : Set (Fin d → ℝ)}
    (hΛ : ∀ x ∈ Λ, f x ∈ Sph) (hρS : f '' face ρ ∩ Sph = ∅) {φ : (Fin (N + 1) → ℝ) → ℝ} :
    Disjoint (f '' outerSlice (face τ) b Λ φ) (f '' face ρ) := by
  have hΛρ : Disjoint Λ (face ρ) := Set.disjoint_left.2 fun x hxΛ hxρ =>
    (Set.eq_empty_iff_forall_notMem.1 hρS) (f x) ⟨⟨x, hxρ, rfl⟩, hΛ x hxΛ⟩
  have hconv : Convex ℝ (face ρ) := by
    rw [face_eq_convexHull]; exact convex_convexHull ℝ _
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩
  have hxx : x' = x := hinj ⟨hx'.1, hx'.2.trans hρτ⟩ hx.1 hxx'
  subst hxx
  exact Set.disjoint_left.1 (disjoint_outerSlice hconv hb hΛρ) hx hx'

/-! ### `Y` and `X` miss the images -/

/-- **`Y` misses `f(T)`.** Let `C₁ ⊆ f(τ)`, `C₂ ⊆ f(σ)` meet a set `S` only in `f(σ) ∩ f(τ)`, let
`S` miss `f(σ ∩ τ)`, and let `f(T) ∩ f(σ) ∩ f(τ) ⊆ f(σ ∩ τ)`. Then `(C₁ ∪ C₂) ∩ S` misses
`f(T)`. -/
theorem disjoint_link_of_inter {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {σ τ T : Finset (Fin (N + 1))} {C₁ C₂ Sph : Set (Fin d → ℝ)} (hC₁ : C₁ ⊆ f '' face τ)
    (hC₂ : C₂ ⊆ f '' face σ) (hC₁S : C₁ ∩ Sph ⊆ f '' face σ) (hC₂S : C₂ ∩ Sph ⊆ f '' face τ)
    (hρS : f '' face (σ ∩ τ) ∩ Sph = ∅)
    (hT : f '' face T ∩ f '' face σ ∩ f '' face τ ⊆ f '' face (σ ∩ τ)) :
    Disjoint ((C₁ ∪ C₂) ∩ Sph) (f '' face T) := by
  rw [Set.disjoint_left]
  rintro y ⟨hyC, hyS⟩ hyT
  have hστ : y ∈ f '' face σ ∧ y ∈ f '' face τ := by
    rcases hyC with hy1 | hy2
    · exact ⟨hC₁S ⟨hy1, hyS⟩, hC₁ hy1⟩
    · exact ⟨hC₂ hy2, hC₂S ⟨hy2, hyS⟩⟩
  exact (Set.eq_empty_iff_forall_notMem.1 hρS) y ⟨hT ⟨⟨hyT, hστ.1⟩, hστ.2⟩, hyS⟩

/-- **`X = C₁ ∪ C₂ ∪ C₃` misses `f(T)`.** Let `C₁ ⊆ f(τ)` miss `f(σ ∩ τ)` and meet the images of
the facets of `τ` only in `f(σ)`; let `C₂ ⊆ f(σ)` meet the images of the facets of `σ` only in
`C₁`; let `C₃` miss `f(T)`. If `f(T) ∩ f(τ)` and `f(T) ∩ f(σ)` lie in the images of the facets of
`τ` resp. `σ`, and `f(T) ∩ f(σ) ∩ f(τ) ⊆ f(σ ∩ τ)`, then `C₁ ∪ C₂ ∪ C₃` misses `f(T)`. -/
theorem disjoint_union_of_inter {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {σ τ T : Finset (Fin (N + 1))} {C₁ C₂ C₃ : Set (Fin d → ℝ)} (hC₁ : C₁ ⊆ f '' face τ)
    (hC₁ρ : Disjoint C₁ (f '' face (σ ∩ τ)))
    (hC₁b : C₁ ∩ ⋃ i ∈ τ, f '' face (τ.erase i) ⊆ f '' face σ) (hC₂ : C₂ ⊆ f '' face σ)
    (hC₂b : C₂ ∩ ⋃ i ∈ σ, f '' face (σ.erase i) ⊆ C₁) (hC₃ : Disjoint C₃ (f '' face T))
    (hT : f '' face T ∩ f '' face σ ∩ f '' face τ ⊆ f '' face (σ ∩ τ))
    (hTτ : f '' face T ∩ f '' face τ ⊆ ⋃ i ∈ τ, f '' face (τ.erase i))
    (hTσ : f '' face T ∩ f '' face σ ⊆ ⋃ i ∈ σ, f '' face (σ.erase i)) :
    Disjoint (C₁ ∪ C₂ ∪ C₃) (f '' face T) := by
  have h1 : ∀ y ∈ C₁, y ∉ f '' face T := fun y hy1 hyT => by
    have hyτ := hC₁ hy1
    have hyσ := hC₁b ⟨hy1, hTτ ⟨hyT, hyτ⟩⟩
    exact Set.disjoint_left.1 hC₁ρ hy1 (hT ⟨⟨hyT, hyσ⟩, hyτ⟩)
  rw [Set.disjoint_left]
  rintro y ((hy1 | hy2) | hy3) hyT
  · exact h1 y hy1 hyT
  · exact h1 y (hC₂b ⟨hy2, hTσ ⟨hyT, hC₂ hy2⟩⟩) hyT
  · exact Set.disjoint_left.1 hC₃ hy3 hyT

/-! ### The faces of `Q` and the faces not adjacent to `σ` in the situation of Prop. 7 -/

/-- **The hypotheses on `T` of `disjoint_link_of_inter` and `disjoint_union_of_inter` in the
situation of Prop. 7** (`WeberProp7Stmt`: `f` injective on `|L|`, `σ ∉ S` new, `τ ∈ S`): they
hold for every face `T ∈ S` that meets `σ` cleanly and does not contain `τ`. This covers the
faces of `Q` (`rank T < rank τ`: `hfirst`, `not_subset_of_rank_lt`) and the faces of `L` not
adjacent to `σ` (`clean_of_disjoint`, `not_subset_of_disjoint`). -/
theorem prop7_face_hyps {S : Set (Finset (Fin (N + 1)))} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hfS : InjOn f (spaceOf S)) {σ τ T : Finset (Fin (N + 1))} (hσS : σ ∉ S)
    (hdown : ∀ τ ∈ S, ∀ τ' ⊆ τ, τ'.Nonempty → τ' ∈ S) (hσ : σ.Nonempty) (hτ : τ ∈ S)
    (hT : T ∈ S) (hcl : Clean f σ T) (hτT : ¬ τ ⊆ T) :
    f '' face T ∩ f '' face σ ∩ f '' face τ ⊆ f '' face (σ ∩ τ) ∧
      f '' face T ∩ f '' face τ ⊆ ⋃ i ∈ τ, f '' face (τ.erase i) ∧
      f '' face T ∩ f '' face σ ⊆ ⋃ i ∈ σ, f '' face (σ.erase i) :=
  ⟨image_inter_inter_subset hfS hτ hT hcl, image_inter_subset_boundary_right hfS hτ hT hτT,
    image_inter_subset_boundary_left hcl (not_subset_of_notMem hσS hdown hσ hT)⟩

end TopComb.HW
