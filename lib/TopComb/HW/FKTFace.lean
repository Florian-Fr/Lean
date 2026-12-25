module

public import TopComb.HW.FKTCollar
public import TopComb.HW.FKTTrace

@[expose] public section

/-!
# Step B of Weber's theorem: the faces of `K` as simplices

* `vtx σ`: the vertices of the face `σ` of the standard simplex; `convexHull_vtx`,
  `affineIndependent_vtx`; `carrier σ b`: the vertices of `σ` on which `b` is positive.
* `homExt G f b ε`: the homogeneous extension `x ↦ G (f (b + ε (x - b))) / ε`; it is PL if `f` and
  `G` are (`isPiecewiseAffineOn_homExt`).
* `weberSlice T b Gf Λ`: Weber's slice of a face `T = face τ` for faces of `K`, the union of the
  rays in `T` from `b` through the link part `Λ = T ∩ f⁻¹ S` (`S` the link sphere of `∂N`).
  It is a cone from `b` (`lineMap_mem_weberSlice`) and meets `∂N` inside the link sphere
  (`image_weberSlice_inter_subset`).
-/

noncomputable section

open Set Finset

namespace TopComb.HW

/-! ### (b) The homogeneous extension -/

section HomExt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
variable {G : (Fin d → ℝ) → ℝ} {f : E → Fin d → ℝ} {b : E} {X : Set E} {ε : ℝ}

/-- The homogeneous extension `x ↦ G (f (b + ε (x - b))) / ε` of `G ∘ f` from the centre `b`. -/
def homExt (G : (Fin d → ℝ) → ℝ) (f : E → Fin d → ℝ) (b : E) (ε : ℝ) (x : E) : ℝ :=
  G (f (AffineMap.lineMap b x ε)) / ε

/-- `homExt` is PL where `f` and `G` are. -/
theorem isPiecewiseAffineOn_homExt {T : Set E} (hf : TauCeti.IsPiecewiseAffineOn f T)
    (hGpl : TauCeti.IsPiecewiseAffineOn G univ)
    (hmaps : MapsTo (fun x => AffineMap.lineMap b x ε) X T) :
    TauCeti.IsPiecewiseAffineOn (homExt G f b ε) X := by
  have hl : TauCeti.IsPiecewiseAffineOn (fun x => AffineMap.lineMap b x ε) X :=
    (TauCeti.isPiecewiseAffineOn_continuousAffineMap
      ((ε • ContinuousLinearMap.id ℝ E).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ E ((1 - ε) • b)) X).congr fun x _ => by
      simp [AffineMap.lineMap_apply_module, add_comm]
  have hc := hGpl.comp (hf.comp hl hmaps) (mapsTo_univ _ _)
  exact (hc.clm_comp (ε⁻¹ • ContinuousLinearMap.id ℝ ℝ)).congr fun x _ => by
    simp [homExt, div_eq_inv_mul]

end HomExt

/-! ### (c) The faces of `K` as simplices, and the transport by `f` -/

section Face

variable {N d : ℕ}

/-- The vertices `eᵢ`, `i ∈ σ`, of the face `σ` of the standard simplex. -/
def vtx (σ : Finset (Fin (N + 1))) : Finset (Fin (N + 1) → ℝ) :=
  σ.image fun i => (Pi.single i 1 : Fin (N + 1) → ℝ)

theorem single_injective :
    Function.Injective fun i : Fin (N + 1) => (Pi.single i 1 : Fin (N + 1) → ℝ) := by
  intro i j h
  have := congrFun h i
  by_contra hij
  simp [hij] at this

theorem convexHull_vtx (σ : Finset (Fin (N + 1))) :
    convexHull ℝ (vtx σ : Set (Fin (N + 1) → ℝ)) = face σ := by
  rw [face_eq_convexHull, vtx, Finset.coe_image]

theorem affineIndependent_vtx (σ : Finset (Fin (N + 1))) :
    AffineIndependent ℝ ((↑) : vtx σ → Fin (N + 1) → ℝ) := by
  have h : AffineIndependent ℝ fun j : Fin (N + 1) => (Pi.single j 1 : Fin (N + 1) → ℝ) := by
    convert (Pi.basisFun ℝ (Fin (N + 1))).linearIndependent.affineIndependent using 1
    funext j
    simp
  refine h.range.mono ?_
  intro x hx
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  exact ⟨i, rfl⟩

theorem vtx_erase (σ : Finset (Fin (N + 1))) (i : Fin (N + 1)) :
    (vtx σ).erase (Pi.single i 1) = vtx (σ.erase i) :=
  (Finset.image_erase single_injective σ i).symm

theorem vtx_sdiff (σ γ : Finset (Fin (N + 1))) : vtx σ \ vtx γ = vtx (σ \ γ) :=
  (Finset.image_sdiff σ γ single_injective).symm

theorem face_erase_subset (σ : Finset (Fin (N + 1))) (i : Fin (N + 1)) :
    face (σ.erase i) ⊆ face σ := fun _ hx => ⟨hx.1, hx.2.trans (Finset.erase_subset i σ)⟩

/-- The carrier `{i ∈ σ | b i ≠ 0}` of a point `b` of `face σ`. -/
def carrier (σ : Finset (Fin (N + 1))) (b : Fin (N + 1) → ℝ) : Finset (Fin (N + 1)) :=
  σ.filter fun i => b i ≠ 0

end Face

/-! ### Weber's slice of a face -/

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial projection `b + (x - b) / Gf x` onto the level set `{Gf = 1}`. -/
def radProj (Gf : E → ℝ) (b x : E) : E := AffineMap.lineMap b x (Gf x)⁻¹

/-- **Weber's slice** of `T` (a face of `K`) through `Λ` (its link part `T ∩ f⁻¹ S`): the union
of the rays in `T` from the centre `b` through `Λ`, for a function `Gf` homogeneous about `b`
whose level set `{Gf = 1}` is `T ∩ f⁻¹ ∂N`. -/
def weberSlice (T : Set E) (b : E) (Gf : E → ℝ) (Λ : Set E) : Set E :=
  {x | x ∈ T ∧ (x = b ∨ radProj Gf b x ∈ Λ)}

variable {T Λ : Set E} {b : E} {Gf : E → ℝ}
  (hT : Convex ℝ T) (hbT : b ∈ T)
  (hhom : ∀ x ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, Gf (AffineMap.lineMap b x t) = t * Gf x)
include hT hbT hhom

omit hT in
theorem apply_centre_of_hom : Gf b = 0 := by
  have := hhom b hbT 0 ⟨le_rfl, zero_le_one⟩
  rwa [AffineMap.lineMap_apply_zero, zero_mul] at this

omit hT in
/-- **The slice meets the level set `{Gf = 1}` only in `Λ`.** -/
theorem mem_of_mem_weberSlice {x : E} (hx : x ∈ weberSlice T b Gf Λ) (hx1 : Gf x = 1) : x ∈ Λ := by
  rcases hx.2 with rfl | h
  · rw [apply_centre_of_hom hbT hhom] at hx1
    exact absurd hx1 zero_ne_one
  · rwa [radProj, hx1, inv_one, AffineMap.lineMap_apply_one] at h

omit hT hbT hhom in
/-- The link part lies in the slice. -/
theorem subset_weberSlice (hΛ : Λ ⊆ T ∩ {x | Gf x = 1}) : Λ ⊆ weberSlice T b Gf Λ := by
  intro x hx
  refine ⟨(hΛ hx).1, Or.inr ?_⟩
  rwa [radProj, (hΛ hx).2, inv_one, AffineMap.lineMap_apply_one]

/-- **The slice is a cone from `b`.** -/
theorem lineMap_mem_weberSlice (hpos : ∀ x ∈ T, x ≠ b → 0 < Gf x) {x : E}
    (hx : x ∈ weberSlice T b Gf Λ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    AffineMap.lineMap b x t ∈ weberSlice T b Gf Λ := by
  refine ⟨hT.lineMap_mem hbT hx.1 ⟨ht.1.le, ht.2⟩, ?_⟩
  rcases hx.2 with rfl | h
  · left; exact AffineMap.lineMap_same_apply _ _
  · by_cases hxb : x = b
    · left; rw [hxb]; exact AffineMap.lineMap_same_apply _ _
    right
    have hG := hpos x hx.1 hxb
    have ht0 := ht.1.ne'
    have heq : t⁻¹ * (Gf x)⁻¹ * t = (Gf x)⁻¹ := by field_simp
    rw [radProj, hhom x hx.1 t ⟨ht.1.le, ht.2⟩, AffineMap.lineMap_lineMap_right, mul_inv, heq]
    exact h

omit hT hbT hhom

/-- **The slice meets `∂N` inside the link sphere** (in the image): if `{Gf = 1}` is
`T ∩ f⁻¹ {G = 1}` and `Λ = T ∩ f⁻¹ S`, then `f(slice) ∩ {G = 1} ⊆ S`. -/
theorem image_weberSlice_inter_subset {d : ℕ} {f : E → Fin d → ℝ} {G : (Fin d → ℝ) → ℝ}
    {S : Set (Fin d → ℝ)} (hbT : b ∈ T)
    (hhom : ∀ x ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, Gf (AffineMap.lineMap b x t) = t * Gf x)
    (hlev : ∀ x ∈ T, Gf x = 1 ↔ G (f x) = 1) :
    f '' weberSlice T b Gf {x | x ∈ T ∧ f x ∈ S} ∩ {z | G z = 1} ⊆ S := by
  rintro _ ⟨⟨x, hx, rfl⟩, hz⟩
  exact (mem_of_mem_weberSlice hbT hhom hx ((hlev x hx.1).2 hz)).2

end Slice

end TopComb.HW
