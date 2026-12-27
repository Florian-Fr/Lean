module

public import TopComb.Polytope.Cube
public import TopComb.Polytopes.Crosspolytopes
public import TopComb.Polytopes.ZonotopeFans

/-!
# The fan of the coordinate hyperplanes

* `TopComb.Polytopes.coordinateFan n`: the fan of the arrangement of the coordinate hyperplanes of
  `ℝⁿ`. Its cones are the products of the cones `{0}`, `[0, ∞)`, `(-∞, 0]` of the line
  (`TopComb.Polytopes.mem_cones_coordinateFan_iff_pi`), and they correspond to the sign vectors
  (`TopComb.Polytopes.mem_cones_coordinateFan`, `TopComb.Polytopes.signCone_proj_le_iff`).
* `TopComb.Polytopes.faceFan_crosspolytope`, `TopComb.Polytopes.comap_normalFan_cube`: **it is the
  face fan of the crosspolytope and the normal fan of the cube**, where a vector `y` is identified
  with the functional `x ↦ ∑ i, x i * y i`.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995,
  Example 7.8.
-/

@[expose] public section

open Set Module Convex TopComb.AffineArrangement TopComb.Polytope
open scoped TopComb.SignVector

namespace TopComb.Polytopes

variable {n : ℕ}

/-- The fan of the arrangement of the coordinate hyperplanes. -/
noncomputable def coordinateFan (n : ℕ) : PolyhedralFan (Fin n → ℝ) :=
  fan fun i => LinearMap.proj i

theorem mem_faces_coordinates (σ : Fin n → SignType) :
    σ ∈ faces (centralForms fun i => (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ)) :=
  ⟨fun i => σ i, funext fun i => by
    change SignType.sign ((σ i : SignType) : ℝ) = σ i
    rcases SignType.trichotomy (σ i) with h | h | h <;> simp [h]⟩

/-- Every sign vector is the sign vector of a cone of the coordinate fan. -/
theorem mem_cones_coordinateFan {C : PointedCone ℝ (Fin n → ℝ)} :
    C ∈ (coordinateFan n).cones ↔ ∃ σ, signCone (fun i => LinearMap.proj i) σ = C :=
  ⟨fun ⟨σ, _, h⟩ => ⟨σ, h⟩, fun ⟨σ, h⟩ => ⟨σ, mem_faces_coordinates σ, h⟩⟩

/-- The cones of the coordinate fan are ordered like the sign vectors. -/
theorem signCone_proj_le_iff {σ τ : Fin n → SignType} :
    signCone (fun i => (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ)) σ ≤
      signCone (fun i => LinearMap.proj i) τ ↔ σ ≤ₛ τ :=
  signCone_le_signCone_iff (mem_faces_coordinates σ)

/-- The cones of the fan of the origin of the line are `{0}`, `[0, ∞)` and `(-∞, 0]`. -/
theorem mem_cones_lineFan {C : PointedCone ℝ ℝ} :
    C ∈ (fan fun _ : Unit => (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).cones ↔
      (C : Set ℝ) = {0} ∨ (C : Set ℝ) = Ici 0 ∨ (C : Set ℝ) = Iic 0 := by
  have h : ∀ s : SignType, (signCone (fun _ : Unit => (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) fun _ => s :
      Set ℝ) = {x | 0 ≤ (s : ℝ) * x ∧ (s = 0 → x = 0)} := fun s => by
    ext x
    exact mem_signCone_iff.trans ⟨fun h => h (), fun h _ => h⟩
  have h0 : (signCone (fun _ : Unit => (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) fun _ => 0 : Set ℝ) = {0} := by
    rw [h]; ext x; simp
  have h1 : (signCone (fun _ : Unit => (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) fun _ => 1 : Set ℝ) =
      Ici 0 := by
    rw [h]; ext x; simp
  have h2 : (signCone (fun _ : Unit => (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) fun _ => -1 : Set ℝ) =
      Iic 0 := by
    rw [h]; ext x; simp
  have hf : ∀ s : SignType, (fun _ => s) ∈
      faces (centralForms fun _ : Unit => (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) := fun s =>
    ⟨(s : ℝ), funext fun _ => by
      change SignType.sign (s : ℝ) = s
      rcases SignType.trichotomy s with h | h | h <;> simp [h]⟩
  constructor
  · rintro ⟨σ, -, rfl⟩
    rw [show σ = fun _ => σ () from rfl]
    rcases SignType.trichotomy (σ ()) with h | h | h <;> rw [h]
    exacts [.inr (.inr h2), .inl h0, .inr (.inl h1)]
  · rintro (h | h | h)
    · exact ⟨_, hf 0, SetLike.coe_injective (h0.trans h.symm)⟩
    · exact ⟨_, hf 1, SetLike.coe_injective (h1.trans h.symm)⟩
    · exact ⟨_, hf (-1), SetLike.coe_injective (h2.trans h.symm)⟩

/-- **The coordinate fan is the direct sum of `n` copies of the fan of the origin of the line**: its
cones are the products of the cones `{0}`, `[0, ∞)` and `(-∞, 0]`. -/
theorem mem_cones_coordinateFan_iff_pi {C : PointedCone ℝ (Fin n → ℝ)} :
    C ∈ (coordinateFan n).cones ↔ ∃ D : Fin n → PointedCone ℝ ℝ,
      (∀ i, D i ∈ (fan fun _ : Unit => (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).cones) ∧
        Submodule.pi univ D = C := by
  have h1 : ∀ σ : Fin n → SignType, Submodule.pi univ
      (fun i => signCone (fun _ : Unit => (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) fun _ => σ i) =
        signCone (fun i => LinearMap.proj i) σ := fun σ => by
    ext x
    rw [Submodule.mem_pi, mem_signCone]
    exact ⟨fun h i => h i (mem_univ i) (), fun h i _ _ => h i⟩
  rw [mem_cones_coordinateFan]
  constructor
  · rintro ⟨σ, rfl⟩
    obtain ⟨x, hx⟩ := mem_faces_coordinates σ
    exact ⟨_, fun i => ⟨fun _ => σ i, ⟨x i, funext fun _ => congrFun hx i⟩, rfl⟩, h1 σ⟩
  · rintro ⟨D, hD, rfl⟩
    choose σ _ hσ using hD
    refine ⟨fun i => σ i (), ?_⟩
    rw [← h1]
    exact congrArg _ (funext hσ)

/-- The normal fan of the cube is the fan of the hyperplanes `{c | c eᵢ = 0}`. -/
theorem normalFan_cube (h : IsPolytope (cube n)) :
    normalFan h = fan (strongEvalForms fun i => (Pi.single i 1 : Fin n → ℝ)) := by
  have h1 : cube n = zonotopeCell (fun i => (Pi.single i 1 : Fin n → ℝ)) 0 0 := by
    rw [zonotopeCell_zero]
    ext x
    rw [mem_cube]
    have h2 : ∀ c : Fin n → ℝ, 0 + ∑ i, c i • (Pi.single i 1 : Fin n → ℝ) = c := fun c => by
      rw [zero_add]
      exact (pi_eq_sum_univ' c).symm
    simp only [abs_le, h2]
    exact ⟨fun h => ⟨x, h, rfl⟩, by rintro ⟨c, h, rfl⟩; exact h⟩
  exact (normalFan_congr h1 h (h1 ▸ h)).trans (normalFan_zonotopeCell _ 0 _)

/-- **The face fan of the crosspolytope is the coordinate fan.** -/
theorem faceFan_crosspolytope (hP : IsPolytope (crosspolytope n))
    (h0 : 0 ∈ intrinsicInterior ℝ (crosspolytope n)) : faceFan hP h0 = coordinateFan n :=
  (fan_eq_faceFan (l := fun i : Fin n => ContinuousLinearMap.proj i)
    (fun _ h => funext h) hP h0).symm

/-- **The normal fan of the cube is the coordinate fan**, if a vector `y` is identified with the
functional `x ↦ ∑ i, x i * y i`. -/
theorem comap_normalFan_cube (h : IsPolytope (cube n)) :
    PolyhedralFan.comap (pairingEquiv (dotProductBilin ℝ ℝ : (Fin n → ℝ) →ₗ[ℝ] _)).toLinearMap
      (normalFan h) = coordinateFan n := by
  rw [normalFan_cube, comap_fan]
  refine congrArg fan (funext fun i => LinearMap.ext fun y => ?_)
  change Pi.single i 1 ⬝ᵥ y = y i
  rw [single_dotProduct, one_mul]

end TopComb.Polytopes
