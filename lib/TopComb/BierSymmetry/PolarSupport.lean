module

public import TopComb.BierSpheres.PolytopalSpheres
public import TopComb.Polytopes.Graph
public import TopComb.Polytopes.SymmetricHulls

/-!
# Points with prescribed supporting functionals and polytopal complexes

Let `K` be a simplicial complex and let `p` assign a point to each vertex of `K`. The points
*support* `K` (`TopComb.BierSymmetry.IsPolarSupport`) if the linear functionals that are at most one
at all points have the value one exactly at the vertices of the faces of `K`, and if no nonzero
functional is nonpositive at all points. Then `K` is the boundary complex of the convex hull of the
points, which is a simplicial polytope with the origin in its relative interior. Conversely, the
vertices of a simplicial polytope with barycenter at the origin support its boundary complex.

This describes polytopal complexes with linear inequalities only. The definition also gives the
complexes that are boundaries of centrally symmetric polytopes.

## Main results

* `TopComb.BierSymmetry.IsPolarSupport.isRealization`: the convex hull of the points is a
  simplicial polytope, and its boundary complex is `K`.
* `TopComb.BierSymmetry.isPolytopal_iff`: polytopal complexes.
* `TopComb.BierSymmetry.IsCsPolytopal`, `TopComb.BierSymmetry.isCsPolytopal_iff`: boundary complexes
  of centrally symmetric simplicial polytopes.
* `TopComb.BierSymmetry.finrank_vectorSpan_eq`: if the complex is a combinatorial sphere, the
  polytope has one dimension more.

## References

* T. Holleben, Y. Yang, *Polytopal Bier spheres and nonrealizable central symmetries*,
  arXiv:2608.07233.
-/

@[expose] public section

open Finset Module PreAbstractSimplicialComplex TauCeti.SetLike TauCeti.PreAbstractSimplicialComplex
open scoped Pointwise

namespace TopComb.BierSymmetry

open Polytope

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V}

/-- The points `f v` realize the complex `K` as the boundary of `P`: `P` is a simplicial polytope,
`f` is injective on the vertices of `K`, and the images of the faces of `K` are the faces of the
boundary complex of `P`. -/
structure IsRealization {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] (K : PreAbstractSimplicialComplex V) (P : Set E) (f : V → E) : Prop where
  isPolytope : Convex.IsPolytope P
  isSimplicial : IsSimplicial P
  injOn : Set.InjOn f K.vertices
  map_eq : K.map f = boundaryComplex P

/-- A simplicial complex is **cs-polytopal** if it is isomorphic to the boundary complex of a
centrally symmetric simplicial polytope, that is, of a simplicial polytope `P` with `-P = P`. No
condition relates the symmetry of `P` to a symmetry of `K` that is given in advance. -/
def IsCsPolytopal (K : PreAbstractSimplicialComplex V) : Prop :=
  ∃ (n : ℕ) (P : Set (EuclideanSpace ℝ (Fin n))), -P = P ∧ ∃ f, IsRealization K P f

omit [DecidableEq V] in
theorem isPolytopal_iff_exists_isRealization : IsPolytopal K ↔
    ∃ (n : ℕ) (P : Set (EuclideanSpace ℝ (Fin n))) (f : V → EuclideanSpace ℝ (Fin n)),
      IsRealization K P f :=
  ⟨fun ⟨n, P, h₁, h₂, f, h₃, h₄⟩ => ⟨n, P, f, h₁, h₂, h₃, h₄⟩,
    fun ⟨n, P, f, h₁, h₂, h₃, h₄⟩ => ⟨n, P, h₁, h₂, f, h₃, h₄⟩⟩

omit [DecidableEq V] in
theorem IsCsPolytopal.isPolytopal (h : IsCsPolytopal K) : IsPolytopal K := by
  obtain ⟨n, P, -, f, hf⟩ := h
  exact isPolytopal_iff_exists_isRealization.mpr ⟨n, P, f, hf⟩

/-- The points `p v` **support** the complex `K`: a functional that is nonpositive at all points is
zero at them, the functionals that are at most one at the points have the value one at the vertices
of a face, and each face is the set of the vertices at which some functional has its maximum one. -/
structure IsPolarSupport {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : PreAbstractSimplicialComplex V) (p : V → E) : Prop where
  eq_zero : ∀ g : Dual ℝ E, (∀ v ∈ K.vertices, g (p v) ≤ 0) → ∀ v ∈ K.vertices, g (p v) = 0
  mem : ∀ g : Dual ℝ E, (∀ v ∈ K.vertices, g (p v) ≤ 1) → ∀ σ : Finset V, σ.Nonempty →
    (∀ v ∈ σ, v ∈ K.vertices ∧ g (p v) = 1) → σ ∈ K
  exists_dual : ∀ σ ∈ K, ∃ g : Dual ℝ E,
    (∀ v ∈ σ, g (p v) = 1) ∧ ∀ v ∈ K.vertices, v ∉ σ → g (p v) < 1

omit [DecidableEq V] in
theorem subset_vertices {σ : Finset V} (hσ : σ ∈ K) {v : V} (hv : v ∈ σ) : v ∈ K.vertices :=
  (K.isRelLowerSet_faces hσ).2 (singleton_subset_iff.mpr hv) (singleton_nonempty _)

namespace IsPolarSupport

section Linear

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {p : V → E}

omit [DecidableEq V] in
/-- An injective linear map preserves the property. -/
theorem map (h : IsPolarSupport K p) (φ : E →ₗ[ℝ] F) (hφ : Function.Injective φ) :
    IsPolarSupport K (φ ∘ p) := by
  obtain ⟨ψ, hψ⟩ := φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hφ)
  refine ⟨fun g hg => h.eq_zero (g ∘ₗ φ) hg, fun g hg => h.mem (g ∘ₗ φ) hg, fun σ hσ => ?_⟩
  obtain ⟨g, h₁, h₂⟩ := h.exists_dual σ hσ
  have e : ∀ x, g (ψ (φ x)) = g x := fun x => congrArg g (LinearMap.congr_fun hψ x)
  exact ⟨g ∘ₗ ψ, fun v hv => (e _).trans (h₁ v hv), fun v hv hv' => (e _).trans_lt (h₂ v hv hv')⟩

/-- The points of a face are linearly independent. -/
theorem linearIndependent (h : IsPolarSupport K p) {σ : Finset V} (hσ : σ ∈ K) :
    LinearIndependent ℝ fun v : σ => p v := by
  refine linearIndependent_iff'.mpr fun s c hc j hj => ?_
  obtain ⟨g, h₁, -⟩ := h.exists_dual σ hσ
  obtain ⟨g', h₃, h₄⟩ : ∃ g' : Dual ℝ E, (∀ v ∈ σ.erase j, g' (p v) = 1) ∧ g' (p j) < 1 := by
    rcases (σ.erase j).eq_empty_or_nonempty with he | hne
    · exact ⟨0, by simp [he], by simp⟩
    · obtain ⟨g', h₃, h₄⟩ := h.exists_dual _ ((K.isRelLowerSet_faces hσ).2 (erase_subset _ _) hne)
      exact ⟨g', h₃, h₄ j (subset_vertices hσ j.2) (notMem_erase _ _)⟩
  have h₅ := congrArg (g - g') hc
  rw [map_sum, map_zero, sum_eq_single_of_mem j hj fun i _ hij => by
    rw [map_smul, LinearMap.sub_apply, h₁ i i.2,
      h₃ i (mem_erase.mpr ⟨fun e => hij (Subtype.ext e), i.2⟩), sub_self, smul_zero], map_smul,
    smul_eq_mul, LinearMap.sub_apply, h₁ j j.2] at h₅
  exact (mul_eq_zero.mp h₅).resolve_right (by linarith)

omit [DecidableEq V] in
theorem injOn (h : IsPolarSupport K p) : Set.InjOn p K.vertices := by
  intro v hv w hw hvw
  by_contra hne
  obtain ⟨g, h₁, h₂⟩ := h.exists_dual {v} hv
  have := h₂ w hw (by simpa using fun e => hne e.symm)
  rw [← hvw, h₁ v (by simp)] at this
  exact lt_irrefl _ this

end Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : V → E}

omit [DecidableEq V] in
theorem apply_le_of_mem {g : E →ₗ[ℝ] ℝ} {c : ℝ} (hg : ∀ v ∈ K.vertices, g (p v) ≤ c) {x : E}
    (hx : x ∈ convexHull ℝ (p '' K.vertices)) : g x ≤ c :=
  convexHull_min (t := {x | g x ≤ c}) (Set.image_subset_iff.mpr hg)
    (convex_halfSpace_le (𝕜 := ℝ) g.isLinear c) hx

omit [DecidableEq V] in
/-- The vertices of the convex hull are the points. -/
theorem extremePoints_eq [Finite V] (h : IsPolarSupport K p) :
    (convexHull ℝ (p '' K.vertices)).extremePoints ℝ = p '' K.vertices := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨v, hv, rfl⟩
  by_contra hcon
  obtain ⟨g, h₁, h₂⟩ := h.exists_dual {v} hv
  have hP : Convex.IsPolytope (convexHull ℝ (p '' K.vertices)) :=
    ⟨((Set.toFinite K.vertices).image p).toFinset, by simp⟩
  have hx := subset_convexHull ℝ _ (Set.mem_image_of_mem p hv)
  have he := hP.convexHull_extremePoints
  have : g (p v) < 1 := by
    refine convexHull_min (s := (convexHull ℝ (p '' K.vertices)).extremePoints ℝ)
      (t := {x | g x < 1}) (fun y hy => ?_) (convex_halfSpace_lt (𝕜 := ℝ) g.isLinear 1) (he ▸ hx)
    obtain ⟨w, hw, rfl⟩ := extremePoints_convexHull_subset hy
    refine h₂ w hw fun hwv => hcon ?_
    rwa [mem_singleton.mp hwv] at hy
  exact this.ne (h₁ v (by simp))

omit [DecidableEq V] in
/-- The vertices in a proper face of the convex hull form a face of `K`. -/
theorem mem_of_isFace (h : IsPolarSupport K p) {G : Set E}
    (hG : Convex.IsFace (convexHull ℝ (p '' K.vertices)) G)
    (hGP : G ≠ convexHull ℝ (p '' K.vertices)) {σ : Finset V} (hσ : σ.Nonempty)
    (hσG : ∀ v ∈ σ, v ∈ K.vertices ∧ p v ∈ G) : σ ∈ K := by
  obtain ⟨v₀, hv₀⟩ := hσ
  rw [Convex.isFace_def] at hG
  obtain ⟨l, hl⟩ := hG ⟨_, (hσG v₀ hv₀).2⟩
  have hsub : ∀ v ∈ K.vertices, p v ∈ convexHull ℝ (p '' K.vertices) := fun v hv =>
    subset_convexHull ℝ _ (Set.mem_image_of_mem p hv)
  have hmax : ∀ v ∈ σ, ∀ y ∈ convexHull ℝ (p '' K.vertices), l y ≤ l (p v) := fun v hv => by
    have := (hσG v hv).2
    rw [hl] at this
    exact this.2
  have hm : ∀ v ∈ σ, l (p v) = l (p v₀) := fun v hv =>
    le_antisymm (hmax v₀ hv₀ _ (hsub v (hσG v hv).1)) (hmax v hv _ (hsub v₀ (hσG v₀ hv₀).1))
  have hpos : 0 < l (p v₀) := by
    by_contra hcon
    have h₀ := h.eq_zero (l : E →ₗ[ℝ] ℝ) fun v hv =>
      (hmax v₀ hv₀ _ (hsub v hv)).trans (not_lt.mp hcon)
    refine hGP (hl.trans (Set.Subset.antisymm (fun x hx => hx.1) fun x hx => ⟨hx, fun y hy => ?_⟩))
    have h₁ := apply_le_of_mem (g := (l : E →ₗ[ℝ] ℝ)) (fun v hv => (h₀ v hv).le) hy
    have h₂ := apply_le_of_mem (g := -(l : E →ₗ[ℝ] ℝ)) (fun v hv => by
      rw [LinearMap.neg_apply, h₀ v hv, neg_zero]) hx
    rw [LinearMap.neg_apply, neg_nonpos] at h₂
    exact h₁.trans h₂
  refine h.mem ((l (p v₀))⁻¹ • (l : E →ₗ[ℝ] ℝ)) (fun v hv => ?_) σ ⟨v₀, hv₀⟩ fun v hv =>
    ⟨(hσG v hv).1, ?_⟩
  · simpa [inv_mul_le_one₀ hpos] using hmax v₀ hv₀ _ (hsub v hv)
  · simp [hm v hv, inv_mul_cancel₀ hpos.ne']

/-- **Points that support `K` realize it.** The convex hull is a simplicial polytope and `K` is its
boundary complex. -/
theorem isRealization [Finite V] [FiniteDimensional ℝ E] [DecidableEq E] (h : IsPolarSupport K p) :
    IsRealization K (convexHull ℝ (p '' K.vertices)) p := by
  have := Fintype.ofFinite V
  classical
  refine ⟨⟨((Set.toFinite K.vertices).image p).toFinset, by simp⟩, fun G hG hGP => ?_, h.injOn, ?_⟩
  · rw [h.extremePoints_eq]
    let σ : Finset V := {v | v ∈ K.vertices ∧ p v ∈ G}
    have hσ : ∀ v, v ∈ σ ↔ v ∈ K.vertices ∧ p v ∈ G := fun v => by simp [σ]
    have hset : p '' K.vertices ∩ G = Set.range fun v : σ => p v := by
      ext x
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hx⟩
        exact ⟨⟨v, (hσ v).mpr ⟨hv, hx⟩⟩, rfl⟩
      · rintro ⟨v, rfl⟩
        exact ⟨⟨v, ((hσ v).mp v.2).1, rfl⟩, ((hσ v).mp v.2).2⟩
    rw [hset]
    rcases σ.eq_empty_or_nonempty with he | hne
    · have : IsEmpty σ := isEmpty_coe_sort.mpr he
      have : IsEmpty (Set.range fun v : σ => p v) := Set.isEmpty_coe_sort.mpr (Set.range_eq_empty _)
      exact affineIndependent_of_subsingleton ℝ _
    · exact ((h.linearIndependent (h.mem_of_isFace hG hGP hne fun v hv =>
        (hσ v).mp hv)).affineIndependent).range
  · refine SetLike.ext fun τ => ?_
    rw [mem_map_iff, mem_boundaryComplex, h.extremePoints_eq]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      obtain ⟨g, h₁, h₂⟩ := h.exists_dual σ hσ
      obtain ⟨v₀, hv₀⟩ := (K.isRelLowerSet_faces hσ).1
      have hle : ∀ v ∈ K.vertices, g (p v) ≤ 1 := fun v hv => by
        by_cases hvσ : v ∈ σ
        · exact (h₁ v hvσ).le
        · exact (h₂ v hv hvσ).le
      refine ⟨⟨_, mem_image_of_mem p hv₀⟩, ?_, ?_⟩
      · rw [coe_image]
        exact Set.image_mono fun v hv => subset_vertices hσ hv
      · refine ⟨{x ∈ convexHull ℝ (p '' K.vertices) | g x = 1}, ?_, fun he => ?_, ?_⟩
        · rw [Convex.isFace_def]
          rintro ⟨x₀, hx₀⟩
          refine ⟨LinearMap.toContinuousLinearMap g, Set.ext fun x => ⟨fun hx => ⟨hx.1, ?_⟩,
            fun hx => ⟨hx.1, ?_⟩⟩⟩
          · exact fun y hy => (apply_le_of_mem hle hy).trans_eq hx.2.symm
          · exact le_antisymm (apply_le_of_mem hle hx.1) (hx₀.2.symm.trans_le (hx.2 x₀ hx₀.1))
        · have h₃ : ∀ v ∈ K.vertices, g (p v) = 1 := fun v hv =>
            (he.ge (subset_convexHull ℝ _ (Set.mem_image_of_mem p hv))).2
          have h₄ := h.eq_zero (-g) (fun v hv => by rw [LinearMap.neg_apply, h₃ v hv]; norm_num) v₀
            (subset_vertices hσ hv₀)
          rw [LinearMap.neg_apply, h₁ v₀ hv₀] at h₄
          norm_num at h₄
        · rintro _ hx
          obtain ⟨v, hv, rfl⟩ := mem_image.mp (mem_coe.mp hx)
          exact ⟨subset_convexHull ℝ _ (Set.mem_image_of_mem p (subset_vertices hσ hv)), h₁ v hv⟩
    · rintro ⟨hne, hsub, G, hG, hGP, hτG⟩
      obtain ⟨s, hs, rfl⟩ : ∃ s : Finset V, (s : Set V) ⊆ K.vertices ∧ s.image p = τ := by
        obtain ⟨s, hs, h₁⟩ := Finset.subset_set_image_iff.mp hsub
        exact ⟨s, hs, h₁⟩
      refine ⟨s, h.mem_of_isFace hG hGP (image_nonempty.mp hne) fun v hv => ⟨hs hv, ?_⟩, rfl⟩
      exact hτG (mem_coe.mpr (mem_image_of_mem p hv))

end IsPolarSupport

/-! ### From polytopes to supporting points -/

namespace IsRealization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {P : Set E}
  {f : V → E}

omit [DecidableEq V] in
theorem image_mem (h : IsRealization K P f) {σ : Finset V} (hσ : σ ∈ K) :
    σ.image f ∈ boundaryComplex P := h.map_eq ▸ ⟨σ, hσ, rfl⟩

omit [DecidableEq V] in
/-- A set of vertices whose image is a face of the boundary complex is a face of `K`. -/
theorem mem_of_image_mem (h : IsRealization K P f) {σ : Finset V} (hσ : ∀ v ∈ σ, v ∈ K.vertices)
    (hf : σ.image f ∈ boundaryComplex P) : σ ∈ K := by
  rw [← h.map_eq, mem_map_iff] at hf
  obtain ⟨τ, hτ, he⟩ := hf
  have : τ = σ := by
    refine Finset.coe_injective (h.injOn.image_eq_image_iff (fun v hv => subset_vertices hτ hv)
      (fun v hv => hσ v hv) |>.mp ?_)
    rw [← coe_image, ← coe_image, he]
  exact this ▸ hτ

omit [DecidableEq V] in
/-- The vertices of the polytope are the images of the vertices of `K`, if `K` has a face. -/
theorem image_vertices [FiniteDimensional ℝ E] (h : IsRealization K P f) {σ : Finset V}
    (hσ : σ ∈ K) : f '' K.vertices = P.extremePoints ℝ := by
  refine Set.Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact (h.image_mem hv).2.1 (by simp)
  · have hx' : ({x} : Finset E) ∈ boundaryComplex P := by
      refine ⟨singleton_nonempty _, by simpa using hx, {x},
        (Polytopes.isFace_singleton_iff h.isPolytope).mpr hx, fun he => ?_, by simp⟩
      obtain ⟨hne, -, G, hG, hGP, hsub⟩ := h.image_mem hσ
      obtain ⟨y, hy⟩ := hne
      refine hGP (Set.Subset.antisymm hG.subset ?_)
      have hyx : y = x := by simpa using he.ge (hG.subset (hsub hy))
      rw [← he, Set.singleton_subset_iff, ← hyx]
      exact hsub hy
    rw [← h.map_eq] at hx'
    obtain ⟨v, hv, rfl⟩ := singleton_mem_map_iff.mp hx'
    exact ⟨v, hv, rfl⟩

omit [DecidableEq V] in
/-- **The vertices of a simplicial polytope support its boundary complex**, if their barycenter is
moved to the origin. -/
theorem isPolarSupport [FiniteDimensional ℝ E] (h : IsRealization K P f) {S : Finset V}
    (hS : ∀ v, v ∈ S ↔ v ∈ K.vertices) {x₀ : E} (hx₀ : ∑ v ∈ S, (f v - x₀) = 0) :
    IsPolarSupport K fun v => f v - x₀ := by
  have hsum : ∀ g : Dual ℝ E, ∑ v ∈ S, g (f v - x₀) = 0 := fun g => by
    rw [← map_sum, hx₀, map_zero]
  have hzero : ∀ g : Dual ℝ E, (∀ v ∈ K.vertices, g (f v - x₀) ≤ 0) →
      ∀ v ∈ K.vertices, g (f v - x₀) = 0 := fun g hg v hv =>
    (sum_eq_zero_iff_of_nonpos fun w hw => hg w ((hS w).mp hw)).mp (hsum g) v ((hS v).mpr hv)
  refine ⟨hzero, fun g hg σ hσ hσg => ?_, fun σ hσ => ?_⟩
  · refine h.mem_of_image_mem (fun v hv => (hσg v hv).1) ?_
    obtain ⟨v₀, hv₀⟩ := hσ
    have hface : ∃ σ, σ ∈ K := ⟨{v₀}, (hσg v₀ hv₀).1⟩
    obtain ⟨σ', hσ'⟩ := hface
    have hP : P = convexHull ℝ (f '' K.vertices) := by
      exact (h.image_vertices hσ' ▸ h.isPolytope.convexHull_extremePoints)
    have hle : ∀ y ∈ P, g y ≤ 1 + g x₀ := fun y hy => by
      rw [hP] at hy
      refine IsPolarSupport.apply_le_of_mem (fun v hv => ?_) hy
      have := hg v hv
      rw [map_sub] at this
      linarith
    have heq : ∀ v ∈ σ, g (f v) = 1 + g x₀ := fun v hv => by
      have := (hσg v hv).2
      rw [map_sub] at this
      linarith
    have hmemP : ∀ v ∈ K.vertices, f v ∈ P := fun v hv =>
      hP ▸ subset_convexHull ℝ _ (Set.mem_image_of_mem f hv)
    refine ⟨⟨_, mem_image_of_mem f hv₀⟩, ?_, {x ∈ P | g x = 1 + g x₀}, ?_, fun he => ?_, ?_⟩
    · rw [← h.image_vertices hσ', coe_image]
      exact Set.image_mono fun v hv => (hσg v hv).1
    · rw [Convex.isFace_def]
      rintro ⟨x₁, hx₁⟩
      exact ⟨LinearMap.toContinuousLinearMap g, Set.ext fun x => ⟨fun hx =>
        ⟨hx.1, fun y hy => (hle y hy).trans_eq hx.2.symm⟩, fun hx => ⟨hx.1,
        le_antisymm (hle x hx.1) (hx₁.2.symm.trans_le (hx.2 x₁ hx₁.1))⟩⟩⟩
    · have h₁ : ∀ v ∈ K.vertices, g (f v - x₀) = 1 := fun v hv => by
        have := (he.ge (hmemP v hv)).2
        rw [map_sub, this]
        ring
      have h₂ := hzero (-g) (fun v hv => by
        rw [LinearMap.neg_apply, h₁ v hv]; norm_num) v₀ (hσg v₀ hv₀).1
      rw [LinearMap.neg_apply, h₁ v₀ (hσg v₀ hv₀).1] at h₂
      norm_num at h₂
    · rintro _ hx
      obtain ⟨v, hv, rfl⟩ := mem_image.mp (mem_coe.mp hx)
      exact ⟨hmemP v (hσg v hv).1, heq v hv⟩
  · obtain ⟨hF, hFP, -⟩ := isFace_convexHull h.isPolytope h.isSimplicial (h.image_mem hσ)
    have hFne : (convexHull ℝ ((σ.image f : Finset E) : Set E)).Nonempty :=
      (coe_nonempty.mpr (h.image_mem hσ).1).convexHull
    rw [Convex.isFace_def] at hF
    obtain ⟨l, hl⟩ := hF hFne
    obtain ⟨j, hj⟩ := (K.isRelLowerSet_faces hσ).1
    have hP : P = convexHull ℝ (f '' K.vertices) := by
      exact (h.image_vertices hσ ▸ h.isPolytope.convexHull_extremePoints)
    have hmemP : ∀ v ∈ K.vertices, f v ∈ P := fun v hv =>
      hP ▸ subset_convexHull ℝ _ (Set.mem_image_of_mem f hv)
    have hmax : ∀ i ∈ σ, ∀ y ∈ P, l y ≤ l (f i) := fun i hi => by
      have : f i ∈ convexHull ℝ ((σ.image f : Finset E) : Set E) :=
        subset_convexHull ℝ _ (mem_coe.mpr (mem_image_of_mem f hi))
      rw [hl] at this
      exact this.2
    have heq : ∀ i ∈ σ, l (f i) = l (f j) := fun i hi =>
      le_antisymm (hmax j hj _ (hmemP i (subset_vertices hσ hi)))
        (hmax i hi _ (hmemP j (subset_vertices hσ hj)))
    have hlt : ∀ i ∈ K.vertices, i ∉ σ → l (f i) < l (f j) := fun i hi hiσ => by
      refine lt_of_le_of_ne (hmax j hj _ (hmemP i hi)) fun he => hiσ ?_
      have h₂ : f i ∈ convexHull ℝ ((σ.image f : Finset E) : Set E) := by
        rw [hl]
        exact ⟨hmemP i hi, fun y hy => he ▸ hmax j hj y hy⟩
      have h₃ : f i ∈ ((σ.image f : Finset E) : Set E) := by
        rw [← extremePoints_inter_convexHull h.isPolytope (h.image_mem hσ)]
        exact ⟨h.image_vertices hσ ▸ Set.mem_image_of_mem f hi, h₂⟩
      obtain ⟨k, hk, hk'⟩ := mem_image.mp (mem_coe.mp h₃)
      rwa [← h.injOn (subset_vertices hσ hk) hi hk']
    have hpos : 0 < l (f j) - l x₀ := by
      by_contra hcon
      have h₁ := hzero (l : E →ₗ[ℝ] ℝ) fun v hv => by
        have := hmax j hj _ (hmemP v hv)
        change l (f v - x₀) ≤ 0
        rw [map_sub]
        linarith
      have h₂ : ∀ v ∈ K.vertices, l (f v) = l x₀ := fun v hv => by
        have : l (f v - x₀) = 0 := h₁ v hv
        rw [map_sub] at this
        linarith
      refine hFP (hP ▸ Set.Subset.antisymm (convexHull_mono ?_) (convexHull_mono ?_))
      · rw [coe_image]
        exact Set.image_mono fun v hv => subset_vertices hσ hv
      · rw [coe_image]
        refine Set.image_mono fun v hv => ?_
        by_contra hvσ
        exact (hlt v hv hvσ).ne ((h₂ v hv).trans (h₂ j (subset_vertices hσ hj)).symm)
    refine ⟨(l (f j) - l x₀)⁻¹ • (l : E →ₗ[ℝ] ℝ), fun i hi => ?_, fun i hi hiσ => ?_⟩
    · change (l (f j) - l x₀)⁻¹ * l (f i - x₀) = 1
      rw [map_sub, heq i hi, inv_mul_cancel₀ hpos.ne']
    · change (l (f j) - l x₀)⁻¹ * l (f i - x₀) < 1
      rw [map_sub, inv_mul_lt_one₀ hpos]
      exact sub_lt_sub_right (hlt i hi hiσ) _

/-- **The dimension.** If a combinatorial sphere of dimension `e` is the boundary of a simplicial
polytope, the polytope has dimension `e + 1`. -/
theorem finrank_vectorSpan_eq [FiniteDimensional ℝ E] (h : IsRealization K P f) {e : ℕ}
    (hK : K.IsCombinatorialSphere e) : finrank ℝ (vectorSpan ℝ P) = e + 1 := by
  classical
  have hpure : K.IsPure e := (isClosedWeakPseudomanifold_iff.mp
    hK.isClosedWeakPseudomanifold).1.isPure
  obtain ⟨σ, hσ⟩ : ∃ σ, σ ∈ K := by
    by_contra hcon
    push Not at hcon
    exact hK.ne_bot (SetLike.ext fun σ => iff_of_false (hcon σ) id)
  have hcard : ∀ τ ∈ K, (τ.image f).card = τ.card := fun τ hτ =>
    card_image_of_injOn (h.injOn.mono fun v hv => subset_vertices hτ hv)
  rcases Nat.eq_zero_or_pos (finrank ℝ (vectorSpan ℝ P)) with h₀ | hpos
  · obtain ⟨⟨x, hx⟩, -, G, hG, hGP, hsub⟩ := h.image_mem hσ
    refine (hGP (Set.Subset.antisymm hG.subset fun y hy => ?_)).elim
    have : y - x ∈ vectorSpan ℝ P := vsub_mem_vectorSpan ℝ hy (hG.subset (hsub hx))
    rw [Submodule.finrank_eq_zero.mp h₀, Submodule.mem_bot, sub_eq_zero] at this
    exact this ▸ hsub hx
  · have hpure' := (isClosedWeakPseudomanifold_iff.mp (isCombinatorialSphere_boundaryComplex
      h.isPolytope h.isSimplicial hpos rfl).isClosedWeakPseudomanifold).1.isPure
    obtain ⟨τ, hτ, -, hτc⟩ := hpure.exists_coface hσ
    obtain ⟨ρ, hρ, -, hρc⟩ := hpure'.exists_coface (h.image_mem hσ)
    have h₁ := hpure'.card_le (h.image_mem hτ)
    rw [← h.map_eq] at hρ
    obtain ⟨ρ', hρ', rfl⟩ := hρ
    have h₂ := hpure.card_le hρ'
    rw [hcard _ hτ] at h₁
    have h₃ := hcard _ hρ'
    change (ρ'.image f).card = _ at hρc
    omega

end IsRealization

/-! ### Polytopal and cs-polytopal complexes -/

/-- **Points that support `K` show that `K` is polytopal.** -/
theorem IsPolarSupport.isPolytopal [Finite V] {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {p : V → E} (h : IsPolarSupport K p) : IsPolytopal K := by
  classical
  let φ : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := LinearEquiv.ofFinrankEq _ _ (by simp)
  exact isPolytopal_iff_exists_isRealization.mpr
    ⟨_, _, _, (h.map φ.toLinearMap φ.injective).isRealization⟩

/-- A complex is **polytopal** if and only if it is supported by points. -/
theorem isPolytopal_iff [Finite V] : IsPolytopal K ↔
    ∃ (n : ℕ) (p : V → EuclideanSpace ℝ (Fin n)), IsPolarSupport K p := by
  classical
  refine ⟨fun h => ?_, fun ⟨n, p, h⟩ => h.isPolytopal⟩
  obtain ⟨n, P, f, h⟩ := isPolytopal_iff_exists_isRealization.mp h
  have hfin := Set.toFinite K.vertices
  refine ⟨n, _, h.isPolarSupport (S := hfin.toFinset)
    (x₀ := (hfin.toFinset.card : ℝ)⁻¹ • ∑ v ∈ hfin.toFinset, f v) (by simp) ?_⟩
  rcases hfin.toFinset.eq_empty_or_nonempty with he | hne
  · rw [he, sum_empty]
  · have : (hfin.toFinset.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hne).ne'
    rw [sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ this,
      one_smul, sub_self]

/-- Points that support `K` and form a set that is symmetric about the origin show that `K` is
cs-polytopal. -/
theorem IsPolarSupport.isCsPolytopal [Finite V] {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {p : V → E} (h : IsPolarSupport K p)
    (hneg : ∀ v ∈ K.vertices, ∃ w ∈ K.vertices, p w = -p v) : IsCsPolytopal K := by
  classical
  let φ : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := LinearEquiv.ofFinrankEq _ _ (by simp)
  refine ⟨_, _, ?_, _, (h.map φ.toLinearMap φ.injective).isRealization⟩
  rw [← convexHull_neg]
  congr 1
  have : ∀ v ∈ K.vertices, -φ (p v) ∈ (φ.toLinearMap ∘ p) '' K.vertices := fun v hv => by
    obtain ⟨w, hw, he⟩ := hneg v hv
    exact ⟨w, hw, by simp [he]⟩
  ext x
  constructor
  · rintro ⟨v, hv, hx⟩
    rw [← neg_neg x, ← hx]
    exact this v hv
  · rintro ⟨v, hv, rfl⟩
    exact this v hv

omit [DecidableEq V] in
/-- If `P` is centrally symmetric, its vertices support the complex without a translation. -/
theorem IsRealization.isPolarSupport_of_neg_eq [Finite V] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E] {P : Set E} {f : V → E}
    (h : IsRealization K P f) (hneg : -P = P) :
    IsPolarSupport K f ∧ ∀ v ∈ K.vertices, ∃ w ∈ K.vertices, f w = -f v := by
  classical
  have hw : ∀ v ∈ K.vertices, ∃ w ∈ K.vertices, f w = -f v := fun v hv => by
    have h₁ : f v ∈ P.extremePoints ℝ :=
      h.image_vertices (σ := {v}) hv ▸ Set.mem_image_of_mem f hv
    have h₂ := Polytopes.neg_mem_extremePoints hneg h₁
    rwa [← h.image_vertices (σ := {v}) hv] at h₂
  refine ⟨?_, hw⟩
  have hfin := Set.toFinite K.vertices
  have h₀ : ∑ v ∈ hfin.toFinset, f v = 0 := by
    choose! w hwK hwf using hw
    have h₁ : ∑ v ∈ hfin.toFinset, f v = ∑ v ∈ hfin.toFinset, f (w v) := by
      refine (sum_nbij w (fun v hv => by simpa using hwK v (by simpa using hv)) ?_ ?_
        fun _ _ => rfl).symm
      · intro v hv v' hv' he
        have hv : v ∈ K.vertices := by simpa using hv
        have hv' : v' ∈ K.vertices := by simpa using hv'
        refine h.injOn hv hv' (neg_injective ?_)
        rw [← hwf v hv, ← hwf v' hv', he]
      · intro v hv
        have hv : v ∈ K.vertices := by simpa using hv
        refine ⟨w v, by simpa using hwK v hv, h.injOn (hwK _ (hwK v hv)) hv ?_⟩
        rw [hwf _ (hwK v hv), hwf v hv, neg_neg]
    rw [sum_congr rfl fun v hv => hwf v (by simpa using hv), sum_neg_distrib] at h₁
    have h₂ : (2 : ℝ) • ∑ v ∈ hfin.toFinset, f v = 0 := by
      rw [two_smul]
      nth_rewrite 2 [h₁]
      exact add_neg_cancel _
    exact (smul_eq_zero.mp h₂).resolve_left two_ne_zero
  simpa using h.isPolarSupport (S := hfin.toFinset) (x₀ := 0) (by simp) (by simpa using h₀)

/-- A complex is **cs-polytopal** if and only if it is supported by a set of points that is
symmetric about the origin. -/
theorem isCsPolytopal_iff [Finite V] : IsCsPolytopal K ↔
    ∃ (n : ℕ) (p : V → EuclideanSpace ℝ (Fin n)), IsPolarSupport K p ∧
      ∀ v ∈ K.vertices, ∃ w ∈ K.vertices, p w = -p v := by
  classical
  refine ⟨fun ⟨n, P, hneg, f, h⟩ => ⟨n, f, h.isPolarSupport_of_neg_eq hneg⟩,
    fun ⟨n, p, h, hneg⟩ => h.isCsPolytopal hneg⟩

end TopComb.BierSymmetry
