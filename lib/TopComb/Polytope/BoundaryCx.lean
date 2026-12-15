module

public import TopComb.Prescribable.Complex
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The boundary complex of a polytope given by its vertices

Let `p : Fin (N + 1) → E` be finitely many points of a real normed space and `P = conv p`
(`hull p`). The boundary complex `boundaryCx p : Cx N` has as faces the nonempty vertex sets
that lie in a supporting hyperplane, that is, in the set of maximizers of a nonzero continuous
linear functional (`InSupportingFace`). The point with barycentric coordinates `x` is
`bary p x = ∑ v, x v • p v`.

* `image_bary_space`: if `P` has nonempty interior, `bary p` maps the realization of
  `boundaryCx p` onto the frontier of `P`;
* `injOn_bary_space`: if `p` is simplicial (`IsSimplicialConfig`: the points of every face of
  `boundaryCx p` are affinely independent), `bary p` is injective there;
* `baryHomeomorph`: for simplicial `p` with interior points, `bary p` is a homeomorphism from
  the realization of `boundaryCx p` onto the frontier of `P`;
* `nonempty_homeomorph_sphere`: the realization of the boundary complex of a simplicial
  full-dimensional polytope is homeomorphic to the unit sphere of `E` (the frontier of `P` is
  homeomorphic to the sphere by Mathlib's gauge rescaling);
* `IsExactFace`, `IsNeighborly`: a vertex set is exactly the set of maximizers of a nonzero
  functional; `IsNeighborly p m` says this for every nonempty set of at most `m` vertices.
* `isSimplicialConfig_of_isNeighborly`: a `d`-neighborly polytope in a space of dimension `2d`
  is simplicial (Radon's theorem, Section 5 of arXiv:1607.01003).
-/

@[expose] public section

noncomputable section

open Finset Topology Filter

namespace TopComb.Polytope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

/-- The point with barycentric coordinates `x` with respect to `p`. -/
def bary (p : Fin (N + 1) → E) (x : Fin (N + 1) → ℝ) : E := ∑ v, x v • p v

/-- The polytope spanned by the points `p`. -/
def hull (p : Fin (N + 1) → E) : Set E := convexHull ℝ (Set.range p)

/-- The vertex set `σ` lies in the set of maximizers of a nonzero continuous linear functional on
the points `p`. -/
def InSupportingFace (p : Fin (N + 1) → E) (σ : Finset (Fin (N + 1))) : Prop :=
  ∃ ℓ : E →L[ℝ] ℝ, ℓ ≠ 0 ∧ ∀ v, ∀ w ∈ σ, ℓ (p v) ≤ ℓ (p w)

/-- The boundary complex of the polytope spanned by `p`: nonempty vertex sets lying in a
supporting hyperplane. -/
def boundaryCx (p : Fin (N + 1) → E) : Cx N where
  faces := {σ | σ.Nonempty ∧ InSupportingFace p σ}
  nonempty_of_mem _ h := h.1
  down_closed _ hσ _ hτσ hτ := by
    obtain ⟨ℓ, hℓ, h⟩ := hσ.2
    exact ⟨hτ, ℓ, hℓ, fun v w hw => h v w (hτσ hw)⟩

@[simp] theorem mem_boundaryCx {p : Fin (N + 1) → E} {σ : Finset (Fin (N + 1))} :
    σ ∈ (boundaryCx p).faces ↔ σ.Nonempty ∧ InSupportingFace p σ := Iff.rfl

/-- Affine independence of the points `p v`, `v ∈ σ`, in barycentric form. -/
def AffIndepOn (p : Fin (N + 1) → E) (σ : Finset (Fin (N + 1))) : Prop :=
  ∀ w : Fin (N + 1) → ℝ, (∀ v ∉ σ, w v = 0) → ∑ v, w v = 0 → ∑ v, w v • p v = 0 → w = 0

/-- The polytope spanned by `p` is simplicial: the points of every face of its boundary complex
are affinely independent. -/
def IsSimplicialConfig (p : Fin (N + 1) → E) : Prop :=
  ∀ σ ∈ (boundaryCx p).faces, AffIndepOn p σ

/-- The vertex set `σ` is exactly the set of maximizers of a nonzero continuous linear functional
on the points `p`: it determines a face. -/
def IsExactFace (p : Fin (N + 1) → E) (σ : Finset (Fin (N + 1))) : Prop :=
  ∃ ℓ : E →L[ℝ] ℝ, ℓ ≠ 0 ∧ ∃ c : ℝ, ∀ v, ℓ (p v) ≤ c ∧ (ℓ (p v) = c ↔ v ∈ σ)

/-- `m`-neighborliness: every nonempty set of at most `m` points determines a face. -/
def IsNeighborly (p : Fin (N + 1) → E) (m : ℕ) : Prop :=
  ∀ σ : Finset (Fin (N + 1)), σ.Nonempty → σ.card ≤ m → IsExactFace p σ

theorem IsExactFace.inSupportingFace {p : Fin (N + 1) → E} {σ : Finset (Fin (N + 1))}
    (h : IsExactFace p σ) : InSupportingFace p σ := by
  obtain ⟨ℓ, hℓ, c, hc⟩ := h
  exact ⟨ℓ, hℓ, fun v w hw => ((hc w).2.2 hw) ▸ (hc v).1⟩

theorem IsExactFace.mem_boundaryCx {p : Fin (N + 1) → E} {σ : Finset (Fin (N + 1))}
    (h : IsExactFace p σ) (hne : σ.Nonempty) : σ ∈ (boundaryCx p).faces :=
  ⟨hne, h.inSupportingFace⟩

/-! ### Barycentric points -/

theorem map_bary (ℓ : E →L[ℝ] ℝ) (p : Fin (N + 1) → E) (x : Fin (N + 1) → ℝ) :
    ℓ (bary p x) = ∑ v, x v * ℓ (p v) := by
  simp [bary, map_sum, map_smul, smul_eq_mul]

theorem bary_add_smul (p : Fin (N + 1) → E) (x y : Fin (N + 1) → ℝ) (a b : ℝ) :
    bary p (a • x + b • y) = a • bary p x + b • bary p y := by
  simp only [bary, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
    Finset.sum_add_distrib, Finset.smul_sum]

theorem continuous_bary (p : Fin (N + 1) → E) : Continuous (bary p) := by
  unfold bary
  fun_prop

theorem bary_vertex (p : Fin (N + 1) → E) (v : Fin (N + 1)) : bary p (vertex v) = p v := by
  simp [bary, vertex]

theorem bary_mem_hull (p : Fin (N + 1) → E) {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) :
    bary p x ∈ hull p :=
  (convex_convexHull ℝ _).sum_mem (fun v _ => hx.1 v) hx.2
    (fun v _ => subset_convexHull ℝ _ ⟨v, rfl⟩)

theorem convex_Simplex (N : ℕ) : Convex ℝ (Simplex N) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun v => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 v)) (mul_nonneg hb (hy.1 v))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]

/-- Every point of the polytope has barycentric coordinates in the simplex. -/
theorem exists_bary_eq (p : Fin (N + 1) → E) {y : E} (hy : y ∈ hull p) :
    ∃ x ∈ Simplex N, bary p x = y := by
  have hconv : Convex ℝ (bary p '' Simplex N) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ a b ha hb hab
    exact ⟨a • x + b • x', convex_Simplex N hx hx' ha hb hab, bary_add_smul p x x' a b⟩
  have hsub : Set.range p ⊆ bary p '' Simplex N := by
    rintro _ ⟨v, rfl⟩
    exact ⟨vertex v, vertex_mem_Simplex v, bary_vertex p v⟩
  exact convexHull_min hsub hconv hy

theorem isCompact_hull (p : Fin (N + 1) → E) : IsCompact (hull p) :=
  show IsCompact (convexHull ℝ (Set.range p)) from (Set.finite_range p).isCompact_convexHull ℝ

theorem isClosed_hull (p : Fin (N + 1) → E) : IsClosed (hull p) :=
  (isCompact_hull p).isClosed

/-- A functional bounded by `c` on the points attains `c` at a convex combination only on the
points with positive weight. -/
theorem eq_of_mem_supp_of_map_bary_eq {p : Fin (N + 1) → E} {ℓ : E →L[ℝ] ℝ} {c : ℝ}
    (hle : ∀ v, ℓ (p v) ≤ c) {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N)
    (hc : ℓ (bary p x) = c) {v : Fin (N + 1)} (hv : v ∈ supp x) : ℓ (p v) = c := by
  have hsum : ∑ u, x u * (c - ℓ (p u)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx.2, one_mul]
    rw [← map_bary, hc, sub_self]
  have hnn : ∀ u ∈ (univ : Finset (Fin (N + 1))), 0 ≤ x u * (c - ℓ (p u)) :=
    fun u _ => mul_nonneg (hx.1 u) (sub_nonneg.mpr (hle u))
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum v (mem_univ v)
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h (mem_supp.mp hv)
  · linarith

/-- A functional bounded by `c` on the points is bounded by `c` on the polytope. -/
theorem map_le_of_mem_hull {p : Fin (N + 1) → E} {ℓ : E →L[ℝ] ℝ} {c : ℝ}
    (hle : ∀ v, ℓ (p v) ≤ c) {y : E} (hy : y ∈ hull p) : ℓ y ≤ c := by
  suffices h : hull p ⊆ {z | ℓ z ≤ c} from h hy
  refine convexHull_min ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact hle v
  · intro a ha b hb s t hs ht hst
    simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at ha hb ⊢
    have h1 := mul_le_mul_of_nonneg_left ha hs
    have h2 := mul_le_mul_of_nonneg_left hb ht
    have h3 : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
    linarith

/-- A point maximizing a nonzero functional on a set is not an interior point. -/
theorem not_mem_interior_of_isMaxOn {S : Set E} {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) {y : E}
    (hmax : ∀ z ∈ S, ℓ z ≤ ℓ y) : y ∉ interior S := by
  intro hy
  obtain ⟨u, hu⟩ : ∃ u, 0 < ℓ u := by
    by_contra h
    push Not at h
    apply hℓ
    ext u
    have h1 := h u
    have h2 := h (-u)
    simp only [map_neg] at h2
    simp only [zero_apply]
    linarith
  have hcont : Continuous fun t : ℝ => y + t • u := by fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), y + t • u ∈ interior S :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds hy)
  obtain ⟨t, ht, htpos⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have := hmax _ (interior_subset ht)
  simp only [map_add, map_smul, smul_eq_mul] at this
  have : 0 < t * ℓ u := mul_pos htpos hu
  linarith

/-! ### The realization of the boundary complex and the frontier -/

/-- On a face of the boundary complex, the defining functional is constant on the vertices. -/
theorem exists_level {p : Fin (N + 1) → E} {σ : Finset (Fin (N + 1))}
    (hσ : σ ∈ (boundaryCx p).faces) :
    ∃ ℓ : E →L[ℝ] ℝ, ℓ ≠ 0 ∧ ∃ c, (∀ v, ℓ (p v) ≤ c) ∧ ∀ w ∈ σ, ℓ (p w) = c := by
  obtain ⟨⟨w₀, hw₀⟩, ℓ, hℓ, h⟩ := hσ
  exact ⟨ℓ, hℓ, ℓ (p w₀), fun v => h v w₀ hw₀,
    fun w hw => le_antisymm (h w w₀ hw₀) (h w₀ w hw)⟩

theorem map_bary_eq_of_supp_subset {p : Fin (N + 1) → E} {ℓ : E →L[ℝ] ℝ} {c : ℝ}
    {σ : Finset (Fin (N + 1))} (hσ : ∀ w ∈ σ, ℓ (p w) = c) {x : Fin (N + 1) → ℝ}
    (hx : x ∈ Simplex N) (hxσ : supp x ⊆ σ) : ℓ (bary p x) = c := by
  rw [map_bary]
  have : ∀ v ∈ (univ : Finset (Fin (N + 1))), x v * ℓ (p v) = x v * c := by
    intro v _
    by_cases hv : v ∈ supp x
    · rw [hσ v (hxσ hv)]
    · rw [notMem_supp.mp hv, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl this, ← Finset.sum_mul, hx.2, one_mul]

/-- `bary p` maps the realization of the boundary complex into the frontier of the polytope. -/
theorem bary_mem_frontier {p : Fin (N + 1) → E} {x : Fin (N + 1) → ℝ}
    (hx : x ∈ (boundaryCx p).space) : bary p x ∈ frontier (hull p) := by
  have hxS : x ∈ Simplex N := ⟨hx.1, hx.2.1⟩
  obtain ⟨ℓ, hℓ, c, hle, heq⟩ := exists_level hx.2.2
  have hc : ℓ (bary p x) = c := map_bary_eq_of_supp_subset heq hxS subset_rfl
  rw [frontier, (isClosed_hull p).closure_eq]
  refine ⟨bary_mem_hull p hxS, not_mem_interior_of_isMaxOn hℓ fun z hz => ?_⟩
  rw [hc]
  exact map_le_of_mem_hull hle hz

/-- If the polytope has interior points, every frontier point is the image of a point of the
realization of the boundary complex. -/
theorem exists_mem_space_of_mem_frontier {p : Fin (N + 1) → E}
    (hint : (interior (hull p)).Nonempty) {y : E} (hy : y ∈ frontier (hull p)) :
    ∃ x ∈ (boundaryCx p).space, bary p x = y := by
  rw [frontier, (isClosed_hull p).closure_eq] at hy
  obtain ⟨hyP, hyint⟩ := hy
  have hconv : Convex ℝ (hull p) := convex_convexHull ℝ _
  obtain ⟨ℓ, hℓ⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior hyint
  have hℓ0 : ℓ ≠ 0 := by
    rintro rfl
    obtain ⟨z, hz⟩ := hint
    simpa using hℓ z hz
  -- `ℓ ≤ ℓ y` on the closure of the interior, which is the polytope
  have hle : ∀ z ∈ hull p, ℓ z ≤ ℓ y := by
    intro z hz
    have hcl : hull p ⊆ closure (interior (hull p)) := by
      rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint]
      exact subset_closure
    exact closure_minimal (fun w hw => (hℓ w hw).le)
      (isClosed_le ℓ.continuous continuous_const) (hcl hz)
  obtain ⟨x, hxS, rfl⟩ := exists_bary_eq p hyP
  have hpv : ∀ v, ℓ (p v) ≤ ℓ (bary p x) :=
    fun v => hle _ (subset_convexHull ℝ _ ⟨v, rfl⟩)
  refine ⟨x, ⟨hxS.1, hxS.2, supp_nonempty_of_mem_Simplex hxS, ℓ, hℓ0, fun v w hw => ?_⟩, rfl⟩
  rw [eq_of_mem_supp_of_map_bary_eq hpv hxS rfl hw]
  exact hpv v

/-- `bary p` maps the realization of the boundary complex onto the frontier. -/
theorem image_bary_space {p : Fin (N + 1) → E} (hint : (interior (hull p)).Nonempty) :
    bary p '' (boundaryCx p).space = frontier (hull p) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact bary_mem_frontier hx
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := exists_mem_space_of_mem_frontier hint hy
    exact ⟨x, hx, rfl⟩

/-- For a simplicial polytope, `bary p` is injective on the realization of the boundary
complex. -/
theorem injOn_bary_space {p : Fin (N + 1) → E} (hsimp : IsSimplicialConfig p) :
    Set.InjOn (bary p) (boundaryCx p).space := by
  classical
  intro x hx x' hx' hxx'
  have hxS : x ∈ Simplex N := ⟨hx.1, hx.2.1⟩
  have hxS' : x' ∈ Simplex N := ⟨hx'.1, hx'.2.1⟩
  obtain ⟨ℓ, hℓ, c, hle, heq⟩ := exists_level hx.2.2
  have hc : ℓ (bary p x) = c := map_bary_eq_of_supp_subset heq hxS subset_rfl
  -- the face of all vertices at level `c`
  let τ : Finset (Fin (N + 1)) := univ.filter fun v => ℓ (p v) = c
  have hsupp : supp x ⊆ τ := fun v hv => by simpa [τ] using heq v hv
  have hsupp' : supp x' ⊆ τ := fun v hv => by
    simpa [τ] using eq_of_mem_supp_of_map_bary_eq hle hxS' (hxx' ▸ hc) hv
  have hτ : τ ∈ (boundaryCx p).faces := by
    refine ⟨(supp_nonempty_of_mem_Simplex hxS).mono hsupp, ℓ, hℓ, fun v w hw => ?_⟩
    rw [(Finset.mem_filter.mp hw).2]
    exact hle v
  have h0 := hsimp τ hτ (x - x') (fun v hv => ?_) ?_ ?_
  · exact sub_eq_zero.mp h0
  · have h1 : v ∉ supp x := fun h => hv (hsupp h)
    have h2 : v ∉ supp x' := fun h => hv (hsupp' h)
    simp [notMem_supp.mp h1, notMem_supp.mp h2]
  · simp [Finset.sum_sub_distrib, hxS.2, hxS'.2]
  · have : bary p x - bary p x' = 0 := by rw [hxx', sub_self]
    simpa [bary, sub_smul, Finset.sum_sub_distrib] using this

theorem isCompact_space (K : Cx N) : IsCompact K.space :=
  (isCompact_Simplex N).of_isClosed_subset K.isClosed_space fun _ hx => ⟨hx.1, hx.2.1⟩

/-- The realization of the boundary complex of a simplicial polytope with interior points is
homeomorphic to its frontier, by the barycentric map. -/
def baryHomeomorph {p : Fin (N + 1) → E} (hsimp : IsSimplicialConfig p)
    (hint : (interior (hull p)).Nonempty) : (boundaryCx p).space ≃ₜ frontier (hull p) :=
  have hbij : Set.BijOn (bary p) (boundaryCx p).space (frontier (hull p)) := by
    rw [← image_bary_space hint]
    exact (injOn_bary_space hsimp).bijOn_image
  have : CompactSpace (boundaryCx p).space :=
    isCompact_iff_compactSpace.mp (isCompact_space _)
  Continuous.homeoOfEquivCompactToT2 (f := hbij.equiv (bary p))
    (((continuous_bary p).comp continuous_subtype_val).subtype_mk _)

@[simp] theorem coe_baryHomeomorph_apply {p : Fin (N + 1) → E} (hsimp : IsSimplicialConfig p)
    (hint : (interior (hull p)).Nonempty) (x : (boundaryCx p).space) :
    (baryHomeomorph hsimp hint x : E) = bary p x :=
  rfl

/-- The realization of the boundary complex of a simplicial polytope with interior points is
homeomorphic to its frontier. -/
theorem nonempty_homeomorph_frontier {p : Fin (N + 1) → E} (hsimp : IsSimplicialConfig p)
    (hint : (interior (hull p)).Nonempty) :
    Nonempty ((boundaryCx p).space ≃ₜ frontier (hull p)) :=
  ⟨baryHomeomorph hsimp hint⟩

/-- **The boundary of a simplicial polytope is a sphere.** If the polytope spanned by `p` has
interior points and is simplicial, the realization of its boundary complex is homeomorphic to the
unit sphere of `E`. -/
theorem nonempty_homeomorph_sphere {p : Fin (N + 1) → E} (hsimp : IsSimplicialConfig p)
    (hint : (interior (hull p)).Nonempty) :
    Nonempty ((boundaryCx p).space ≃ₜ Metric.sphere (0 : E) 1) := by
  obtain ⟨e₁⟩ := nonempty_homeomorph_frontier hsimp hint
  obtain ⟨h, -, -, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_convexHull ℝ (Set.range p)) hint (isCompact_hull p).isBounded
  exact ⟨e₁.trans ((h.image _).trans (Homeomorph.setCongr hfr))⟩

/-! ### Neighborly polytopes are simplicial -/

/-- Affinely independent points on a hyperplane: at most `dim E` of them. -/
theorem card_le_finrank_of_affIndepOn [FiniteDimensional ℝ E] {p : Fin (N + 1) → E}
    {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) {c : ℝ} {ρ : Finset (Fin (N + 1))}
    (hρ : ∀ v ∈ ρ, ℓ (p v) = c) (hind : AffIndepOn p ρ) : ρ.card ≤ Module.finrank ℝ E := by
  classical
  rcases ρ.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · simp
  let ρ' := ρ.erase v₀
  let u : ρ' → LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) := fun v => ⟨p v - p v₀, by
    simp [hρ v (mem_of_mem_erase v.2), hρ v₀ hv₀]⟩
  have hli : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg v
    let W : Fin (N + 1) → ℝ := fun x =>
      ∑ i : ρ', g i * ((if x = i then 1 else 0) - (if x = v₀ then 1 else 0))
    have hgE : ∑ i : ρ', g i • (p i - p v₀) = 0 := by
      have := congrArg Subtype.val hg
      simpa [u] using this
    have hW : W = 0 := by
      refine hind W (fun x hx => ?_) ?_ ?_
      · have hx0 : x ≠ v₀ := fun h => hx (h ▸ hv₀)
        refine Finset.sum_eq_zero fun i _ => ?_
        have hxi : x ≠ i := fun h => hx (h ▸ mem_of_mem_erase i.2)
        simp [hxi, hx0]
      · simp only [W]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [mul_sub, Finset.sum_sub_distrib]
      · simp only [W, Finset.sum_smul]
        rw [Finset.sum_comm]
        rw [← hgE]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [mul_sub, sub_smul, Finset.sum_sub_distrib, ite_smul, smul_sub]
    have hv0 : (v : Fin (N + 1)) ≠ v₀ := ne_of_mem_erase v.2
    have := congrFun hW v
    simpa [W, hv0, Subtype.val_inj] using this
  have h1 := hli.fintype_card_le_finrank
  have h2 := (ℓ : E →ₗ[ℝ] ℝ).finrank_range_add_finrank_ker
  have h3 : 0 < Module.finrank ℝ (LinearMap.range (ℓ : E →ₗ[ℝ] ℝ)) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    by_contra hcon
    push Not at hcon
    apply hℓ
    ext x
    have := hcon ⟨ℓ x, x, rfl⟩
    simpa using congrArg Subtype.val this
  have h4 : Fintype.card ρ' = ρ.card - 1 := by
    rw [Fintype.card_coe, card_erase_of_mem hv₀]
  have h5 : 1 ≤ ρ.card := card_pos.mpr ⟨v₀, hv₀⟩
  omega

/-- A nontrivial affine dependence whose positive part is a face and whose negative part is
nonempty is impossible. -/
theorem false_of_dependence {p : Fin (N + 1) → E} {w : Fin (N + 1) → ℝ}
    (hsum : ∑ v, w v = 0) (hdep : ∑ v, w v • p v = 0)
    (hA : IsExactFace p (univ.filter fun v => 0 < w v)) (hB : ∃ v, w v < 0) : False := by
  classical
  obtain ⟨ℓ, -, c, hc⟩ := hA
  have h0 : ∑ v, w v * (c - ℓ (p v)) = 0 := by
    have : ∑ v, w v * ℓ (p v) = 0 := by
      have := congrArg ℓ hdep
      simpa [map_sum, smul_eq_mul] using this
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, zero_mul, this,
      sub_zero]
  have hle : ∀ v ∈ (univ : Finset (Fin (N + 1))), w v * (c - ℓ (p v)) ≤ 0 := by
    intro v _
    rcases lt_trichotomy (w v) 0 with h | h | h
    · exact mul_nonpos_of_nonpos_of_nonneg h.le (sub_nonneg.mpr (hc v).1)
    · simp [h]
    · have : ℓ (p v) = c := (hc v).2.mpr (by simp [h])
      simp [this]
  obtain ⟨v, hv⟩ := hB
  have hlt : w v * (c - ℓ (p v)) < 0 := by
    have hne : ℓ (p v) ≠ c := fun h => by
      have := (hc v).2.mp h
      simp at this
      linarith
    exact mul_neg_of_neg_of_pos hv (sub_pos.mpr (lt_of_le_of_ne (hc v).1 hne))
  have := Finset.sum_lt_sum (f := fun v => w v * (c - ℓ (p v))) (g := fun _ => (0 : ℝ))
    hle ⟨v, mem_univ v, hlt⟩
  simp only [Finset.sum_const_zero] at this
  linarith

/-- **Neighborly polytopes are simplicial.** A `d`-neighborly polytope in a space of dimension
`2d` is simplicial (Section 5 of arXiv:1607.01003): a minimal affine dependence among the vertices
of a proper face has at most `2d + 1` points, so one of its two sides has at most `d` points and
spans a face, which the other side would meet. -/
theorem isSimplicialConfig_of_isNeighborly [FiniteDimensional ℝ E] {p : Fin (N + 1) → E}
    {d : ℕ} (hdim : Module.finrank ℝ E = 2 * d) (hn : IsNeighborly p d) :
    IsSimplicialConfig p := by
  classical
  intro σ hσ
  obtain ⟨ℓ, hℓ, c, -, heq⟩ := exists_level hσ
  suffices H : ∀ k, ∀ w : Fin (N + 1) → ℝ, (supp w).card ≤ k → (∀ v ∉ σ, w v = 0) →
      ∑ v, w v = 0 → ∑ v, w v • p v = 0 → w = 0 from
    fun w hw h1 h2 => H _ w le_rfl hw h1 h2
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro w hk hw h1 h2
  by_contra hw0
  by_cases hbig : 2 * d + 1 < (supp w).card
  · -- a dependence with smaller support
    obtain ⟨τ, hτ, hτc⟩ := exists_subset_card_eq (show 2 * d + 1 ≤ (supp w).card by omega)
    have hτσ : τ ⊆ σ := fun v hv => by
      by_contra h
      exact (mem_supp.mp (hτ hv)) (hw v h)
    have hnot : ¬ AffIndepOn p τ := fun hind => by
      have := card_le_finrank_of_affIndepOn hℓ (fun v hv => heq v (hτσ hv)) hind
      omega
    unfold AffIndepOn at hnot
    push Not at hnot
    obtain ⟨w', hw'τ, h1', h2', hw'0⟩ := hnot
    have hsub : supp w' ⊆ τ := fun v hv => by
      by_contra h
      exact mem_supp.mp hv (hw'τ v h)
    have hlt : (supp w').card < (supp w).card := lt_of_le_of_lt (card_le_card hsub) (by omega)
    exact hw'0 (ih _ (by omega) w' le_rfl (fun v hv => hw'τ v fun h => hv (hτσ h)) h1' h2')
  · push Not at hbig
    have hpos : ∃ v, 0 < w v := by
      by_contra h
      push Not at h
      apply hw0
      have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun v (_ : v ∈ univ) => h v)).mp h1
      funext v
      exact hz v (mem_univ v)
    have hneg : ∃ v, w v < 0 := by
      by_contra h
      push Not at h
      apply hw0
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun v (_ : v ∈ univ) => h v)).mp h1
      funext v
      exact hz v (mem_univ v)
    let A := univ.filter fun v => 0 < w v
    let B := univ.filter fun v => w v < 0
    have hAB : A.card + B.card ≤ 2 * d + 1 := by
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_filter]
        intro v _ h h'
        linarith
      have hsub : A ∪ B ⊆ supp w := by
        intro v hv
        rcases Finset.mem_union.mp hv with h | h <;>
          · simp only [A, B, Finset.mem_filter] at h
            exact mem_supp.mpr (by linarith [h.2])
      have := card_le_card hsub
      rw [card_union_of_disjoint hdisj] at this
      omega
    by_cases hA : A.card ≤ d
    · obtain ⟨v, hv⟩ := hpos
      exact false_of_dependence h1 h2 (hn A ⟨v, by simp [A, hv]⟩ hA) hneg
    · have hB : (univ.filter fun v => 0 < (-w) v) = B := by
        ext v
        simp [B]
      obtain ⟨v, hv⟩ := hneg
      obtain ⟨u, hu⟩ := hpos
      refine false_of_dependence (p := p) (w := -w) (by simp [h1]) (by simp [neg_smul, h2]) ?_
        ⟨u, by simp [hu]⟩
      rw [hB]
      exact hn B ⟨v, by simp [B, hv]⟩ (by omega)

end TopComb.Polytope
