module

public import TopComb.HW.FKTFace

@[expose] public section

/-!
# Step B of Weber's theorem: Lemma 4 in the outer part of Weber's slice (W4, `C₁`)

Weber's `C₁` is the trace (Lemma 4) of the double set `X = f(B₂ᵖ) ∩ f(τ₂)` in the outer part
`τ₂ = slice ∩ {Gf ≥ 1}` of Weber's slice of a face `τ` of `K` (`weberSlice`, `HW/FKTFace.lean`).
The slice is the union of the rays from the centre `b` through the link part `Λ ⊆ {Gf = 1}`.
The chart of the outer part of the whole face (`HW/FKTChart.lean`) is onto `F × [0,1]`, `F` the
far facets; its restriction to the rays through `Λ` is onto `ρ Λ × [0,1]`, `ρ` the radial
projection onto `F`. That product is not star-shaped. It becomes a convex cell through the
projection `p` from the face `γ` spanned by the carrier of `b` onto the opposite face
`face (τ ∖ γ)`: `p` is constant along the rays from `b`, and it is a bijection from `Λ` onto
`face (τ ∖ γ)` (in Weber's situation, by the structure of the link of the common simplex).

* `projMap A ℓ x = (ℓ x)⁻¹ • A x`: projective maps. They carry simplices onto the convex hulls of
  the images of the vertices (`image_convexHull_projMap`), so the vertex interpolation of a
  piecewise projective injective map on any fine triangulation is an injective PL map with the
  same images of the chosen subpolyhedra (`exists_pwProj_interp`).
* `exists_trace_of_chart`: the generic cone through a PL chart of a model that is star-shaped
  from an open family of apexes.
-/

noncomputable section

open Set Finset Module

namespace TopComb.HW

/-! ### Projective maps and their vertex interpolation -/

section ProjInterp

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The projective map `x ↦ (ℓ x)⁻¹ • A x`. -/
def projMap (A : E →ᵃ[ℝ] F) (ℓ : E →ᵃ[ℝ] ℝ) (x : E) : F := (ℓ x)⁻¹ • A x

variable {A : E →ᵃ[ℝ] F} {ℓ : E →ᵃ[ℝ] ℝ}

theorem affineMap_sum_id {V : Type*} [AddCommGroup V] [Module ℝ V] (B : E →ᵃ[ℝ] V)
    (s : Finset E) (w : E → ℝ) (hw1 : ∑ p ∈ s, w p = 1) :
    B (∑ p ∈ s, w p • p) = ∑ p ∈ s, w p • B p :=
  affineMap_sum_smul B s w (fun p => p) hw1

theorem exists_pos_weight {κ : Type*} {s : Finset κ} {w : κ → ℝ}
    (hw1 : ∑ p ∈ s, w p = 1) : ∃ q ∈ s, 0 < w q := by
  by_contra h
  push Not at h
  have : ∑ p ∈ s, w p ≤ 0 := Finset.sum_nonpos fun p hp => h p hp
  linarith

theorem ell_sum_pos {s : Finset E} {w : E → ℝ} (hw0 : ∀ p ∈ s, 0 ≤ w p)
    (hw1 : ∑ p ∈ s, w p = 1) (hpos : ∀ p ∈ s, 0 < ℓ p) : 0 < ℓ (∑ p ∈ s, w p • p) := by
  rw [affineMap_sum_id ℓ s w hw1]
  obtain ⟨q, hq, hwq⟩ := exists_pos_weight hw1
  exact Finset.sum_pos' (fun p hp => smul_nonneg (hw0 p hp) (hpos p hp).le)
    ⟨q, hq, smul_pos hwq (hpos q hq)⟩

/-- **The convex-combination identity** for projective maps. -/
theorem projMap_sum {s : Finset E} {w : E → ℝ} (hw1 : ∑ p ∈ s, w p = 1)
    (hpos : ∀ p ∈ s, ℓ p ≠ 0) :
    projMap A ℓ (∑ p ∈ s, w p • p) =
      ∑ p ∈ s, (w p * ℓ p / ℓ (∑ q ∈ s, w q • q)) • projMap A ℓ p := by
  rw [projMap, affineMap_sum_id A s w hw1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [projMap, smul_smul]
  congr 1
  field_simp [hpos p hp]

theorem sum_fwd_weights {s : Finset E} {w : E → ℝ} (hw0 : ∀ p ∈ s, 0 ≤ w p)
    (hw1 : ∑ p ∈ s, w p = 1) (hpos : ∀ p ∈ s, 0 < ℓ p) :
    ∑ p ∈ s, w p * ℓ p / ℓ (∑ q ∈ s, w q • q) = 1 := by
  have hD := ell_sum_pos hw0 hw1 hpos
  rw [← Finset.sum_div, div_eq_one_iff_eq hD.ne', affineMap_sum_id ℓ s w hw1]
  simp [smul_eq_mul]

/-- The reweighting `ŵ_p ∝ w_p / ℓ p`. -/
def projRew (ℓ : E →ᵃ[ℝ] ℝ) (s : Finset E) (w : E → ℝ) (p : E) : ℝ :=
  w p / ℓ p / ∑ q ∈ s, w q / ℓ q

theorem sum_div_ell_pos {s : Finset E} {w : E → ℝ} (hw0 : ∀ p ∈ s, 0 ≤ w p)
    (hw1 : ∑ p ∈ s, w p = 1) (hpos : ∀ p ∈ s, 0 < ℓ p) : 0 < ∑ q ∈ s, w q / ℓ q := by
  obtain ⟨q, hq, hwq⟩ := exists_pos_weight hw1
  exact Finset.sum_pos' (fun p hp => div_nonneg (hw0 p hp) (hpos p hp).le)
    ⟨q, hq, div_pos hwq (hpos q hq)⟩

theorem projRew_nonneg {s : Finset E} {w : E → ℝ} (hw0 : ∀ p ∈ s, 0 ≤ w p)
    (hw1 : ∑ p ∈ s, w p = 1) (hpos : ∀ p ∈ s, 0 < ℓ p) : ∀ p ∈ s, 0 ≤ projRew ℓ s w p :=
  fun p hp => div_nonneg (div_nonneg (hw0 p hp) (hpos p hp).le) (sum_div_ell_pos hw0 hw1 hpos).le

theorem sum_projRew {s : Finset E} {w : E → ℝ} (hw0 : ∀ p ∈ s, 0 ≤ w p)
    (hw1 : ∑ p ∈ s, w p = 1) (hpos : ∀ p ∈ s, 0 < ℓ p) : ∑ p ∈ s, projRew ℓ s w p = 1 := by
  unfold projRew
  rw [← Finset.sum_div, div_self (sum_div_ell_pos hw0 hw1 hpos).ne']

theorem sum_projRew_mul {s : Finset E} {w : E → ℝ} (hw1 : ∑ p ∈ s, w p = 1)
    (hpos : ∀ p ∈ s, 0 < ℓ p) :
    ∑ p ∈ s, projRew ℓ s w p * ℓ p = (∑ q ∈ s, w q / ℓ q)⁻¹ := by
  simp only [projRew]
  rw [Finset.sum_congr rfl fun p hp => show w p / ℓ p / (∑ q ∈ s, w q / ℓ q) * ℓ p =
      w p / (∑ q ∈ s, w q / ℓ q) by field_simp [(hpos p hp).ne']]
  rw [← Finset.sum_div, hw1, one_div]

/-- The projective image of the reweighted combination is the combination of the images. -/
theorem projMap_projRew {s : Finset E} {w : E → ℝ} (hw0 : ∀ p ∈ s, 0 ≤ w p)
    (hw1 : ∑ p ∈ s, w p = 1) (hpos : ∀ p ∈ s, 0 < ℓ p) :
    projMap A ℓ (∑ p ∈ s, projRew ℓ s w p • p) = ∑ p ∈ s, w p • projMap A ℓ p := by
  have hS := sum_div_ell_pos hw0 hw1 hpos
  have hsum := sum_projRew hw0 hw1 hpos
  have hl : ℓ (∑ p ∈ s, projRew ℓ s w p • p) = (∑ q ∈ s, w q / ℓ q)⁻¹ := by
    rw [affineMap_sum_id ℓ s _ hsum, ← sum_projRew_mul hw1 hpos]
    simp [smul_eq_mul]
  rw [projMap, hl, inv_inv, affineMap_sum_id A s _ hsum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [projRew, projMap, smul_smul]
  congr 1
  field_simp [(hpos p hp).ne', hS.ne']

/-- **Simplices.** An affine map agreeing with a projective map (positive denominator) on the
vertices of a simplex has the same image of the simplex. -/
theorem image_convexHull_projMap {s : Finset E} (hpos : ∀ p ∈ s, 0 < ℓ p) {B : E →ᴬ[ℝ] F}
    (hB : ∀ p ∈ s, B p = projMap A ℓ p) :
    B '' convexHull ℝ (s : Set E) = projMap A ℓ '' convexHull ℝ (s : Set E) := by
  have hBw : ∀ u : E → ℝ, ∑ p ∈ s, u p = 1 →
      B (∑ p ∈ s, u p • p) = ∑ p ∈ s, u p • projMap A ℓ p := fun u hu => by
    rw [ProjCollar.affine_sum B s u hu]
    exact Finset.sum_congr rfl fun p hp => by rw [hB p hp]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
    refine ⟨∑ p ∈ s, projRew ℓ s w p • p, Finset.mem_convexHull'.2 ⟨_,
      projRew_nonneg hw0 hw1 hpos, sum_projRew hw0 hw1 hpos, rfl⟩, ?_⟩
    rw [projMap_projRew hw0 hw1 hpos, hBw w hw1]
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
    have hD := ell_sum_pos hw0 hw1 hpos
    have h1 := sum_fwd_weights hw0 hw1 hpos
    refine ⟨∑ p ∈ s, (w p * ℓ p / ℓ (∑ q ∈ s, w q • q)) • p, Finset.mem_convexHull'.2 ⟨_,
      fun p hp => div_nonneg (mul_nonneg (hw0 p hp) (hpos p hp).le) hD.le, h1, rfl⟩, ?_⟩
    rw [hBw _ h1, projMap_sum hw1 fun p hp => (hpos p hp).ne']

/-- **Injectivity on a simplex.** If the projective map is injective on a simplex, so is an
affine map agreeing with it on the vertices. -/
theorem injOn_convexHull_projMap {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    (hpos : ∀ p ∈ s, 0 < ℓ p) (hinj : InjOn (projMap A ℓ) (convexHull ℝ (s : Set E)))
    {B : E →ᴬ[ℝ] F} (hB : ∀ p ∈ s, B p = projMap A ℓ p) : InjOn B (convexHull ℝ (s : Set E)) := by
  have hBw : ∀ u : E → ℝ, ∑ p ∈ s, u p = 1 →
      B (∑ p ∈ s, u p • p) = ∑ p ∈ s, u p • projMap A ℓ p := fun u hu => by
    rw [ProjCollar.affine_sum B s u hu]
    exact Finset.sum_congr rfl fun p hp => by rw [hB p hp]
  intro x hx x' hx' hxx
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
  obtain ⟨w', hw0', hw1', rfl⟩ := Finset.mem_convexHull'.1 hx'
  rw [hBw w hw1, hBw w' hw1', ← projMap_projRew hw0 hw1 hpos,
    ← projMap_projRew hw0' hw1' hpos] at hxx
  have hz := hinj (Finset.mem_convexHull'.2 ⟨_, projRew_nonneg hw0 hw1 hpos,
    sum_projRew hw0 hw1 hpos, rfl⟩) (Finset.mem_convexHull'.2 ⟨_, projRew_nonneg hw0' hw1' hpos,
    sum_projRew hw0' hw1' hpos, rfl⟩) hxx
  have heq := Simplicial.IsBaryWeights.eq_on hs
    ⟨projRew_nonneg hw0 hw1 hpos, sum_projRew hw0 hw1 hpos, rfl⟩
    ⟨projRew_nonneg hw0' hw1' hpos, sum_projRew hw0' hw1' hpos, hz.symm⟩
  have hrec : ∀ u : E → ℝ, (∀ p ∈ s, 0 ≤ u p) → ∑ p ∈ s, u p = 1 →
      ∀ p ∈ s, u p = projRew ℓ s u p * ℓ p / ∑ q ∈ s, projRew ℓ s u q * ℓ q := by
    intro u hu0 hu1 p hp
    have hS := sum_div_ell_pos hu0 hu1 hpos
    rw [sum_projRew_mul hu1 hpos, projRew]
    field_simp [(hpos p hp).ne', hS.ne']
  have hww : ∀ p ∈ s, w p = w' p := by
    intro p hp
    rw [hrec w hw0 hw1 p hp, hrec w' hw0' hw1' p hp, heq p hp,
      Finset.sum_congr rfl fun q hq => by rw [heq q hq]]
  exact Finset.sum_congr rfl fun p hp => by rw [hww p hp]

/-- **Vertex interpolation of a piecewise projective map.** Let `W` be a compact polyhedron
covered by finitely many compact polyhedra `P j ⊆ W`, and `φ` injective on `W`, equal on each
`P j` to a projective map with positive denominator. Then some injective PL map `κ` on `W` has
the same images as `φ` of `W` and of finitely many given subpolyhedra `Y i`. -/
theorem exists_pwProj_interp [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {W : Set E}
    (hW : IsCompactPolyhedron W) {J : Type*} [Finite J]
    {P : J → Set E} (hP : ∀ j, IsCompactPolyhedron (P j)) (hPW : ∀ j, P j ⊆ W)
    (hcov : W ⊆ ⋃ j, P j) {φ : E → F} (A : J → E →ᵃ[ℝ] F) (ℓ : J → E →ᵃ[ℝ] ℝ)
    (hℓ : ∀ j, ∀ x ∈ P j, 0 < ℓ j x) (hφ : ∀ j, ∀ x ∈ P j, φ x = projMap (A j) (ℓ j) x)
    (hinj : InjOn φ W) {ι : Type*} [Finite ι] {Y : ι → Set E}
    (hY : ∀ i, IsCompactPolyhedron (Y i)) (hYW : ∀ i, Y i ⊆ W) :
    ∃ κ : E → F, TauCeti.IsPiecewiseAffineOn κ W ∧ InjOn κ W ∧ κ '' W = φ '' W ∧
      ∀ i, κ '' Y i = φ '' Y i := by
  classical
  obtain ⟨K, hK, hKY, -⟩ := hW.exists_triangulation (Y := Sum.elim Y P) (M := Empty) (F := ℝ)
    (fun k => by cases k with | inl i => exact hY i | inr j => exact hP j)
    (fun k => by cases k with | inl i => exact hYW i | inr j => exact hPW j)
    (f := Empty.elim) (fun m => m.elim)
  have : Finite K.faces := hK.1.to_subtype
  obtain ⟨κ, -, -, hκA⟩ := K.exists_continuousOn_simplexwise_affine (locallyFinite_of_finite _) φ
  choose B hBv hBeq using hκA
  have hcW : ∀ s ∈ K.faces, convexHull ℝ (s : Set E) ⊆ W := fun s hs => by
    rw [← hK.2]; exact K.convexHull_subset_space hs
  -- every simplex lies in a piece
  have hpiece : ∀ s ∈ K.faces, ∃ j, convexHull ℝ (s : Set E) ⊆ P j := by
    intro s hs
    have hne := K.nonempty_of_mem_faces hs
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov (hcW s hs (bary_mem hne)))
    have hKj := (hKY (.inr j)).2
    simp only [Sum.elim_inr] at hKj
    rw [← hKj] at hj
    obtain ⟨t, ht, hbt⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hj
    refine ⟨j, ?_⟩
    have hst : s ⊆ t := by
      intro v hv
      by_contra hvt
      have hI := K.inter_subset_convexHull hs ht.1 ⟨bary_mem hne, hbt⟩
      have hsub : ((s : Set E) ∩ (t : Set E)) ⊆ ((s.erase v : Finset E) : Set E) := by
        rintro x ⟨hxs, hxt⟩
        exact Finset.mem_erase.2 ⟨fun h => hvt (h ▸ hxt), hxs⟩
      have hc := Finset.card_pos.2 hne
      exact not_mem_convexHull_erase (K.indep hs) (sum_inv_card_finset hne) hv (by positivity)
        (convexHull_mono hsub hI)
    exact (convexHull_mono (Finset.coe_subset.2 hst)).trans ht.2
  choose jj hjj using hpiece
  have hvP : ∀ s (hs : s ∈ K.faces), ∀ p ∈ s, p ∈ P (jj s hs) := fun s hs p hp =>
    hjj s hs (subset_convexHull ℝ _ hp)
  -- images of simplices
  have hsimp : ∀ s (hs : s ∈ K.faces), κ '' convexHull ℝ (s : Set E) =
      φ '' convexHull ℝ (s : Set E) := fun s hs => by
    have hφs : EqOn φ (projMap (A (jj s hs)) (ℓ (jj s hs))) (convexHull ℝ (s : Set E)) :=
      fun x hx => hφ _ x (hjj s hs hx)
    rw [(hBeq s hs).image_eq, hφs.image_eq]
    exact image_convexHull_projMap (fun p hp => hℓ _ p (hvP s hs p hp))
      fun p hp => (hBv s hs hp).trans (hφ _ p (hvP s hs p hp))
  -- images of subcomplexes
  have hsub : ∀ Z : Set E, Triangulates (subcomplexIn K Z) Z → κ '' Z = φ '' Z := fun Z hZ => by
    rw [← hZ.2, Geometry.SimplicialComplex.space, image_iUnion₂, image_iUnion₂]
    exact iUnion₂_congr fun s hs => hsimp s hs.1
  have hWsub : Triangulates (subcomplexIn K W) W := by
    refine ⟨(hK.1.subset fun s hs => hs.1), ?_⟩
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
      exact hs.2 hxs
    · intro x hx
      rw [← hK.2] at hx
      obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
      exact Geometry.SimplicialComplex.mem_space_iff.2 ⟨s, ⟨hs, hcW s hs⟩, hxs⟩
  refine ⟨κ, ?_, ?_, hsub W hWsub, fun i => hsub (Y i) (by
    have := hKY (.inl i); simpa only [Sum.elim_inl] using this)⟩
  · -- PL
    rw [hK.eq_sUnion_cells]
    refine isPiecewiseAffineOn_sUnion_cells (hK.1.image _) ?_ ?_
    · rintro C ⟨s, hs, rfl⟩
      exact isCell_of_mem_faces hs
    · rintro C ⟨s, hs, rfl⟩
      exact (TauCeti.isPLOn_continuousAffineMap (B s hs) _).congr fun x hx => hBeq s hs hx
  · -- injective
    intro x hx x' hx' hxx
    rw [← hK.2] at hx hx'
    obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨s', hs', hxs'⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx'
    have hm : κ x ∈ φ '' convexHull ℝ (s : Set E) := hsimp s hs ▸ ⟨x, hxs, rfl⟩
    have hm' : κ x ∈ φ '' convexHull ℝ (s' : Set E) := hsimp s' hs' ▸ ⟨x', hxs', hxx.symm⟩
    obtain ⟨z, hz, hzx⟩ := hm
    obtain ⟨z', hz', hzx'⟩ := hm'
    have hzz : z = z' := hinj (hcW s hs hz) (hcW s' hs' hz') (hzx.trans hzx'.symm)
    subst hzz
    have hzI : z ∈ convexHull ℝ ((s ∩ s' : Finset E) : Set E) := by
      rw [Finset.coe_inter]; exact K.inter_subset_convexHull hs hs' ⟨hz, hz'⟩
    have hne : (s ∩ s').Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      rw [hem, Finset.coe_empty, convexHull_empty] at hzI
      exact hzI
    have hI := K.down_closed hs Finset.inter_subset_left hne
    obtain ⟨y, hy, hyz⟩ : φ z ∈ κ '' convexHull ℝ ((s ∩ s' : Finset E) : Set E) := by
      rw [hsimp _ hI]; exact ⟨z, hzI, rfl⟩
    have hys : y ∈ convexHull ℝ (s : Set E) := convexHull_mono (by simp) hy
    have hys' : y ∈ convexHull ℝ (s' : Set E) := convexHull_mono (by simp) hy
    have hinjs : ∀ t (ht : t ∈ K.faces), InjOn κ (convexHull ℝ (t : Set E)) := fun t ht => by
      have hφt : EqOn φ (projMap (A (jj t ht)) (ℓ (jj t ht))) (convexHull ℝ (t : Set E)) :=
        fun x hx => hφ _ x (hjj t ht hx)
      have h := injOn_convexHull_projMap (K.indep ht) (fun p hp => hℓ _ p (hvP t ht p hp))
        ((hinj.mono (hcW t ht)).congr hφt) fun p hp =>
          (hBv t ht hp).trans (hφ _ p (hvP t ht p hp))
      exact fun a ha b hb hab => h ha hb (by rw [← hBeq t ht ha, ← hBeq t ht hb]; exact hab)
    have h1 : y = x := hinjs s hs hys hxs (hyz.trans hzx)
    have h2 : y = x' := hinjs s' hs' hys' hxs' ((hyz.trans hzx).trans hxx)
    exact h1.symm.trans h2

end ProjInterp

/-! ### The projection onto the opposite face, and the radial projection onto the far facets -/

section Opp

variable {N : ℕ}

theorem mem_face_of {σ : Finset (Fin (N + 1))} {x : Fin (N + 1) → ℝ} (h0 : ∀ i, 0 ≤ x i)
    (hz : ∀ i ∉ σ, x i = 0) (h1 : ∑ i ∈ σ, x i = 1) : x ∈ face σ := by
  refine ⟨⟨h0, ?_⟩, fun i hi => ?_⟩
  · rw [← h1]; exact (Finset.sum_subset (Finset.subset_univ σ) fun v _ hv => hz v hv).symm
  · by_contra hiσ; exact (Finset.mem_filter.1 hi).2 (hz i hiσ)

/-- The projection from the face spanned by `γ` onto the opposite face `τ ∖ γ`. -/
def oppProj (τ γ : Finset (Fin (N + 1))) (x : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  (∑ i ∈ τ \ γ, x i)⁻¹ • fun i => if i ∈ τ \ γ then x i else 0

/-- The numerator of `oppProj`. -/
def oppNum (τ γ : Finset (Fin (N + 1))) : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin (N + 1) → ℝ) :=
  (LinearMap.pi fun i => if i ∈ τ \ γ then LinearMap.proj i else 0).toAffineMap

/-- The denominator of `oppProj`. -/
def oppDen (τ γ : Finset (Fin (N + 1))) : (Fin (N + 1) → ℝ) →ᵃ[ℝ] ℝ :=
  (∑ i ∈ τ \ γ, (LinearMap.proj i : (Fin (N + 1) → ℝ) →ₗ[ℝ] ℝ)).toAffineMap

variable {τ γ : Finset (Fin (N + 1))}

theorem oppDen_apply (x : Fin (N + 1) → ℝ) : oppDen τ γ x = ∑ i ∈ τ \ γ, x i := by
  simp [oppDen]

theorem oppProj_eq_projMap (x : Fin (N + 1) → ℝ) :
    oppProj τ γ x = projMap (oppNum τ γ) (oppDen τ γ) x := by
  rw [projMap, oppDen_apply, oppProj]
  congr 1
  funext i
  simp only [oppNum, LinearMap.coe_toAffineMap, LinearMap.pi_apply]
  split_ifs <;> simp

/-- `oppProj` is constant along the rays from a point vanishing on `τ ∖ γ`. -/
theorem oppProj_lineMap {b : Fin (N + 1) → ℝ} (hb : ∀ i ∈ τ \ γ, b i = 0)
    (x : Fin (N + 1) → ℝ) {t : ℝ} (ht : t ≠ 0) :
    oppProj τ γ (AffineMap.lineMap b x t) = oppProj τ γ x := by
  have hc : ∀ i ∈ τ \ γ, (AffineMap.lineMap b x t) i = t * x i := fun i hi => by
    simp [AffineMap.lineMap_apply_module, hb i hi]
  unfold oppProj
  rw [Finset.sum_congr rfl hc, ← Finset.mul_sum]
  set S := ∑ i ∈ τ \ γ, x i
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  split_ifs with hi
  · rw [hc i hi, mul_inv, show t⁻¹ * S⁻¹ * (t * x i) = (t⁻¹ * t) * (S⁻¹ * x i) by ring,
      inv_mul_cancel₀ ht, one_mul]
  · simp

theorem oppProj_mem_face {x : Fin (N + 1) → ℝ} (hx : x ∈ face τ)
    (hpos : 0 < ∑ i ∈ τ \ γ, x i) : oppProj τ γ x ∈ face (τ \ γ) := by
  refine mem_face_of (fun i => ?_) (fun i hi => ?_) ?_
  · simp only [oppProj, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · exact mul_nonneg (inv_nonneg.2 hpos.le) (hx.1.1 i)
    · simp
  · simp only [oppProj, Pi.smul_apply, smul_eq_mul, hi, ↓reduceIte, mul_zero]
  · simp only [oppProj, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_congr rfl fun i hi =>
      (show (if i ∈ τ \ γ then x i else 0) = x i by simp only [hi, ↓reduceIte]),
      inv_mul_cancel₀ hpos.ne']

theorem oppProj_apply_eq_zero {x : Fin (N + 1) → ℝ} {i : Fin (N + 1)} (hx : x i = 0) :
    oppProj τ γ x i = 0 := by
  simp [oppProj, hx]

/-- The radial projection from `b` onto the far facets of the face (where the first coordinate
of the carrier `γ` of `b` reaches `0`): `(1 - m)⁻¹ • (x - m • b)`, `m = min_{e ∈ γ} x e / b e`. -/
def radFar (γ : Finset (Fin (N + 1))) (hγ : γ.Nonempty) (b x : Fin (N + 1) → ℝ) :
    Fin (N + 1) → ℝ :=
  (1 - γ.inf' hγ fun e => x e / b e)⁻¹ • (x - (γ.inf' hγ fun e => x e / b e) • b)

/-- **The radial projection.** For `b ∈ face τ`, positive on `γ ⊆ τ` and `0` on `τ ∖ γ`, and
`x ∈ face τ` off the face `γ`, the minimum `m` is in `[0,1)`, `radFar x = lineMap b x (1 - m)⁻¹`,
and it lies on a facet of `τ` opposite a vertex of `γ`. -/
theorem radFar_spec {b : Fin (N + 1) → ℝ} (hbτ : b ∈ face τ) (hγ : γ.Nonempty)
    (hbpos : ∀ e ∈ γ, 0 < b e) (hγτ : γ ⊆ τ) (hbγ : ∀ i ∈ τ \ γ, b i = 0)
    {x : Fin (N + 1) → ℝ} (hx : x ∈ face τ) (hpos : 0 < ∑ i ∈ τ \ γ, x i) :
    (0 ≤ γ.inf' hγ (fun e => x e / b e) ∧ γ.inf' hγ (fun e => x e / b e) < 1) ∧
    radFar γ hγ b x = AffineMap.lineMap b x (1 - γ.inf' hγ fun e => x e / b e)⁻¹ ∧
    ∃ e ∈ γ, radFar γ hγ b x ∈ face (τ.erase e) := by
  classical
  set m := γ.inf' hγ fun e => x e / b e with hm
  have hb1 : ∑ e ∈ γ, b e = 1 := by
    rw [← sum_face hbτ, ← Finset.sum_sdiff hγτ, Finset.sum_eq_zero hbγ, zero_add]
  have hx1 : ∑ e ∈ γ, x e < 1 := by
    have := sum_face hx
    rw [← Finset.sum_sdiff hγτ] at this
    linarith
  obtain ⟨e, he, hme⟩ := Finset.exists_mem_eq_inf' hγ fun e => x e / b e
  have hm0 : 0 ≤ m := by rw [← hm] at hme; rw [hme]; exact div_nonneg (hx.1.1 e) (hbpos e he).le
  have hmle : ∀ i ∈ γ, m * b i ≤ x i := fun i hi => by
    have := Finset.inf'_le (fun e => x e / b e) hi
    rw [← hm] at this
    rwa [le_div_iff₀ (hbpos i hi)] at this
  have hm1 : m < 1 := by
    by_contra h
    push Not at h
    have : ∑ e ∈ γ, b e ≤ ∑ e ∈ γ, x e := Finset.sum_le_sum fun i hi =>
      le_trans (le_mul_of_one_le_left (hbpos i hi).le h) (hmle i hi)
    linarith
  have h1m : 0 < 1 - m := by linarith
  have hxb : ∀ i, m * b i ≤ x i := fun i => by
    by_cases hi : i ∈ γ
    · exact hmle i hi
    · by_cases hiτ : i ∈ τ
      · rw [hbγ i (Finset.mem_sdiff.2 ⟨hiτ, hi⟩), mul_zero]; exact hx.1.1 i
      · rw [zero_of_mem_face hbτ hiτ, mul_zero]; exact hx.1.1 i
  refine ⟨⟨hm0, hm1⟩, ?_, e, he, ?_⟩
  · simp only [radFar, ← hm, AffineMap.lineMap_apply_module]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring
  · refine mem_face_of (fun i => ?_) (fun i hi => ?_) ?_
    · simp only [radFar, ← hm, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 h1m.le) (by linarith [hxb i])
    · simp only [radFar, ← hm, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      by_cases hie : i = e
      · subst hie
        rw [← hm] at hme
        rw [hme, div_mul_cancel₀ _ (hbpos i he).ne', sub_self, mul_zero]
      · have hiτ : i ∉ τ := fun h => hi (Finset.mem_erase.2 ⟨hie, h⟩)
        rw [zero_of_mem_face hx hiτ, zero_of_mem_face hbτ hiτ]; ring
    · have hxe : x e - m * b e = 0 := by
        rw [← hm] at hme; rw [hme, div_mul_cancel₀ _ (hbpos e he).ne', sub_self]
      have hsum : ∑ i ∈ τ, (x i - m * b i) = 1 - m := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_face hx, sum_face hbτ, mul_one]
      simp only [radFar, ← hm, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_erase τ (f := fun i => x i - m * b i) hxe, hsum,
        inv_mul_cancel₀ h1m.ne']

end Opp

/-! ### `C₁`: Lemma 4 in the outer part of Weber's slice -/

section Slice

variable {N : ℕ}

theorem mem_face_erase_of {σ : Finset (Fin (N + 1))} {a : Fin (N + 1) → ℝ} {i : Fin (N + 1)}
    (ha : a ∈ face σ) (hai : a i = 0) : a ∈ face (σ.erase i) := by
  refine mem_face_of ha.1.1 (fun j hj => ?_) ?_
  · by_cases hji : j = i
    · rw [hji]; exact hai
    · exact zero_of_mem_face ha fun h => hj (Finset.mem_erase.2 ⟨hji, h⟩)
  · rw [← sum_face ha]; exact Finset.sum_erase σ hai

/-- **`C₁`: Lemma 4 for the outer part of Weber's slice** (in the domain). Let `b ∈ face τ` with
carrier `γ`, `Gf` PL on `face τ`, homogeneous along the segments from `b`, `> 1` on the facets
opposite the vertices of `γ`. Let `Λ ⊆ face τ ∩ {Gf = 1}` be a compact polyhedron off the face
`γ`, mapped bijectively onto the opposite face `face (τ ∖ γ)` by the projection `oppProj` from
`γ`. Let `X` be a nonempty compact polyhedron of dimension `≤ k`, `2k + 2 ≤ #(τ ∖ γ)`, in the
outer part `τ₂ = weberSlice ∩ {Gf ≥ 1}` of the slice through `Λ`. Then `X` lies in a collapsible
compact polyhedron `C ⊆ τ₂` of dimension `≤ k + 1` that meets `{Gf = 1}` and the facets of `τ`
only in `X`, and each of finitely many sets `Yⱼ` of dimension `≤ mⱼ`, `k + mⱼ + 2 ≤ #(τ ∖ γ)`,
only in `X`. -/
theorem exists_trace_slice {τ : Finset (Fin (N + 1))} {b : Fin (N + 1) → ℝ} (hbτ : b ∈ face τ)
    {Gf : (Fin (N + 1) → ℝ) → ℝ} (hGpl : TauCeti.IsPiecewiseAffineOn Gf (face τ))
    (hhom : ∀ x ∈ face τ, ∀ t ∈ Icc (0 : ℝ) 1, Gf (AffineMap.lineMap b x t) = t * Gf x)
    (hfar : ∀ i ∈ τ, b i ≠ 0 → ∀ y ∈ face (τ.erase i), 1 < Gf y)
    {Λ : Set (Fin (N + 1) → ℝ)} (hΛp : IsCompactPolyhedron Λ)
    (hΛ : Λ ⊆ face τ ∩ {x | Gf x = 1})
    (hΛpos : ∀ z ∈ Λ, 0 < ∑ i ∈ τ \ carrier τ b, z i)
    (hΛinj : InjOn (oppProj τ (carrier τ b)) Λ)
    (hΛsurj : face (τ \ carrier τ b) ⊆ oppProj τ (carrier τ b) '' Λ)
    {k : ℤ} {X : Set (Fin (N + 1) → ℝ)} (hXp : IsCompactPolyhedron X) (hXne : X.Nonempty)
    (hXk : DimLE X k) (hk : 2 * k + 2 ≤ #(τ \ carrier τ b))
    (hXB : X ⊆ weberSlice (face τ) b Gf Λ ∩ {x | 1 ≤ Gf x}) {r : ℕ}
    (Yg : Fin r → Set (Fin (N + 1) → ℝ)) (mY : Fin r → ℤ) (hY : ∀ j, DimLE (Yg j) (mY j))
    (hYk : ∀ j, k + mY j + 2 ≤ #(τ \ carrier τ b)) :
    ∃ C : Set (Fin (N + 1) → ℝ), (∃ x₀, Collapses C {x₀}) ∧ IsCompactPolyhedron C ∧
      DimLE C (k + 1) ∧ X ⊆ C ∧ C ⊆ weberSlice (face τ) b Gf Λ ∩ {x | 1 ≤ Gf x} ∧
      C ∩ ({x | Gf x = 1} ∪ ⋃ i ∈ τ, face (τ.erase i)) ⊆ X ∧ ∀ j, C ∩ Yg j ⊆ X := by
  classical
  have hcen := isCentre_carrier hbτ
  set γ := carrier τ b with hγ_def
  have hγτ : γ ⊆ τ := Finset.filter_subset _ τ
  have hbγ : ∀ i ∈ τ \ γ, b i = 0 := fun i hi => by
    by_contra h
    exact (Finset.mem_sdiff.1 hi).2 (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hi).1, h⟩)
  have hbpos : ∀ e ∈ γ, 0 < b e := fun e he =>
    lt_of_le_of_ne (hbτ.1.1 e) (Ne.symm (Finset.mem_filter.1 he).2)
  have hγne : γ.Nonempty := Finset.image_nonempty.1 hcen.nonempty
  have hk0 : 0 ≤ k := by
    obtain ⟨z, hz⟩ := hXne
    obtain ⟨n, P, hSP, hP⟩ := hXk
    obtain ⟨i, -⟩ := mem_iUnion.1 (hSP hz)
    exact le_trans (Int.natCast_nonneg _) (hP i)
  have hτγne : (τ \ γ).Nonempty := by rw [← Finset.card_pos]; omega
  have hσc : face τ = convexHull ℝ (vtx τ : Set (Fin (N + 1) → ℝ)) := (convexHull_vtx τ).symm
  have hA : (vtx τ \ vtx γ).Nonempty := by
    rw [vtx_sdiff, vtx, Finset.image_nonempty]; exact hτγne
  have hγs : vtx γ ⊆ vtx τ := Finset.image_subset_image hγτ
  have hhom' : ∀ x ∈ convexHull ℝ (vtx τ : Set (Fin (N + 1) → ℝ)), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Gf (AffineMap.lineMap b x t) = t * Gf x := fun x hx => hhom x (by rwa [hσc])
  have hfar' : ∀ y ∈ farSet (vtx τ) (vtx γ), 1 < Gf y := fun y hy => by
    obtain ⟨i, hi, hyi⟩ := mem_farSet_vtx.1 hy
    exact hfar i (hγτ hi) (Finset.mem_filter.1 hi).2 y hyi
  have hGb : Gf b = 0 := apply_centre_of_hom hbτ hhom
  -- the radial projection onto the far facets
  have hρ : ∀ z ∈ Λ, radFar γ hγne b z ∈ face τ ∧ radFar γ hγne b z ∈ farSet (vtx τ) (vtx γ) ∧
      ∃ c : ℝ, 1 ≤ c ∧ radFar γ hγne b z = AffineMap.lineMap b z c ∧
        z = AffineMap.lineMap b (radFar γ hγne b z) c⁻¹ ∧ Gf (radFar γ hγne b z) = c := by
    intro z hz
    obtain ⟨hzτ, hz1⟩ := hΛ hz
    obtain ⟨⟨-, hm1⟩, hlin, e, he, hρe⟩ :=
      radFar_spec hbτ hγne hbpos hγτ hbγ hzτ (hΛpos z hz)
    have hρτ : radFar γ hγne b z ∈ face τ := face_erase_subset τ e hρe
    set c := (1 - γ.inf' hγne fun e => z e / b e)⁻¹ with hc
    have hc1 : 1 ≤ c := (one_le_inv₀ (by linarith)).2 (by linarith [(radFar_spec hbτ hγne hbpos
      hγτ hbγ hzτ (hΛpos z hz)).1.1])
    have hc0 : 0 < c := lt_of_lt_of_le one_pos hc1
    have hzρ : z = AffineMap.lineMap b (radFar γ hγne b z) c⁻¹ := by
      rw [hlin, AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ hc0.ne',
        AffineMap.lineMap_apply_one]
    refine ⟨hρτ, mem_farSet_vtx.2 ⟨e, he, hρe⟩, c, hc1, hlin, hzρ, ?_⟩
    have h1 : Gf z = c⁻¹ * Gf (radFar γ hγne b z) := by
      conv_lhs => rw [hzρ]
      exact hhom _ hρτ _ ⟨inv_nonneg.2 hc0.le, inv_le_one_of_one_le₀ hc1⟩
    rw [hz1] at h1
    calc Gf (radFar γ hγne b z) = c * (c⁻¹ * Gf (radFar γ hγne b z)) := by field_simp
      _ = c := by rw [← h1, mul_one]
  have hρinj : InjOn (radFar γ hγne b) Λ := by
    intro z hz z' hz' hzz
    obtain ⟨-, -, c, -, -, hzρ, hG⟩ := hρ z hz
    obtain ⟨-, -, c', -, -, hzρ', hG'⟩ := hρ z' hz'
    have hcc : c = c' := by rw [← hG, ← hG', hzz]
    rw [hzρ, hzρ', hzz, hcc]
  -- `Y = ρ(Λ)` is a compact polyhedron: `ρ` is projective on the pieces of `Λ`
  let G : ↥γ → ↥γ → (Fin (N + 1) → ℝ) →ᴬ[ℝ] ℝ := fun e e' =>
    (b e'.1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) => ℝ) e.1 -
      b e.1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) => ℝ) e'.1
      ).toContinuousAffineMap
  have hGapp : ∀ e e' z, G e e' z = b e'.1 * z e.1 - b e.1 * z e'.1 := fun e e' z => by
    simp [G]
  let P : ↥γ → Set (Fin (N + 1) → ℝ) := fun e => Λ ∩ {z | ∀ e', G e e' z ≤ 0}
  have hPp : ∀ e, IsCompactPolyhedron (P e) := fun e =>
    hΛp.inter_convexPolyhedron (TauCeti.isConvexPolyhedron_setOf_forall (G e))
  have hmP : ∀ e, ∀ z ∈ P e, γ.inf' hγne (fun e => z e / b e) = z e.1 / b e.1 := by
    intro e z hz
    refine le_antisymm (Finset.inf'_le _ e.2) (Finset.le_inf' _ _ fun e' he' => ?_)
    rw [div_le_div_iff₀ (hbpos e.1 e.2) (hbpos e' he')]
    have := hz.2 ⟨e', he'⟩
    rw [hGapp] at this
    linarith
  have hcov : Λ ⊆ ⋃ e, P e := fun z hz => by
    obtain ⟨e, he, hme⟩ := Finset.exists_mem_eq_inf' hγne fun e => z e / b e
    refine mem_iUnion.2 ⟨⟨e, he⟩, hz, fun e' => ?_⟩
    rw [hGapp]
    have h1 := Finset.inf'_le (fun e => z e / b e) e'.2
    rw [hme, div_le_div_iff₀ (hbpos e he) (hbpos e'.1 e'.2)] at h1
    linarith
  let Aρ : ↥γ → (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin (N + 1) → ℝ) := fun e =>
    (LinearMap.id - (b e.1)⁻¹ •
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) => ℝ) e.1).smulRight b).toAffineMap
  let ℓρ : ↥γ → (Fin (N + 1) → ℝ) →ᵃ[ℝ] ℝ := fun e =>
    ((-(b e.1)⁻¹) • (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) => ℝ) e.1)).toAffineMap +
      AffineMap.const ℝ (Fin (N + 1) → ℝ) (1 : ℝ)
  have hAapp : ∀ e z, Aρ e z = z - (z e.1 / b e.1) • b := fun e z => by
    simp only [Aρ, LinearMap.coe_toAffineMap, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, smul_smul,
      div_eq_inv_mul]
  have hℓapp : ∀ e z, ℓρ e z = 1 - z e.1 / b e.1 := fun e z => by
    show (-(b e.1)⁻¹) * z e.1 + 1 = 1 - z e.1 / b e.1
    ring
  have hℓpos : ∀ e, ∀ z ∈ P e, 0 < ℓρ e z := fun e z hz => by
    rw [hℓapp, ← hmP e z hz]
    have := (radFar_spec hbτ hγne hbpos hγτ hbγ (hΛ hz.1).1 (hΛpos z hz.1)).1.2
    linarith
  have hφρ : ∀ e, ∀ z ∈ P e, radFar γ hγne b z = projMap (Aρ e) (ℓρ e) z := fun e z hz => by
    rw [projMap, hAapp, hℓapp, radFar, hmP e z hz]
  obtain ⟨κρ, hκρpl, -, hκρW, -⟩ := exists_pwProj_interp hΛp hPp (fun e => inter_subset_left)
    hcov Aρ ℓρ hℓpos hφρ hρinj (ι := Empty) (Y := Empty.elim) (fun i => i.elim)
    (fun i => i.elim)
  set Y := radFar γ hγne b '' Λ with hY_def
  have hYp : IsCompactPolyhedron Y := by rw [← hκρW]; exact hΛp.image hκρpl.isPLOn
  have hYF : Y ⊆ farSet (vtx τ) (vtx γ) := by rintro _ ⟨z, hz, rfl⟩; exact (hρ z hz).2.1
  -- the projection `p` onto the opposite face, on `Y`
  have hpρ : ∀ z ∈ Λ, oppProj τ γ (radFar γ hγne b z) = oppProj τ γ z := fun z hz => by
    obtain ⟨-, -, c, hc1, hlin, -, -⟩ := hρ z hz
    rw [hlin, oppProj_lineMap hbγ z (lt_of_lt_of_le one_pos hc1).ne']
  have hpY : oppProj τ γ '' Y = face (τ \ γ) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [hpρ z hz]
      exact oppProj_mem_face (hΛ hz).1 (hΛpos z hz)
    · intro a ha
      obtain ⟨z, hz, rfl⟩ := hΛsurj ha
      exact ⟨_, ⟨z, hz, rfl⟩, hpρ z hz⟩
  have hpYinj : InjOn (oppProj τ γ) Y := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ h
    rw [hpρ z hz, hpρ z' hz'] at h
    rw [hΛinj hz hz' h]
  have hYden : ∀ y ∈ Y, 0 < oppDen τ γ y := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨-, -, c, hc1, hlin, -, -⟩ := hρ z hz
    rw [oppDen_apply, hlin]
    have : ∑ i ∈ τ \ γ, (AffineMap.lineMap b z c) i = c * ∑ i ∈ τ \ γ, z i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by
        simp [AffineMap.lineMap_apply_module, hbγ i hi]
    rw [this]
    exact mul_pos (by linarith) (hΛpos z hz)
  obtain ⟨κp, hκppl, hκpinj, hκpY, hκpS⟩ := exists_pwProj_interp hYp (J := Unit)
    (P := fun _ => Y) (fun _ => hYp) (fun _ => subset_rfl) (fun y hy => mem_iUnion.2 ⟨(), hy⟩)
    (fun _ => oppNum τ γ) (fun _ => oppDen τ γ) (fun _ y hy => hYden y hy)
    (fun _ y _ => oppProj_eq_projMap y) hpYinj (ι := Unit)
    (Y := fun _ => Y ∩ sideSet (vtx τ) (vtx γ)) (fun _ => hYp.inter isCompactPolyhedron_sideSet)
    (fun _ => inter_subset_left)
  rw [hpY] at hκpY
  have hκpS' := hκpS ()
  -- the PL inverse `g : face (τ ∖ γ) → Y`
  have hκpPL : TauCeti.IsPLOn κp Y := hκppl.isPLOn
  let Φp := PLEquiv.ofInjOn' hYp hκpPL hκpinj (rfl : κp '' Y = κp '' Y)
  obtain ⟨-, g, -, hg, -, hge⟩ := Φp.exists_maps
  have hgY' : ∀ a ∈ κp '' Y, g a ∈ Y ∧ κp (g a) = a := fun a ha => by
    have h1 := hge ⟨a, ha⟩
    refine ⟨h1 ▸ (Φp.toHomeomorph.symm ⟨a, ha⟩).2, ?_⟩
    rw [h1]
    have h2 := PLEquiv.ofInjOn'_apply hYp hκpPL hκpinj rfl (Φp.toHomeomorph.symm ⟨a, ha⟩)
    rw [← h2]
    simp [Φp]
  have hgPA : TauCeti.IsPiecewiseAffineOn g (κp '' Y) :=
    hg.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
      (hYp.isCompact.image_of_continuousOn hκpPL.continuousOn)
  rw [hκpY] at hgY' hgPA
  have hgκ : ∀ y ∈ Y, g (κp y) = y := fun y hy => by
    have ha : κp y ∈ face (τ \ γ) := hκpY ▸ mem_image_of_mem κp hy
    exact hκpinj (hgY' _ ha).1 hy (hgY' _ ha).2
  -- the chart of the outer part of `τ`, and the convex model `face (τ ∖ γ) × [0,1]`
  have hGpl' : TauCeti.IsPiecewiseAffineOn Gf (convexHull ℝ (vtx τ : Set _)) := by
    rw [← hσc]; exact hGpl
  obtain ⟨h, hhpl, hhinj, -, hhY, hcorr⟩ := exists_farChart (affineIndependent_vtx τ) hcen hγs hA
    hGpl' hhom' hfar' hYp hYF
  set M : Set ((Fin (N + 1) → ℝ) × ℝ) := face (τ \ γ) ×ˢ Icc (0 : ℝ) 1 with hM_def
  have hMp : IsCompactPolyhedron M := UKCollar.isCompactPolyhedron_prod
    (by rw [← convexHull_vtx]; exact isCompactPolyhedron_convexHull_finset _)
    (UKCollar.isCompactPolyhedron_Icc 0 1)
  have hfstM : TauCeti.IsPiecewiseAffineOn (fun q : (Fin (N + 1) → ℝ) × ℝ => q.1) M :=
    (TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ (Fin (N + 1) → ℝ) ℝ).toContinuousAffineMap M).congr
      fun _ _ => rfl
  have hsndM : TauCeti.IsPiecewiseAffineOn (fun q : (Fin (N + 1) → ℝ) × ℝ => q.2) M :=
    (TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.snd ℝ (Fin (N + 1) → ℝ) ℝ).toContinuousAffineMap M).congr
      fun _ _ => rfl
  have hGM : TauCeti.IsPiecewiseAffineOn
      (fun q : (Fin (N + 1) → ℝ) × ℝ => (g q.1, q.2)) M :=
    (hgPA.comp hfstM fun q hq => hq.1).prodMk hsndM
  have hmapsM : MapsTo (fun q : (Fin (N + 1) → ℝ) × ℝ => (g q.1, q.2)) M
      (farSet (vtx τ) (vtx γ) ×ˢ Icc (0 : ℝ) 1) := fun q hq =>
    ⟨hYF (hgY' q.1 hq.1).1, hq.2⟩
  set κ : (Fin (N + 1) → ℝ) × ℝ → Fin (N + 1) → ℝ := fun q => h (g q.1, q.2) with hκ_def
  have hκpl : TauCeti.IsPiecewiseAffineOn κ M := hhpl.comp hGM hmapsM
  have hκinj : InjOn κ M := by
    intro q hq q' hq' hqq
    have := hhinj (hmapsM hq) (hmapsM hq') hqq
    simp only [Prod.mk.injEq] at this
    obtain ⟨h1, h2⟩ := this
    refine Prod.ext ?_ h2
    rw [← (hgY' q.1 hq.1).2, ← (hgY' q'.1 hq'.1).2, h1]
  have hκM : κ '' M = h '' (Y ×ˢ Icc (0 : ℝ) 1) := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(g q.1, q.2), ⟨(hgY' q.1 hq.1).1, hq.2⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨(κp q.1, q.2), ⟨hκpY ▸ mem_image_of_mem κp hq.1, hq.2⟩, ?_⟩
      show h (g (κp q.1), q.2) = h q
      rw [hgκ q.1 hq.1]
  -- the rays through `Y` in the outer part are the outer part of the slice
  have hslice : convexHull ℝ (vtx τ : Set (Fin (N + 1) → ℝ)) ∩ {x | 1 ≤ Gf x} ∩
      raysThrough b Y = weberSlice (face τ) b Gf Λ ∩ {x | 1 ≤ Gf x} := by
    ext x
    constructor
    · rintro ⟨⟨hxs, hxG⟩, _, ⟨z, hz, rfl⟩, l, ⟨hl0, hl1⟩, rfl⟩
      obtain ⟨hρτ, -, c, hc1, -, hzρ, hGρ⟩ := hρ z hz
      have hc0 : 0 < c := lt_of_lt_of_le one_pos hc1
      refine ⟨⟨by rwa [hσc], Or.inr ?_⟩, hxG⟩
      have hGx : Gf (AffineMap.lineMap b (radFar γ hγne b z) l) = l * c := by
        rw [hhom _ hρτ l ⟨hl0.le, hl1⟩, hGρ]
      rw [radProj, hGx, AffineMap.lineMap_lineMap_right, mul_inv,
        show l⁻¹ * c⁻¹ * l = c⁻¹ by field_simp, ← hzρ]
      exact hz
    · rintro ⟨⟨hxτ, hx⟩, hxG⟩
      have hxG' : 1 ≤ Gf x := hxG
      have hxb : x ≠ b := fun h => by rw [h, hGb] at hxG'; linarith
      have hz : radProj Gf b x ∈ Λ := hx.resolve_left hxb
      obtain ⟨-, hρF, c, hc1, hlin, -, -⟩ := hρ _ hz
      have hc0 : 0 < c := lt_of_lt_of_le one_pos hc1
      have hg0 : 0 < Gf x := by linarith
      have hxz : x = AffineMap.lineMap b (radProj Gf b x) (Gf x) := by
        rw [radProj, AffineMap.lineMap_lineMap_right, mul_inv_cancel₀ hg0.ne',
          AffineMap.lineMap_apply_one]
      have hxρ : x = AffineMap.lineMap b (radFar γ hγne b (radProj Gf b x)) (Gf x * c⁻¹) := by
        rw [hlin, AffineMap.lineMap_lineMap_right, show Gf x * c⁻¹ * c = Gf x by field_simp]
        exact hxz
      obtain ⟨y, hyF, l, hl, hxy⟩ :=
        exists_far_of_mem (affineIndependent_vtx τ) hcen hγs (by rwa [← hσc]) hxb
      have hyy := far_ray_inj (affineIndependent_vtx τ) hcen hγs hyF hρF hl.1
        (mul_pos hg0 (inv_pos.2 hc0)) (hxy.symm.trans hxρ)
      refine ⟨⟨by rwa [← hσc], hxG⟩, _, ⟨_, hz, rfl⟩, l, hl, ?_⟩
      rw [← hyy.1]
      exact hxy
  -- the chart maps only boundary points of the model into the boundary
  have hκcorr : ∀ q ∈ M, κ q ∈ ({x | Gf x = 1} ∪ farSet (vtx τ) (vtx γ) ∪
      sideSet (vtx τ) (vtx γ)) → q ∈ (⋃ i ∈ τ \ γ, face ((τ \ γ).erase i)) ×ˢ Icc (0 : ℝ) 1 ∪
        face (τ \ γ) ×ˢ Icc (0 : ℝ) 0 ∪ face (τ \ γ) ×ˢ Icc (1 : ℝ) 1 := by
    intro q hq hz
    rcases hcorr _ (hmapsM hq) hz with (⟨-, h0⟩ | ⟨-, h1⟩) | ⟨⟨-, hside⟩, -⟩
    · exact Or.inl (Or.inr ⟨hq.1, h0⟩)
    · exact Or.inr ⟨hq.1, h1⟩
    · have hgq := hgY' q.1 hq.1
      have hmem : q.1 ∈ κp '' (Y ∩ sideSet (vtx τ) (vtx γ)) := ⟨g q.1, ⟨hgq.1, hside⟩, hgq.2⟩
      rw [hκpS'] at hmem
      obtain ⟨y, ⟨-, hyS⟩, hyq⟩ := hmem
      obtain ⟨i, hi, hyi⟩ := mem_sideSet_vtx.1 hyS
      have hqi : q.1 i = 0 := by
        rw [← hyq]
        exact oppProj_apply_eq_zero (zero_of_mem_face hyi (Finset.notMem_erase i τ))
      exact Or.inl (Or.inl ⟨mem_iUnion₂.2 ⟨i, hi, mem_face_erase_of hq.1 hqi⟩, hq.2⟩)
  -- the apexes
  obtain ⟨ι, O, hιinj, hO, hOne, hgood⟩ := exists_apex_family (s := vtx (τ \ γ)) (γ := ∅)
    (affineIndependent_vtx (τ \ γ))
    (by rw [Finset.sdiff_empty, vtx, Finset.image_nonempty]; exact hτγne)
  have hV : finrank ℝ (↥(vtx (τ \ γ) \ ∅) → ℝ) = #(τ \ γ) := by
    rw [Finset.sdiff_empty, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, vtx,
      Finset.card_image_of_injective _ single_injective]
  have hcvx : Convex ℝ (face (τ \ γ)) := by rw [← convexHull_vtx]; exact convex_convexHull ℝ _
  have hapex : ∀ w ∈ O, (ι w).1 ∈ face (τ \ γ) ∧ (ι w).2 ∈ Ioo (0 : ℝ) 1 ∧
      ∀ i ∈ τ \ γ, 0 < (ι w).1 i := by
    intro w hw
    obtain ⟨ha2, c, hc0, hc1, -, hcpos, hca⟩ := hgood w hw
    refine ⟨by rw [← convexHull_vtx]; exact Finset.mem_convexHull'.2 ⟨c, hc0, hc1, hca⟩, ha2,
      fun i hi => ?_⟩
    rw [← hca, vtx, Finset.sum_image fun j _ j' _ h => single_injective h, Finset.sum_apply,
      Finset.sum_eq_single i (fun j _ hji => by simp [Ne.symm hji])
        (fun h => absurd hi h)]
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    exact hcpos _ (Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ hi, Finset.notMem_empty _⟩)
  have hstarM : ∀ w ∈ O, ∀ x ∈ M, ∀ t ∈ Icc (0 : ℝ) 1, t • x + (1 - t) • ι w ∈ M := by
    intro w hw x hx t ht
    obtain ⟨ha, ⟨ha0, ha1⟩, -⟩ := hapex w hw
    refine ⟨?_, ?_, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst]
      exact hcvx hx.1 ha ht.1 (by linarith [ht.2]) (by ring)
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith [ht.1, ht.2, hx.2.1]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith [ht.1, ht.2, hx.2.2]
  have havoidM : ∀ w ∈ O, ∀ x ∈ M, ∀ t ∈ Ico (0 : ℝ) 1, t • x + (1 - t) • ι w ∉
      (⋃ i ∈ τ \ γ, face ((τ \ γ).erase i)) ×ˢ Icc (0 : ℝ) 1 ∪
        face (τ \ γ) ×ˢ Icc (0 : ℝ) 0 ∪ face (τ \ γ) ×ˢ Icc (1 : ℝ) 1 := by
    intro w hw x hx t ht
    obtain ⟨-, ⟨ha0, ha1⟩, hai⟩ := hapex w hw
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hsnd0 : 0 < (t • x + (1 - t) • ι w).2 := by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith [ht.1, hx.2.1]
    have hsnd1 : (t • x + (1 - t) • ι w).2 < 1 := by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith [ht.1, hx.2.2]
    rintro ((⟨hmem, -⟩ | ⟨-, h0⟩) | ⟨-, h1⟩)
    · obtain ⟨i, hi, hfi⟩ := mem_iUnion₂.1 hmem
      have hzero := zero_of_mem_face hfi (Finset.notMem_erase i _)
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hzero
      have := hai i hi
      have hxi : 0 ≤ x.1 i := hx.1.1.1 i
      nlinarith [ht.1]
    · linarith [h0.2]
    · linarith [h1.1]
  -- the generic cone
  have hXM : X ⊆ κ '' M := by rw [hκM, hhY, hslice]; exact hXB
  obtain ⟨C, hcol, hCp, hCk, hXC, hCM, hCB, hCY⟩ := exists_trace_of_chart_gp hMp hκpl hκinj ι
    hιinj hO hOne hstarM havoidM hκcorr hXp hXne hXk (by rw [hV]; exact hk) hXM Yg mY hY
    (fun j => by rw [hV]; exact hYk j)
  rw [hκM, hhY, hslice] at hCM
  refine ⟨C, hcol, hCp, hCk, hXC, hCM, fun x hx => hCB ⟨hx.1, ?_⟩, hCY⟩
  rcases hx.2 with hx | hx
  · exact Or.inl (Or.inl hx)
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
    by_cases hbi : b i ≠ 0
    · exact Or.inl (Or.inr (mem_farSet_vtx.2 ⟨i, Finset.mem_filter.2 ⟨hi, hbi⟩, hxi⟩))
    · exact Or.inr (mem_sideSet_vtx.2
        ⟨i, Finset.mem_sdiff.2 ⟨hi, fun h => hbi (Finset.mem_filter.1 h).2⟩, hxi⟩)

end Slice


/-! ### `C₁` in the image -/

section OuterSlice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The outer part of Weber's slice through `Λ`: the points `x ∈ T` with `φ x ≥ 1` whose segment
from `b` meets `Λ`. -/
def outerSlice (T : Set E) (b : E) (Λ : Set E) (φ : E → ℝ) : Set E :=
  {x | x ∈ T ∧ 1 ≤ φ x ∧ ∃ t ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap b x t ∈ Λ}

/-- For a function `Gf` homogeneous about `b` with the level set `{Gf ≥ 1}` of `φ` and
`Λ ⊆ {Gf = 1}`, the outer part of the slice is `weberSlice ∩ {Gf ≥ 1}`. -/
theorem outerSlice_eq {T Λ : Set E} {b : E} {Gf φ : E → ℝ} (hbT : b ∈ T)
    (hhom : ∀ x ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, Gf (AffineMap.lineMap b x t) = t * Gf x)
    (hlev : ∀ x ∈ T, 1 ≤ Gf x ↔ 1 ≤ φ x) (hΛ : ∀ x ∈ Λ, Gf x = 1) :
    outerSlice T b Λ φ = weberSlice T b Gf Λ ∩ {x | 1 ≤ Gf x} := by
  ext x
  constructor
  · rintro ⟨hxT, hφ, t, ht, hz⟩
    have hG : 1 ≤ Gf x := (hlev x hxT).2 hφ
    have h1 : t * Gf x = 1 := by rw [← hhom x hxT t ⟨ht.1.le, ht.2⟩]; exact hΛ _ hz
    have ht' : t = (Gf x)⁻¹ := eq_inv_of_mul_eq_one_left h1
    refine ⟨⟨hxT, Or.inr ?_⟩, hG⟩
    rw [radProj, ← ht']
    exact hz
  · rintro ⟨⟨hxT, hx⟩, hG⟩
    have hG' : 1 ≤ Gf x := hG
    have hxb : x ≠ b := fun h => by
      rw [h, apply_centre_of_hom hbT hhom] at hG'; linarith
    exact ⟨hxT, (hlev x hxT).1 hG', (Gf x)⁻¹,
      ⟨inv_pos.2 (by linarith), inv_le_one_of_one_le₀ hG'⟩, hx.resolve_left hxb⟩

end OuterSlice

section SliceFace

variable {N d : ℕ}

/-- **`C₁`: Lemma 4 for the outer part of Weber's slice, in the image.** Let `f` be PL and
injective on `face τ`, `b ∈ face τ`, `G` a PL gauge about `f b`, `f` radial on the segments from
`b` to the points mapped into `N = {G ≤ 1}`, and `f` map the facets of `τ` opposite the carrier
of `b` outside `N`. Let `S ⊆ ∂N = {G = 1}` be a compact polyhedron (the link sphere), and
`Λ = face τ ∩ f⁻¹ S` off the carrier face, mapped bijectively onto the opposite face by the
projection `oppProj` from the carrier face. Let `X` be a nonempty compact polyhedron of dimension
`≤ k`, `2k + 2 ≤ #{i ∈ τ | b i = 0}`, in the image of the outer part of the slice. Then `X` lies
in a collapsible compact polyhedron `C` in the same image, of dimension `≤ k + 1`, that meets
`∂N` and the images of the facets of `τ` only in `X`, and each of finitely many sets `Yⱼ` of
dimension `≤ mⱼ`, `k + mⱼ + 2 ≤ #{i ∈ τ | b i = 0}`, only in `X`. -/
theorem exists_trace_slice_face {τ : Finset (Fin (N + 1))} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hfpl : TauCeti.IsPiecewiseAffineOn f (face τ)) (hinj : InjOn f (face τ))
    {b : Fin (N + 1) → ℝ} (hbτ : b ∈ face τ) {G : (Fin d → ℝ) → ℝ} (hG : IsGaugeAt (f b) G)
    (hGpl : TauCeti.IsPiecewiseAffineOn G univ)
    (hcone : ∀ x ∈ face τ, G (f x) ≤ 1 →
      ∀ t ∈ Icc (0 : ℝ) 1, f (AffineMap.lineMap b x t) = AffineMap.lineMap (f b) (f x) t)
    (hfar : ∀ i ∈ τ, b i ≠ 0 → ∀ y ∈ face (τ.erase i), 1 < G (f y))
    {S : Set (Fin d → ℝ)} (hSp : IsCompactPolyhedron S) (hS1 : ∀ z ∈ S, G z = 1)
    (hΛpos : ∀ z ∈ face τ, f z ∈ S → 0 < ∑ i ∈ τ.filter (fun i => b i = 0), z i)
    (hΛinj : InjOn (oppProj τ (carrier τ b)) {x | x ∈ face τ ∧ f x ∈ S})
    (hΛsurj : face (τ.filter fun i => b i = 0) ⊆
      oppProj τ (carrier τ b) '' {x | x ∈ face τ ∧ f x ∈ S})
    {k : ℤ} {X : Set (Fin d → ℝ)} (hXp : IsCompactPolyhedron X) (hXne : X.Nonempty)
    (hXk : DimLE X k) (hk : 2 * k + 2 ≤ #(τ.filter fun i => b i = 0))
    (hXB : X ⊆ f '' outerSlice (face τ) b {x | x ∈ face τ ∧ f x ∈ S} (fun x => G (f x)))
    {r : ℕ} (Y : Fin r → Set (Fin d → ℝ)) (mY : Fin r → ℤ) (hY : ∀ j, DimLE (Y j) (mY j))
    (hYk : ∀ j, k + mY j + 2 ≤ #(τ.filter fun i => b i = 0)) :
    ∃ C : Set (Fin d → ℝ), (∃ z, Collapses C {z}) ∧ IsCompactPolyhedron C ∧
      DimLE C (k + 1) ∧ X ⊆ C ∧
      C ⊆ f '' outerSlice (face τ) b {x | x ∈ face τ ∧ f x ∈ S} (fun x => G (f x)) ∧
      C ∩ ({z | G z = 1} ∪ ⋃ i ∈ τ, f '' face (τ.erase i)) ⊆ X ∧ ∀ j, C ∩ Y j ⊆ X := by
  classical
  have hsd : τ \ carrier τ b = τ.filter fun i => b i = 0 := by
    rw [carrier, ← Finset.filter_not]; simp
  have hσc : face τ = convexHull ℝ (vtx τ : Set (Fin (N + 1) → ℝ)) := (convexHull_vtx τ).symm
  have hσcv : Convex ℝ (face τ) := hσc ▸ convex_convexHull ℝ _
  have hσp : IsCompactPolyhedron (face τ) := hσc ▸ isCompactPolyhedron_convexHull_finset _
  have hGf : ContinuousOn (fun x => G (f x)) (face τ) :=
    hGpl.continuousOn.comp hfpl.continuousOn (mapsTo_univ _ _)
  obtain ⟨ε, hε0, hε1, hεX⟩ := exists_homExt_eps hσp.isCompact hσcv hbτ hG hGf
  set Gf := homExt G f b ε with hGf_def
  have hlev : ∀ x ∈ face τ, 1 ≤ Gf x ↔ 1 ≤ G (f x) := fun x hx =>
    one_le_homExt_iff hG hcone hσcv hbτ hε0 hε1 hεX hGf hx
  have hlev1 : ∀ x ∈ face τ, Gf x = 1 ↔ G (f x) = 1 := fun x hx =>
    homExt_eq_one_iff hG hcone hσcv hbτ hε0 hε1 hεX hGf hx
  have hhom : ∀ x ∈ face τ, ∀ t ∈ Icc (0 : ℝ) 1, Gf (AffineMap.lineMap b x t) = t * Gf x :=
    fun x hx t ht => homExt_lineMap hG hcone hσcv hbτ hε0 hε1 hεX hx ht
  set Λ := {x | x ∈ face τ ∧ f x ∈ S} with hΛ_def
  have hΛ : Λ ⊆ face τ ∩ {x | Gf x = 1} := fun x hx => ⟨hx.1, (hlev1 x hx.1).2 (hS1 _ hx.2)⟩
  have hΛp : IsCompactPolyhedron Λ := hσp.inter_preimage hfpl.isPLOn hSp
  have houter : outerSlice (face τ) b Λ (fun x => G (f x)) =
      weberSlice (face τ) b Gf Λ ∩ {x | 1 ≤ Gf x} :=
    outerSlice_eq hbτ hhom hlev fun x hx => (hΛ hx).2
  -- the PL inverse of `f` on `face τ`
  have hhPL : TauCeti.IsPLOn f (face τ) := hfpl.isPLOn
  let Φe := PLEquiv.ofInjOn' hσp hhPL hinj (rfl : f '' face τ = f '' face τ)
  obtain ⟨-, g, -, hg, -, hge⟩ := Φe.exists_maps
  have hgM : ∀ y ∈ f '' face τ, g y ∈ face τ ∧ f (g y) = y := fun y hy => by
    have h1 := hge ⟨y, hy⟩
    refine ⟨h1 ▸ (Φe.toHomeomorph.symm ⟨y, hy⟩).2, ?_⟩
    rw [h1]
    have h2 := PLEquiv.ofInjOn'_apply hσp hhPL hinj rfl (Φe.toHomeomorph.symm ⟨y, hy⟩)
    rw [← h2]
    simp [Φe]
  have hgf : ∀ x ∈ face τ, g (f x) = x := fun x hx =>
    hinj (hgM _ (mem_image_of_mem f hx)).1 hx (hgM _ (mem_image_of_mem f hx)).2
  have hXhM : X ⊆ f '' face τ := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := hXB hz
    exact mem_image_of_mem f hx.1
  have hgPA : TauCeti.IsPiecewiseAffineOn g (f '' face τ) :=
    hg.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
      (hσp.isCompact.image_of_continuousOn hhPL.continuousOn)
  set XD := g '' X with hXD_def
  have hfXD : f '' XD = X := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [(hgM x (hXhM hx)).2]
      exact hx
    · intro hz
      exact ⟨g z, ⟨z, hz, rfl⟩, (hgM z (hXhM hz)).2⟩
  have hXDp : IsCompactPolyhedron XD := hXp.image (hg.mono hXhM)
  have hXDk : DimLE XD k := DimLE.image_of_isPiecewiseAffineOn hgPA hXk hXhM
  have hXDB : XD ⊆ weberSlice (face τ) b Gf Λ ∩ {x | 1 ≤ Gf x} := by
    rw [← houter]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hXB hz
    rw [hgf x hx.1]
    exact hx
  have hYDk : ∀ j, DimLE (g '' (Y j ∩ f '' face τ)) (mY j) := fun j =>
    DimLE.image_of_isPiecewiseAffineOn hgPA ((hY j).mono inter_subset_left le_rfl)
      inter_subset_right
  -- Lemma 4 in the domain
  obtain ⟨C, ⟨x₀, hcol⟩, hCp, hCk, hXC, hCB, hCbd, hCY⟩ := exists_trace_slice hbτ
    (isPiecewiseAffineOn_homExt hfpl hGpl fun x hx => hσcv.lineMap_mem hbτ hx ⟨hε0.le, hε1⟩)
    hhom (fun i hi hbi y hy => (one_lt_homExt_iff hG hcone hσcv hbτ hε0 hε1 hεX hGf
      (face_erase_subset τ i hy)).2 (hfar i hi hbi y hy)) hΛp hΛ
    (fun z hz => by rw [hsd]; exact hΛpos z hz.1 hz.2) hΛinj (by rw [hsd]; exact hΛsurj)
    hXDp (hXne.image g) hXDk (by rw [hsd]; exact hk) hXDB (fun j => g '' (Y j ∩ f '' face τ))
    mY hYDk (fun j => by rw [hsd]; exact hYk j)
  -- the transport by `f`
  have hCσ : C ⊆ face τ := fun x hx => (hCB hx).1.1
  refine ⟨f '' C, ⟨f x₀, ?_⟩, hCp.image (hhPL.mono hCσ),
    DimLE.image_of_isPiecewiseAffineOn hfpl hCk hCσ, ?_, ?_, ?_, fun j => ?_⟩
  · have := hcol.image isCompact_singleton (hfpl.mono hCσ) (hinj.mono hCσ)
    rwa [Set.image_singleton] at this
  · rw [← hfXD]; exact Set.image_mono hXC
  · rw [houter]; exact Set.image_mono hCB
  · rintro _ ⟨⟨c, hc, rfl⟩, hz⟩
    have hcσ := hCσ hc
    suffices hcX : c ∈ XD by rw [← hfXD]; exact ⟨c, hcX, rfl⟩
    refine hCbd ⟨hc, ?_⟩
    rcases hz with hz | hz
    · exact Or.inl ((hlev1 c hcσ).2 hz)
    · obtain ⟨i, hi, y, hy, hyc⟩ := mem_iUnion₂.1 hz
      obtain rfl : c = y := hinj hcσ (face_erase_subset τ i hy) hyc.symm
      exact Or.inr (mem_iUnion₂.2 ⟨i, hi, hy⟩)
  · rintro _ ⟨⟨c, hc, rfl⟩, hz⟩
    have hcσ := hCσ hc
    rw [← hfXD]
    exact ⟨c, hCY j ⟨hc, ⟨f c, ⟨hz, c, hcσ, rfl⟩, hgf c hcσ⟩⟩, rfl⟩

end SliceFace

end TopComb.HW
