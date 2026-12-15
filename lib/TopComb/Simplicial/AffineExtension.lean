module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.Topology.LocallyFinite

/-!
# The affine extension of a simplicial map

Proposition 1.5.4 of J. Matoušek, *Using the Borsuk–Ulam Theorem* (Universitext, 2003), for
Mathlib's geometric simplicial complexes `Geometry.SimplicialComplex ℝ E` in finite-dimensional
spaces. A vertex map `f` sending faces of `Δ₁` to faces of `Δ₂` extends affinely on each simplex:
a point `x = ∑ wᵥ v` of a face `s` (barycentric weights `w` on `s`) goes to `∑ wᵥ f(v)`
(`affineExtension`; the value does not depend on the face, `affineExtension_eq`). For finite `Δ₁`
the extension is a continuous map of the polyhedra (`continuousOn_affineExtension`,
`affineExtension_mem_space`); it is injective if `f` is injective on the vertices
(`injOn_affineExtension`), and a homeomorphism if `f` is an isomorphism
(`exists_homeomorph_affineExtension`).
-/

@[expose] public section

noncomputable section

open Finset Set

namespace TopComb.Simplicial

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- `w` are barycentric weights of `x` on the finite set `s`. -/
def IsBaryWeights (s : Finset E) (w : E → ℝ) (x : E) : Prop :=
  (∀ v ∈ s, 0 ≤ w v) ∧ ∑ v ∈ s, w v = 1 ∧ ∑ v ∈ s, w v • v = x

theorem mem_convexHull_iff_isBaryWeights {s : Finset E} {x : E} :
    x ∈ convexHull ℝ (s : Set E) ↔ ∃ w, IsBaryWeights s w x :=
  Finset.mem_convexHull'

/-- Barycentric weights on an affinely independent set are unique. -/
theorem IsBaryWeights.eq_on {s : Finset E} {w w' : E → ℝ} {x : E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (h : IsBaryWeights s w x)
    (h' : IsBaryWeights s w' x) : ∀ v ∈ s, w v = w' v :=
  hs.eq_of_sum_eq_sum_subtype (h.2.1.trans h'.2.1.symm) (h.2.2.trans h'.2.2.symm)

/-- Weights on `r` extended by zero are weights on every `t ⊇ r`. -/
theorem IsBaryWeights.extend [DecidableEq E] {r t : Finset E} {u : E → ℝ} {x : E}
    (h : IsBaryWeights r u x) (hrt : r ⊆ t) :
    IsBaryWeights t (fun v => if v ∈ r then u v else 0) x := by
  refine ⟨fun v _ => ?_, ?_, ?_⟩
  · by_cases hv : v ∈ r
    · simp only [hv, ite_true]
      exact h.1 v hv
    · simp [hv]
  · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hrt, h.2.1]
  · simp_rw [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hrt, h.2.2]

section Coordinates

variable [FiniteDimensional ℝ E]

/-- The barycentric coordinates on an affinely independent set extend to continuous functions on
the whole space. -/
theorem exists_continuous_coord {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) :
    ∃ c : E → E → ℝ, (∀ v, Continuous (c v)) ∧
      ∀ w x, IsBaryWeights s w x → ∀ v ∈ s, c v x = w v := by
  classical
  obtain ⟨t, hst, ht, hspan⟩ :=
    exists_subset_affineIndependent_affineSpan_eq_top (k := ℝ) (s := (s : Set E)) hs
  let b : AffineBasis t ℝ E := ⟨fun p => p, ht, by rwa [Subtype.range_coe]⟩
  have hb : ∀ p : t, b p = p := fun _ => rfl
  refine ⟨fun v x => if hv : v ∈ t then b.coord ⟨v, hv⟩ x else 0, fun v => ?_,
    fun w x hw v hv => ?_⟩
  · by_cases hv : v ∈ t
    · simp only [hv, dite_true]
      exact (b.coord _).continuous_of_finiteDimensional
    · simp only [hv, dite_false]
      exact continuous_const
  · have hvt : v ∈ t := hst hv
    simp only [hvt, dite_true]
    have hx : x = s.affineCombination ℝ id w := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw.2.1, ← hw.2.2]
      rfl
    rw [hx, Finset.map_affineCombination _ _ _ hw.2.1,
      Finset.affineCombination_eq_linear_combination _ _ _ hw.2.1]
    rw [Finset.sum_eq_single v]
    · have : b.coord ⟨v, hvt⟩ v = 1 := b.coord_apply_eq ⟨v, hvt⟩
      simp [this]
    · intro u hu huv
      have hut : u ∈ t := hst hu
      have : b.coord ⟨v, hvt⟩ u = 0 :=
        b.coord_apply_ne (i := ⟨v, hvt⟩) (j := ⟨u, hut⟩) fun h => huv (congrArg Subtype.val h).symm
      simp [this]
    · intro h
      exact absurd hv h

end Coordinates

variable (Δ : Geometry.SimplicialComplex ℝ E)

open Classical in
/-- The **affine extension** `‖f‖` of a vertex map `f` on the polyhedron of `Δ` (Definition 1.5.3 of
J. Matoušek, *Using the Borsuk–Ulam Theorem*): a point with barycentric weights `w` on a face goes
to `∑ wᵥ f(v)`. Outside the polyhedron it is `0`. -/
def affineExtension (f : E → F) (x : E) : F :=
  if h : ∃ s ∈ Δ.faces, ∃ w, IsBaryWeights s w x then
    ∑ v ∈ h.choose, h.choose_spec.2.choose v • f v
  else 0

variable {Δ}

/-- The affine extension computed on any face containing the point. -/
theorem affineExtension_eq (f : E → F) {s : Finset E} (hs : s ∈ Δ.faces) {w : E → ℝ} {x : E}
    (hw : IsBaryWeights s w x) : affineExtension Δ f x = ∑ v ∈ s, w v • f v := by
  classical
  have h : ∃ s ∈ Δ.faces, ∃ w, IsBaryWeights s w x := ⟨s, hs, w, hw⟩
  rw [affineExtension, dite_eq_left h]
  have hs₀ : h.choose ∈ Δ.faces := h.choose_spec.1
  have hw₀ : IsBaryWeights h.choose h.choose_spec.2.choose x := h.choose_spec.2.choose_spec
  have hx : x ∈ convexHull ℝ ((h.choose ∩ s : Finset E) : Set E) := by
    rw [Finset.coe_inter]
    exact Δ.inter_subset_convexHull hs₀ hs
      ⟨mem_convexHull_iff_isBaryWeights.mpr ⟨_, hw₀⟩, mem_convexHull_iff_isBaryWeights.mpr ⟨w, hw⟩⟩
  obtain ⟨u, hu⟩ := mem_convexHull_iff_isBaryWeights.mp hx
  have e₀ := hw₀.eq_on (Δ.indep hs₀) (hu.extend Finset.inter_subset_left)
  have e := hw.eq_on (Δ.indep hs) (hu.extend Finset.inter_subset_right)
  have hsum : ∀ t, h.choose ∩ s ⊆ t →
      ∑ v ∈ t, (if v ∈ h.choose ∩ s then u v else 0) • f v = ∑ v ∈ h.choose ∩ s, u v • f v :=
    fun t ht => by
      simp_rw [ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr ht]
  rw [Finset.sum_congr rfl fun v hv => by rw [e₀ v hv], hsum _ Finset.inter_subset_left,
    ← hsum _ Finset.inter_subset_right]
  exact Finset.sum_congr rfl fun v hv => by rw [e v hv]

variable {Δ₂ : Geometry.SimplicialComplex ℝ F}

/-- The affine extension of a simplicial map lands in the polyhedron of the target. -/
theorem affineExtension_mem_space [DecidableEq F] {f : E → F}
    (hf : ∀ s ∈ Δ.faces, s.image f ∈ Δ₂.faces) {x : E} (hx : x ∈ Δ.space) :
    affineExtension Δ f x ∈ Δ₂.space := by
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨w, hw⟩ := mem_convexHull_iff_isBaryWeights.mp hxs
  rw [affineExtension_eq f hs hw]
  refine Geometry.SimplicialComplex.convexHull_subset_space (hf s hs) ?_
  exact (convex_convexHull ℝ _).sum_mem (fun v hv => hw.1 v hv) hw.2.1
    fun v hv => subset_convexHull ℝ _ (by simpa using Finset.mem_image_of_mem f hv)

/-- On each face, the affine extension is continuous. -/
theorem continuousOn_affineExtension_convexHull [FiniteDimensional ℝ E] (f : E → F)
    {s : Finset E} (hs : s ∈ Δ.faces) :
    ContinuousOn (affineExtension Δ f) (convexHull ℝ (s : Set E)) := by
  obtain ⟨c, hc, hcw⟩ := exists_continuous_coord (Δ.indep hs)
  have hcont : Continuous fun x => ∑ v ∈ s, c v x • f v := by fun_prop
  refine hcont.continuousOn.congr fun x hx => ?_
  obtain ⟨w, hw⟩ := mem_convexHull_iff_isBaryWeights.mp hx
  rw [affineExtension_eq f hs hw]
  exact Finset.sum_congr rfl fun v hv => by rw [hcw w x hw v hv]

/-- The affine extension of a finite complex is continuous on its polyhedron. -/
theorem continuousOn_affineExtension [FiniteDimensional ℝ E] (hΔ : Δ.faces.Finite)
    (f : E → F) : ContinuousOn (affineExtension Δ f) Δ.space := by
  have : Finite Δ.faces := hΔ
  have hsp : Δ.space = ⋃ s : Δ.faces, convexHull ℝ ((s : Finset E) : Set E) := by
    rw [Geometry.SimplicialComplex.space, Set.biUnion_eq_iUnion]
  rw [hsp]
  exact (locallyFinite_of_finite _).continuousOn_iUnion
    (fun s => (Set.Finite.isCompact_convexHull (𝕜 := ℝ) s.1.finite_toSet).isClosed)
    fun s => continuousOn_affineExtension_convexHull f s.2

/-- A vertex of a face is a vertex of the complex. -/
theorem mem_vertices_of_mem_face {s : Finset E} (hs : s ∈ Δ.faces) {v : E} (hv : v ∈ s) :
    v ∈ Δ.vertices :=
  Δ.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Weights on `s` are determined by the combination of the images `f v`, if `f` is injective on
`s` with affinely independent image. -/
theorem eq_on_of_affineIndependent_image [DecidableEq F] {s : Finset E} {f : E → F}
    (hinj : Set.InjOn f s) (hind : AffineIndependent ℝ ((↑) : s.image f → F)) {w w' : E → ℝ}
    (h1 : ∑ v ∈ s, w v = ∑ v ∈ s, w' v) (h2 : ∑ v ∈ s, w v • f v = ∑ v ∈ s, w' v • f v) :
    ∀ v ∈ s, w v = w' v := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, -⟩
  · simp
  have : Nonempty E := ⟨a⟩
  let g := Function.invFunOn f (s : Set E)
  have hg : ∀ v ∈ s, g (f v) = v := fun v hv => hinj.leftInvOn_invFunOn hv
  have hinj' : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y := fun x hx y hy h => hinj hx hy h
  have key := hind.eq_of_sum_eq_sum_subtype (w₁ := fun y => w (g y)) (w₂ := fun y => w' (g y))
    (by
      rw [Finset.sum_image hinj', Finset.sum_image hinj']
      rw [Finset.sum_congr rfl fun v hv => by rw [hg v hv],
        Finset.sum_congr rfl fun v hv => by rw [hg v hv] (f := fun v => w' (g (f v)))]
      exact h1)
    (by
      rw [Finset.sum_image hinj', Finset.sum_image hinj']
      rw [Finset.sum_congr rfl fun v hv => by rw [hg v hv],
        Finset.sum_congr rfl fun v hv => by rw [hg v hv] (f := fun v => w' (g (f v)) • f v)]
      exact h2)
  intro v hv
  simpa [hg v hv] using key (f v) (Finset.mem_image_of_mem f hv)

/-- The affine extension of a simplicial map injective on the vertices is injective on the
polyhedron. -/
theorem injOn_affineExtension [DecidableEq E] [DecidableEq F] {f : E → F}
    (hf : ∀ s ∈ Δ.faces, s.image f ∈ Δ₂.faces) (hinj : Set.InjOn f Δ.vertices) :
    Set.InjOn (affineExtension Δ f) Δ.space := by
  intro x hx y hy hxy
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨t, ht, hyt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hy
  obtain ⟨w, hw⟩ := mem_convexHull_iff_isBaryWeights.mp hxs
  obtain ⟨w', hw'⟩ := mem_convexHull_iff_isBaryWeights.mp hyt
  rw [affineExtension_eq f hs hw, affineExtension_eq f ht hw'] at hxy
  have hinjst : Set.InjOn f ((s ∪ t : Finset E) : Set E) := hinj.mono fun v hv => by
    rcases Finset.mem_union.mp hv with hv | hv
    · exact mem_vertices_of_mem_face hs hv
    · exact mem_vertices_of_mem_face ht hv
  have hinjs : Set.InjOn f (s : Set E) := hinjst.mono (by simp)
  have hinjt : Set.InjOn f (t : Set E) := hinjst.mono (by simp)
  have hpf : ∀ {r : Finset E} {u : E → ℝ}, IsBaryWeights r u x → r = s →
      ∑ v ∈ r, u v • f v ∈ convexHull ℝ ((s.image f : Finset F) : Set F) := by
    rintro r u hu rfl
    exact (convex_convexHull ℝ _).sum_mem (fun v hv => hu.1 v hv) hu.2.1
      fun v hv => subset_convexHull ℝ _ (by simpa using Finset.mem_image_of_mem f hv)
  have hp : ∑ v ∈ s, w v • f v ∈ convexHull ℝ (((s ∩ t).image f : Finset F) : Set F) := by
    rw [Finset.image_inter_of_injOn _ _ (by rwa [Finset.coe_union] at hinjst), Finset.coe_inter]
    refine Δ₂.inter_subset_convexHull (hf s hs) (hf t ht) ⟨hpf hw rfl, ?_⟩
    rw [hxy]
    exact (convex_convexHull ℝ _).sum_mem (fun v hv => hw'.1 v hv) hw'.2.1
      fun v hv => subset_convexHull ℝ _ (by simpa using Finset.mem_image_of_mem f hv)
  obtain ⟨u, hu⟩ := mem_convexHull_iff_isBaryWeights.mp hp
  let z : E → ℝ := fun v => if v ∈ s ∩ t then u (f v) else 0
  have hinjr : ∀ a ∈ s ∩ t, ∀ b ∈ s ∩ t, f a = f b → a = b := fun a ha b hb h =>
    hinjst (by simp_all) (by simp_all) h
  have hz : ∀ (r : Finset E), s ∩ t ⊆ r → ∀ g : E → F,
      ∑ v ∈ r, z v • g v = ∑ v ∈ s ∩ t, u (f v) • g v := fun r hr g => by
    simp only [z, ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hr]
  have hz1 : ∀ (r : Finset E), s ∩ t ⊆ r → ∑ v ∈ r, z v = 1 := fun r hr => by
    simp only [z]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hr, ← hu.2.1, Finset.sum_image hinjr]
  have hzf : ∀ (r : Finset E), s ∩ t ⊆ r →
      ∑ v ∈ r, z v • f v = ∑ v ∈ s, w v • f v := fun r hr => by
    rw [hz r hr f, ← hu.2.2, Finset.sum_image hinjr]
  have hzE : ∀ (r : Finset E), s ∩ t ⊆ r →
      ∑ v ∈ r, z v • v = ∑ v ∈ s ∩ t, u (f v) • v := fun r hr => by
    simp only [z, ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hr]
  have ew := eq_on_of_affineIndependent_image hinjs (Δ₂.indep (hf s hs))
    (w := w) (w' := z) (by rw [hw.2.1, hz1 s Finset.inter_subset_left])
    (hzf s Finset.inter_subset_left).symm
  have ew' := eq_on_of_affineIndependent_image hinjt (Δ₂.indep (hf t ht))
    (w := w') (w' := z) (by rw [hw'.2.1, hz1 t Finset.inter_subset_right])
    (by rw [hzf t Finset.inter_subset_right, hxy])
  rw [← hw.2.2, ← hw'.2.2, Finset.sum_congr rfl fun v hv => by rw [ew v hv],
    Finset.sum_congr rfl fun v hv => by rw [ew' v hv] (f := fun v => w' v • v),
    hzE s Finset.inter_subset_left, hzE t Finset.inter_subset_right]

/-- For a simplicial isomorphism `f` with inverse `g`, the affine extension of `g` inverts that of
`f` on the polyhedron. -/
theorem affineExtension_affineExtension [DecidableEq E] [DecidableEq F] {f : E → F} {g : F → E}
    (hf : ∀ s ∈ Δ.faces, s.image f ∈ Δ₂.faces) (hgf : ∀ v ∈ Δ.vertices, g (f v) = v) {x : E}
    (hx : x ∈ Δ.space) : affineExtension Δ₂ g (affineExtension Δ f x) = x := by
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨w, hw⟩ := mem_convexHull_iff_isBaryWeights.mp hxs
  have hg : ∀ v ∈ s, g (f v) = v := fun v hv => hgf v (mem_vertices_of_mem_face hs hv)
  have hinj : ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b := fun a ha b hb h => by
    rw [← hg a ha, ← hg b hb, h]
  have hW : IsBaryWeights (s.image f) (fun y => w (g y)) (∑ v ∈ s, w v • f v) := by
    refine ⟨fun y hy => ?_, ?_, ?_⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      dsimp only
      rw [hg v hv]
      exact hw.1 v hv
    · rw [Finset.sum_image hinj, ← hw.2.1]
      exact Finset.sum_congr rfl fun v hv => by rw [hg v hv]
    · rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun v hv => by dsimp only; rw [hg v hv]
  rw [affineExtension_eq f hs hw, affineExtension_eq g (hf s hs) hW, Finset.sum_image hinj,
    ← hw.2.2]
  exact Finset.sum_congr rfl fun v hv => by rw [hg v hv]

/-- **Proposition 1.5.4** of J. Matoušek, *Using the Borsuk–Ulam Theorem*, last part: the affine
extension of a simplicial isomorphism of finite complexes is a homeomorphism of the polyhedra. -/
theorem exists_homeomorph_affineExtension [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [DecidableEq E] [DecidableEq F] (hΔ : Δ.faces.Finite) (hΔ₂ : Δ₂.faces.Finite) {f : E → F}
    {g : F → E} (hf : ∀ s ∈ Δ.faces, s.image f ∈ Δ₂.faces)
    (hg : ∀ t ∈ Δ₂.faces, t.image g ∈ Δ.faces) (hgf : ∀ v ∈ Δ.vertices, g (f v) = v)
    (hfg : ∀ y ∈ Δ₂.vertices, f (g y) = y) :
    ∃ e : Δ.space ≃ₜ Δ₂.space, ∀ x, (e x : F) = affineExtension Δ f x :=
  ⟨{ toFun := fun x => ⟨affineExtension Δ f x, affineExtension_mem_space hf x.2⟩
     invFun := fun y => ⟨affineExtension Δ₂ g y, affineExtension_mem_space hg y.2⟩
     left_inv := fun x => Subtype.ext (affineExtension_affineExtension hf hgf x.2)
     right_inv := fun y => Subtype.ext (affineExtension_affineExtension hg hfg y.2)
     continuous_toFun := ((continuousOn_affineExtension hΔ f).comp_continuous
        continuous_subtype_val fun x => x.2).subtype_mk _
     continuous_invFun := ((continuousOn_affineExtension hΔ₂ g).comp_continuous
        continuous_subtype_val fun y => y.2).subtype_mk _ }, fun _ => rfl⟩

end TopComb.Simplicial
