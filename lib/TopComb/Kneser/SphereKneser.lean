module

public import TopComb.Kneser.Sarkaria
public import TopComb.Kneser.Greedy
public import TopComb.Kneser.Stable
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.CompleteMetrizable
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Kneser hypergraphs of the missing faces of a sphere

Theorem 5.3 of arXiv:1607.01003: if the realization of a complex `K` on the vertex set of `Δ_N`
is homeomorphic to the sphere `S^{d-1}`, then the Kneser graph of its minimal nonfaces has
chromatic number `N + 1 - d`.

* `Cx.cone`: the cone over `K` with apex the new last vertex; `Cx.minNonfaces_cone`: it has the
  minimal nonfaces of `K`, relabeled; `Cx.familyChromatic_minNonfaces_anti`: a larger complex on
  the same vertices has a Kneser hypergraph of at most the same chromatic number.
* `exists_coneEmbedding`: if `|K| ≅ S^{d-1}`, the cone embeds into `ℝ^d`
  (`(1 - s) y + s · apex ↦ (1 - s) h(y)`).
* `exists_face_card_ge_of_homeomorph_sphere`: if `|K| ≅ S^n`, then `K` has a face with at least
  `n + 1` vertices. Otherwise the finitely many simplices of `K` of dimension less than `n` would
  cover a chart of the sphere; by Baire's theorem one of them would contain a nonempty open subset
  of `ℝ^n`, which invariance of domain rules out.
* `familyChromatic_minNonfaces_of_homeomorph_sphere`: Theorem 5.3. The lower bound is
  Corollary 4.7 for the cone, the upper bound the greedy coloring of Remark 4.10.
-/

@[expose] public section

noncomputable section

open Finset Topology Filter

namespace TopComb

variable {N : ℕ}

/-! ### Families under relabeling -/

theorem familyChromatic_image_map {α β : Type*} [DecidableEq α] (r : ℕ) (e : α ↪ β)
    (F : Set (Finset α)) :
    familyChromatic r ((fun σ => σ.map e) '' F) = familyChromatic r F := by
  unfold familyChromatic
  congr 1
  ext k
  exact ⟨FamilyColorable.comap e, FamilyColorable.map e⟩

/-! ### The cone over a complex -/

namespace Cx

/-- The vertices of `Δ_N` in a vertex set of `Δ_{N+1}`. -/
def baseSet (σ : Finset (Fin (N + 1 + 1))) : Finset (Fin (N + 1)) :=
  univ.filter fun v => v.castSucc ∈ σ

@[simp] theorem mem_baseSet {σ : Finset (Fin (N + 1 + 1))} {v : Fin (N + 1)} :
    v ∈ baseSet σ ↔ v.castSucc ∈ σ := by simp [baseSet]

theorem baseSet_mono {σ τ : Finset (Fin (N + 1 + 1))} (h : τ ⊆ σ) : baseSet τ ⊆ baseSet σ :=
  fun _ hv => mem_baseSet.mpr (h (mem_baseSet.mp hv))

@[simp] theorem baseSet_map (ρ : Finset (Fin (N + 1))) :
    baseSet (ρ.map Fin.castSuccEmb) = ρ := by
  ext
  simp

/-- The cone over `K`, with apex the last vertex of `Δ_{N+1}`. -/
def cone (K : Cx N) : Cx (N + 1) where
  faces := {σ | σ.Nonempty ∧ (baseSet σ = ∅ ∨ baseSet σ ∈ K.faces)}
  nonempty_of_mem _ h := h.1
  down_closed σ hσ τ hτσ hτ := by
    refine ⟨hτ, ?_⟩
    by_cases h : baseSet τ = ∅
    · exact Or.inl h
    · right
      rcases hσ.2 with h' | h'
      · exact absurd (Finset.subset_empty.mp (h' ▸ baseSet_mono hτσ)) h
      · exact K.down_closed _ h' _ (baseSet_mono hτσ) (Finset.nonempty_iff_ne_empty.mpr h)

theorem mem_cone {K : Cx N} {σ : Finset (Fin (N + 1 + 1))} :
    σ ∈ (cone K).faces ↔ σ.Nonempty ∧ (baseSet σ = ∅ ∨ baseSet σ ∈ K.faces) := Iff.rfl

theorem eq_map_baseSet {σ : Finset (Fin (N + 1 + 1))} (hσ : Fin.last (N + 1) ∉ σ) :
    σ = (baseSet σ).map Fin.castSuccEmb := by
  ext u
  induction u using Fin.lastCases with
  | last => simp [hσ]
  | cast v => simp

/-- The cone has the minimal nonfaces of `K`. -/
theorem minNonfaces_cone (K : Cx N) :
    (cone K).minNonfaces (full (N + 1)) =
      (fun σ => σ.map Fin.castSuccEmb) '' K.minNonfaces (full N) := by
  classical
  ext σ
  constructor
  · rintro ⟨hσne, hσK, hmin⟩
    have hnot : baseSet σ ≠ ∅ ∧ baseSet σ ∉ K.faces := by
      refine ⟨fun h => hσK ⟨hσne, Or.inl h⟩, fun h => hσK ⟨hσne, Or.inr h⟩⟩
    have hlast : Fin.last (N + 1) ∉ σ := by
      intro hl
      have hsub : σ.erase (Fin.last (N + 1)) ⊂ σ := Finset.erase_ssubset hl
      have hbase : baseSet (σ.erase (Fin.last (N + 1))) = baseSet σ := by
        ext v
        simp [Fin.castSucc_ne_last]
      obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hnot.1
      have hne : (σ.erase (Fin.last (N + 1))).Nonempty :=
        ⟨v.castSucc, Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last v, mem_baseSet.mp hv⟩⟩
      rcases (hmin _ hsub hne).2 with h | h
      · exact hnot.1 (hbase ▸ h)
      · exact hnot.2 (hbase ▸ h)
    refine ⟨baseSet σ, ⟨Finset.nonempty_iff_ne_empty.mpr hnot.1, hnot.2, fun τ hτ hτne => ?_⟩,
      (eq_map_baseSet hlast).symm⟩
    have hsub : τ.map Fin.castSuccEmb ⊂ σ := by
      rw [eq_map_baseSet hlast]
      exact Finset.map_ssubset_map.mpr hτ
    rcases (hmin _ hsub (hτne.map)).2 with h | h
    · rw [baseSet_map] at h
      exact absurd h hτne.ne_empty
    · rwa [baseSet_map] at h
  · rintro ⟨ρ, ⟨hρne, hρK, hmin⟩, rfl⟩
    refine ⟨hρne.map, fun h => ?_, fun τ hτ hτne => ⟨hτne, ?_⟩⟩
    · rcases h.2 with h | h
      · rw [baseSet_map] at h
        exact hρne.ne_empty h
      · rw [baseSet_map] at h
        exact hρK h
    · by_cases h0 : baseSet τ = ∅
      · exact Or.inl h0
      · right
        have hlast : Fin.last (N + 1) ∉ τ := fun hl => by
          have := hτ.subset hl
          simp [Fin.castSucc_ne_last] at this
        have hsub : baseSet τ ⊆ ρ := by
          simpa using baseSet_mono (σ := ρ.map Fin.castSuccEmb) hτ.subset
        have hne : baseSet τ ≠ ρ := by
          intro heq
          apply hτ.ne
          rw [eq_map_baseSet hlast, heq]
        exact hmin _ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
          (Finset.nonempty_iff_ne_empty.mpr h0)

/-- The Kneser hypergraphs of `K` and of its cone have the same chromatic number. -/
theorem familyChromatic_minNonfaces_cone (r : ℕ) (K : Cx N) :
    familyChromatic r ((cone K).minNonfaces (full (N + 1))) =
      familyChromatic r (K.minNonfaces (full N)) := by
  rw [minNonfaces_cone]
  exact familyChromatic_image_map r Fin.castSuccEmb _

/-- A coloring of the minimal nonfaces of `K` colors the minimal nonfaces of every complex `L ⊇ K`
on the same vertices: each of them is a nonface of `K` and so contains a minimal nonface of `K`
(Example 4.9 of arXiv:1607.01003). -/
theorem familyColorable_minNonfaces_of_subset {r k : ℕ} {K L : Cx N} (hKL : K.faces ⊆ L.faces)
    (h : FamilyColorable r k (K.minNonfaces (full N))) :
    FamilyColorable r k (L.minNonfaces (full N)) :=
  h.of_forall_exists_subset fun _ hσ =>
    exists_minNonfaces_subset (L := full N) hσ.1 fun h' => hσ.2.1 (hKL h')

/-- Enlarging a complex on the same vertices does not increase the chromatic number of the
Kneser hypergraph of its minimal nonfaces. -/
theorem familyChromatic_minNonfaces_anti {r : ℕ} (hr : 2 ≤ r) {K L : Cx N}
    (hKL : K.faces ⊆ L.faces) :
    familyChromatic r (L.minNonfaces (full N)) ≤ familyChromatic r (K.minNonfaces (full N)) :=
  le_familyChromatic hr (empty_not_mem_minNonfaces _ _) fun _ hk =>
    familyChromatic_le (familyColorable_minNonfaces_of_subset hKL hk)

end Cx

/-! ### The cone over a sphere embeds in `ℝ^d` -/

section ConeEmbedding

variable {d : ℕ}

/-- The coordinates of a point of `Δ_{N+1}` at the vertices of `Δ_N`. -/
def coneBase (x : Fin (N + 1 + 1) → ℝ) : Fin (N + 1) → ℝ := fun v => x v.castSucc

/-- The total weight of a point of `Δ_{N+1}` away from the apex. -/
def coneMass (x : Fin (N + 1 + 1) → ℝ) : ℝ := ∑ v : Fin (N + 1), x v.castSucc

theorem continuous_coneMass : Continuous (coneMass (N := N)) := by
  unfold coneMass
  fun_prop

theorem continuous_coneBase : Continuous (coneBase (N := N)) := by
  unfold coneBase
  fun_prop

theorem coneMass_nonneg {x : Fin (N + 1 + 1) → ℝ} (hx : x ∈ Simplex (N + 1)) :
    0 ≤ coneMass x :=
  Finset.sum_nonneg fun _ _ => hx.1 _

theorem coneMass_add_last {x : Fin (N + 1 + 1) → ℝ} (hx : x ∈ Simplex (N + 1)) :
    coneMass x + x (Fin.last (N + 1)) = 1 := by
  rw [← hx.2, Fin.sum_univ_castSucc]
  rfl

/-- The base of a point of the cone with positive mass, rescaled, lies in `|K|`. -/
theorem smul_coneBase_mem_space {K : Cx N} {x : Fin (N + 1 + 1) → ℝ}
    (hx : x ∈ (Cx.cone K).space) (hm : 0 < coneMass x) :
    (coneMass x)⁻¹ • coneBase x ∈ K.space := by
  have hinv : (coneMass x)⁻¹ ≠ 0 := inv_ne_zero hm.ne'
  have hsupp : supp ((coneMass x)⁻¹ • coneBase x) = Cx.baseSet (supp x) := by
    ext v
    simp [mem_supp, coneBase, hinv]
  refine ⟨fun v => mul_nonneg (inv_nonneg.mpr hm.le) (hx.1 _), ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hm.ne'
  · rw [hsupp]
    rcases hx.2.2.2 with h | h
    · exfalso
      obtain ⟨v, hv⟩ : ∃ v, x (Fin.castSucc v) ≠ 0 := by
        by_contra hall
        push Not at hall
        have : coneMass x = 0 := Finset.sum_eq_zero fun v _ => hall v
        linarith
      have : v ∈ Cx.baseSet (supp x) := Cx.mem_baseSet.mpr (mem_supp.mpr hv)
      rw [h] at this
      simp at this
    · exact h

variable (K : Cx N) (h : K.space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)

/-- `h`, extended by zero outside `|K|`. -/
def sphereExt (y : Fin (N + 1) → ℝ) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if hy : y ∈ K.space then (h ⟨y, hy⟩ : EuclideanSpace ℝ (Fin d)) else 0

theorem sphereExt_of_mem {y : Fin (N + 1) → ℝ} (hy : y ∈ K.space) :
    sphereExt K h y = h ⟨y, hy⟩ := by
  simp [sphereExt, hy]

theorem norm_sphereExt_of_mem {y : Fin (N + 1) → ℝ} (hy : y ∈ K.space) :
    ‖sphereExt K h y‖ = 1 := by
  rw [sphereExt_of_mem K h hy]
  exact norm_eq_of_mem_sphere _

theorem norm_sphereExt_le (y : Fin (N + 1) → ℝ) : ‖sphereExt K h y‖ ≤ 1 := by
  by_cases hy : y ∈ K.space
  · exact (norm_sphereExt_of_mem K h hy).le
  · simp [sphereExt, hy]

theorem continuousOn_sphereExt : ContinuousOn (sphereExt K h) K.space := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : K.space.domRestrict (sphereExt K h) = fun y => (h y : EuclideanSpace ℝ (Fin d)) := by
    funext y
    exact sphereExt_of_mem K h y.2
  rw [this]
  exact continuous_subtype_val.comp h.continuous

/-- The cone map `(1 - s) y + s · apex ↦ (1 - s) h(y)`. -/
def coneMap (x : Fin (N + 1 + 1) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  coneMass x • sphereExt K h ((coneMass x)⁻¹ • coneBase x)

theorem norm_coneMap {x : Fin (N + 1 + 1) → ℝ} (hx : x ∈ (Cx.cone K).space) :
    ‖coneMap K h x‖ = coneMass x := by
  have hm := coneMass_nonneg (x := x) ⟨hx.1, hx.2.1⟩
  rcases hm.lt_or_eq with hm | hm
  · rw [coneMap, norm_smul, norm_sphereExt_of_mem K h (smul_coneBase_mem_space hx hm),
      Real.norm_of_nonneg hm.le, mul_one]
  · rw [coneMap, ← hm, zero_smul, norm_zero]

theorem continuousOn_coneMap : ContinuousOn (coneMap K h) (Cx.cone K).space := by
  intro x hx
  have hm := coneMass_nonneg (x := x) ⟨hx.1, hx.2.1⟩
  rcases hm.lt_or_eq with hm | hm
  · -- away from the apex
    have hU : {y : Fin (N + 1 + 1) → ℝ | 0 < coneMass y} ∈ 𝓝 x :=
      (isOpen_lt continuous_const continuous_coneMass).mem_nhds hm
    rw [← continuousWithinAt_inter hU]
    have hmaps : Set.MapsTo (fun y => (coneMass y)⁻¹ • coneBase y)
        ((Cx.cone K).space ∩ {y | 0 < coneMass y}) K.space :=
      fun y hy => smul_coneBase_mem_space hy.1 hy.2
    have hc : ContinuousOn (fun y => (coneMass y)⁻¹ • coneBase y)
        ((Cx.cone K).space ∩ {y | 0 < coneMass y}) := by
      have h1 : ContinuousOn (fun y : Fin (N + 1 + 1) → ℝ => (coneMass y)⁻¹)
          ((Cx.cone K).space ∩ {y | 0 < coneMass y}) :=
        (continuous_coneMass (N := N)).continuousOn.inv₀ fun y hy => hy.2.ne'
      exact h1.smul (continuous_coneBase (N := N)).continuousOn
    exact ((continuous_coneMass (N := N)).continuousOn.smul
      ((continuousOn_sphereExt K h).comp hc hmaps)) x ⟨hx, hm⟩
  · -- at the apex the map tends to zero
    have h0 : coneMap K h x = 0 := by rw [coneMap, ← hm, zero_smul]
    rw [ContinuousWithinAt, h0]
    refine squeeze_zero_norm (a := fun y => |coneMass y|) (fun y => ?_) ?_
    · rw [coneMap, norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (norm_sphereExt_le K h _)
    · have : Tendsto (fun y => |coneMass y|) (𝓝 x) (𝓝 |coneMass x|) :=
        (continuous_abs.comp continuous_coneMass).tendsto x
      rw [← hm, abs_zero] at this
      exact this.mono_left nhdsWithin_le_nhds

theorem injOn_coneMap : Set.InjOn (coneMap K h) (Cx.cone K).space := by
  intro x hx x' hx' heq
  have hxS : x ∈ Simplex (N + 1) := ⟨hx.1, hx.2.1⟩
  have hxS' : x' ∈ Simplex (N + 1) := ⟨hx'.1, hx'.2.1⟩
  have hm : coneMass x = coneMass x' := by
    rw [← norm_coneMap K h hx, ← norm_coneMap K h hx', heq]
  have hlast : x (Fin.last (N + 1)) = x' (Fin.last (N + 1)) := by
    have := coneMass_add_last hxS
    have := coneMass_add_last hxS'
    linarith
  have hbase : coneBase x = coneBase x' := by
    rcases (coneMass_nonneg hxS).lt_or_eq with hpos | hzero
    · have h1 := smul_coneBase_mem_space hx hpos
      have h2 := smul_coneBase_mem_space hx' (hm ▸ hpos)
      have heq' : sphereExt K h ((coneMass x)⁻¹ • coneBase x) =
          sphereExt K h ((coneMass x')⁻¹ • coneBase x') := by
        unfold coneMap at heq
        rw [← hm] at heq ⊢
        exact smul_right_injective _ hpos.ne' heq
      rw [sphereExt_of_mem K h h1, sphereExt_of_mem K h h2] at heq'
      have := congrArg Subtype.val (h.injective (Subtype.ext heq'))
      simp only at this
      rw [← hm] at this
      exact smul_right_injective _ (inv_ne_zero hpos.ne') this
    · have hz : ∀ (y : Fin (N + 1 + 1) → ℝ), y ∈ Simplex (N + 1) → coneMass y = 0 →
          coneBase y = 0 := by
        intro y hy hy0
        funext v
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hy.1 _)).mp hy0 v (mem_univ v)
      rw [hz x hxS hzero.symm, hz x' hxS' (hm ▸ hzero.symm)]
  funext u
  induction u using Fin.lastCases with
  | last => exact hlast
  | cast v => exact congrFun hbase v

/-- **The cone over a sphere embeds.** If `|K| ≅ S^{d-1}`, the cone over `K` admits a continuous
injection into `ℝ^d`. -/
theorem exists_coneEmbedding (K : Cx N)
    (h : K.space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∃ f : (Fin (N + 1 + 1) → ℝ) → Fin d → ℝ,
      ContinuousOn f (Cx.cone K).space ∧ Set.InjOn f (Cx.cone K).space :=
  ⟨fun x => WithLp.ofLp (coneMap K h x),
    (PiLp.continuous_ofLp 2 _).comp_continuousOn (continuousOn_coneMap K h),
    fun _ hx _ hx' heq => injOn_coneMap K h hx hx' (WithLp.ofLp_injective 2 heq)⟩

end ConeEmbedding

/-- A map injective on `|K|` has no coincidences between pairwise disjoint faces. -/
theorem not_imagesMeet_of_injOn {K : Cx N} {d r : ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : Set.InjOn f K.space) (hr : 2 ≤ r) (σ : Fin r → Finset (Fin (N + 1)))
    (hσ : ∀ i, σ i ∈ K.faces) (hd : ∀ i j, i ≠ j → Disjoint (σ i) (σ j)) :
    ¬ ImagesMeet f σ := by
  rintro ⟨y, hy⟩
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, by omega⟩
  obtain ⟨x, hx, rfl⟩ := hy i
  obtain ⟨x', hx', hxx'⟩ := hy j
  have heq : x' = x := hf (K.face_subset_space (hσ j) hx') (K.face_subset_space (hσ i) hx) hxx'
  subst heq
  obtain ⟨v, hv⟩ := supp_nonempty_of_mem_Simplex hx.1
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  exact Finset.disjoint_left.mp (hd i j hij) (hx.2 hv) (hx'.2 hv)

/-! ### Large faces of spheres -/

/-- If `|K|` is homeomorphic to the sphere `S^n`, then `K` has a face with at least `n + 1`
vertices. -/
theorem exists_face_card_ge_of_homeomorph_sphere (K : Cx N) {n : ℕ}
    (h : K.space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ∃ σ ∈ K.faces, n + 1 ≤ σ.card := by
  classical
  by_contra hcon
  push Not at hcon
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  let φ := stereographic' n v₀
  have hφc : Continuous φ.symm := by
    rw [← continuousOn_univ, ← stereographic'_target (n := n) v₀]
    exact φ.continuousOn_symm
  let g : EuclideanSpace ℝ (Fin n) → Fin (N + 1) → ℝ := fun y => (h.symm (φ.symm y) : _)
  have hg : Continuous g := continuous_subtype_val.comp (h.symm.continuous.comp hφc)
  have hginj : Function.Injective g := by
    intro y y' hyy'
    have h1 : φ.symm y = φ.symm y' := h.symm.injective (Subtype.ext hyy')
    exact φ.symm.injOn (by simp [φ]) (by simp [φ]) h1
  have hgK : ∀ y, g y ∈ K.space := fun y => (h.symm (φ.symm y)).2
  -- the simplices of `K` cover the chart
  let A : Finset (Fin (N + 1)) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun σ => {y | σ ∈ K.faces ∧ g y ∈ face σ}
  have hA : ∀ σ, IsClosed (A σ) := by
    intro σ
    by_cases hσ : σ ∈ K.faces
    · have : A σ = g ⁻¹' face σ := by ext y; simp [A, hσ]
      rw [this]
      exact (isClosed_face σ).preimage hg
    · have : A σ = ∅ := by ext y; simp [A, hσ]
      rw [this]
      exact isClosed_empty
  have hcover : ⋃ σ, A σ = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    have := hgK y
    rw [K.space_eq_biUnion] at this
    simp only [Set.mem_iUnion] at this
    obtain ⟨σ, hσ, hy⟩ := this
    exact Set.mem_iUnion.mpr ⟨σ, hσ, hy⟩
  obtain ⟨σ, y₀, hy₀⟩ := nonempty_interior_of_iUnion_of_closed hA hcover
  have hσK : σ ∈ K.faces := (interior_subset hy₀).1
  have hcard : Fintype.card σ ≤ Fintype.card (Fin n) := by
    have := hcon σ hσK
    simp only [Fintype.card_coe, Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  -- coordinates of the points of the simplex `σ`
  let L : (Fin (N + 1) → ℝ) → Fin n → ℝ := fun x i => ∑ u : σ, if e u = i then x u else 0
  have hLc : Continuous L := by
    refine continuous_pi fun i => continuous_finsetSum _ fun u _ => ?_
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  have hLe : ∀ x u, L x (e u) = x u := by
    intro x u
    simp only [L, e.injective.eq_iff]
    rw [Finset.sum_ite_eq']
    simp
  have hLinj : Set.InjOn L (face σ) := by
    intro x hx x' hx' hxx'
    funext v
    by_cases hv : v ∈ σ
    · have := congrFun hxx' (e ⟨v, hv⟩)
      rwa [hLe, hLe] at this
    · have h1 : x v = 0 := notMem_supp.mp fun h => hv (hx.2 h)
      have h2 : x' v = 0 := notMem_supp.mp fun h => hv (hx'.2 h)
      rw [h1, h2]
  have hLsum : ∀ x ∈ face σ, ∑ i, L x i = 1 := by
    intro x hx
    simp only [L]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, mem_univ, ite_true]
    rw [Finset.sum_coe_sort σ (fun v => x v), ← hx.1.2]
    refine (Finset.sum_subset (subset_univ σ) fun v _ hv => ?_)
    exact notMem_supp.mp fun h => hv (hx.2 h)
  -- invariance of domain
  let U := interior (A σ)
  have hopen : IsOpen ((L ∘ g) '' U) := by
    refine isOpen_interior.image_of_continuousOn_of_injOn (E := EuclideanSpace ℝ (Fin n))
      (F := Fin n → ℝ) (hLc.comp hg).continuousOn ?_ ?_
    · intro y hy y' hy' hyy'
      exact hginj (hLinj (interior_subset hy).2 (interior_subset hy').2 hyy')
    · simp
  have hsum : ∀ z ∈ (L ∘ g) '' U, ∑ i, z i = 1 := by
    rintro _ ⟨y, hy, rfl⟩
    exact hLsum _ (interior_subset hy).2
  have hz₀ : (L ∘ g) y₀ ∈ (L ∘ g) '' U := ⟨y₀, hy₀, rfl⟩
  rcases n with _ | n
  · simpa using hsum _ hz₀
  · have hcont : Continuous fun t : ℝ => (L ∘ g) y₀ + t • Pi.single (0 : Fin (n + 1)) (1 : ℝ) := by
      fun_prop
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
        (L ∘ g) y₀ + t • Pi.single (0 : Fin (n + 1)) (1 : ℝ) ∈ (L ∘ g) '' U :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hopen.mem_nhds hz₀)
    obtain ⟨t, ht, htpos⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    have h1 := hsum _ ht
    have h2 := hsum _ hz₀
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, smul_eq_mul] at h1
    rw [h2] at h1
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ,
      ite_true] at h1
    have : (0 : ℝ) < t := htpos
    linarith

/-! ### Theorem 5.3 -/

/-- **Theorem 5.3 of arXiv:1607.01003.** If the realization of a complex `K` on the vertex set of
`Δ_N` is homeomorphic to the sphere `S^{d-1}`, the Kneser graph `KG²(K, Δ_N)` of its minimal
nonfaces has chromatic number `N + 1 - d`. -/
theorem familyChromatic_minNonfaces_of_homeomorph_sphere (K : Cx N) {d : ℕ}
    (h : K.space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    familyChromatic 2 (K.minNonfaces (Cx.full N)) = N + 1 - d := by
  classical
  apply le_antisymm
  · -- the greedy coloring from a large face
    apply familyChromatic_le
    rcases d with _ | n
    · apply familyColorable_of_meets_finset le_rfl univ (by simp)
      intro σ hσ
      obtain ⟨v, hv⟩ := Cx.nonempty_of_mem_minNonfaces hσ
      exact ⟨v, hv, mem_univ v⟩
    · obtain ⟨σ, hσ, hcard⟩ := exists_face_card_ge_of_homeomorph_sphere K h
      apply familyColorable_minNonfaces_of_face K le_rfl hσ
      have := card_le_univ σ
      simp only [Fintype.card_fin] at this
      omega
  · -- Corollary 4.7 for the cone
    by_cases hdN : d ≤ N
    · obtain ⟨f, hfc, hfi⟩ := exists_coneEmbedding K h
      have := le_familyChromatic_of_noCoincidence (r := 2) Nat.prime_two.isPrimePow
        (by omega : (2 - 1) * (d + 1) ≤ N + 1) (Cx.cone K) f hfc
        (fun σ hσ hd => not_imagesMeet_of_injOn hfi le_rfl σ hσ hd)
      rw [Cx.familyChromatic_minNonfaces_cone] at this
      simpa using this
    · omega

end TopComb
