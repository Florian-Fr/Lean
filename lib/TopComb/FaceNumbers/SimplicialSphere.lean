module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.DehnSommerville
public import TopComb.CohenMacaulay.Purity
public import TopComb.CohenMacaulay.Sphere
public import TopComb.FaceNumbers.EulerianSphere
public import TopComb.FaceRing.AcyclicLinks
public import TopComb.Leray.Basic
public import TopComb.Simplicial.SphereCyclesModTwo
public import TopComb.TransformationGroups.SecondClassificationTheoremContractible

/-!
# Triangulations of spheres are Cohen–Macaulay and Eulerian

Let `K` be a finite simplicial complex whose polyhedron is homeomorphic to the sphere `S^d`. The
triangulation need not be combinatorial, so the links of the faces need not be spheres.

* `TopComb.FaceNumbers.acyc_link_of_deletion`: the homology of the link of a face `σ` vanishes in a
  degree if the homology of the complex and the homology of the subcomplex of the faces that do not
  contain `σ` vanish in the corresponding degrees.
* `TopComb.FaceNumbers.contractibleSpace_faceDeletion`: in a triangulation of a sphere the faces that
  do not contain a given face `σ` form a contractible complex. It is a retract of the complement of
  the barycenter of `σ`.
* `TopComb.FaceNumbers.isCohenMacaulay_of_homeomorph_sphere`: **triangulations of spheres are
  Cohen–Macaulay over every commutative ring**.
* `TopComb.FaceNumbers.isEulerianSphere_of_homeomorph_sphere`: **triangulations of spheres are
  Eulerian spheres**, so they satisfy the Dehn–Sommerville equations.
* `TopComb.FaceNumbers.isEulerianSphere_of_isCombinatorialSphere`: the special case of combinatorial
  spheres.

The first of these statements is a special case of the theorem of J. Munkres, *Topological results in
combinatorics*, Michigan Math. J. 31 (1984), 113–128, that the Cohen–Macaulay property depends only
on the polyhedron. The equations for the f-vector were proved for triangulated manifolds by V. Klee,
*A combinatorial analogue of Poincaré's duality theorem*, Canad. J. Math. 16 (1964), 517–531.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.PreAbstractSimplicialComplex
  TopComb.SetChain TopComb.FaceRing Metric TopologicalSpace

namespace TopComb.FaceNumbers

/-! ### The homology of a link and of the complement of the open star -/

section Chains

variable {α : Type*} [LinearOrder α] (R : Type*) [CommRing R]

/-- If the homology of `S` relative to the faces that do not contain `σ` vanishes in a degree, the
reduced homology of the link of `σ` vanishes in the degree lowered by the number of vertices of
`σ`. -/
theorem acyc_link_of_relative {σ : Finset α} : ∀ {S : Set (Finset α)} {n : ℕ},
    (∀ c, supp R S (n + σ.card) c → (∀ s, σ ⊆ s → bd R c s = 0) →
      ∃ y, supp R S (n + σ.card + 1) y ∧ ∀ s, σ ⊆ s → bd R y s = c s) →
    Acyc R (Leray.link S σ) n := by
  classical
  induction σ using Finset.induction_on with
  | empty =>
    intro S n h z hz hbz
    rw [Leray.link_empty] at hz ⊢
    obtain ⟨y, hy, hyz⟩ := h z hz fun s _ => by rw [hbz, Finsupp.zero_apply]
    exact ⟨y, hy, Finsupp.ext fun s => hyz s (Finset.empty_subset s)⟩
  | insert v σ hv ih =>
    intro S n h
    rw [link_insert_eq_link_vertexLink S hv]
    rw [Finset.card_insert_of_notMem hv] at h
    refine ih fun c hc hbc => ?_
    have hca := Leray.avoids_of_supp_vertexLink R hc
    obtain ⟨y, hy, hyc⟩ := h (cone R v c) (Leray.supp_cone_of_vertexLink R hc) fun s hs => by
      obtain ⟨hvs, hσs⟩ := Finset.insert_subset_iff.mp hs
      have h1 : c s = 0 := by
        by_contra h1
        exact hca s h1 hvs
      have h2 : bd R c (s.erase v) = 0 := hbc _ (Finset.subset_erase.mpr ⟨hσs, hv⟩)
      have h3 := cone_apply_insert R (Finset.notMem_erase v s) (bd R c)
      rw [Finset.insert_erase hvs, h2, mul_zero] at h3
      rw [bd_cone_eq, Finsupp.sub_apply, h1, h3, sub_zero]
    obtain ⟨y₀, y₁, rfl, h₀, h₁⟩ := Leray.exists_add_cone_of_supp R hy v
    have ha₁ := Leray.avoids_of_supp_vertexLink R h₁
    refine ⟨-y₁, Leray.supp_neg R h₁, fun t ht => ?_⟩
    rw [map_neg]
    by_cases hvt : v ∈ t
    · have h1 : c t = 0 := by
        by_contra h1
        exact hca t h1 hvt
      have h2 : (-bd R y₁) t = 0 := by
        by_contra h2
        exact Leray.Avoids.neg R (avoids_bd R ha₁) t h2 hvt
      rw [h1, h2]
    · have h1 := hyc (insert v t) (Finset.insert_subset_insert v ht)
      have h2 : (bd R y₀ + y₁) (insert v t) = 0 := by
        by_contra h2
        exact Leray.Avoids.add R (avoids_bd R (Leray.avoids_of_supp_vertexDeletion R h₀)) ha₁ _ h2
          (Finset.mem_insert_self v t)
      rw [Leray.bd_add_cone, Finsupp.add_apply, h2, zero_add, cone_apply_insert R hvt,
        cone_apply_insert R hvt] at h1
      have h3 := congrArg (sgn R (insert v t) v * ·) h1
      simpa only [← mul_assoc, sgn_sq, one_mul] using h3

/-- **The link of a face.** If the reduced homology of `S` vanishes on the chains with `n + |σ|`
vertices, and the reduced homology of the faces that do not contain `σ` vanishes on the chains with
`n + |σ| - 1` vertices, the reduced homology of the link of `σ` vanishes on the chains with `n`
vertices. -/
theorem acyc_link_of_deletion {S : Set (Finset α)} (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) {σ : Finset α}
    {n m : ℕ} (hm : n + σ.card = m + 1) (h : Acyc R S (m + 1))
    (hdel : Acyc R {s | s ∈ S ∧ ¬ σ ⊆ s} m) : Acyc R (Leray.link S σ) n := by
  refine acyc_link_of_relative R fun c hc hbc => ?_
  rw [hm] at hc ⊢
  have hbS := (supp_iff R).mp (supp_bd R hS hc)
  obtain ⟨w, hw, hwc⟩ := hdel (bd R c) ((supp_iff R).mpr fun s hs =>
    ⟨⟨(hbS s hs).1, fun h' => hs (hbc s h')⟩, (hbS s hs).2⟩) (bd_bd R c)
  obtain ⟨y, hy, hyc⟩ := h (c - w) (supp_sub R hc (supp_mono R (Set.sep_subset S fun s => ¬ σ ⊆ s) hw))
    (by rw [map_sub, hwc, sub_self])
  refine ⟨y, hy, fun s hs => ?_⟩
  have h1 : w s = 0 := by
    by_contra h1
    exact ((supp_iff R).mp hw s h1).1.2 hs
  rw [hyc, Finsupp.sub_apply, h1, sub_zero]

end Chains

/-! ### The faces that do not contain a given face -/

variable {ι : Type*}

/-- The subcomplex of the faces of `K` that do not contain `σ`. -/
def faceDeletion (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) :
    PreAbstractSimplicialComplex ι where
  faces := {τ | τ ∈ K ∧ ¬ σ ⊆ τ}
  isRelLowerSet_faces := fun _ hτ => ⟨(K.isRelLowerSet_faces hτ.1).1, fun _ hs hne =>
    ⟨(K.isRelLowerSet_faces hτ.1).2 hs hne, fun h => hτ.2 (h.trans hs)⟩⟩

variable {K : PreAbstractSimplicialComplex ι} {σ τ : Finset ι}

theorem mem_faceDeletion : τ ∈ faceDeletion K σ ↔ τ ∈ K ∧ ¬ σ ⊆ τ := Iff.rfl

theorem finite_faceDeletion (hK : K.faces.Finite) (σ : Finset ι) :
    (faceDeletion K σ).faces.Finite :=
  hK.subset (Set.sep_subset K.faces fun τ => ¬ σ ⊆ τ)

theorem augFaces_faceDeletion (hσ : σ.Nonempty) :
    augFaces (faceDeletion K σ) = {τ | τ ∈ augFaces K ∧ ¬ σ ⊆ τ} := by
  ext τ
  change τ ∈ augFaces (faceDeletion K σ) ↔ τ ∈ augFaces K ∧ ¬ σ ⊆ τ
  rw [mem_augFaces, mem_augFaces, mem_faceDeletion]
  constructor
  · rintro (rfl | h)
    · exact ⟨.inl rfl, fun h => hσ.ne_empty (Finset.subset_empty.mp h)⟩
    · exact ⟨.inr h.1, h.2⟩
  · rintro ⟨rfl | h, h'⟩
    · exact .inl rfl
    · exact .inr ⟨h, h'⟩

theorem faceDeletion_map [DecidableEq ι] {κ : Type*} (L : PreAbstractSimplicialComplex κ)
    (f : κ ↪ ι) (ρ : Finset κ) : faceDeletion (L.map f) (ρ.image f) = (faceDeletion L ρ).map f := by
  refine SetLike.ext fun τ => ?_
  rw [mem_faceDeletion, mem_map_iff, mem_map_iff]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, h⟩
    exact ⟨s, ⟨hs, fun h' => h (Finset.image_subset_image h')⟩, rfl⟩
  · rintro ⟨s, ⟨hs, h⟩, rfl⟩
    exact ⟨⟨s, hs, rfl⟩, fun h' => h ((Finset.image_subset_image_iff f.injective).mp h')⟩

/-- **The complement of the open star of a face of a triangulated sphere is contractible.** -/
theorem contractibleSpace_faceDeletion [Fintype ι] {d : ℕ}
    (e : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (hσ : σ ∈ K) :
    ContractibleSpace (Nerve.Poly (faceDeletion K σ)) := by
  classical
  have hne : σ.Nonempty := (K.isRelLowerSet_faces hσ).1
  have hbs : (SphereCycles.bary σ).support = σ := by
    ext v
    have : (σ.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
    by_cases hv : v ∈ σ <;> simp [SphereCycles.bary, hv, this]
  -- The barycenter of `σ`, and the complement of this point.
  let b : Nerve.Poly K := ⟨⟨SphereCycles.bary σ, SphereCycles.bary_mem ⊤
    (AbstractSimplicialComplex.mem_top_iff.mpr hne) hne⟩, by
      change (SphereCycles.bary σ).support ∈ K
      rwa [hbs]⟩
  let X := {x : Nerve.Poly K // x ≠ b}
  have hX : ContractibleSpace X := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    have : ContractibleSpace {y // y ≠ e b} := contractibleSpace_sphere_compl_singleton (e b)
    exact (e.subtype (q := fun y => y ≠ e b) fun x => by
      rw [ne_eq, ne_eq, e.injective.eq_iff]).contractibleSpace
  let μ : X → ℝ := fun x => SphereCycles.minOn hne (x.1.1.1 : ι → ℝ)
  have hd : ∀ x : X, 0 < 1 - σ.card * μ x := fun x =>
    SphereCycles.denom_pos (K := ⊤) hne ⟨x.1.1, fun h => x.2 (Subtype.ext (Subtype.ext h))⟩
  let y : X → ι →₀ ℝ := fun x =>
    Finsupp.equivFunOnFinite.symm (SphereCycles.projCoord hne (x.1.1.1 : ι → ℝ))
  have hyv : ∀ x v, y x v = (x.1.1.1 v - μ x * (if v ∈ σ then 1 else 0)) / (1 - σ.card * μ x) :=
    fun x v => rfl
  have hμ0 : ∀ x, 0 ≤ μ x := fun x => SphereCycles.minOn_nonneg hne x.1.1
  have hμle : ∀ x, ∀ v ∈ σ, μ x ≤ x.1.1.1 v := fun x v hv => Finset.inf'_le _ hv
  have hnum : ∀ x v, 0 ≤ x.1.1.1 v - μ x * (if v ∈ σ then 1 else 0) := fun x v => by
    split_ifs with hv
    · rw [mul_one, sub_nonneg]
      exact hμle x v hv
    · rw [mul_zero, sub_zero]
      exact AbstractSimplicialComplex.Realization.nonneg ⊤ x.1.1 v
  have hsum : ∀ x, ∑ v, y x v = 1 := fun x => by
    simp only [hyv, ← Finset.sum_div]
    have hc : ∑ v, μ x * (if v ∈ σ then (1 : ℝ) else 0) = σ.card * μ x := by
      rw [← Finset.mul_sum, Finset.sum_boole, mul_comm]
      simp
    rw [div_eq_one_iff_eq (hd x).ne', Finset.sum_sub_distrib, SphereCycles.sum_coord ⊤ x.1.1, hc]
  have hsupp : ∀ x, (y x).support ⊆ x.1.1.1.support := fun x v hv => by
    rw [Finsupp.mem_support_iff] at hv ⊢
    intro h0
    refine hv ?_
    rw [hyv, h0]
    split_ifs with hvσ
    · rw [le_antisymm (h0 ▸ hμle x v hvσ) (hμ0 x)]
      simp
    · simp
  have hyne : ∀ x, (y x).support.Nonempty := fun x => by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
    have := hsum x
    simp [h] at this
  have hnot : ∀ x, ¬ σ ⊆ (y x).support := fun x h => by
    obtain ⟨v, hv, hvμ⟩ := Finset.exists_mem_eq_inf' hne (fun w => x.1.1.1 w)
    refine Finsupp.mem_support_iff.mp (h hv) ?_
    have : μ x = x.1.1.1 v := hvμ
    rw [hyv, this, ite_eq_left hv, mul_one, sub_self, zero_div]
  -- The radial projection from the barycenter.
  let r : X → Nerve.Poly (faceDeletion K σ) := fun x =>
    ⟨⟨y x, SphereCycles.mem_space ⊤ (fun v => div_nonneg (hnum x v) (hd x).le) (hsum x)
      (AbstractSimplicialComplex.mem_top_iff.mpr (hyne x)) subset_rfl⟩,
      (K.isRelLowerSet_faces x.1.2).2 (hsupp x) (hyne x), hnot x⟩
  have hr : Continuous r := by
    refine Continuous.subtype_mk ?_ _
    rw [((⊤ : AbstractSimplicialComplex ι).isClosedEmbedding_realization_coe
      (Set.toFinite _)).continuous_iff]
    have hc : Continuous fun x : X => (x.1.1.1 : ι → ℝ) :=
      (AbstractSimplicialComplex.continuous_realization_coe ⊤).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    have hμ : Continuous μ :=
      Continuous.finset_inf'_apply hne fun w _ => (continuous_apply w).comp hc
    refine continuous_pi fun v => ?_
    change Continuous fun x : X => y x v
    simp only [hyv]
    exact (((continuous_apply v).comp hc).sub (hμ.mul continuous_const)).div
      (continuous_const.sub (continuous_const.mul hμ)) fun x => (hd x).ne'
  let i : Nerve.Poly (faceDeletion K σ) → X := fun x => ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (by
    have h1 : x.1.1 = SphereCycles.bary σ := congrArg (fun z : Nerve.Poly K => z.1.1) h
    rw [h1, hbs])⟩
  have hi : Continuous i := (continuous_subtype_val.subtype_mk _).subtype_mk _
  refine contractibleSpace_of_retract ⟨i, hi⟩ ⟨r, hr⟩ fun x => ?_
  have hμx : μ (i x) = 0 := by
    refine le_antisymm ?_ (hμ0 _)
    obtain ⟨v, hv, hvx⟩ := Finset.not_subset.mp x.2.2
    have : x.1.1 v = 0 := Finsupp.notMem_support_iff.mp hvx
    exact this ▸ hμle (i x) v hv
  refine Subtype.ext (Subtype.ext (Finsupp.ext fun v => ?_))
  change y (i x) v = x.1.1 v
  rw [hyv, hμx]
  simp [i]

/-! ### Triangulations of spheres -/

variable {R : Type*} [CommRing R] {d : ℕ}

/-- The homology of a triangulated sphere of dimension `d` vanishes below the degree `d`. -/
theorem isAcyclicBelow_of_homeomorph_sphere (hK : K.faces.Finite)
    (e : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    IsAcyclicBelow R K (d + 1) := by
  classical
  have : Finite {a : ι // ({a} : Finset ι) ∈ K} :=
    (hK.preimage Finset.singleton_injective.injOn).to_subtype
  rw [← PreCx.toCx_map K, isAcyclicBelow_map_iff (Function.Embedding.subtype _).injective]
  refine isAcyclicBelow_of_isConnBelow ((IsConnBelow.homeomorph_iff
    (((Nerve.relabelHomeomorph _ _).trans (Nerve.congrHomeomorph (PreCx.toCx_map K))).trans e) d).2
      (isConnBelow_sphere_of_finrank (by simp)))

theorem isAcyclicBelow_faceDeletion (hK : K.faces.Finite)
    (e : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (hσ : σ ∈ K) (m : ℕ) :
    IsAcyclicBelow R (faceDeletion K σ) m := by
  classical
  have : Finite {a : ι // ({a} : Finset ι) ∈ K} :=
    (hK.preimage Finset.singleton_injective.injOn).to_subtype
  have := Fintype.ofFinite {a : ι // ({a} : Finset ι) ∈ K}
  rw [← PreCx.toCx_map K] at hσ
  obtain ⟨ρ, hρ, rfl⟩ := mem_map_iff.mp hσ
  have h := contractibleSpace_faceDeletion ((Nerve.relabelHomeomorph _ _).trans
    ((Nerve.congrHomeomorph (PreCx.toCx_map K)).trans e)) hρ
  have h1 : IsAcyclicBelow R (faceDeletion (PreCx.toCx K).toPreAbstractSimplicialComplex ρ) m :=
    (isAcyclicBelow_of_isConnBelow (IsConnBelow.of_contractibleSpace m)).mono (Nat.le_succ m)
  rw [← isAcyclicBelow_map_iff (Function.Embedding.subtype _).injective, ← faceDeletion_map,
    PreCx.toCx_map K] at h1
  exact h1

/-- The faces of a triangulated sphere of dimension `d` have at most `d + 1` vertices. -/
theorem card_le_of_homeomorph_sphere
    (e : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (hσ : σ ∈ K) :
    σ.card ≤ d + 1 := by
  classical
  rw [← PreCx.toCx_map K] at hσ
  obtain ⟨ρ, hρ, rfl⟩ := mem_map_iff.mp hσ
  rw [Finset.card_image_of_injective _ (Function.Embedding.subtype _).injective]
  let h := (Nerve.realizationHomeomorph (PreCx.toCx K)).trans ((Nerve.relabelHomeomorph _ _).trans
    ((Nerve.congrHomeomorph (PreCx.toCx_map K)).trans e))
  exact AbstractSimplicialComplex.card_le_of_injective_sphere h.continuous h.injective hρ

/-- The links of the faces of a triangulated sphere have the homology of spheres in the degrees below
the top degree. -/
theorem isAcyclicBelow_link_of_homeomorph_sphere [DecidableEq ι] (hK : K.faces.Finite)
    (e : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (hσ : σ ∈ augFaces K) :
    IsAcyclicBelow R (link K σ) (d + 1 - σ.card) := by
  rcases σ.eq_empty_or_nonempty with rfl | hne
  · rw [link_empty]
    exact isAcyclicBelow_of_homeomorph_sphere hK e
  obtain ⟨o⟩ := exists_linearOrder ι
  have hdec : ‹DecidableEq ι› = o.toDecidableEq := Subsingleton.elim _ _
  subst hdec
  refine isAcyclicBelow_iff.mpr fun j hj => ?_
  have hlink : augFaces (link K σ) = Leray.link (augFaces K) σ :=
    Set.ext fun τ => (mem_augFaces_link hσ).trans Leray.mem_link.symm
  have hpos := hne.card_pos
  have h1 := isAcyclicBelow_iff.mp (isAcyclicBelow_of_homeomorph_sphere (R := R) hK e)
    (j + σ.card - 1 + 1) (by omega)
  have h2 := isAcyclicBelow_iff.mp (isAcyclicBelow_faceDeletion (R := R) hK e
    ((mem_augFaces_of_nonempty hne).mp hσ) (j + σ.card)) (j + σ.card - 1) (by omega)
  rw [augFaces_faceDeletion hne] at h2
  rw [hlink]
  exact acyc_link_of_deletion R augFaces_down (by omega) h1 h2

/-- A triangulation of the sphere `S^d` is pure of dimension `d`. -/
theorem isPure_of_homeomorph_sphere (hK : K.faces.Finite)
    (e : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) : K.IsPure d := by
  classical
  exact isPure_of_isAcyclicBelow_link (R := ℤ) hK (fun σ hσ => card_le_of_homeomorph_sphere e hσ)
    fun σ hσ => isAcyclicBelow_link_of_homeomorph_sphere hK e hσ

theorem ne_bot_of_homeomorph_sphere
    (e : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) : K ≠ ⊥ := by
  rintro rfl
  obtain ⟨x⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin (d + 1))))
    (r := 1)).mpr zero_le_one |>.coe_sort
  exact notMem_bot (τ := (e.symm x).1.1.support) (e.symm x).2

/-- **Triangulations of spheres are Cohen–Macaulay** over every commutative ring. -/
theorem isCohenMacaulay_of_homeomorph_sphere [DecidableEq ι] (hK : K.faces.Finite)
    (e : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) : IsCohenMacaulay R K :=
  isCohenMacaulay_of_isAcyclicBelow_link (fun _ hσ => card_le_of_homeomorph_sphere e hσ)
    fun _ hσ => isAcyclicBelow_link_of_homeomorph_sphere hK e hσ

/-- The Euler characteristic of a finite complex without reduced homology. -/
theorem one_sub_eulerChar_eq_zero (hK : K.faces.Finite) (h : ∀ m, IsAcyclicBelow ℚ K m) :
    1 - K.eulerChar = 0 := by
  obtain ⟨o⟩ := exists_linearOrder ι
  obtain ⟨n, hn⟩ := (hK.image Finset.card).bddAbove
  have hn' : ∀ σ ∈ K, σ.card ≤ n := fun σ hσ => hn ⟨σ, hσ, rfl⟩
  have hfin : (augFaces K).Finite := (hK.insert ∅).subset fun σ hσ => hσ
  have h1 := finrank_cyclesOfCard (k := ℚ) augFaces_down hfin (n := n + 1)
    (isAcyclicBelow_iff.mp (h (n + 1)))
  have h2 : faces (augFaces K) (n + 1) = ∅ := Set.eq_empty_of_forall_notMem fun s hs => by
    rcases hs.1 with rfl | h'
    · exact absurd hs.2 (by simp)
    · have := hn' s h'
      have := hs.2
      omega
  have h3 : cyclesOfCard ℚ (augFaces K) (n + 1) = ⊥ := by
    rw [cyclesOfCard, h2, Finsupp.supported_empty, bot_inf_eq]
  rw [h3, finrank_bot, Nat.cast_zero, mul_zero] at h1
  rw [one_sub_eulerChar_eq_sum hK fun σ hσ => (hn' σ hσ).trans (Nat.le_succ n), ← h1]

/-- The Euler characteristics of a complex, of the link of a face and of the subcomplex of the faces
that do not contain it. -/
theorem one_sub_eulerChar_eq_add [DecidableEq ι] (hK : K.faces.Finite) (hσ : σ ∈ K) :
    1 - K.eulerChar =
      (1 - (faceDeletion K σ).eulerChar) + (-1) ^ σ.card * (1 - (link K σ).eulerChar) := by
  have hdel := finite_faceDeletion hK σ
  have hne : σ.Nonempty := (K.isRelLowerSet_faces hσ).1
  have key : ∀ {L : PreAbstractSimplicialComplex ι} (hL : L.faces.Finite),
      1 - L.eulerChar = ∑ τ ∈ insert ∅ hL.toFinset, (-1 : ℤ) ^ τ.card := fun {L} hL => by
    have := sum_cofaces_neg_one_pow_eq_one_sub_eulerChar_link hL (σ := ∅) (.inl rfl)
    rw [link_empty] at this
    rw [← this]
    simp
  rw [key hK, key hdel, ← sum_cofaces_neg_one_pow_eq_one_sub_eulerChar_link hK (.inr hσ),
    ← Finset.sum_filter_add_sum_filter_not (insert ∅ hK.toFinset) (¬ σ ⊆ ·)]
  simp only [not_not]
  congr 1
  · refine Finset.sum_congr (Finset.ext fun τ => ?_) fun _ _ => rfl
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_insert, Set.Finite.mem_toFinset,
      Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨rfl | h, h'⟩
      · exact .inl rfl
      · exact .inr ⟨h, h'⟩
    · rintro (rfl | h)
      · exact ⟨.inl rfl, fun h => hne.ne_empty (Finset.subset_empty.mp h)⟩
      · exact ⟨.inr h.1, h.2⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [← pow_add, Nat.add_sub_cancel' (Finset.card_le_card (Finset.mem_filter.mp hτ).2)]

/-- **Triangulations of spheres are Eulerian spheres**: the complex and the links of all faces have
the Euler characteristics of spheres. -/
theorem isEulerianSphere_of_homeomorph_sphere [DecidableEq ι] (hK : K.faces.Finite)
    (e : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    K.IsEulerianSphere (d + 1) := by
  have key : ∀ σ ∈ K, 1 - K.eulerChar = (-1) ^ σ.card * (1 - (link K σ).eulerChar) :=
    fun σ hσ => by
      rw [one_sub_eulerChar_eq_add hK hσ, one_sub_eulerChar_eq_zero (finite_faceDeletion hK σ)
        fun m => isAcyclicBelow_faceDeletion hK e hσ m, zero_add]
  have hpure := isPure_of_homeomorph_sphere hK e
  -- The link of a facet is empty.
  obtain ⟨τ, hτ⟩ := exists_mem_of_ne_bot (ne_bot_of_homeomorph_sphere e)
  obtain ⟨F, hF, hFτ⟩ := hK.exists_le_maximal hτ
  have hcard : F.card = d + 1 := hpure.card_eq_of_maximal hFτ
  have hbot : link K F = ⊥ := by
    refine eq_bot_iff.mpr fun ρ hρ => ?_
    have hρne := ((link K F).isRelLowerSet_faces hρ).1
    obtain ⟨hdis, hρF⟩ := (mem_link_iff_of_nonempty hρne).mp hρ
    obtain ⟨x, hx⟩ := hρne
    exact absurd (hFτ.2 hρF Finset.subset_union_right (Finset.mem_union_left _ hx))
      (Finset.disjoint_left.mp hdis hx)
  have h0 : (⊥ : PreAbstractSimplicialComplex ι).eulerChar = 0 := by
    have hb : (⊥ : PreAbstractSimplicialComplex ι).faces.Finite := Set.finite_empty
    rw [eulerChar_eq_sum_toFinset hb]
    refine Finset.sum_eq_zero fun s hs => absurd (hb.mem_toFinset.mp hs) notMem_bot
  have hK1 : 1 - K.eulerChar = (-1) ^ (d + 1) := by
    rw [key F hFτ.1, hbot, h0, hcard, sub_zero, mul_one]
  refine (isEulerianSphere_def K _).mpr ⟨hK, fun σ hσ => card_le_of_homeomorph_sphere e hσ, hK1,
    fun σ hσ => ?_⟩
  have hle := card_le_of_homeomorph_sphere e hσ
  have h1 := key σ hσ
  rw [hK1] at h1
  have h2 : ((-1 : ℤ) ^ σ.card) * (-1) ^ σ.card = 1 := by
    rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
  calc 1 - (link K σ).eulerChar = (-1) ^ σ.card * ((-1) ^ σ.card * (1 - (link K σ).eulerChar)) := by
        rw [← mul_assoc, h2, one_mul]
    _ = (-1) ^ σ.card * (-1) ^ (σ.card + (d + 1 - σ.card)) := by
        rw [← h1, Nat.add_sub_cancel' hle]
    _ = (-1) ^ (d + 1 - σ.card) := by rw [pow_add, ← mul_assoc, h2, one_mul]

/-- The polyhedron of a combinatorial sphere is a sphere. -/
theorem nonempty_homeomorph_sphere_of_isCombinatorialSphere [DecidableEq ι]
    (h : IsCombinatorialSphere K d) :
    Nonempty (Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  h.nonempty_homeomorph_sphere (A := (⊤ : AbstractSimplicialComplex ι))
    (PreAbstractSimplicialComplex.le_top K)

/-- **Combinatorial spheres are Eulerian spheres.** -/
theorem isEulerianSphere_of_isCombinatorialSphere [DecidableEq ι] (h : IsCombinatorialSphere K d) :
    K.IsEulerianSphere (d + 1) :=
  (nonempty_homeomorph_sphere_of_isCombinatorialSphere h).elim
    (isEulerianSphere_of_homeomorph_sphere h.finite_faces)

end TopComb.FaceNumbers
