module

public import TopComb.TriangulatedSurfaces.Numbers
public import TopComb.TriangulatedSurfaces.Orientation
public import TopComb.CohenMacaulay.TopHomology
public import TopComb.AlgebraicShifting.BjornerKalai

/-!
# Graphs in the 1-skeleton of a triangulated surface

Let `K` be a connected triangulated closed surface and let `E` be a set of edges of `K` with end
points in a set `W` of `n ≥ 1` vertices. Two triangles belong to the same region of `E` if they are
joined by a sequence of triangles in which consecutive triangles have a common edge that is not in
`E`.

* `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.ncard_add_eulerChar_le`: **Euler's
  inequality** `|E| + χ(K) ≤ n + f`, where `f` is the number of regions.
* `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.three_mul_card_region_le`: `3 f ≤ 2 |E|` if
  `|E| ≥ 2`.
* `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.ncard_le`: `|E| ≤ 3 n - 3 χ(K)`.

The first inequality is a calculation with ranks of the boundary maps modulo two.

## References

* B. Mohar, C. Thomassen, *Graphs on Surfaces*, Johns Hopkins University Press, 2001.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb.Pseudomanifold TopComb.SetChain Finset Module

namespace TopComb.TriangulatedSurfaces

/-! ### Boundaries modulo two -/

section ModTwo

variable {ι : Type*} [LinearOrder ι]

theorem bd_two_single {σ ρ : Finset ι} (h : σ.card = ρ.card + 1) :
    bd (ZMod 2) (Finsupp.single σ 1) ρ = if ρ ⊆ σ then 1 else 0 := by
  have h1 : ∀ v, sgn (ZMod 2) σ v = 1 := fun v => by
    rw [sgn, show (-1 : ZMod 2) = 1 from rfl, one_pow]
  rw [bd_single, one_smul, bdFace, Finsupp.finsetSum_apply]
  simp only [h1, one_smul]
  split_ifs with h2
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.1
      (show (σ \ ρ).card = 1 by rw [Finset.card_sdiff_of_subset h2, h]; omega)
    have hv' : v ∈ σ \ ρ := hv ▸ Finset.mem_singleton_self v
    rw [Finset.mem_sdiff] at hv'
    have h3 : σ.erase v = ρ := by
      rw [Finset.erase_eq, ← hv, Finset.sdiff_sdiff_eq_self h2]
    rw [Finset.sum_eq_single_of_mem v hv'.1, h3, Finsupp.single_eq_same]
    intro w hw hwv
    refine Finsupp.single_eq_of_ne fun h4 => hwv ?_
    by_contra h5
    have h6 : v ∈ σ.erase w := Finset.mem_erase.2 ⟨fun h => h5 h.symm, hv'.1⟩
    exact hv'.2 (h4 ▸ h6)
  · refine Finset.sum_eq_zero fun v _ => Finsupp.single_eq_of_ne ?_
    rintro rfl
    exact h2 (Finset.erase_subset _ _)

/-- A coefficient of the boundary modulo two is the sum of the coefficients of the cofaces. -/
theorem bd_two_apply {z : Finset ι →₀ ZMod 2} {ρ : Finset ι}
    (hz : ∀ σ, z σ ≠ 0 → σ.card = ρ.card + 1) {s : Finset (Finset ι)}
    (hs : ∀ σ ∈ s, ρ ⊆ σ ∧ σ.card = ρ.card + 1) (hs' : ∀ σ, z σ ≠ 0 → ρ ⊆ σ → σ ∈ s) :
    bd (ZMod 2) z ρ = ∑ σ ∈ s, z σ := by
  have h1 : bd (ZMod 2) z = ∑ σ ∈ z.support ∪ s, z σ • bd (ZMod 2) (Finsupp.single σ 1) := by
    conv_lhs => rw [← Finsupp.sum_single z]
    rw [Finsupp.sum_of_support_subset z Finset.subset_union_left _ (by simp), map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h1, Finsupp.finsetSum_apply, ← Finset.sum_subset
    (Finset.subset_union_right (s₁ := z.support))]
  · refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [Finsupp.smul_apply, bd_two_single (hs σ hσ).2, ite_eq_left (hs σ hσ).1, smul_eq_mul,
      mul_one]
  · intro σ _ hσ
    rw [Finsupp.smul_apply, smul_eq_mul]
    by_cases h2 : z σ = 0
    · rw [h2, zero_mul]
    · rw [bd_two_single (hz σ h2), ite_eq_right fun h3 => hσ (hs' σ h2 h3), mul_zero]

end ModTwo

/-! ### Regions -/

section Regions

variable {ι : Type*} (K : PreAbstractSimplicialComplex ι) (E : Set (Finset ι))

/-- The triangles of `K`. -/
abbrev Triangle : Type _ := {σ : Finset ι // σ ∈ K ∧ σ.card = 3}

/-- Two triangles have a common edge that does not belong to `E`. -/
def AcrossEdge (σ τ : Triangle K) : Prop :=
  ∃ ρ ∈ K, ρ.card = 2 ∧ ρ ∉ E ∧ ρ ⊆ σ.1 ∧ ρ ⊆ τ.1

/-- The regions of a set `E` of edges: classes of triangles that are joined by a sequence of
triangles in which consecutive triangles have a common edge that is not in `E`. -/
def Region : Type _ := Quot (AcrossEdge K E)

end Regions

namespace IsTriangulatedSurface

variable {ι : Type*} [LinearOrder ι] {K : PreAbstractSimplicialComplex ι}
  (h : IsTriangulatedSurface K) {E : Set (Finset ι)}

include h

theorem finite_triangle : Finite (Triangle K) := by
  have : Finite {σ : Finset ι // σ ∈ K} := h.finite
  exact Finite.of_injective (fun σ : Triangle K => (⟨σ.1, σ.2.1⟩ : {σ : Finset ι // σ ∈ K}))
    fun σ τ hστ => Subtype.ext (Subtype.mk.inj hστ)

omit h [LinearOrder ι] in
/-- The chains of triangles that are constant on the regions. -/
noncomputable def regionChain (K : PreAbstractSimplicialComplex ι) (E : Set (Finset ι))
    [Finite (Triangle K)] : (Region K E → ZMod 2) →ₗ[ZMod 2] (Finset ι →₀ ZMod 2) :=
  (Finsupp.lmapDomain (ZMod 2) (ZMod 2) Subtype.val).comp
    ((Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (Triangle K)).symm.toLinearMap.comp
      (LinearMap.funLeft (ZMod 2) (ZMod 2) (Quot.mk (AcrossEdge K E))))

omit h [LinearOrder ι] in
theorem regionChain_apply [Finite (Triangle K)] (g : Region K E → ZMod 2) (σ : Triangle K) :
    regionChain K E g σ.1 = g (Quot.mk _ σ) :=
  Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ σ

omit h [LinearOrder ι] in
theorem regionChain_of_notMem [Finite (Triangle K)] (g : Region K E → ZMod 2) {σ : Finset ι}
    (hσ : ¬ (σ ∈ K ∧ σ.card = 3)) : regionChain K E g σ = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨τ, rfl⟩; exact hσ τ.2)

omit h in
/-- The coefficient of an edge in the boundary of a chain of triangles modulo two. -/
theorem bd_two_eq_add {z : Finset ι →₀ ZMod 2} (hz : supp (ZMod 2) (augFaces K) 3 z)
    {ρ σ τ : Finset ι} (hρ : ρ.card = 2) (hne : σ ≠ τ)
    (he : K.incidentFacets 2 ρ = {σ, τ}) : bd (ZMod 2) z ρ = z σ + z τ := by
  have h1 : ∀ x, x ∈ ({σ, τ} : Finset (Finset ι)) ↔ x ∈ K ∧ ρ ⊆ x ∧ x.card = 3 := fun x => by
    rw [← Finset.mem_coe, Finset.coe_pair, ← he, mem_incidentFacets_iff]
  rw [bd_two_apply (s := {σ, τ}) (fun x hx => by rw [((supp_iff _).1 hz x hx).2, hρ])
    (fun x hx => by rw [hρ]; exact ((h1 x).1 hx).2) (fun x hx hx' => ?_), Finset.sum_pair hne]
  obtain ⟨h2, h3⟩ := (supp_iff _).1 hz x hx
  exact (h1 x).2 ⟨h2.resolve_left (by rintro rfl; simp at h3), hx', h3⟩

theorem exists_incidentFacets {ρ : Finset ι} (hρ : ρ ∈ K) (hcard : ρ.card = 2) :
    ∃ σ τ, σ ≠ τ ∧ K.incidentFacets 2 ρ = {σ, τ} :=
  Set.ncard_eq_two.1 (h.ncard_incidentFacets hρ hcard)

/-- Chains of triangles with boundary in `E` are constant on the regions. -/
theorem mem_range_regionChain [Finite (Triangle K)] {z : Finset ι →₀ ZMod 2}
    (hz : supp (ZMod 2) (augFaces K) 3 z) (hE : bd (ZMod 2) z ∈ Finsupp.supported _ (ZMod 2) E) :
    z ∈ LinearMap.range (regionChain K E) := by
  have hr : ∀ σ τ : Triangle K, AcrossEdge K E σ τ → z σ.1 = z τ.1 := by
    rintro ⟨σ, hσ⟩ ⟨τ, hτ⟩ ⟨ρ, hρ, hcard, hρE, h1, h2⟩
    change z σ = z τ
    by_cases hne : σ = τ
    · rw [hne]
    have h3 : K.incidentFacets 2 ρ = {σ, τ} := by
      refine (Set.eq_of_subset_of_ncard_le ?_ ?_ ?_).symm
      · rintro _ (rfl | rfl)
        · exact mem_incidentFacets_iff.2 ⟨hσ.1, h1, hσ.2⟩
        · exact mem_incidentFacets_iff.2 ⟨hτ.1, h2, hτ.2⟩
      · rw [h.ncard_incidentFacets hρ hcard, Set.ncard_pair hne]
      · exact h.finite.subset fun σ hσ => (mem_incidentFacets_iff.1 hσ).1
    have h4 : bd (ZMod 2) z ρ = 0 := by
      by_contra h5
      exact hρE (hE (Finsupp.mem_support_iff.2 h5))
    rw [bd_two_eq_add hz hcard hne h3] at h4
    exact CharTwo.add_eq_zero.1 h4
  refine ⟨Quot.lift (fun σ => z σ.1) hr, Finsupp.ext fun σ => ?_⟩
  by_cases hσ : σ ∈ K ∧ σ.card = 3
  · exact regionChain_apply _ ⟨σ, hσ⟩
  · refine (regionChain_of_notMem _ hσ).trans ?_
    by_contra h1
    obtain ⟨h2, h3⟩ := (supp_iff _).1 hz σ fun h4 => h1 h4.symm
    exact hσ ⟨h2.resolve_left (by rintro rfl; simp at h3), h3⟩

/-- **Euler's inequality.** Let `E` be a set of edges of a connected triangulated closed surface `K`
with end points in a set `W ≠ ∅` of vertices. Then `|E| + χ(K) ≤ |W| + f`, where `f` is the number
of regions of `E`. -/
theorem ncard_add_eulerChar_le (hc : IsConnectedComplex K) {W : Finset ι} (hW : W.Nonempty)
    (hE : ∀ ρ ∈ E, ρ ∈ K ∧ ρ.card = 2 ∧ ρ ⊆ W) :
    (E.ncard : ℤ) + K.eulerChar ≤ W.card + Nat.card (Region K E) := by
  have := h.finite_triangle
  have : Finite (Region K E) := Quot.finite _
  have hfaces : ∀ j, (faces (augFaces K) j).Finite := fun j =>
    (h.finite.union (Set.finite_singleton ∅)).subset fun σ hσ => hσ.1.symm
  have hfs : ∀ T : Set (Finset ι), T.Finite →
      Module.Finite (ZMod 2) (Finsupp.supported (ZMod 2) (ZMod 2) T) := fun T hT => by
    have := hT.to_subtype
    exact Module.Finite.equiv (Finsupp.supportedEquivFinsupp _).symm
  have hfinite := fun j => hfs _ (hfaces j)
  have hEf : E.Finite := h.finite.subset fun ρ hρ => (hE ρ hρ).1
  set U : ℕ → Submodule (ZMod 2) (Finset ι →₀ ZMod 2) := fun j =>
    Finsupp.supported (ZMod 2) (ZMod 2) (faces (augFaces K) j) with hU
  set D := bd (R := ZMod 2) (α := ι) with hbd
  set A : Submodule (ZMod 2) (Finset ι →₀ ZMod 2) := Finsupp.supported (ZMod 2) (ZMod 2) E with hA
  set S : Set (Finset ι) := (fun x => ({x} : Finset ι)) '' (W : Set ι) with hS
  set N : Submodule (ZMod 2) (Finset ι →₀ ZMod 2) := Finsupp.supported (ZMod 2) (ZMod 2) S with hN
  have key : ∀ j, finrank (ZMod 2) ((U j).map D) + finrank (ZMod 2) (U j ⊓ LinearMap.ker D :
      Submodule (ZMod 2) (Finset ι →₀ ZMod 2)) = (faces (augFaces K) j).ncard := fun j => by
    have := hfinite j
    rw [finrank_map_add_finrank_inf_ker, finrank_supported]
  have hbdbd : ∀ c, D (D c) = 0 := bd_bd _
  have hU3 : (U 3).map D ≤ U 2 ⊓ LinearMap.ker D := by
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨supp_bd _ augFaces_down hc, hbdbd c⟩
  have hAU : A ≤ U 2 := Finsupp.supported_mono fun ρ hρ =>
    ⟨.inr (hE ρ hρ).1, (hE ρ hρ).2.1⟩
  -- the chains of triangles with boundary in `E`
  set P : Submodule (ZMod 2) (Finset ι →₀ ZMod 2) := U 3 ⊓ A.comap D with hP
  have := hfinite 2
  have := hfinite 3
  have hfle : ∀ {X Y : Submodule (ZMod 2) (Finset ι →₀ ZMod 2)}, X ≤ Y →
      Module.Finite (ZMod 2) Y → Module.Finite (ZMod 2) X := fun hXY _ =>
    Submodule.finiteDimensional_of_le hXY
  have hPfin : Module.Finite (ZMod 2) P := hfle inf_le_left this
  have hAfin : Module.Finite (ZMod 2) A := hfs E hEf
  have hZfin : Module.Finite (ZMod 2) (U 2 ⊓ LinearMap.ker D :
    Submodule (ZMod 2) (Finset ι →₀ ZMod 2)) := hfle inf_le_left ‹_›
  have hP1 := finrank_map_add_finrank_inf_ker P D
  have hP2 : P ⊓ LinearMap.ker D = U 3 ⊓ LinearMap.ker D := by
    refine le_antisymm (inf_le_inf_right _ inf_le_left) fun z hz => ⟨⟨hz.1, ?_⟩, hz.2⟩
    change D z ∈ A
    rw [show D z = 0 from hz.2]
    exact A.zero_mem
  have hP3 : P.map D = (U 3).map D ⊓ A := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz.1, rfl⟩, hz.2⟩
    · rintro _ ⟨⟨z, hz, rfl⟩, hz'⟩
      exact ⟨z, ⟨hz, hz'⟩, rfl⟩
  have hP4 : finrank (ZMod 2) P ≤ Nat.card (Region K E) := by
    have h1 : P ≤ LinearMap.range (regionChain K E) := fun z hz =>
      h.mem_range_regionChain hz.1 hz.2
    have := Fintype.ofFinite (Region K E)
    refine (Submodule.finrank_mono h1).trans ((LinearMap.finrank_range_le _).trans ?_)
    rw [finrank_pi, Nat.card_eq_fintype_card]
  -- cycles and boundaries in `E`
  have hA1 := finrank_map_add_finrank_inf_ker A D
  rw [finrank_supported] at hA1
  have hA2 := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ LinearMap.ker D) ((U 3).map D)
  have hA3 : finrank (ZMod 2) ((A ⊓ LinearMap.ker D) ⊔ (U 3).map D :
      Submodule (ZMod 2) (Finset ι →₀ ZMod 2)) ≤ finrank (ZMod 2) (U 2 ⊓ LinearMap.ker D :
        Submodule (ZMod 2) (Finset ι →₀ ZMod 2)) :=
    Submodule.finrank_mono (sup_le (inf_le_inf_right _ hAU) hU3)
  have hA4 : (A ⊓ LinearMap.ker D) ⊓ (U 3).map D = (U 3).map D ⊓ A := by
    refine le_antisymm (fun z hz => ⟨hz.2, hz.1.1⟩) fun z hz => ⟨⟨hz.2, (hU3 hz.1).2⟩, hz.1⟩
  -- boundaries of chains in `E` are supported on `W`
  have hSf : S.Finite := W.finite_toSet.image _
  have hNfin : Module.Finite (ZMod 2) N := hfs S hSf
  have hN1 := finrank_map_add_finrank_inf_ker N D
  rw [finrank_supported, Set.ncard_image_of_injective _ Finset.singleton_injective,
    Set.ncard_coe_finset] at hN1
  have hN2 : 1 ≤ finrank (ZMod 2) (N.map D) := by
    obtain ⟨w, hw⟩ := hW
    have : Module.Finite (ZMod 2) (N.map D) := inferInstance
    refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
    rw [Submodule.finrank_eq_zero] at h0
    have h1 : D (Finsupp.single {w} 1) ∈ N.map D :=
      ⟨_, Finsupp.single_mem_supported _ _ ⟨w, hw, rfl⟩, rfl⟩
    rw [h0, Submodule.mem_bot] at h1
    have h2 := bd_two_single (σ := {w}) (ρ := ∅) (by simp)
    rw [← hbd, h1] at h2
    simp at h2
  have hN3 : A.map D ≤ N ⊓ LinearMap.ker D := by
    rintro _ ⟨c, hc, rfl⟩
    refine ⟨fun ρ hρ => ?_, hbdbd c⟩
    obtain ⟨-, h2⟩ := (supp_iff (ZMod 2)).1 (supp_bd (ZMod 2) augFaces_down (n := 1) (hAU hc)) ρ
      (Finsupp.mem_support_iff.1 hρ)
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h2
    refine ⟨x, ?_, rfl⟩
    by_contra hx
    refine Finsupp.mem_support_iff.1 hρ ?_
    have h3 : ∀ σ, c σ ≠ 0 → σ ∈ E := fun σ hσ => hc (Finsupp.mem_support_iff.2 hσ)
    refine (bd_two_apply (s := ∅) (fun σ hσ => ?_) (by simp) fun σ hσ hxσ => ?_).trans (by simp)
    · rw [(hE σ (h3 σ hσ)).2.1, Finset.card_singleton]
    · exact absurd ((hE σ (h3 σ hσ)).2.2 (hxσ (Finset.mem_singleton_self x))) hx
  have hN4 : finrank (ZMod 2) (A.map D) ≤ finrank (ZMod 2) (N ⊓ LinearMap.ker D :
      Submodule (ZMod 2) (Finset ι →₀ ZMod 2)) :=
    have := hfle (inf_le_left : N ⊓ LinearMap.ker D ≤ N) hNfin
    Submodule.finrank_mono hN3
  -- the face numbers
  obtain ⟨⟨x, hx⟩, hconn⟩ := hc
  have hacyc : IsAcyclicBelow (ZMod 2) K 2 :=
    isAcyclicBelow_two_of_reflTransGen hx fun v hv => hconn x v hx hv
  have hac : ∀ j < 2, (U (j + 1)).map D = U j ⊓ LinearMap.ker D := by
    intro j hj
    apply le_antisymm
    · rintro _ ⟨c, hc, rfl⟩
      exact ⟨supp_bd _ augFaces_down hc, hbdbd c⟩
    · rintro z ⟨hz, hbz⟩
      obtain ⟨y, hy, rfl⟩ := isAcyclicBelow_iff.1 hacyc j hj z hz hbz
      exact ⟨y, hy, rfl⟩
  have e0 := key 0
  have e1 := key 1
  have e2 := key 2
  have e3 := key 3
  rw [hac 0 (by omega)] at e1
  rw [hac 1 (by omega)] at e2
  have n0 : (faces (augFaces K) 0).ncard = 1 := by
    rw [Set.ncard_eq_one]
    refine ⟨∅, Set.ext fun σ => ⟨fun h => Finset.card_eq_zero.1 h.2, ?_⟩⟩
    rintro rfl
    exact ⟨empty_mem_augFaces, rfl⟩
  rw [n0] at e0
  rw [← AlgebraicShifting.faceCount_eq_ncard_faces] at e1 e2 e3
  have hchi := h.eulerChar_eq
  rw [hP2, hP3] at hP1
  rw [hA4] at hA2
  omega

/-! ### The sides of a region -/

omit h in
/-- A boundary modulo two that consists of at most two edges is zero, since two vertices are joined
by at most one edge. -/
theorem bd_two_eq_zero_of_card_le_two {z : Finset ι →₀ ZMod 2}
    (hz : supp (ZMod 2) (augFaces K) 3 z) (hs : (bd (ZMod 2) z).support.card ≤ 2) :
    bd (ZMod 2) z = 0 := by
  by_contra h0
  obtain ⟨ρ, hρ⟩ := Finsupp.ne_iff.1 h0
  have h1 : ∀ ρ, bd (ZMod 2) z ρ ≠ 0 → ρ.card = 2 := fun ρ hρ =>
    ((supp_iff (ZMod 2)).1 (supp_bd (ZMod 2) augFaces_down (n := 2) hz) ρ hρ).2
  -- an end point of an edge with coefficient one lies in a second such edge
  have h2 : ∀ x ∈ ρ, ∃ ρ', x ∈ ρ' ∧ ρ' ≠ ρ ∧ bd (ZMod 2) z ρ' ≠ 0 := by
    intro x hx
    by_contra! h3
    have h4 := bd_two_apply (z := bd (ZMod 2) z) (ρ := {x}) (s := {ρ})
      (fun σ hσ => by rw [h1 σ hσ, Finset.card_singleton])
      (fun σ hσ => by
        rw [Finset.mem_singleton.1 hσ, h1 ρ hρ, Finset.card_singleton]
        exact ⟨Finset.singleton_subset_iff.2 hx, rfl⟩)
      (fun σ hσ hxσ => by
        rw [Finset.mem_singleton]
        by_contra h5
        exact hσ (h3 σ (Finset.singleton_subset_iff.1 hxσ) h5))
    rw [bd_bd, Finset.sum_singleton] at h4
    exact hρ h4.symm
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 (h1 ρ hρ)
  obtain ⟨ρ₁, hx₁, hne₁, hρ₁⟩ := h2 x (by simp)
  obtain ⟨ρ₂, hy₂, hne₂, hρ₂⟩ := h2 y (by simp)
  have h3 : ρ₁ ≠ ρ₂ := by
    rintro rfl
    refine hne₁ (Finset.eq_of_subset_of_card_le ?_ (by rw [h1 _ hρ₁, Finset.card_pair hxy])).symm
    exact Finset.insert_subset hx₁ (Finset.singleton_subset_iff.2 hy₂)
  have h4 : ({{x, y}, ρ₁, ρ₂} : Finset (Finset ι)) ⊆ (bd (ZMod 2) z).support := by
    intro σ hσ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rw [Finsupp.mem_support_iff]
    rcases hσ with rfl | rfl | rfl
    exacts [hρ, hρ₁, hρ₂]
  have h5 := Finset.card_le_card h4
  rw [Finset.card_eq_three.2 ⟨_, _, _, hne₁.symm, hne₂.symm, h3, rfl⟩] at h5
  omega

/-- **The sides of the regions.** If `E` has at least two edges, then every region of `E` has at
least three sides, so that `3 f ≤ 2 |E|` for the number `f` of regions. -/
theorem three_mul_card_region_le (hc : IsConnectedComplex K)
    (hE : ∀ ρ ∈ E, ρ ∈ K ∧ ρ.card = 2) (h2 : 2 ≤ E.ncard) :
    3 * Nat.card (Region K E) ≤ 2 * E.ncard := by
  classical
  have := h.finite_triangle
  have hEf : E.Finite := h.finite.subset fun ρ hρ => (hE ρ hρ).1
  have : Finite (Region K E) := Quot.finite _
  let _ := Fintype.ofFinite (Region K E)
  let _ := Fintype.ofFinite (Triangle K)
  let cl : Triangle K → Region K E := Quot.mk _
  -- the number of triangles of the region `q` at the edge `ρ`
  let s : Region K E → Finset ι → ℕ := fun q ρ =>
    (Finset.univ.filter fun t : Triangle K => ρ ⊆ t.1 ∧ cl t = q).card
  have hedge : ∀ ρ ∈ K, ρ.card = 2 → ∃ t₁ t₂ : Triangle K, t₁ ≠ t₂ ∧
      K.incidentFacets 2 ρ = {t₁.1, t₂.1} ∧ ∀ t : Triangle K, ρ ⊆ t.1 ↔ t = t₁ ∨ t = t₂ := by
    intro ρ hρ hcard
    obtain ⟨σ, τ, hne, he⟩ := h.exists_incidentFacets hρ hcard
    have h3 := mem_incidentFacets_iff.1 (show σ ∈ K.incidentFacets 2 ρ from he ▸ by simp)
    have h4 := mem_incidentFacets_iff.1 (show τ ∈ K.incidentFacets 2 ρ from he ▸ by simp)
    refine ⟨⟨σ, h3.1, h3.2.2⟩, ⟨τ, h4.1, h4.2.2⟩, fun h' => hne (congrArg Subtype.val h'), he,
      fun t => ?_⟩
    rw [Subtype.ext_iff, Subtype.ext_iff]
    change _ ↔ t.1 ∈ ({σ, τ} : Set (Finset ι))
    rw [← he, mem_incidentFacets_iff]
    exact ⟨fun h' => ⟨t.2.1, h', t.2.2⟩, fun h' => h'.2.1⟩
  have hs : ∀ q, ∀ ρ ∈ K, ρ.card = 2 → ∀ t₁ t₂ : Triangle K, t₁ ≠ t₂ →
      (∀ t : Triangle K, ρ ⊆ t.1 ↔ t = t₁ ∨ t = t₂) →
        s q ρ = (if cl t₁ = q then 1 else 0) + if cl t₂ = q then 1 else 0 := by
    intro q ρ _ _ t₁ t₂ hne ht
    have h3 : (Finset.univ.filter fun t : Triangle K => ρ ⊆ t.1 ∧ cl t = q) =
        ({t₁, t₂} : Finset (Triangle K)).filter fun t => cl t = q := by
      ext t
      simp [ht]
    change Finset.card _ = _
    rw [h3, Finset.card_filter, Finset.sum_pair hne]
  -- the total number of sides is twice the number of edges
  have htotal : ∑ q, ∑ ρ ∈ hEf.toFinset, s q ρ = 2 * E.ncard := by
    rw [Finset.sum_comm, Set.ncard_eq_toFinset_card _ hEf, mul_comm, ← smul_eq_mul,
      ← Finset.sum_const]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    obtain ⟨h3, h4⟩ := hE ρ (hEf.mem_toFinset.1 hρ)
    obtain ⟨t₁, t₂, hne, -, ht⟩ := hedge ρ h3 h4
    rw [Finset.sum_congr rfl fun q _ => hs q ρ h3 h4 t₁ t₂ hne ht, Finset.sum_add_distrib]
    simp
  have hsides : ∀ q, 3 ≤ ∑ ρ ∈ hEf.toFinset, s q ρ := by
    intro q
    by_contra! hlt
    set z := regionChain K E (Pi.single q 1) with hzdef
    have hzt : ∀ t : Triangle K, z t.1 = if cl t = q then 1 else 0 := fun t => by
      exact (regionChain_apply _ t).trans (Pi.single_apply q (1 : ZMod 2) (cl t))
    have hz : supp (ZMod 2) (augFaces K) 3 z := (supp_iff _).2 fun σ hσ => by
      by_contra h3
      exact hσ (regionChain_of_notMem _ fun h4 => h3 ⟨.inr h4.1, h4.2⟩)
    have hbd : ∀ ρ ∈ K, ρ.card = 2 → bd (ZMod 2) z ρ = (s q ρ : ZMod 2) := by
      intro ρ hρ hcard
      obtain ⟨t₁, t₂, hne, he, ht⟩ := hedge ρ hρ hcard
      rw [bd_two_eq_add hz hcard (fun h' => hne (Subtype.ext h')) he, hzt, hzt,
        hs q ρ hρ hcard t₁ t₂ hne ht]
      push_cast
      rfl
    have hsupp : ∀ ρ, bd (ZMod 2) z ρ ≠ 0 → ρ ∈ K ∧ ρ.card = 2 := fun ρ hρ => by
      obtain ⟨h3, h4⟩ := (supp_iff (ZMod 2)).1 (supp_bd (ZMod 2) augFaces_down (n := 2) hz) ρ hρ
      exact ⟨h3.resolve_left (by rintro rfl; simp at h4), h4⟩
    have hsub : (bd (ZMod 2) z).support ⊆ hEf.toFinset := fun ρ hρ => by
      rw [Finsupp.mem_support_iff] at hρ
      rw [hEf.mem_toFinset]
      by_contra h3
      obtain ⟨h4, h5⟩ := hsupp ρ hρ
      obtain ⟨t₁, t₂, hne, he, ht⟩ := hedge ρ h4 h5
      have h6 : cl t₁ = cl t₂ :=
        Quot.sound ⟨ρ, h4, h5, h3, (ht t₁).2 (.inl rfl), (ht t₂).2 (.inr rfl)⟩
      rw [bd_two_eq_add hz h5 (fun h' => hne (Subtype.ext h')) he, hzt, hzt, h6] at hρ
      exact hρ (CharTwo.add_self_eq_zero _)
    have h0 : bd (ZMod 2) z = 0 := by
      refine bd_two_eq_zero_of_card_le_two hz ?_
      have h3 : (bd (ZMod 2) z).support.card ≤ ∑ ρ ∈ (bd (ZMod 2) z).support, s q ρ := by
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_le_sum fun ρ hρ => Nat.one_le_iff_ne_zero.2 fun h4 => ?_
        rw [Finsupp.mem_support_iff] at hρ
        obtain ⟨h5, h6⟩ := hsupp ρ hρ
        rw [hbd ρ h5 h6, h4] at hρ
        exact hρ Nat.cast_zero
      have h4 := Finset.sum_le_sum_of_subset (f := s q) hsub
      omega
    -- the region is the whole surface
    have hall : ∀ t : Triangle K, cl t = q := by
      obtain ⟨t₀, ht₀⟩ := Quot.exists_rep q
      have h4 := Rigidity.isPseudomanifold_of_isNormalPseudomanifold
        (isTriangulatedSurface_and_isConnectedComplex_iff.1 ⟨h, hc⟩).2
      intro t
      have h5 := (isPseudomanifold_iff.1 h4).2 t₀ t
      induction h5 with
      | refl => exact ht₀
      | @tail α β _ hαβ ih =>
        obtain ⟨-, hn⟩ := (ridgeAdjacent_def _ _ _).1 hαβ
        rw [← Finset.coe_inter, Set.ncard_coe_finset] at hn
        have h6 : α.1 ∩ β.1 ∈ K := (K.isRelLowerSet_faces α.2.1).2 Finset.inter_subset_left
          (Finset.card_pos.1 (by omega))
        obtain ⟨t₁, t₂, hne, -, ht⟩ := hedge _ h6 hn
        have h7 := hbd _ h6 hn
        rw [h0, hs q _ h6 hn t₁ t₂ hne ht] at h7
        have h8 := (ht α).1 Finset.inter_subset_left
        have h9 := (ht β).1 Finset.inter_subset_right
        have h10 : cl t₁ = q ∧ cl t₂ = q := by
          by_cases h11 : cl t₁ = q <;> by_cases h12 : cl t₂ = q <;>
            simp only [h11, h12, ite_true, ite_false] at h7
          · exact ⟨h11, h12⟩
          · rw [Finsupp.zero_apply] at h7
            norm_num at h7
          · rw [Finsupp.zero_apply] at h7
            norm_num at h7
          · rcases h8 with rfl | rfl
            · exact absurd ih h11
            · exact absurd ih h12
        rcases h9 with rfl | rfl
        · exact h10.1
        · exact h10.2
    have h3 : ∑ ρ ∈ hEf.toFinset, s q ρ = 2 * E.ncard := by
      rw [Set.ncard_eq_toFinset_card _ hEf, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      obtain ⟨h3, h4⟩ := hE ρ (hEf.mem_toFinset.1 hρ)
      obtain ⟨t₁, t₂, hne, -, ht⟩ := hedge ρ h3 h4
      rw [hs q ρ h3 h4 t₁ t₂ hne ht, hall, hall]
      simp
    omega
  have h3 := Finset.sum_le_sum fun q (_ : q ∈ (Finset.univ : Finset (Region K E))) => hsides q
  rw [htotal, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] at h3
  omega

/-- **The number of edges of a graph on a surface.** A set of at least two edges of a connected
triangulated closed surface with Euler characteristic `χ`, with end points in a set of `n` vertices,
has at most `3 n - 3 χ` elements. -/
theorem ncard_le (hc : IsConnectedComplex K) {W : Finset ι}
    (hE : ∀ ρ ∈ E, ρ ∈ K ∧ ρ.card = 2 ∧ ρ ⊆ W) (h2 : 2 ≤ E.ncard) :
    (E.ncard : ℤ) ≤ 3 * W.card - 3 * K.eulerChar := by
  obtain ⟨ρ, hρ⟩ := Set.nonempty_of_ncard_ne_zero (show E.ncard ≠ 0 by omega)
  have hW : W.Nonempty := (Finset.card_pos.1 (by rw [(hE ρ hρ).2.1]; omega)).mono (hE ρ hρ).2.2
  have h3 := h.ncard_add_eulerChar_le hc hW hE
  have h4 := h.three_mul_card_region_le hc (fun ρ hρ => ⟨(hE ρ hρ).1, (hE ρ hρ).2.1⟩) h2
  omega

end IsTriangulatedSurface

end TopComb.TriangulatedSurfaces
