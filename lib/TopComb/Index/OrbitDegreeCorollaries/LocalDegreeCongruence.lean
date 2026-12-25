module

public import TopComb.Index.EquivHopf.ConeIndex
public import TopComb.Index.OrbitDegree.Coefficient
public import TopComb.Index.OrbitDegree.Transport
public import TopComb.Index.OrbitDegreeCorollaries.InvariantSubspaces
public import TopComb.Index.OrbitDegreeCorollaries.SphereCongruence

/-!
# Local degrees of equivariant maps between representations

Let `F : E → V` be a map between Euclidean spaces of the same dimension which vanishes only at the
origin. Its local degree at the origin is the degree of the map `x ↦ F x / |F x|` of the unit
spheres. If a finite group `Q` acts orthogonally on both spaces, the congruences for equivariant
maps between spheres of representations give congruences for these local degrees, the numbers
`α(K, H)` of Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*
(p. 46).

* `TopComb.OrbitDegree.exists_localDegree_eq_degree_unitMap`: local degrees and degrees of maps
  of spheres;
* `TopComb.OrbitDegree.localDegree_modEq_index_of_eqOn`: the congruence modulo `|Q / P|`;
* `TopComb.OrbitDegree.isCoprime_localDegree_of_semifree`: for actions which are free outside the
  fixed vectors, the local degree of a map which is a linear isomorphism on the fixed vectors is
  prime to the order of the group.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction unitInterval

namespace TopComb.OrbitDegree

open EquivHopf

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The map `x ↦ F x / |F x|` between the unit spheres, for a map `F` which vanishes only at the
origin. -/
def unitMap (F : C(E, V)) (h : ∀ x, F x = 0 → x = 0) : C(sphere (0 : E) 1, sphere (0 : V) 1) where
  toFun x := ⟨NormedSpace.normalize (F x), mem_sphere_zero_iff_norm.mpr
    (NormedSpace.norm_normalize fun hx => ne_zero_of_mem_unit_sphere x (h x hx))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((F.continuous.comp continuous_subtype_val).norm.inv₀ fun x hx =>
      ne_zero_of_mem_unit_sphere x (h x (norm_eq_zero.mp hx))).smul
        (F.continuous.comp continuous_subtype_val)

omit [InnerProductSpace ℝ E] in
theorem coe_unitMap (F : C(E, V)) (h : ∀ x, F x = 0 → x = 0) (x : sphere (0 : E) 1) :
    (unitMap F h x : V) = ‖F x‖⁻¹ • F x := rfl

variable [FiniteDimensional ℝ E]

/-- The maps `(t, x) ↦ |x| F ((1 - t) x + t x / |x|)` form a homotopy. -/
theorem continuous_radialHomotopy (F : C(E, V)) :
    Continuous fun p : I × E => ‖p.2‖ • F ((1 - (p.1 : ℝ) + (p.1 : ℝ) * ‖p.2‖⁻¹) • p.2) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases hp : p.2 = 0
  · obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 2).exists_bound_of_continuousOn
      F.continuous.continuousOn
    have h₁ : Filter.Tendsto (fun q : I × E => ‖q.2‖) (𝓝 p) (𝓝 0) := by
      have := (continuous_norm.comp (continuous_snd (X := I) (Y := E))).tendsto p
      rwa [Function.comp_apply, hp, norm_zero] at this
    have h₂ : ∀ᶠ q : I × E in 𝓝 p,
        ‖F ((1 - (q.1 : ℝ) + (q.1 : ℝ) * ‖q.2‖⁻¹) • q.2)‖ ≤ C := by
      filter_upwards [h₁.eventually_le_const zero_lt_one] with q hq
      refine hC _ (mem_closedBall_zero_iff.mpr ?_)
      have h₃ := q.1.2.1
      have h₄ := q.1.2.2
      have h₅ : 0 ≤ 1 - (q.1 : ℝ) + (q.1 : ℝ) * ‖q.2‖⁻¹ :=
        add_nonneg (sub_nonneg.mpr h₄) (mul_nonneg h₃ (inv_nonneg.mpr (norm_nonneg _)))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h₅, add_mul, mul_assoc]
      have h₆ : ‖q.2‖⁻¹ * ‖q.2‖ ≤ 1 := inv_mul_le_one
      nlinarith [norm_nonneg q.2]
    rw [ContinuousAt, hp, norm_zero, zero_smul]
    exact h₁.zero_smul_isBoundedUnder_le ⟨C, Filter.eventually_map.mpr h₂⟩
  · have h₁ : ContinuousAt (fun q : I × E => ‖q.2‖⁻¹) p :=
      (continuous_norm.comp continuous_snd).continuousAt.inv₀ (norm_ne_zero_iff.mpr hp)
    have h₂ : ContinuousAt (fun q : I × E => (1 - (q.1 : ℝ) + (q.1 : ℝ) * ‖q.2‖⁻¹) • q.2) p :=
      ((by fun_prop : Continuous fun q : I × E => 1 - (q.1 : ℝ)).continuousAt.add
        ((by fun_prop : Continuous fun q : I × E => (q.1 : ℝ)).continuousAt.mul h₁)).smul
          continuous_snd.continuousAt
    exact (continuous_norm.comp continuous_snd).continuousAt.smul
      (F.continuous.continuousAt.comp h₂)

variable [FiniteDimensional ℝ V] {m : ℕ}
  [hE : Fact (finrank ℝ E = m + 1 + 1)] [hV : Fact (finrank ℝ V = m + 1 + 1)]

/-- **Local degrees and degrees of maps of spheres.** For given orientations of `E` and `V` there
are orientations of the unit spheres for which the local degree at the origin of each map which
vanishes only at the origin is the degree of the map of the unit spheres. The model space of the
orientation of `E` is arbitrary. -/
theorem exists_localDegree_eq_degree_unitMap {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [ChartedSpace X E] (o : HomologicalOrientation E X (m + 1 + 1))
    (hX : finrank ℝ X = m + 1 + 1) (oV : HomologicalOrientation V V (m + 1 + 1)) :
    ∃ (oS : HomologicalOrientation (sphere (0 : E) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
      (oT : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)),
      ∀ (F : C(E, V)) (_ : F 0 = 0) (h : ∀ x, F x = 0 → x = 0), o.localDegree oV hX F 0 =
        oS.degree oT finrank_euclideanSpace_fin (unitMap F h) := by
  let o₁ := EquivHopf.changeOrientationModel E o (hX.trans hE.out.symm)
  let o₂ := EquivHopf.changeOrientationModel V oV rfl
  refine ⟨sphereBoundaryOrientation o₁, sphereBoundaryOrientation o₂, fun F h₀ h => ?_⟩
  rw [← localIndex_normalCone, ← localDegree_changeOrientationModel o oV (hX.trans hE.out.symm) rfl
    hX hE.out hV.out F 0]
  have hc : normalCone (unitMap F h) ⁻¹' {0} = {0} := by
    ext x
    exact normalCone_eq_zero_iff _ x
  rw [← o₁.localDegree_eq_localIndex o₂ hE.out hV.out _ hc]
  -- the homotopy to the homogeneous map
  let f₀ : C(E, V) := ⟨fun x => ‖x‖ • F x, by fun_prop⟩
  let f₁ : C(E, V) := ⟨fun x => ‖x‖ • F (‖x‖⁻¹ • x), by
    have := (continuous_radialHomotopy F).comp (by fun_prop : Continuous fun x : E => ((1 : I), x))
    refine this.congr fun x => ?_
    change ‖x‖ • F ((1 - (1 : ℝ) + (1 : ℝ) * ‖x‖⁻¹) • x) = _
    rw [sub_self, zero_add, one_mul]⟩
  let Θ : f₀.Homotopy f₁ :=
    { toFun := fun p => ‖p.2‖ • F ((1 - (p.1 : ℝ) + (p.1 : ℝ) * ‖p.2‖⁻¹) • p.2)
      continuous_toFun := continuous_radialHomotopy F
      map_zero_left := fun x => by
        change ‖x‖ • F ((1 - (0 : ℝ) + (0 : ℝ) * ‖x‖⁻¹) • x) = ‖x‖ • F x
        rw [sub_zero, zero_mul, add_zero, one_smul]
      map_one_left := fun x => by
        change ‖x‖ • F ((1 - (1 : ℝ) + (1 : ℝ) * ‖x‖⁻¹) • x) = ‖x‖ • F (‖x‖⁻¹ • x)
        rw [sub_self, zero_add, one_mul] }
  have hΘ : IsCompact (Θ ⁻¹' {0}) := by
    refine (isCompact_univ.prod (isCompact_singleton (x := (0 : E)))).of_isClosed_subset
      (isClosed_singleton.preimage Θ.continuous) ?_
    rintro ⟨t, x⟩ hx
    refine ⟨mem_univ _, ?_⟩
    by_contra hx0
    have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have h₁ : ‖x‖ • F ((1 - (t : ℝ) + (t : ℝ) * ‖x‖⁻¹) • x) = 0 := hx
    have h₂ := h _ ((smul_eq_zero.mp h₁).resolve_left hx'.ne')
    have h₃ : 0 < 1 - (t : ℝ) + (t : ℝ) * ‖x‖⁻¹ := by
      have h₄ := inv_pos.mpr hx'
      rcases t.2.1.eq_or_lt with h₅ | h₅
      · rw [← h₅, sub_zero, zero_mul, add_zero]
        exact one_pos
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.2.2) (mul_pos h₅ h₄)
    exact hx0 ((smul_eq_zero.mp h₂).resolve_left h₃.ne')
  have hz {g : C(E, V)} (hg : ∀ x, g x = 0 → x = 0) : IsCompact (g ⁻¹' {0}) :=
    (isCompact_singleton (x := (0 : E))).of_isClosed_subset
      (isClosed_singleton.preimage g.continuous) fun x hx => hg x hx
  have h₁ : o₁.localDegree o₂ hE.out f₀ 0 = o₁.localDegree o₂ hE.out F 0 := by
    refine localDegree_eq_of_pos_smul o₁ o₂ hE.out hV.out f₀ F isOpen_univ (subset_univ _)
      (subset_univ _) (hz h) fun x _ => ?_
    by_cases hx : x = 0
    · exact ⟨1, one_pos, by
        change ‖x‖ • F x = _
        rw [hx, h₀, smul_zero, smul_zero]⟩
    · exact ⟨‖x‖, norm_pos_iff.mpr hx, rfl⟩
  have h₂ : o₁.localDegree o₂ hE.out (normalCone (unitMap F h)) 0 =
      o₁.localDegree o₂ hE.out f₁ 0 := by
    have hf₁ (x : E) (hx : f₁ x = 0) : x = 0 := by
      by_contra hx0
      have h₃ := h _ ((smul_eq_zero.mp (show ‖x‖ • F (‖x‖⁻¹ • x) = 0 from hx)).resolve_left
        (norm_ne_zero_iff.mpr hx0))
      exact hx0 ((smul_eq_zero.mp h₃).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hx0)))
    refine localDegree_eq_of_pos_smul o₁ o₂ hE.out hV.out _ f₁ isOpen_univ (subset_univ _)
      (subset_univ _) (hz hf₁) fun x _ => ?_
    by_cases hx : x = 0
    · exact ⟨1, one_pos, by
        change _ = (1 : ℝ) • ‖x‖ • F (‖x‖⁻¹ • x)
        rw [hx, normalCone_zero, norm_zero, zero_smul, smul_zero]⟩
    · let z : sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x,
        mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hx)⟩
      have hxz : x = ‖x‖ • (z : E) := (NormedSpace.norm_smul_normalize x).symm
      have hFz : F z ≠ 0 := fun h₄ => ne_zero_of_mem_unit_sphere z (h _ h₄)
      refine ⟨‖F z‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr hFz), ?_⟩
      conv_lhs => rw [hxz, normalCone_smul_coe _ (norm_nonneg _), coe_unitMap]
      change _ = ‖F z‖⁻¹ • ‖x‖ • F z
      rw [smul_comm]
  rw [← h₁, h₂]
  exact o₁.localDegree_eq_of_homotopy_of_isCompact o₂ hE.out hV.out Θ hΘ

variable {Q : Type*} [Group Q] [Finite Q] {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [ChartedSpace X E] (o : HomologicalOrientation E X (m + 1 + 1))
  (hX : finrank ℝ X = m + 1 + 1) (oV : HomologicalOrientation V V (m + 1 + 1))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] hE hV [Finite Q] in
/-- The map of the unit spheres given by an equivariant map is equivariant. -/
theorem unitMap_equivariant (θ : Q →* (E ≃ₗᵢ[ℝ] E)) (η : Q →* (V ≃ₗᵢ[ℝ] V)) {F : C(E, V)}
    (hF : ∀ g x, F (θ g x) = η g (F x)) (h : ∀ x, F x = 0 → x = 0) (g : Q)
    (x y : sphere (0 : E) 1) (hy : (y : E) = θ g x) :
    (unitMap F h y : V) = η g (unitMap F h x) := by
  rw [coe_unitMap, coe_unitMap, hy, hF, LinearIsometryEquiv.norm_map, map_smul]

/-- **Congruence of the local degrees modulo `|Q / P|`.** Let a finite group `Q` act orthogonally on
`E` and `V`, two spaces of the same dimension at least two, and let the subgroup `P` act trivially
on both. Let `F` and `F'` be equivariant maps from `E` to `V` which vanish only at the origin and
agree on a closed invariant set `A`. If each nonzero point outside `A` has the isotropy group `P` or
an isotropy group `L` with `dim E^L < dim V^L`, the local degrees of `F` and `F'` at the origin are
congruent modulo the index of `P`. -/
theorem localDegree_modEq_index_of_eqOn (θ : Q →* (E ≃ₗᵢ[ℝ] E)) (η : Q →* (V ≃ₗᵢ[ℝ] V))
    {P : Subgroup Q} (hP : ∀ g ∈ P, (∀ e, θ g e = e) ∧ ∀ v, η g v = v) {A : Set E}
    (hA : IsClosed A) (hAi : ∀ g, ∀ x ∈ A, θ g x ∈ A)
    (hd : ∀ x : E, x ≠ 0 → x ∉ A → ∀ L : Subgroup Q, (∀ g, g ∈ L ↔ θ g x = x) →
      L = P ∨ finrank ℝ (fixedVec θ L) < finrank ℝ (fixedVec η L)) {F F' : C(E, V)}
    (hF : ∀ g x, F (θ g x) = η g (F x)) (hF' : ∀ g x, F' (θ g x) = η g (F' x))
    (h₀ : F 0 = 0) (h₀' : F' 0 = 0) (h : ∀ x, F x = 0 → x = 0) (h' : ∀ x, F' x = 0 → x = 0)
    (he : ∀ x ∈ A, F x = F' x) :
    o.localDegree oV hX F 0 ≡ o.localDegree oV hX F' 0 [ZMOD (P.index : ℤ)] := by
  obtain ⟨oS, oT, hd'⟩ := exists_localDegree_eq_degree_unitMap o hX oV
  rw [hd' F h₀ h, hd' F' h₀' h']
  refine degree_modEq_index_of_eqOn oS oT θ η hP hA hAi hd _ _
    (unitMap_equivariant θ η hF h) (unitMap_equivariant θ η hF' h') fun x hx => ?_
  exact Subtype.ext (by rw [coe_unitMap, coe_unitMap, he x hx])

/-- **Local degrees for actions which are free outside the fixed vectors.** Let a finite group `Q`
act orthogonally on `E` and `V`, two spaces of the same dimension at least two, freely outside the
fixed vectors. Let `F` be an equivariant map from `E` to `V` which vanishes only at the origin, and
which is a linear isomorphism from the fixed vectors of `E` to those of `V`. The local degree of `F`
at the origin is prime to the order of `Q`. -/
theorem isCoprime_localDegree_of_semifree (θ : Q →* (E ≃ₗᵢ[ℝ] E)) (η : Q →* (V ≃ₗᵢ[ℝ] V))
    (hθ : ∀ x ∉ fixedVec θ ⊤, ∀ g, θ g x = x → g = 1)
    (hη : ∀ x ∉ fixedVec η ⊤, ∀ g, η g x = x → g = 1) {F : C(E, V)}
    (hF : ∀ g x, F (θ g x) = η g (F x)) (h : ∀ x, F x = 0 → x = 0)
    (A : fixedVec θ ⊤ ≃L[ℝ] fixedVec η ⊤) (hA : ∀ u : fixedVec θ ⊤, F u = A u) :
    IsCoprime (o.localDegree oV hX F 0) (Nat.card Q : ℤ) := by
  have : ConnectedSpace (sphere (0 : E) 1) := BoundaryDegree.connectedSpace_sphere (m := m)
  have : ConnectedSpace (sphere (0 : V) 1) := BoundaryDegree.connectedSpace_sphere (m := m)
  have hF₀ : F 0 = 0 := by simpa using hA 0
  -- a map in the opposite direction
  have hdim : finrank ℝ (fixedVec η ⊤)ᗮ = finrank ℝ (fixedVec θ ⊤)ᗮ := by
    have h₁ := (fixedVec η ⊤).finrank_add_finrank_orthogonal
    have h₂ := (fixedVec θ ⊤).finrank_add_finrank_orthogonal
    have h₃ := A.toLinearEquiv.finrank_eq
    rw [hV.out] at h₁
    rw [hE.out] at h₂
    omega
  obtain ⟨c, hc, hcU, hcadd, hc0, hchom⟩ := exists_equivariant_map_of_finrank_le η θ
    (W := (fixedVec η ⊤)ᗮ) (fun g _ hv => rep_mem_orthogonal (Subgroup.mem_top g) hv)
    (U := (fixedVec θ ⊤)ᗮ) (fun g _ hv => rep_mem_orthogonal (Subgroup.mem_top g) hv)
    fun t ht ht0 L hL => by
      have h₁ : t ∉ fixedVec η ⊤ := fun h₂ =>
        ht0 (Submodule.disjoint_def.mp (Submodule.orthogonal_disjoint _) _ h₂ ht)
      have h₂ : L = ⊥ := (Subgroup.eq_bot_iff_forall _).mpr fun g hg => hη t h₁ g ((hL g).mp hg)
      have h₃ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
          (ζ : Q →* (W ≃ₗᵢ[ℝ] W)) : fixedVec ζ ⊥ = ⊤ := eq_top_iff.mpr fun v _ g hg => by
        rw [Subgroup.mem_bot.mp hg, map_one]
        rfl
      rw [h₂, h₃, h₃, inf_top_eq, inf_top_eq, hdim]
  let p : V →L[ℝ] fixedVec η ⊤ := (fixedVec η ⊤).orthogonalProjectionOnto
  have hp (u : fixedVec η ⊤) : p u = u := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u
  have hc_fix (u : fixedVec η ⊤) : c u = 0 := by
    have h₁ := hcadd 0 u (Submodule.le_orthogonal_orthogonal _ u.2)
    have h₂ := hchom 0 0 le_rfl
    rw [zero_add] at h₁
    rwa [zero_smul, zero_smul, ← h₁] at h₂
  let F' : C(V, E) := ⟨fun v => (A.symm (p v) : E) + c v, by fun_prop⟩
  have hF'e (g : Q) (v : V) : F' (η g v) = θ g (F' v) := by
    change (A.symm (p (η g v)) : E) + c (η g v) = θ g (A.symm (p v) + c v)
    rw [map_add, hc, (A.symm (p v)).2 g (Subgroup.mem_top g),
      show p (η g v) = p v from Subtype.ext (starProjection_rep (Subgroup.mem_top g) v)]
  have hF'0 (v : V) (hv : F' v = 0) : v = 0 := by
    have h₁ : (A.symm (p v) : E) = -c v := eq_neg_of_add_eq_zero_left hv
    have h₂ : (A.symm (p v) : E) = 0 :=
      Submodule.disjoint_def.mp (Submodule.orthogonal_disjoint _) _ (A.symm (p v)).2
        (h₁ ▸ Submodule.neg_mem _ (hcU v))
    have h₃ : p v = 0 := by
      have : A.symm (p v) = 0 := Subtype.ext h₂
      simpa using this
    have h₄ : v ∈ (fixedVec η ⊤) := by
      have := hc0 v (by rw [h₂] at h₁; exact (neg_eq_zero.mp h₁.symm))
      rwa [Submodule.orthogonal_orthogonal] at this
    have h₅ := hp ⟨v, h₄⟩
    rw [show p ((⟨v, h₄⟩ : fixedVec η ⊤) : V) = p v from rfl, h₃] at h₅
    exact (congrArg Subtype.val h₅).symm
  have hF'hom (r : ℝ) (v : V) (hr : 0 ≤ r) : F' (r • v) = r • F' v := by
    change (A.symm (p (r • v)) : E) + c (r • v) = r • ((A.symm (p v) : E) + c v)
    rw [hchom r v hr, map_smul, map_smul, smul_add]
    rfl
  have hG (x : E) (hx : (F'.comp F) x = 0) : x = 0 := h x (hF'0 _ hx)
  have hcomp : (unitMap F' hF'0).comp (unitMap F h) = unitMap (F'.comp F) hG := by
    ext x
    have hx : 0 < ‖F x‖ := norm_pos_iff.mpr fun h₁ => ne_zero_of_mem_unit_sphere x (h _ h₁)
    change ‖F' (‖F x‖⁻¹ • F x)‖⁻¹ • F' (‖F x‖⁻¹ • F x) = ‖F' (F x)‖⁻¹ • F' (F x)
    rw [hF'hom _ _ (inv_pos.mpr hx).le, norm_smul, norm_inv, norm_norm, mul_inv, inv_inv, smul_smul,
      mul_right_comm, mul_inv_cancel₀ hx.ne', one_mul]
  obtain ⟨oS, oT, hd⟩ := exists_localDegree_eq_degree_unitMap o hX oV
  have h₁ := degree_modEq_index_of_eqOn oS oS θ θ (P := ⊥)
    (fun g hg => by rw [Subgroup.mem_bot.mp hg, map_one]; exact ⟨fun _ => rfl, fun _ => rfl⟩)
    (A := (fixedVec θ ⊤ : Set E)) (Submodule.isClosed_of_finiteDimensional _)
    (fun g x hx => by rw [hx g (Subgroup.mem_top g)]; exact hx)
    (fun x _ hx L hL => Or.inl ((Subgroup.eq_bot_iff_forall _).mpr fun g hg =>
      hθ x hx g ((hL g).mp hg))) (unitMap (F'.comp F) hG) (ContinuousMap.id _)
    (unitMap_equivariant θ θ (fun g x => by
      change F' (F (θ g x)) = θ g (F' (F x))
      rw [hF, hF'e]) hG) (fun _ _ _ hy => hy) fun x hx => by
        have h₂ : F' (F x) = x := by
          have h₃ := hA ⟨x, hx⟩
          change F x = _ at h₃
          rw [h₃]
          change (A.symm (p (A ⟨x, hx⟩)) : E) + c (A ⟨x, hx⟩) = x
          rw [hp, hc_fix, A.symm_apply_apply, add_zero]
        apply Subtype.ext
        change ‖F' (F x)‖⁻¹ • F' (F x) = x
        rw [h₂, mem_sphere_zero_iff_norm.mp x.2, inv_one, one_smul]
  have h₂ : Nonempty (sphere (0 : E) 1) := inferInstance
  rw [← hcomp, oS.degree_comp oT oS finrank_euclideanSpace_fin finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin (ContinuousMap.continuous _).isProperMap
    (ContinuousMap.continuous _).isProperMap, oS.degree_id, Subgroup.index_bot] at h₁
  rw [hd F hF₀ h]
  obtain ⟨k, hk⟩ := h₁.symm.dvd
  exact ⟨oT.degree oS finrank_euclideanSpace_fin (unitMap F' hF'0), -k, by linear_combination hk⟩

end TopComb.OrbitDegree
