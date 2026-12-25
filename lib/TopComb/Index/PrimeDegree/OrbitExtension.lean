module

public import TopComb.EquivariantHopf.ManifoldClassification.Realization

/-!
# Extension of a map of a fixed set to an equivariant map

Let a finite group `G` act on a compact metrizable space `M`, and let `H` be the isotropy group of
all points of `M^H`; this holds if `H` is a maximal isotropy group. A map from `M^H` to the unit
sphere of `V^H` which commutes with the normalizer of `H` extends to an equivariant map from the
union of the translates of `M^H` to the unit sphere of `V`, and to `M` if
`dim M^K ≤ dim S(V^K)` for the isotropy groups `K`. This is the construction in the proof of
Theorem 5.8 in Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*
(p. 122).

* `TopComb.OrbitDegree.IsNormalizerEquiv`: maps of the fixed sets which commute with the normalizer;
* `TopComb.OrbitDegree.isNormalizerEquiv_fixedMap`: the maps given by equivariant maps;
* `TopComb.OrbitDegree.exists_extension_of_isNormalizerEquiv`: the extension.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TopologicalSpace

namespace TopComb.OrbitDegree

variable {G : Type*} [Group G] {M V : Type} [TopologicalSpace M] [MulAction G M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {H : Subgroup G}

variable (ρ) in
/-- **Equivariance for the Weyl group.** A map from `M^H` to the unit sphere of `V^H` commutes with
the elements of the normalizer of `H`. Since `H` acts trivially on both sets, this is equivariance
for the Weyl group `N(H)/H`. -/
def IsNormalizerEquiv (f : C(fixedSubMulAction H M, sphere (0 : fixedVec ρ H) 1)) : Prop :=
  ∀ n ∈ Subgroup.normalizer (H : Set G), ∀ x x' : fixedSubMulAction H M, (x' : M) = n • (x : M) →
    ((f x' : fixedVec ρ H) : V) = ρ n (f x : fixedVec ρ H)

/-- The map of the fixed sets which is given by an equivariant map commutes with the normalizer. -/
theorem isNormalizerEquiv_fixedMap {f : C(M, sphere (0 : V) 1)} (hf : IsEquiv ρ f) :
    IsNormalizerEquiv ρ (fixedMap H f hf) := fun n _ x x' h => by
  rw [coe_fixedMap, coe_fixedMap, h, hf]

variable [Finite G] [T2Space M] [CompactSpace M] [MetrizableSpace M] [ContinuousConstSMul G M]
  [FiniteDimensional ℝ V]

omit [CompactSpace M] in
/-- **Extension of a map of a fixed set.** Let `H` be the isotropy group of all points of `M^H`, and
let `dim M^K ≤ dim S(V^K)` for the isotropy groups `K`. Every map from `M^H` to the unit sphere of
`V^H` which commutes with the normalizer of `H` is the restriction of an equivariant map from `M` to
the unit sphere of `V`. -/
theorem exists_extension_of_isNormalizerEquiv [MulAction G (sphere (0 : V) 1)]
    [ContinuousConstSMul G (sphere (0 : V) 1)]
    (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
    (hH : ∀ x ∈ fixedSubMulAction H M, stabilizer G x = H)
    (hd : ∀ x : M, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    {f : C(fixedSubMulAction H M, sphere (0 : fixedVec ρ H) 1)} (hf : IsNormalizerEquiv ρ f) :
    ∃ (F : C(M, sphere (0 : V) 1)) (_ : IsEquiv ρ F),
      ∀ x : fixedSubMulAction H M, ((f x : fixedVec ρ H) : V) = F x := by
  classical
  -- the union of the translates of `M^H`
  let B (g : G) : Set M := {x | g⁻¹ • x ∈ fixedSubMulAction H M}
  let A : Set M := ⋃ g, B g
  have hB (g : G) : IsClosed (B g) := by
    have : B g = ⋂ k ∈ H, {x | k • g⁻¹ • x = g⁻¹ • x} := by
      ext x
      simp only [mem_iInter]
      rfl
    rw [this]
    exact isClosed_biInter fun k _ => isClosed_eq (by fun_prop) (by fun_prop)
  have hA (g : G) (x : M) (hx : x ∈ A) : g • x ∈ A := by
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨g * k, ?_⟩
    change (g * k)⁻¹ • g • x ∈ fixedSubMulAction H M
    rwa [mul_inv_rev, mul_smul, inv_smul_smul]
  let j : C(sphere (0 : fixedVec ρ H) 1, sphere (0 : V) 1) :=
    ⟨fun y => ⟨(y : fixedVec ρ H), mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp y.2)⟩,
      by fun_prop⟩
  -- the value at `x` is given by any translate which contains `x`
  have hwd (g k : G) (x : M) (hg : x ∈ B g) (hk : x ∈ B k) :
      g • j (f ⟨g⁻¹ • x, hg⟩) = k • j (f ⟨k⁻¹ • x, hk⟩) := by
    have h₀ : k⁻¹ • x = (k⁻¹ * g) • g⁻¹ • x := by rw [mul_smul, smul_inv_smul]
    have h₁ : k⁻¹ * g ∈ Subgroup.normalizer (H : Set G) := by
      have h₂ := stabilizer_smul_eq_stabilizer_map_conj (k⁻¹ * g) (g⁻¹ • x)
      rw [← h₀, hH _ hg, hH _ hk] at h₂
      refine Subgroup.mem_normalizer_iff.mpr fun h => ⟨fun hh => ?_, fun hh => ?_⟩
      · rw [h₂]
        exact ⟨h, hh, rfl⟩
      · rw [h₂] at hh
        obtain ⟨h', hh', he⟩ := hh
        have : h' = h := (MulAut.conj (k⁻¹ * g)).injective he
        exact this ▸ hh'
    refine Subtype.ext ?_
    rw [hρ, hρ]
    change ρ g (f _ : fixedVec ρ H) = ρ k (f _ : fixedVec ρ H)
    rw [hf _ h₁ ⟨g⁻¹ • x, hg⟩ ⟨k⁻¹ • x, hk⟩ h₀, ← rep_mul_apply, mul_inv_cancel_left]
  let c (x : A) : G := (mem_iUnion.mp x.2).choose
  have hc (x : A) : (x : M) ∈ B (c x) := (mem_iUnion.mp x.2).choose_spec
  let φ (x : A) : sphere (0 : V) 1 := c x • j (f ⟨(c x)⁻¹ • (x : M), hc x⟩)
  have hφ (g : G) (x : A) (hx : (x : M) ∈ B g) : φ x = g • j (f ⟨g⁻¹ • (x : M), hx⟩) :=
    hwd _ _ _ _ _
  have hφc : Continuous φ := by
    refine (locallyFinite_of_finite fun g : G => (Subtype.val ⁻¹' B g : Set A)).continuous
      (eq_univ_of_forall fun x => mem_iUnion.mpr ⟨c x, hc x⟩)
      (fun g => (hB g).preimage continuous_subtype_val) fun g => ?_
    rw [continuousOn_iff_continuous_domRestrict]
    have : (Subtype.val ⁻¹' B g : Set A).domRestrict φ =
        fun x : (Subtype.val ⁻¹' B g : Set A) => g • j (f ⟨g⁻¹ • ((x : A) : M), x.2⟩) :=
      funext fun x => hφ g x x.2
    rw [this]
    fun_prop
  obtain ⟨F, hF, hFφ⟩ := exists_equivariant_extension_unitSphere hρ (isClosed_iUnion_of_finite hB)
    hA (fun x _ => hd x) ⟨φ, hφc⟩ fun g x => by
      have hx : g • (x : M) ∈ B (g * c x) := by
        change (g * c x)⁻¹ • g • (x : M) ∈ fixedSubMulAction H M
        rw [mul_inv_rev, mul_smul, inv_smul_smul]
        exact hc x
      have h₁ : (⟨(g * c x)⁻¹ • g • (x : M), hx⟩ : fixedSubMulAction H M) =
          ⟨(c x)⁻¹ • (x : M), hc x⟩ :=
        Subtype.ext (show (g * c x)⁻¹ • g • (x : M) = (c x)⁻¹ • (x : M) by
          rw [mul_inv_rev, mul_smul, inv_smul_smul])
      change φ _ = g • φ x
      rw [hφ (g * c x) ⟨g • (x : M), hA g x x.2⟩ hx, h₁, mul_smul]
  refine ⟨F, fun g x => by rw [hF, hρ], fun x => ?_⟩
  have hx : (x : M) ∈ B 1 := by
    change (1 : G)⁻¹ • (x : M) ∈ fixedSubMulAction H M
    rw [inv_one, one_smul]
    exact x.2
  have h₁ : (⟨(1 : G)⁻¹ • (x : M), hx⟩ : fixedSubMulAction H M) = x :=
    Subtype.ext (show (1 : G)⁻¹ • (x : M) = x by rw [inv_one, one_smul])
  have h₂ := (hFφ ⟨x, mem_iUnion.mpr ⟨1, hx⟩⟩).trans (hφ 1 _ hx)
  rw [h₁, one_smul] at h₂
  exact (congrArg Subtype.val h₂).symm

end TopComb.OrbitDegree
