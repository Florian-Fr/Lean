module

public import TopComb.TransformationGroups.LocallySmoothOrbitTypes
public import TopComb.TransformationGroups.OneOrbitTypeSphereCompact

/-!
# Compact components of the set of nonprincipal orbits

Let a compact Lie group `G` act locally smoothly on a manifold `M` that is mod `p` acyclic for every
prime `p`, and let `C` be a compact component of the union of the nonprincipal orbits.

* `TopComb.IsTorusByPGroup.fixedPoints_eq_singleton_of_mem`: if `y ∈ C` is fixed by an extension `Q`
  of a `p`-group by a torus which is not conjugate into a principal isotropy group, then
  `M^Q = {y}`.
* `TopComb.exists_isMaximalTorus_le_stabilizer`: the isotropy groups at the points of `C` contain
  maximal tori of `G`.
* `TopComb.connectedComponentIn_nonprincipal_eq`: `C` is the orbit of each of its points under the
  identity component of `G`; in particular `C` lies in one orbit of `G`.

This is the first part of Theorem IV.7.3 of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972), p. 202.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti.Lie

open scoped Pointwise

namespace TopComb

universe u

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {M : Type u} [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
  {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  (hacyc : ∀ p, p.Prime → Cech.IsModCohomologyDisk p M ∅ 0) {x₀ : M}
  (hC : IsCompact (connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀))
include hG hM n hacyc hC

/-- **Fixed sets in a compact component are points** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Theorem IV.7.3 (p. 203)). Let `Q` be an extension of a `p`-group by
a torus that is not conjugate into the principal isotropy group `H`. If `Q` fixes a point `y` of a
compact component `C` of the union of the nonprincipal orbits, then `M^Q = {y}`: the connected set
`M^Q` lies in `C`. -/
theorem IsTorusByPGroup.fixedPoints_eq_singleton_of_mem {H : Subgroup G}
    (hH : IsPrincipalIsotropy G M H) {p : ℕ} (hp : p.Prime) {Q T : Subgroup G}
    (hQ : IsTorusByPGroup p Q T) (hQH : ∀ g : G, ¬Q.map (MulAut.conj g).toMonoidHom ≤ H) {y : M}
    (hy : y ∈ connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀)
    (hQy : Q ≤ stabilizer G y) : fixedPoints Q M = {y} := by
  have := Fact.mk hp
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have hyQ : y ∈ fixedPoints Q M := mem_fixedPoints_subgroup_iff.2 hQy
  have hsub : fixedPoints Q M ⊆ connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀ := by
    rw [connectedComponentIn_eq hy]
    exact (isPreconnected_of_isModCohomologyDisk hp (hQ.isModCohomologyDisk hG hM (n := n)
      (hacyc p hp))).subset_connectedComponentIn hyQ (fixedPoints_subset_nonprincipal hH hQH)
  have hcl : IsClosed (fixedPoints Q M) := by
    rw [fixedPoints, ofPred_forall]
    exact isClosed_iInter fun q => isClosed_eq (continuous_const_smul (q : G)) continuous_id
  exact hQ.fixedPoints_eq_singleton hG hM (n := n) hacyc hp (hC.of_isClosed_subset hcl hsub) hyQ

/-- **Isotropy groups in a compact component**: every point `y` of a compact component of the union
of the nonprincipal orbits is the only fixed point of some extension `Q` of a `p`-group by a
torus. -/
theorem exists_fixedPoints_eq_singleton {y : M}
    (hy : y ∈ connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀) :
    ∃ p, p.Prime ∧ ∃ Q T : Subgroup G, IsTorusByPGroup p Q T ∧ fixedPoints Q M = {y} := by
  have := hG.isTopologicalGroup
  have := Fact.mk Nat.prime_two
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have : ConnectedSpace M := Cech.IsModCohomologyDisk.connectedSpace 2 (hacyc 2 Nat.prime_two)
  have : PreconnectedSpace (orbitRel.Quotient G M) :=
    inferInstanceAs (PreconnectedSpace (Quotient (orbitRel G M)))
  obtain ⟨H, hH, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hG hM
  obtain ⟨p, hp, Q, T, hQ, hQy, hQH⟩ := exists_isTorusByPGroup_le_stabilizer hG hM (n := n) hacyc hH
    (connectedComponentIn_subset _ _ hy)
  exact ⟨p, hp, Q, T, hQ, hQ.fixedPoints_eq_singleton_of_mem hG hM (n := n) hacyc hC hH hp hQH hy
    hQy⟩

/-- **Isotropy groups of maximal rank** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem IV.7.3 (p. 202)). The isotropy groups at the points of a compact component of the union of
the nonprincipal orbits contain maximal tori of `G`. -/
theorem exists_isMaximalTorus_le_stabilizer {y : M}
    (hy : y ∈ connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀) :
    ∃ T' : Subgroup G, IsMaximalTorus T' ∧ T' ≤ stabilizer G y := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨p, hp, Q, T, hQ, hQy⟩ := exists_fixedPoints_eq_singleton hG hM (n := n) hacyc hC hy
  have := Fact.mk hp
  have := hQ.normal
  have := hQ.finite hp
  obtain ⟨T', hT'0, -, hdim⟩ := exists_isTorus_coveringDim_eq_lieRank hG ⊤
  have hT' : IsMaximalTorus T' := isMaximalTorusOf_top_iff.1
    ((isMaximalTorusOf_iff_coveringDim_eq hG (Subgroup.coe_top (G := G) ▸ isClosed_univ)).2
      ⟨hT'0, le_top, hdim⟩)
  -- Lemma IV.7.1: `g Q g⁻¹ ⊆ N(T')`
  obtain ⟨g, hg⟩ := exists_map_conj_le_normalizer hG hT' hQ.1 hQ.2.1 hQ.isPGroup
  set N := Subgroup.normalizer (T' : Set G)
  set Q₁ := Q.map (MulAut.conj g).toMonoidHom
  have hQ₁ := hQ.map_conj g
  have hT₁ : T.map (MulAut.conj g).toMonoidHom ≤ T' :=
    le_of_isTorus_of_le_normalizer hG hT' hQ₁.1 (hQ₁.2.1.trans hg)
  -- `Q₁ T'` is an extension of a `p`-group by `T'`
  have hTN : T' ≤ N := Subgroup.le_normalizer
  have hR : IsTorusByPGroup p (Q₁ ⊔ T') T' := by
    refine ⟨hT'.isTorus, le_sup_right, sup_le hg hTN, ?_⟩
    have : (T'.subgroupOf N).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hTN).2 le_rfl
    have h1 : T'.relIndex (Q₁ ⊔ T') = T'.relIndex Q₁ := by
      rw [← Subgroup.relIndex_subgroupOf (sup_le hg hTN), Subgroup.subgroupOf_sup hg hTN,
        Subgroup.relIndex_sup_right, Subgroup.relIndex_subgroupOf hg]
    obtain ⟨k, hk⟩ := hQ₁.2.2.2
    have h2 : T'.relIndex Q₁ ∣ p ^ k := by
      rw [← Subgroup.inf_relIndex_right, ← hk]
      exact Subgroup.relIndex_dvd_of_le_left (L := Q₁) (le_inf hT₁ hQ₁.2.1)
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 h2
    exact ⟨j, h1.trans hj⟩
  -- a point `w` of `M^{Q₁ T'}`; then `g⁻¹ w ∈ M^Q = {y}`
  obtain ⟨⟨w, hw⟩⟩ := Cech.nonempty_of_isModCohomologyDisk
    (hR.isModCohomologyDisk hG hM (n := n) (hacyc p hp))
  have hwQ₁ : Q₁ ≤ stabilizer G w := le_sup_left.trans (mem_fixedPoints_subgroup_iff.1 hw)
  have hwT' : T' ≤ stabilizer G w := le_sup_right.trans (mem_fixedPoints_subgroup_iff.1 hw)
  have hz : g⁻¹ • w = y := by
    have hz : Q ≤ stabilizer G (g⁻¹ • w) := by
      rw [stabilizer_smul_eq_stabilizer_map_conj]
      have := Subgroup.map_mono (f := (MulAut.conj g⁻¹).toMonoidHom) hwQ₁
      rwa [map_conj_map_conj, inv_mul_cancel, map_conj_one] at this
    exact hQy.subset (mem_fixedPoints_subgroup_iff.2 hz)
  refine ⟨T'.map (MulAut.conj g⁻¹).toMonoidHom, isMaximalTorusOf_top_iff.1 ?_, ?_⟩
  · have := (isMaximalTorusOf_top_iff.2 hT').map_conj g⁻¹
    rwa [Subgroup.map_top_of_surjective _ (MulAut.conj g⁻¹).surjective] at this
  · rw [← hz, stabilizer_smul_eq_stabilizer_map_conj]
    exact Subgroup.map_mono hwT'

/-- **Ranks in a compact component** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem IV.7.3 (p. 202)): `rank G_y = rank G` for the points `y` of a compact component of the union
of the nonprincipal orbits. -/
theorem lieRank_stabilizer_eq {y : M}
    (hy : y ∈ connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀) :
    lieRank (stabilizer G y) = lieRank (⊤ : Subgroup G) := by
  obtain ⟨T', hT', hle⟩ := exists_isMaximalTorus_le_stabilizer hG hM (n := n) hacyc hC hy
  refine le_antisymm (lieRank_mono hG le_top) ?_
  have h1 := coveringDim_le_lieRank hG hT'.isTorus hle
  rw [(isMaximalTorusOf_top_iff.2 hT').coveringDim_eq_lieRank hG
    (Subgroup.coe_top (G := G) ▸ isClosed_univ)] at h1
  exact_mod_cast h1

/-- **Points of smallest type are isolated modulo `G`.** Let `S` be a slice at a point `x` of the
compact component `C`, and suppose that `G_x` has the smallest type among the points of `C`. Then
`C ∩ G(S) ⊆ G(x)`, more precisely `g • s ∈ C` implies `s = x` for `g ∈ G` and `s ∈ S`. -/
theorem eq_of_smul_mem_connectedComponentIn {x : M}
    (hx : x ∈ connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀)
    (hmin : ∀ z ∈ connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀,
      orbitTypeOf G z ≤ orbitTypeOf G x → orbitTypeOf G x ≤ orbitTypeOf G z) {S : Set M}
    (hS : IsSlice G x S) {g : G} {s : M} (hs : s ∈ S)
    (hgs : g • s ∈ connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀) : s = x := by
  have := hG.isTopologicalGroup
  have hle : stabilizer G s ≤ stabilizer G x := fun k hk =>
    hS.mem_stabilizer hs (by rw [show k • s = s from hk]; exact hs)
  have h1 := orbitType_mk_mono hle
  have h2 := hmin _ hgs (by rw [orbitTypeOf_smul]; exact h1)
  rw [orbitTypeOf_smul] at h2
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1
    (orbitType_mk_eq_of_le_of_le (isClosed_stabilizer_of_continuousSMul s) h1 h2).symm
  have heq := eq_of_le_of_map_conj_eq (isClosed_stabilizer_of_continuousSMul s) hle ha
  obtain ⟨-, -, Q, T, -, hQx⟩ := exists_fixedPoints_eq_singleton hG hM (n := n) hacyc hC hx
  refine hQx.subset (mem_fixedPoints_subgroup_iff.2 ?_)
  rw [← heq]
  exact mem_fixedPoints_subgroup_iff.1 (hQx.symm.subset rfl)

/-- **A compact component is an orbit of the identity component** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem IV.7.3 (p. 202)). Let `C` be a compact component of the union of the
nonprincipal orbits. Then `C = G₀(x)` for every `x ∈ C`, where `G₀` is the identity component of
`G`. -/
theorem connectedComponentIn_nonprincipal_eq {x : M}
    (hx : x ∈ connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀) :
    connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀ =
      (fun g : G => g • x) '' connectedComponent (1 : G) := by
  have := hG.isTopologicalGroup
  set C := connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀ with hCdef
  have hG₀ : IsOpen (connectedComponent (1 : G)) := by
    have := locallyConnectedSpace_of_isFiniteDimRealLieGroup hG
    exact isOpen_connectedComponent
  -- orbits of `G₀` through points of `C` lie in `C`
  have hsub : ∀ y ∈ C, (fun g : G => g • y) '' connectedComponent (1 : G) ⊆ C := fun y hy => by
    rw [hCdef, connectedComponentIn_eq hy]
    refine (isPreconnected_connectedComponent.image _
      (continuous_id.smul continuous_const).continuousOn).subset_connectedComponentIn
        ⟨1, mem_connectedComponent, one_smul _ _⟩ ?_
    rintro _ ⟨g, -, rfl⟩ h
    exact connectedComponentIn_subset _ _ hy ((isPrincipalOrbit_smul_iff g).1 h)
  -- a point `y` of `C` of smallest type
  obtain ⟨y, hyC, hy⟩ := Set.Finite.exists_minimalFor' (orbitTypeOf G) C
    (hM.finite_image_orbitTypeOf hG hC) ⟨x, hx⟩
  suffices h : C ⊆ (fun g : G => g • y) '' connectedComponent (1 : G) by
    refine (hsub x hx).antisymm' fun z hz => ?_
    obtain ⟨a, ha, rfl⟩ := h hx
    obtain ⟨b, hb, rfl⟩ := h hz
    have ha' : a ∈ Subgroup.connectedComponentOfOne G := ha
    have hb' : b ∈ Subgroup.connectedComponentOfOne G := hb
    exact ⟨b * a⁻¹, mul_mem hb' (inv_mem ha'), by
      change (b * a⁻¹) • a • y = b • y
      rw [smul_smul, inv_mul_cancel_right]⟩
  obtain ⟨S, hS⟩ := hM y
  have hSo : IsOpen (connectedComponent (1 : G) • S) := hS.1.isOpen_smul hG₀
  have hK : IsClosed ((fun g : G => g • y) '' connectedComponent (1 : G)) :=
    (isClosed_connectedComponent.isCompact.image (continuous_id.smul continuous_const)).isClosed
  have hinter : ∀ z ∈ C, z ∈ connectedComponent (1 : G) • S →
      z ∈ (fun g : G => g • y) '' connectedComponent (1 : G) := by
    rintro _ hz ⟨g, hg, s, hs, rfl⟩
    have := eq_of_smul_mem_connectedComponentIn hG hM (n := n) hacyc hC hyC
      (fun w hw h => hy hw h) hS.1 hs hz
    exact ⟨g, hg, by rw [this]⟩
  by_contra hne
  obtain ⟨z, hz, hzn⟩ := not_subset.1 hne
  obtain ⟨w, hw, hw1, hw2⟩ := isPreconnected_connectedComponentIn (α := M) _ _ hSo hK.isOpen_compl
    (fun w hw => by
      by_cases h : w ∈ connectedComponent (1 : G) • S
      · exact Or.inl h
      · refine Or.inr fun ⟨g, hg, hgy⟩ => h ⟨g, hg, y, hS.1.mem, hgy⟩)
    ⟨y, hyC, 1, mem_connectedComponent, y, hS.1.mem, one_smul _ _⟩ ⟨z, hz, hzn⟩
  exact hw2 (hinter w hw hw1)

/-- **A compact component lies in one orbit** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem IV.7.3 (p. 202)). If moreover `G` is connected, the component is the orbit. -/
theorem connectedComponentIn_nonprincipal_subset_orbit {x : M}
    (hx : x ∈ connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀) :
    connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀ ⊆ orbit G x ∧
      (ConnectedSpace G → connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀ = orbit G x) := by
  rw [connectedComponentIn_nonprincipal_eq hG hM (n := n) hacyc hC hx]
  refine ⟨?_, fun _ => ?_⟩
  · rintro _ ⟨g, -, rfl⟩
    exact mem_orbit x g
  · rw [PreconnectedSpace.connectedComponent_eq_univ, image_univ]
    rfl

end TopComb
