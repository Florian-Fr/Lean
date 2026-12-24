module

public import TopComb.TransformationGroups.ExercisesIVTorusExtensions

/-!
# A compact set meeting every component of `B ∪ E`: Exercise IV.6

Bredon, *Introduction to Compact Transformation Groups*, Exercise IV.6 (p. 222): for a compact Lie
group `G` acting locally smoothly on a connected orientable manifold `M` of finite type, some
compact set meets every component of the set `B ∪ E` of points on nonprincipal orbits, and these
components are finitely many.

* `exists_isTorusByPGroup_le_stabilizer_of_preconnected`: for `M/G` connected, every nonprincipal
  isotropy group `G_y` contains an extension `Q` of a `p`-group by a torus, no conjugate of which
  lies in the principal isotropy group `H`. As in the proof of Theorem IV.7.2, `y` is carried along
  its orbit into `X₀^T`, `T` a maximal torus of `H` (Theorem IV.5.2), keeping `H ⊆ G_y`.
* `exists_isOpen_inter_nonprincipal_subset_connectedComponentIn`: the components of `B ∪ E` are
  open in `B ∪ E`. In a linear slice at `y` the isotropy groups are constant along the rays from
  `y`, so the points of `B ∪ E` near `y` are joined to `y` within `B ∪ E`.
* `exists_isCompact_inter_connectedComponentIn_nonprincipal_nonempty`: the compact set `K` of
  Theorem IV.10.4 meets every component of `B ∪ E`, since `y ∈ M^Q ⊆ B ∪ E` and every component
  of `M^Q` meets `K` (`IsTorusByPGroup.inter_connectedComponentIn_fixedPoints_nonempty`).
* `finite_image_connectedComponentIn_nonprincipal`: the components of `B ∪ E` are finitely many.
* `setOf_isSingularOrbit_or_isExceptionalOrbit_eq`: `B ∪ E` is the set of points on nonprincipal
  orbits.
-/

@[expose] public section

noncomputable section

open Set MulAction TauCeti.Lie

open scoped Pointwise

namespace TopComb

/-! ### Nonprincipal isotropy groups -/

section Isotropy

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {M : Type*} [TopologicalSpace M] [T2Space M]
  [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
  [PreconnectedSpace (orbitRel.Quotient G M)]
include hG hM

/-- **Nonprincipal isotropy groups containing a principal one** (Bredon, *Introduction to
Compact Transformation Groups*, proof of Theorem IV.7.2, p. 202). Let `H` be a principal isotropy
group with maximal torus `T`, and `y` a point on a nonprincipal orbit with `H ⊆ G_y`, lying in
`X₀^T` if `G_y` and `H` have the same rank. Then `G_y` contains an extension `Q` of a `p`-group
by a torus, for some prime `p`, no conjugate of which lies in `H`. -/
theorem exists_isTorusByPGroup_of_mem_principalFixedComponents {H T : Subgroup G}
    (hH : IsPrincipalIsotropy G M H) (hTHm : IsMaximalTorusOf H T) {y : M}
    (hy : ¬IsPrincipalOrbit G y) (hHy : H ≤ stabilizer G y)
    (hyX : lieRank (stabilizer G y) = lieRank H → y ∈ principalFixedComponents G H T M) :
    ∃ p, p.Prime ∧ ∃ Q S : Subgroup G, IsTorusByPGroup p Q S ∧ Q ≤ stabilizer G y ∧
      ∀ g : G, ¬Q.map (MulAut.conj g).toMonoidHom ≤ H := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  set K := stabilizer G y
  have hKc : IsClosed (K : Set G) := isClosed_stabilizer_of_continuousSMul y
  have hHc : IsClosed (H : Set G) := hH.isClosed
  by_cases hr : lieRank H < lieRank K
  · -- a maximal torus of `G_y` is not conjugate into `H`
    obtain ⟨S, hS, hSK, hdim⟩ := exists_isTorus_coveringDim_eq_lieRank hG K
    refine ⟨2, Nat.prime_two, S, S, isTorusByPGroup_self hS, hSK, fun g hg => ?_⟩
    have h1 := coveringDim_le_lieRank hG (hS.map _ (continuous_conj_toMonoidHom g)) hg
    rw [coveringDim_map_conj hG, hdim] at h1
    have : lieRank K ≤ lieRank H := by exact_mod_cast h1
    omega
  -- `T` is a maximal torus of `G_y`
  have hrK : lieRank K = lieRank H := le_antisymm (not_lt.1 hr) (lieRank_mono hG hHy)
  obtain ⟨hT, hTH, hdim⟩ := (isMaximalTorusOf_iff_coveringDim_eq hG hHc).1 hTHm
  have hTKm : IsMaximalTorusOf K T :=
    (isMaximalTorusOf_iff_coveringDim_eq hG hKc).2 ⟨hT, hTH.trans hHy, hdim.trans (by rw [hrK])⟩
  set N := Subgroup.normalizer (T : Set G)
  have hfin := hTKm.relIndex_inf_normalizer_ne_zero hG hKc
  -- Theorem IV.5.2: `N(T) ∩ G_y ≠ N(T) ∩ H`
  have hne : ¬K ⊓ N ≤ H ⊓ N := by
    intro hle
    let y' : principalFixedComponents G H T M := ⟨y, hyX hrK⟩
    have hstab : stabilizer N y' = H.subgroupOf N := by
      rw [SubMulAction.stabilizer_of_subMul, stabilizer_subgroup_eq_subgroupOf]
      ext m
      simp only [Subgroup.mem_subgroupOf]
      exact ⟨fun h => (hle ⟨h, m.2⟩).1, fun h => hHy h⟩
    have hyN : IsPrincipalOrbit N y' := by
      unfold IsPrincipalOrbit
      rw [hstab]
      exact isPrincipalIsotropy_principalFixedComponents hG hM hH hTHm
    exact hy ((isPrincipalOrbit_normalizer_iff hG hM hH hTHm y').1 hyN)
  -- a subgroup `Q/T` of `(N(T) ∩ G_y)/T` of order `pᵏ`, `pᵏ ∤ [N(T) ∩ H : T]`
  obtain ⟨p, k, hp, Q, hTQ, hQL, hk, hndvd⟩ := exists_relIndex_eq_pow_not_dvd
    (le_inf hTH Subgroup.le_normalizer) (inf_le_inf_right N hHy) inf_le_right hfin hne
  refine ⟨p, hp, Q, T, ⟨hT, hTQ, hQL.trans inf_le_right, k, hk⟩, hQL.trans inf_le_left,
    fun g hg => ?_⟩
  -- move `g T g⁻¹ ⊆ H` back to `T` inside `H`
  have hT1 : T.map (MulAut.conj g).toMonoidHom ≤ H := (Subgroup.map_mono hTQ).trans hg
  obtain ⟨h, hh, hhT⟩ := hTHm.exists_mem_map_conj_le hG hHc
    (hT.map _ (continuous_conj_toMonoidHom g)) hT1
  rw [map_conj_map_conj] at hhT
  have heq : T = T.map (MulAut.conj (h * g)).toMonoidHom :=
    eq_of_le_of_map_conj_eq (isClosed_map_conj hT.isClosed _) hhT rfl
  have hc : h * g ∈ N := mem_normalizer_of_map_conj_eq heq.symm
  have hQ2H : Q.map (MulAut.conj (h * g)).toMonoidHom ≤ H := by
    rw [← map_conj_map_conj]
    calc _ ≤ H.map (MulAut.conj h).toMonoidHom := Subgroup.map_mono hg
      _ = H := map_conj_eq_self_of_mem hh
  have hQ2N : Q.map (MulAut.conj (h * g)).toMonoidHom ≤ N := by
    rintro _ ⟨q, hq, rfl⟩
    show h * g * q * (h * g)⁻¹ ∈ N
    exact N.mul_mem (N.mul_mem hc (hQL hq).2) (N.inv_mem hc)
  have hTQ2 : T ≤ Q.map (MulAut.conj (h * g)).toMonoidHom := heq.le.trans (Subgroup.map_mono hTQ)
  have hrel : T.relIndex (Q.map (MulAut.conj (h * g)).toMonoidHom) = p ^ k := by
    conv_lhs => rw [heq]
    rw [Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj (h * g)).injective, hk]
  have hdvd : T.relIndex (Q.map (MulAut.conj (h * g)).toMonoidHom) ∣ T.relIndex (H ⊓ N) :=
    Dvd.intro _ (Subgroup.relIndex_mul_relIndex T _ _ hTQ2 (le_inf hQ2H hQ2N))
  exact hndvd (hrel ▸ hdvd)

omit [TopologicalSpace G] [CompactSpace G] [TopologicalSpace M] [T2Space M]
  [ContinuousSMul G M] [PreconnectedSpace (orbitRel.Quotient G M)] hG hM in
/-- If `H ⊆ G_x` after conjugation by `c`, then `H ⊆ G_{c⁻¹ x}`. -/
theorem le_stabilizer_inv_smul_of_map_conj_le {H : Subgroup G} {x : M} {c : G}
    (h : H.map (MulAut.conj c).toMonoidHom ≤ stabilizer G x) : H ≤ stabilizer G (c⁻¹ • x) := by
  rw [stabilizer_smul_eq_stabilizer_map_conj]
  have := Subgroup.map_mono (f := (MulAut.conj c⁻¹).toMonoidHom) h
  rwa [map_conj_map_conj, inv_mul_cancel, map_conj_one] at this

/-- **Nonprincipal isotropy groups** (Bredon, *Introduction to Compact Transformation Groups*,
proof of Theorem IV.7.2, p. 202). Let `M/G` be connected, `H` a principal isotropy group and `y`
a point on a nonprincipal orbit. Then `G_y` contains an extension `Q` of a `p`-group by a torus,
for some prime `p`, no conjugate of which lies in `H`; hence every point of `M^Q` lies on a
nonprincipal orbit (`fixedPoints_subset_nonprincipal`). -/
theorem exists_isTorusByPGroup_le_stabilizer_of_preconnected {H : Subgroup G}
    (hH : IsPrincipalIsotropy G M H) {y : M} (hy : ¬IsPrincipalOrbit G y) :
    ∃ p, p.Prime ∧ ∃ Q S : Subgroup G, IsTorusByPGroup p Q S ∧ Q ≤ stabilizer G y ∧
      ∀ g : G, ¬Q.map (MulAut.conj g).toMonoidHom ≤ H := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have hHc : IsClosed (H : Set G) := hH.isClosed
  obtain ⟨T, hT, hTH, hdim⟩ := exists_isTorus_coveringDim_eq_lieRank hG H
  have hTHm : IsMaximalTorusOf H T :=
    (isMaximalTorusOf_iff_coveringDim_eq hG hHc).2 ⟨hT, hTH, hdim⟩
  -- a point `a y` of the orbit of `y` with `H ⊆ G_{a y}`, in `X₀^T` if the ranks agree
  suffices h : ∃ a : G, H ≤ stabilizer G (a • y) ∧
      (lieRank (stabilizer G (a • y)) = lieRank H → a • y ∈ principalFixedComponents G H T M) by
    obtain ⟨a, haH, haX⟩ := h
    obtain ⟨p, hp, Q, S, hQ, hQy, hQH⟩ :=
      exists_isTorusByPGroup_of_mem_principalFixedComponents hG hM hH hTHm
        (fun h => hy ((isPrincipalOrbit_smul_iff a).1 h)) haH haX
    refine ⟨p, hp, Q.map (MulAut.conj a⁻¹).toMonoidHom, S.map (MulAut.conj a⁻¹).toMonoidHom,
      hQ.map_conj a⁻¹, ?_, fun g hg => hQH (g * a⁻¹) ?_⟩
    · rw [stabilizer_smul_eq_stabilizer_map_conj] at hQy
      have := Subgroup.map_mono (f := (MulAut.conj a⁻¹).toMonoidHom) hQy
      rwa [map_conj_map_conj, inv_mul_cancel, map_conj_one] at this
    · rwa [map_conj_map_conj] at hg
  -- the orbit of `y` meets `X₀^T` (Theorem IV.5.2)
  obtain ⟨q, hq⟩ := fixedOrbitMap_surjective hG hM hH hTHm (Quotient.mk _ y)
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  obtain ⟨b, hb⟩ : ∃ b : G, b • y = (x : M) := Quotient.exact hq
  set K := stabilizer G (x : M)
  have hKc : IsClosed (K : Set G) := isClosed_stabilizer_of_continuousSMul _
  obtain ⟨g₁, hg₁⟩ := hH.2 x
  by_cases hr : lieRank K = lieRank H
  · -- `T` and `g₁ T g₁⁻¹` are maximal tori of `G_x`; conjugate the second onto the first
    have hTK : T ≤ K := fun t ht => x.2.1 t ht
    have hTKm : IsMaximalTorusOf K T :=
      (isMaximalTorusOf_iff_coveringDim_eq hG hKc).2 ⟨hT, hTK, hdim.trans (by rw [hr])⟩
    obtain ⟨k, hk, hkT⟩ := hTKm.exists_mem_map_conj_le hG hKc
      (hT.map _ (continuous_conj_toMonoidHom g₁)) ((Subgroup.map_mono hTH).trans hg₁)
    rw [map_conj_map_conj] at hkT
    have heq : T = T.map (MulAut.conj (k * g₁)).toMonoidHom :=
      eq_of_le_of_map_conj_eq (isClosed_map_conj hT.isClosed _) hkT rfl
    have hc : k * g₁ ∈ Subgroup.normalizer (T : Set G) := mem_normalizer_of_map_conj_eq heq.symm
    have hHc' : H.map (MulAut.conj (k * g₁)).toMonoidHom ≤ K := by
      rw [← map_conj_map_conj]
      calc _ ≤ K.map (MulAut.conj k).toMonoidHom := Subgroup.map_mono hg₁
        _ = K := map_conj_eq_self_of_mem hk
    refine ⟨(k * g₁)⁻¹ * b, ?_, fun _ => ?_⟩ <;> rw [mul_smul, hb]
    · exact le_stabilizer_inv_smul_of_map_conj_le hHc'
    · exact (principalFixedComponents G H T M).smul_mem
        (⟨(k * g₁)⁻¹, Subgroup.inv_mem _ hc⟩ : Subgroup.normalizer (T : Set G)) x.2
  · refine ⟨g₁⁻¹ * b, ?_, fun h => absurd ?_ hr⟩ <;> rw [mul_smul, hb] at *
    · exact le_stabilizer_inv_smul_of_map_conj_le hg₁
    · rwa [stabilizer_smul_eq_stabilizer_map_conj, lieRank_map_conj hG] at h

/-- **`B ∪ E` is the set of points on nonprincipal orbits** when `M/G` is connected (Bredon,
*Introduction to Compact Transformation Groups*, p. 181). -/
theorem setOf_isSingularOrbit_or_isExceptionalOrbit_eq :
    {x : M | IsSingularOrbit G x ∨ IsExceptionalOrbit G x} = {x : M | ¬IsPrincipalOrbit G x} := by
  have := hG.isTopologicalGroup
  ext x
  have : Nonempty M := ⟨x⟩
  obtain ⟨H, hH, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hG hM
  exact isSingularOrbit_or_isExceptionalOrbit_iff hH

end Isotropy

/-! ### The components of `B ∪ E` are open in `B ∪ E` -/

section Local

variable {G : Type*} [Group G] [TopologicalSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {M : Type*} [TopologicalSpace M]
  [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
include hG hM

/-- **The components of `B ∪ E` are open in `B ∪ E`**: a point `y` on a nonprincipal orbit has an
open neighborhood `W` whose points on nonprincipal orbits lie in the component of `y` in `B ∪ E`.
In a linear slice `S ≅ ℝᵐ` at `y`, `e(y) = 0`, the isotropy groups are constant along the rays
`t ↦ t v`, `t > 0`; `W = G₀ S`. -/
theorem exists_isOpen_inter_nonprincipal_subset_connectedComponentIn {y : M}
    (hy : ¬IsPrincipalOrbit G y) :
    ∃ W : Set M, IsOpen W ∧ y ∈ W ∧ W ∩ {z | ¬IsPrincipalOrbit G z} ⊆
      connectedComponentIn {z | ¬IsPrincipalOrbit G z} y := by
  have := hG.isTopologicalGroup
  set Y := {z : M | ¬IsPrincipalOrbit G z}
  have hYsmul : ∀ (g : G) (z : M), g • z ∈ Y ↔ z ∈ Y := fun g z =>
    not_congr (isPrincipalOrbit_smul_iff g)
  obtain ⟨S, hS⟩ := hM y
  obtain ⟨m, ρ, e, -, he, hy0⟩ := hS.exists_zero
  have key : ∀ (h : stabilizer G y) (u : EuclideanSpace ℝ (Fin m)),
      (h : G) • (e.symm u : M) = e.symm u ↔ orthogonalOp ρ h u = u := fun h u => by
    rw [← he]
    exact ⟨fun h' => e.symm.injective (Subtype.ext h'), fun h' => by rw [h']⟩
  have hmem : ∀ (g : G) (u : EuclideanSpace ℝ (Fin m)),
      g ∈ stabilizer G (e.symm u : M) → g ∈ stabilizer G y := fun g u hu =>
    hS.1.mem_stabilizer (e.symm u).2 (by rw [mem_stabilizer_iff.1 hu]; exact (e.symm u).2)
  -- the isotropy groups are constant along rays
  have hstab : ∀ (v : EuclideanSpace ℝ (Fin m)) (t : ℝ), t ≠ 0 →
      stabilizer G (e.symm (t • v) : M) = stabilizer G (e.symm v : M) := fun v t ht => by
    ext g
    constructor
    · intro hg
      have hgy := hmem g _ hg
      have h1 := (key ⟨g, hgy⟩ _).1 hg
      rw [map_smul] at h1
      exact (key ⟨g, hgy⟩ v).2 (smul_right_injective _ ht h1)
    · intro hg
      have hgy := hmem g _ hg
      exact (key ⟨g, hgy⟩ _).2 (by rw [map_smul, (key ⟨g, hgy⟩ v).1 hg])
  have hG₀ : IsOpen (connectedComponent (1 : G)) := hG.isOpen_connectedComponent 1
  refine ⟨connectedComponent (1 : G) • S, hS.1.isOpen_smul hG₀,
    ⟨1, mem_connectedComponent, y, hS.1.mem, one_smul G y⟩, ?_⟩
  rintro _ ⟨⟨g, hg, s, hs, rfl⟩, hz⟩
  have hsY : s ∈ Y := (hYsmul g s).1 hz
  -- the segment from `y` to `s` in the slice
  set v := e ⟨s, hs⟩
  let γ : ℝ → M := fun t => (e.symm (t • v) : M)
  have hγ : Continuous γ := continuous_subtype_val.comp (e.symm.continuous.comp
    (continuous_id.smul continuous_const))
  have hγ0 : γ 0 = y := by
    simp only [γ, zero_smul, ← hy0, Homeomorph.symm_apply_apply]
  have hγ1 : γ 1 = s := by
    simp only [γ, one_smul, v, Homeomorph.symm_apply_apply]
  have hA : γ '' Icc 0 1 ⊆ Y := by
    rintro _ ⟨t, -, rfl⟩
    rcases eq_or_ne t 0 with rfl | ht
    · rw [hγ0]
      exact hy
    · change ¬IsPrincipalOrbit G (e.symm (t • v) : M)
      unfold IsPrincipalOrbit
      rw [hstab v t ht]
      have : (e.symm v : M) = s := by simp [v]
      rw [this]
      exact hsY
  have hApre : IsPreconnected (γ '' Icc 0 1) := isPreconnected_Icc.image γ hγ.continuousOn
  -- the orbit of `y` under the identity component
  set C := (fun g' : G => g' • y) '' connectedComponent (1 : G)
  have hCpre : IsPreconnected C :=
    isPreconnected_connectedComponent.image _ (continuous_id.smul continuous_const).continuousOn
  have hCY : C ⊆ Y := by
    rintro _ ⟨g', -, rfl⟩
    exact (hYsmul g' y).2 hy
  set B := (fun z => g • z) '' (γ '' Icc 0 1)
  have hBpre : IsPreconnected B :=
    hApre.image _ (continuous_const_smul g).continuousOn
  have hBY : B ⊆ Y := by
    rintro _ ⟨z, hzA, rfl⟩
    exact (hYsmul g z).2 (hA hzA)
  have hgy : g • y ∈ C ∩ B :=
    ⟨⟨g, hg, rfl⟩, γ 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, by rw [hγ0]⟩
  have hU := hCpre.union (g • y) hgy.1 hgy.2 hBpre
  refine hU.subset_connectedComponentIn (Or.inl ⟨1, mem_connectedComponent, one_smul G y⟩)
    (union_subset hCY hBY) (Or.inr ⟨γ 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ?_⟩)
  rw [hγ1]

end Local

/-! ### Exercise IV.6 -/

section Exercise

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] {n : ℕ}
  (hMe : Cech.IsLocallyEuclidean n M) (ho : Cech.IsOrientable ℤ n M)
  (hft : Cech.IsFiniteType M) {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [MulAction G M] [ContinuousSMul G M]
  (hM : IsLocallySmooth G M) [PreconnectedSpace M]
include hMe ho hft hG hM

/-- **A compact set meeting every component of `B ∪ E`** (Bredon, *Introduction to Compact
Transformation Groups*, Exercise IV.6, p. 222). Let a compact Lie group `G` act locally smoothly
on a connected orientable manifold `M` of finite type. Then some compact set `K ⊆ M` meets every
component of the set `B ∪ E` of points on nonprincipal orbits. -/
theorem exists_isCompact_inter_connectedComponentIn_nonprincipal_nonempty :
    ∃ K : Set M, IsCompact K ∧ ∀ y : M, ¬IsPrincipalOrbit G y →
      (K ∩ connectedComponentIn {z : M | ¬IsPrincipalOrbit G z} y).Nonempty := by
  obtain ⟨K, hK, hP⟩ :=
    exists_isCompact_inter_connectedComponentIn_fixedPoints_nonempty hMe ho hft hG hM
  refine ⟨K, hK, fun y hy => ?_⟩
  have : PreconnectedSpace (orbitRel.Quotient G M) := ⟨by
    have : range (Quotient.mk (orbitRel G M)) = univ :=
      eq_univ_of_forall fun q => Quotient.exists_rep q
    rw [← this, ← image_univ]
    exact isPreconnected_univ.image _ continuous_quotient_mk'.continuousOn⟩
  have : Nonempty M := ⟨y⟩
  obtain ⟨H, hH, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hG hM
  obtain ⟨p, hp, Q, T, hQ, hQy, hQH⟩ :=
    exists_isTorusByPGroup_le_stabilizer_of_preconnected hG hM hH hy
  obtain ⟨k, hkK, hkC⟩ := hQ.inter_connectedComponentIn_fixedPoints_nonempty hMe ho hft hG hM
    hP hp y (mem_fixedPoints_subgroup_iff.2 hQy)
  exact ⟨k, hkK, isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (mem_fixedPoints_subgroup_iff.2 hQy))
    ((connectedComponentIn_subset _ _).trans (fixedPoints_subset_nonprincipal hH hQH)) hkC⟩

/-- **The components of `B ∪ E` are finitely many** (Bredon, *Introduction to Compact
Transformation Groups*, Exercise IV.6, p. 222). Let a compact Lie group `G` act locally smoothly
on a connected orientable manifold `M` of finite type. Then the set `B ∪ E` of points on
nonprincipal orbits has only finitely many components. -/
theorem finite_image_connectedComponentIn_nonprincipal :
    ((fun y => connectedComponentIn {z : M | ¬IsPrincipalOrbit G z} y) ''
      {z : M | ¬IsPrincipalOrbit G z}).Finite := by
  have := hG.isTopologicalGroup
  set Y := {z : M | ¬IsPrincipalOrbit G z}
  obtain ⟨K, hK, hKY⟩ :=
    exists_isCompact_inter_connectedComponentIn_nonprincipal_nonempty hMe ho hft hG hM
  rcases isEmpty_or_nonempty M with hM0 | hM0
  · rw [Set.eq_empty_of_isEmpty Y, image_empty]
    exact finite_empty
  have : PreconnectedSpace (orbitRel.Quotient G M) := ⟨by
    have : range (Quotient.mk (orbitRel G M)) = univ :=
      eq_univ_of_forall fun q => Quotient.exists_rep q
    rw [← this, ← image_univ]
    exact isPreconnected_univ.image _ continuous_quotient_mk'.continuousOn⟩
  obtain ⟨H, hH, hHo, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hG hM
  have hYc : IsClosed Y := by
    have : Y = (pointsOfType G H : Set M)ᶜ := by
      ext z
      simp only [Y, mem_ofPred_eq, mem_compl_iff]
      exact not_congr (isPrincipalOrbit_iff_mem_pointsOfType hH)
    rw [this]
    exact hHo.isClosed_compl
  choose W hWo hyW hWY using fun y : Y =>
    exists_isOpen_inter_nonprincipal_subset_connectedComponentIn hG hM y.2
  obtain ⟨t, ht⟩ := (hK.inter_right hYc).elim_finite_subcover (fun y : Y => W y) hWo
    fun k hk => mem_iUnion.2 ⟨⟨k, hk.2⟩, hyW _⟩
  refine (t.finite_toSet.image fun y : Y => connectedComponentIn Y y).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨k, hkK, hkC⟩ := hKY y hy
  have hkY : k ∈ Y := connectedComponentIn_subset _ _ hkC
  obtain ⟨z, hzt, hkz⟩ := mem_iUnion₂.1 (ht ⟨hkK, hkY⟩)
  refine ⟨z, hzt, ?_⟩
  change connectedComponentIn Y z = connectedComponentIn Y y
  rw [connectedComponentIn_eq hkC, connectedComponentIn_eq (hWY z ⟨hkz, hkY⟩)]

end Exercise

end TopComb
