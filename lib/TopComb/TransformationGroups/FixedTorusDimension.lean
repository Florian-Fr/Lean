module

public import TopComb.TransformationGroups.FixedTorusLocal

/-!
# The dimension of the fixed set of a maximal torus

Theorem IV.5.3 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972, p. 194): for a locally smooth action of a compact Lie group `G` on an `n`-manifold `M` with
principal isotropy group `H` and maximal torus `T` of `G`,
`dim M^T ≤ n - dim G/H - (rank G - rank H)`. Dimensions are covering dimensions, the rank is
`lieRank`, and the inequality is stated additively in `WithBot ℕ∞`:
`dim M^T + dim G/H + rank G ≤ n + rank H` (for `M^T = ∅` it holds trivially, `dim ∅ = ⊥`).

* `exists_ne_zero_coveringDim_le_lieRank_add_one`: a torus `T` acting orthogonally on `ℝᵐ`,
  `m ≥ 1`, has a nonzero vector `v` with `dim T ≤ rank K_v + 1` (a two-dimensional invariant plane
  of a topological generator);
* `finrank_orthogonalFixed_add_le`: the inequality for orthogonal representations, by induction
  on `m`, reducing at a point `x ≠ 0` to the representation of `K_x` on a linear slice;
* `coveringDim_fixedPoints_add_le`: the inequality for locally smooth actions on spaces locally
  Euclidean of dimension `n` (Theorem IV.5.3);
* `lieRank_add_lieRank_le_coveringDim_quotient`: Corollary IV.5.4, `rank G + rank H ≤ dim G/H`
  if `G` acts effectively on a connected homogeneous space `G/H`.
-/

@[expose] public section

open Set MulAction Topology TopologicalSpace TauCeti.Lie Module Pointwise TauCeti

open scoped Manifold ContDiff

namespace TopComb

section Weight

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] {m : ℕ}
  (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ)

omit [TopologicalSpace K] [CompactSpace K] in
theorem orthogonalOp_inv_apply_apply (g : K) (u : EuclideanSpace ℝ (Fin m)) :
    orthogonalOp ρ g⁻¹ (orthogonalOp ρ g u) = u := by
  rw [← orthogonalOp_mul_apply, inv_mul_cancel, orthogonalOp_one]
  rfl

omit [TopologicalSpace K] [CompactSpace K] in
theorem orthogonalOp_apply_inv_apply (g : K) (u : EuclideanSpace ℝ (Fin m)) :
    orthogonalOp ρ g (orthogonalOp ρ g⁻¹ u) = u := by
  rw [← orthogonalOp_mul_apply, mul_inv_cancel, orthogonalOp_one]
  rfl

omit [TopologicalSpace K] [CompactSpace K] in
/-- `ρ(g) + ρ(g⁻¹)` is symmetric. -/
theorem isSymmetric_orthogonalOp_add_inv (g : K) :
    ((orthogonalOp ρ g + orthogonalOp ρ g⁻¹ : EuclideanSpace ℝ (Fin m) →L[ℝ] _) :
      EuclideanSpace ℝ (Fin m) →ₗ[ℝ] _).IsSymmetric := by
  intro u w
  have h1 : inner ℝ (orthogonalOp ρ g u) w = inner ℝ u (orthogonalOp ρ g⁻¹ w) := by
    rw [← inner_orthogonalOp_apply ρ g⁻¹, orthogonalOp_inv_apply_apply]
  have h2 : inner ℝ (orthogonalOp ρ g⁻¹ u) w = inner ℝ u (orthogonalOp ρ g w) := by
    rw [← inner_orthogonalOp_apply ρ g, orthogonalOp_apply_inv_apply]
  simp only [ContinuousLinearMap.coe_coe, add_apply, inner_add_left,
    inner_add_right, h1, h2]
  ring

theorem isMulCommutative_of_le {G : Type*} [Group G] {A T : Subgroup G} (hT : IsMulCommutative T)
    (h : A ≤ T) : IsMulCommutative A :=
  ⟨⟨fun x y => Subtype.ext (by
    simpa using congrArg Subtype.val (hT.is_comm.comm ⟨x, h x.2⟩ ⟨y, h y.2⟩))⟩⟩

/-- **An orbit of a torus of dimension at most one.** Let a torus `T` of the compact Lie group `K`
act on `ℝᵐ`, `m ≥ 1`, through a continuous orthogonal representation `ρ`. Some vector `v ≠ 0`
has `dim T ≤ rank K_v + 1`: for a topological generator `t` of `T`, an eigenvector `v` of the
symmetric operator `ρ(t) + ρ(t)⁻¹` spans with `ρ(t) v` a plane invariant under `T`, so `T(v)` lies
in a circle and `dim T/T_v ≤ 1`, while `T_v` is a closed commutative subgroup of `K_v`. -/
theorem exists_ne_zero_coveringDim_le_lieRank_add_one
    (hK : TopologicalGroup.IsFiniteDimRealLieGroup K) (hρ : Continuous ρ) {T : Subgroup K}
    (hT : IsTorus T) (hm : 0 < m) :
    letI := orthogonalMulAction ρ
    ∃ v : EuclideanSpace ℝ (Fin m), v ≠ 0 ∧
      coveringDim T ≤ ((lieRank (stabilizer K v) + 1 : ℕ) : WithBot ℕ∞) := by
  let _ := orthogonalMulAction ρ
  have := hK.isTopologicalGroup
  have := hK.t2Space
  have := continuousSMul_orthogonalMulAction ρ hρ
  have hgen' : ∃ t₀ ∈ T, closedZpowers t₀ = T := by
    obtain ⟨_, d, _, hL⟩ := hK
    have : LieGroup (𝓡 d) ∞ K := hL
    exact hT.exists_closedZpowers_eq (𝓡 d)
  obtain ⟨t₀, -, hgen⟩ := hgen'
  have hA := isSymmetric_orthogonalOp_add_inv ρ t₀
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
  set b := hA.eigenvectorBasis hn
  set v := b ⟨0, hm⟩
  set lam := hA.eigenvalues hn ⟨0, hm⟩
  have hv1 : ‖v‖ = 1 := b.orthonormal.1 _
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv1
  have hAv : (orthogonalOp ρ t₀) v + (orthogonalOp ρ t₀⁻¹) v = lam • v :=
    hA.apply_eigenvectorBasis hn ⟨0, hm⟩
  classical
  set P := Submodule.span ℝ ((({v, (orthogonalOp ρ t₀) v} : Finset (EuclideanSpace ℝ (Fin m))) :
    Set (EuclideanSpace ℝ (Fin m))))
  have hvP : v ∈ P := Submodule.subset_span (by simp)
  have hOvP : (orthogonalOp ρ t₀) v ∈ P := Submodule.subset_span (by simp)
  have hOP : P ≤ P.comap ((orthogonalOp ρ t₀) : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] _) := by
    refine Submodule.span_le.2 ?_
    intro u hu
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hu
    rcases hu with rfl | rfl
    · exact hOvP
    · change (orthogonalOp ρ t₀) ((orthogonalOp ρ t₀) v) ∈ P
      have : orthogonalOp ρ t₀ (orthogonalOp ρ t₀ v) = lam • orthogonalOp ρ t₀ v - v := by
        have h := congrArg (orthogonalOp ρ t₀) hAv
        rw [map_add, map_smul, orthogonalOp_apply_inv_apply] at h
        exact eq_sub_of_add_eq h
      rw [this]
      exact P.sub_mem (P.smul_mem _ hOvP) hvP
  have hO'P : P ≤ P.comap ((orthogonalOp ρ t₀⁻¹) : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] _) := by
    refine Submodule.span_le.2 ?_
    intro u hu
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hu
    rcases hu with rfl | rfl
    · change (orthogonalOp ρ t₀⁻¹) v ∈ P
      rw [show (orthogonalOp ρ t₀⁻¹) v = lam • v - (orthogonalOp ρ t₀) v by rw [← hAv]; abel]
      exact P.sub_mem (P.smul_mem _ hvP) hOvP
    · change (orthogonalOp ρ t₀⁻¹) ((orthogonalOp ρ t₀) v) ∈ P
      rw [orthogonalOp_inv_apply_apply]
      exact hvP
  -- the subgroup of elements preserving `P`
  have hPc : IsClosed (P : Set (EuclideanSpace ℝ (Fin m))) := P.isClosed_of_finiteDimensional
  let Q : Subgroup K :=
    { carrier := {k | ∀ u ∈ P, orthogonalOp ρ k u ∈ P ∧ orthogonalOp ρ k⁻¹ u ∈ P}
      one_mem' := fun u hu => by simp [orthogonalOp_one, hu]
      mul_mem' := fun {a c} ha hc u hu => by
        refine ⟨?_, ?_⟩
        · rw [orthogonalOp_mul_apply]
          exact (ha _ (hc u hu).1).1
        · rw [mul_inv_rev, orthogonalOp_mul_apply]
          exact (hc _ (ha u hu).2).2
      inv_mem' := fun {a} ha u hu => by
        rw [inv_inv]
        exact ⟨(ha u hu).2, (ha u hu).1⟩ }
  have hQc : IsClosed (Q : Set K) := by
    have : (Q : Set K) = ⋂ u ∈ P, ((fun k => orthogonalOp ρ k u) ⁻¹' P ∩
        (fun k => orthogonalOp ρ k⁻¹ u) ⁻¹' P) := by
      ext k
      simp only [mem_iInter, mem_inter_iff, mem_preimage, SetLike.mem_coe]
      rfl
    rw [this]
    refine isClosed_biInter fun u _ => (hPc.preimage ?_).inter (hPc.preimage ?_)
    · exact (continuous_id.smul continuous_const : Continuous fun k : K => k • u)
    · exact ((continuous_inv.smul continuous_const : Continuous fun k : K => k⁻¹ • u))
  have hTQ : T ≤ Q := by
    rw [← hgen, closedZpowers_le hQc]
    exact fun u hu => ⟨hOP hu, hO'P hu⟩
  -- the orbit `T(v)` lies in the unit sphere of `P`
  have hPpos : 0 < finrank ℝ P := Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, hvP⟩,
    fun h => hv0 (congrArg Subtype.val h)⟩
  have hP2 : finrank ℝ P ≤ 2 := (finrank_span_finset_le_card _).trans
    ((Finset.card_insert_le _ _).trans (by simp))
  obtain ⟨k, hk⟩ : ∃ k, finrank ℝ P = k + 1 := ⟨finrank ℝ P - 1, by omega⟩
  have : Fact (finrank ℝ P = k + 1) := ⟨hk⟩
  have : Nonempty (Metric.sphere (0 : P) 1) :=
    ⟨⟨⟨v, hvP⟩, by rw [mem_sphere_zero_iff_norm]; exact hv1⟩⟩
  have hsph : coveringDim (Metric.sphere (0 : P) 1) = k :=
    (coveringDim_eq_of_chartedSpace (E := EuclideanSpace ℝ (Fin k))).trans (by simp)
  have hmemP : ∀ u ∈ orbit T v, u ∈ P := by
    rintro _ ⟨t, rfl⟩
    exact (hTQ t.2 v hvP).1
  have hnorm : ∀ u ∈ orbit T v, ‖u‖ = 1 := by
    rintro _ ⟨t, rfl⟩
    change ‖orthogonalOp ρ (t : K) v‖ = 1
    rw [norm_orthogonalOp_apply, hv1]
  let j : orbit T v → Metric.sphere (0 : P) 1 := fun u =>
    ⟨⟨u, hmemP u u.2⟩, by rw [mem_sphere_zero_iff_norm]; exact hnorm u u.2⟩
  have hj : IsEmbedding j := (IsEmbedding.of_comp_iff
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)).1 IsEmbedding.subtypeVal
  have hTc : IsClosed (T : Set K) := hT.isClosed
  have hTL := isFiniteDimRealLieGroup_subgroup_of_isClosed hK T hTc
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT.isCompact
  have hSc : IsClosed (stabilizer T v : Set T) := isClosed_stabilizer_of_continuousSMul v
  obtain ⟨a, b', ha, hb, hab⟩ := exists_isLocallyEuclideanAt_subgroup_quotient hTL hSc
  obtain ⟨b'', hb'', hb''L⟩ := exists_coveringDim_quotient_eq hTL hSc
  obtain ⟨c, hc, hcL⟩ := exists_coveringDim_subgroup_eq hK hTc
  obtain ⟨a', ha', ha'L⟩ := exists_coveringDim_subgroup_eq hTL hSc
  have e1 : b'' = b' := (hb''L ((1 : T) : T ⧸ stabilizer T v)).eq (hb _)
  have e2 : c = a + b' := (hcL 1).eq (hab 1)
  have e3 : a' = a := (ha'L 1).eq (ha 1)
  have hb1 : b' ≤ 1 := by
    have h := hj.coveringDim_le
    rw [coveringDim_orbit, hb'', hsph, e1] at h
    have : b' ≤ k := by exact_mod_cast h
    omega
  set A := (stabilizer T v).map T.subtype
  have hAK : A ≤ stabilizer K v := by
    rintro _ ⟨s, hs, rfl⟩
    exact hs
  have hAc : IsClosed (A : Set K) := by
    rw [Subgroup.coe_map]
    exact (hSc.isCompact.image continuous_subtype_val).isClosed
  have hAcomm : IsMulCommutative A :=
    isMulCommutative_of_le hT.isMulCommutative (Subgroup.map_subtype_le _)
  have hle := coveringDim_le_lieRank_of_isMulCommutative hK hAc hAcomm hAK
  rw [coveringDim_map_subtype, ha', e3] at hle
  have hle' : a ≤ lieRank (stabilizer K v) := by exact_mod_cast hle
  refine ⟨v, hv0, ?_⟩
  rw [hc, e2]
  exact_mod_cast (by omega : a + b' ≤ lieRank (stabilizer K v) + 1)

end Weight

section Linear

universe u

/-- **Theorem IV.5.3 for orthogonal representations.** Let a compact Lie group `K` act on `ℝᵐ`
through a continuous orthogonal representation `ρ`, with principal isotropy group `H`,
`d = dim K/H`, and let `T` be a maximal torus of `K`. Then
`dim (ℝᵐ)^T + d + rank K ≤ m + rank H`. The proof is by induction on `m`: at a point `x ≠ 0`
fixed by `T` (or, if there is none, at a point `x ≠ 0` with `rank K ≤ rank K_x + 1`), the
inequality for the representation of `K_x` on a linear slice, with its fixed vectors split off,
gives the inequality for `K` (`add_le_of_isLinearSlice`). -/
theorem finrank_orthogonalFixed_add_le (m : ℕ) :
    ∀ (K : Type u) [Group K] [TopologicalSpace K] [CompactSpace K],
      TopologicalGroup.IsFiniteDimRealLieGroup K →
      ∀ (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ), Continuous ρ →
      ∀ T : Subgroup K, IsMaximalTorus T →
      letI := orthogonalMulAction ρ
      ∀ H : Subgroup K, IsPrincipalIsotropy K (EuclideanSpace ℝ (Fin m)) H →
      ∀ d : ℕ, coveringDim (K ⧸ H) = d →
        finrank ℝ (orthogonalFixed (ρ.comp T.subtype)) + d + lieRank (⊤ : Subgroup K) ≤
          m + lieRank H := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro K _ _ _ hK ρ hρ T hT
  let _ := orthogonalMulAction ρ
  intro H hH d hd
  have := hK.isTopologicalGroup
  have := hK.t2Space
  have := continuousSMul_orthogonalMulAction ρ hρ
  have hXs := isLocallySmooth_orthogonalMulAction_of_isFiniteDimRealLieGroup hK ρ hρ
  have htop : ∀ L : Subgroup K, lieRank (⊤ : Subgroup L) = lieRank L := fun L => by
    rw [← lieRank_map_subtype, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have step : ∀ x : EuclideanSpace ℝ (Fin m), x ≠ 0 →
      ∀ (S : Set (EuclideanSpace ℝ (Fin m))) (hS : IsSlice K x S) (m' : ℕ)
        (ρ' : stabilizer K x →* Matrix.orthogonalGroup (Fin m') ℝ)
        (e : S ≃ₜ EuclideanSpace ℝ (Fin m')), Continuous ρ' →
        (∀ (h : stabilizer K x) (v : EuclideanSpace ℝ (Fin m')),
          ((e.symm (orthogonalOp ρ' h v) : S) : EuclideanSpace ℝ (Fin m)) =
            (h : K) • (e.symm v : EuclideanSpace ℝ (Fin m))) →
        e ⟨x, hS.mem⟩ = 0 → ∀ T₁ : Subgroup (stabilizer K x), IsMaximalTorus T₁ →
        0 < finrank ℝ (orthogonalFixed (ρ'.comp T₁.subtype)) ∧
        finrank ℝ (orthogonalFixed (ρ'.comp T₁.subtype)) + d + lieRank (stabilizer K x) ≤
          m + lieRank H := by
    intro x hx0 S hS m' ρ' e hρ' he hex T₁ hT₁
    have hb := finrank_orthogonalFixed_pos ρ hρ x hx0 S hS m' ρ' e he hex
    have hbk : finrank ℝ (orthogonalFixed ρ') ≤
        finrank ℝ (orthogonalFixed (ρ'.comp T₁.subtype)) :=
      Submodule.finrank_mono fun v hv => mem_orthogonalFixed.2 fun t =>
        mem_orthogonalFixed.1 hv _
    have hm' : m' ≤ m := by
      have h := coveringDim_quotient_add_le_of_isSlice hK hS e
        (isLocallyEuclideanAt_euclideanSpace x)
      exact_mod_cast natCast_le_of_add_le (coveringDim_nonneg_of_nonempty _) h
    have hsplit := Submodule.finrank_add_finrank_orthogonal (orthogonalFixed ρ')
    rw [finrank_euclideanSpace_fin] at hsplit
    have hc : finrank ℝ (orthogonalFixed ρ')ᗮ < m := by omega
    have hKx := isFiniteDimRealLieGroup_stabilizer hK x
    have : CompactSpace (stabilizer K x) := compactSpace_stabilizer x
    refine ⟨by omega, ?_⟩
    refine add_le_of_isLinearSlice hK hXs hH hd (isLocallyEuclideanAt_euclideanSpace x) hS hρ'
      he ?_
    intro H' hH' d' hd'
    have h := ih _ hc (stabilizer K x) hKx (orthogonalFixedComplRep ρ')
      (continuous_orthogonalFixedComplRep ρ' hρ') T₁ hT₁ H'
      ((isPrincipalIsotropy_orthogonalFixedComplRep_iff ρ' H').1 hH') d' hd'
    rw [htop] at h
    have h2 := finrank_orthogonalFixed_comp_subtype ρ' T₁
    omega
  by_cases hk : ∃ x, x ≠ 0 ∧ x ∈ orthogonalFixed (ρ.comp T.subtype)
  · obtain ⟨x, hx0, hxT⟩ := hk
    have hTx : T ≤ stabilizer K x := fun t ht => mem_orthogonalFixed.1 hxT ⟨t, ht⟩
    obtain ⟨⟨-, hT₁⟩, hrank⟩ := isMaximalTorusOf_of_isMaximalTorus hK
      (isClosed_stabilizer_of_continuousSMul x) hT hTx
    obtain ⟨S, hSlin⟩ := hXs x
    obtain ⟨m', ρ', e, hρ', he, hex⟩ := hSlin.exists_zero
    obtain ⟨-, hstep⟩ := step x hx0 S hSlin.1 m' ρ' e hρ' he hex _ hT₁
    obtain ⟨U, hU, hxU, hUS⟩ := hSlin.1.exists_isOpen_inter_fixedPoints_subset hK hT hTx
    have hC := coveringDim_inter_fixedPoints_le he (T.subgroupOf (stabilizer K x))
    rw [Subgroup.map_subgroupOf_eq_of_le hTx] at hC
    have hlow := natCast_finrank_le_coveringDim_inter (orthogonalFixed (ρ.comp T.subtype)) hU
      hxU hxT
    have hfixset : (orthogonalFixed (ρ.comp T.subtype) : Set (EuclideanSpace ℝ (Fin m))) =
        fixedPoints T (EuclideanSpace ℝ (Fin m)) := by
      ext v
      exact mem_orthogonalFixed
    rw [hfixset] at hlow
    have hmono : coveringDim ↥(U ∩ fixedPoints T (EuclideanSpace ℝ (Fin m))) ≤
        coveringDim ↥(S ∩ fixedPoints T (EuclideanSpace ℝ (Fin m))) :=
      (IsEmbedding.inclusion (show U ∩ fixedPoints T (EuclideanSpace ℝ (Fin m)) ⊆
        S ∩ fixedPoints T (EuclideanSpace ℝ (Fin m)) from fun y hy =>
          ⟨hUS hy, hy.2⟩)).coveringDim_le
    have hkk : finrank ℝ (orthogonalFixed (ρ.comp T.subtype)) ≤
        finrank ℝ (orthogonalFixed (ρ'.comp (T.subgroupOf (stabilizer K x)).subtype)) := by
      exact_mod_cast hlow.trans (hmono.trans hC)
    rw [← hrank]
    omega
  · push Not at hk
    have hk0 : finrank ℝ (orthogonalFixed (ρ.comp T.subtype)) = 0 :=
      Submodule.finrank_eq_zero.2 ((Submodule.eq_bot_iff _).2 fun x hx => by
        by_contra h
        exact hk x h hx)
    rw [hk0, zero_add]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨x, hx⟩ := hH.1
      have hHtop : H = ⊤ := by
        rw [← hx]
        exact eq_top_iff.2 fun k _ => mem_stabilizer_iff.2 (Subsingleton.elim _ _)
      subst hHtop
      obtain ⟨b, hb, hbL⟩ := exists_coveringDim_quotient_eq hK (K := ⊤) isClosed_univ
      have hdb : d = b := by
        rw [hb] at hd
        exact_mod_cast hd.symm
      have hb0 : b = 0 := by
        by_contra h
        have := infinite_of_isLocallyEuclideanAt (hbL ((1 : K) : K ⧸ (⊤ : Subgroup K)))
          (Nat.pos_of_ne_zero h)
        exact not_finite (K ⧸ (⊤ : Subgroup K))
      omega
    · obtain ⟨v, hv0, hvT⟩ := exists_ne_zero_coveringDim_le_lieRank_add_one ρ hK hρ hT.isTorus hm
      rw [coveringDim_eq_lieRank_of_isMaximalTorus hK hT] at hvT
      have hvT' : lieRank (⊤ : Subgroup K) ≤ lieRank (stabilizer K v) + 1 := by
        exact_mod_cast hvT
      have hKv := isFiniteDimRealLieGroup_stabilizer hK v
      have : CompactSpace (stabilizer K v) := compactSpace_stabilizer v
      obtain ⟨T₁, hT₁⟩ : ∃ T₁ : Subgroup (stabilizer K v), IsMaximalTorus T₁ := by
        obtain ⟨_, dd, _, hL⟩ := hKv
        have : LieGroup (𝓡 dd) ∞ (stabilizer K v) := hL
        exact exists_isMaximalTorus (𝓡 dd)
      obtain ⟨S, hSlin⟩ := hXs v
      obtain ⟨m', ρ', e, hρ', he, hex⟩ := hSlin.exists_zero
      obtain ⟨hpos, hstep⟩ := step v hv0 S hSlin.1 m' ρ' e hρ' he hex T₁ hT₁
      omega

end Linear

section Main

universe u

variable {G : Type u} {X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **The dimension of the fixed set of a maximal torus** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem IV.5.3, p. 194). Let a compact Lie group `G` act locally smoothly
on a Hausdorff, second countable space `X` which is locally Euclidean of dimension `n`, with `X/G`
connected and principal isotropy group `H`, and let `T` be a maximal torus of `G`. Then
`dim X^T + dim G/H + rank G ≤ n + rank H`, that is, `dim X^T ≤ n - d - r` with `d = dim G/H` and
`r = rank G - rank H` (if `X^T = ∅`, its dimension is `⊥`). -/
theorem coveringDim_fixedPoints_add_le [T2Space X] [SecondCountableTopology X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    [PreconnectedSpace (orbitRel.Quotient G X)] {n : ℕ} (hn : ∀ x : X, IsLocallyEuclideanAt x n)
    {H : Subgroup G} (hH : IsPrincipalIsotropy G X H) {T : Subgroup G} (hT : IsMaximalTorus T) :
    coveringDim (fixedPoints T X) + coveringDim (G ⧸ H) + lieRank (⊤ : Subgroup G) ≤
      n + lieRank H := by
  have := hG.isTopologicalGroup
  have := hX.metrizableSpace hG
  obtain ⟨d, hd, -⟩ := exists_coveringDim_quotient_eq hG hH.isClosed
  rw [hd, add_assoc, ← Nat.cast_add, ← Nat.cast_add]
  refine coveringDim_add_le_of_forall_exists_isOpen fun y => ?_
  have hTy : T ≤ stabilizer G (y : X) := fun t ht => y.2 ⟨t, ht⟩
  have hKc : IsClosed (stabilizer G (y : X) : Set G) := isClosed_stabilizer_of_continuousSMul _
  obtain ⟨⟨-, hT₁⟩, hrank⟩ := isMaximalTorusOf_of_isMaximalTorus hG hKc hT hTy
  obtain ⟨S, hSlin⟩ := hX y
  obtain ⟨m, ρ, e, hρ, he, -⟩ := hSlin.exists_zero
  have hKy := isFiniteDimRealLieGroup_stabilizer hG (y : X)
  have : CompactSpace (stabilizer G (y : X)) := compactSpace_stabilizer _
  set k := finrank ℝ (orthogonalFixed (ρ.comp (T.subgroupOf (stabilizer G (y : X))).subtype))
  have hA := add_le_of_isLinearSlice hG hX hH hd (hn y) hSlin.1 hρ he (k := k)
    (r := lieRank (⊤ : Subgroup G)) fun H' hH' d' hd' => by
      have h := finrank_orthogonalFixed_add_le m _ hKy ρ hρ _ hT₁ H' hH' d' hd'
      rwa [← lieRank_map_subtype, ← MonoidHom.range_eq_map, Subgroup.range_subtype,
        hrank] at h
  obtain ⟨U, hU, hyU, hUS⟩ := hSlin.1.exists_isOpen_inter_fixedPoints_subset hG hT hTy
  have hC := coveringDim_inter_fixedPoints_le he (T.subgroupOf (stabilizer G (y : X)))
  rw [Subgroup.map_subgroupOf_eq_of_le hTy] at hC
  refine ⟨Subtype.val ⁻¹' U, hU.preimage continuous_subtype_val, hyU, ?_⟩
  let f : (Subtype.val ⁻¹' U : Set (fixedPoints T X)) → ↥(S ∩ fixedPoints T X) :=
    fun u => ⟨u.1.1, hUS ⟨u.2, u.1.2⟩, u.1.2⟩
  have hf : IsEmbedding f := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal :
      IsEmbedding fun u : (Subtype.val ⁻¹' U : Set (fixedPoints T X)) => (u.1.1 : X))
  calc coveringDim (Subtype.val ⁻¹' U : Set (fixedPoints T X)) + ((d + lieRank ⊤ : ℕ) :
        WithBot ℕ∞) ≤ (k : WithBot ℕ∞) + ((d + lieRank ⊤ : ℕ) : WithBot ℕ∞) := by
        gcongr
        exact hf.coveringDim_le.trans hC
    _ ≤ ((n + lieRank H : ℕ) : WithBot ℕ∞) := by
        rw [← Nat.cast_add]
        exact_mod_cast (by omega : k + (d + lieRank (⊤ : Subgroup G)) ≤ n + lieRank H)

end Main

section Corollary

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- The rank of the trivial subgroup is `0`. -/
theorem lieRank_bot (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    lieRank (⊥ : Subgroup G) = 0 := by
  have := hG.t2Space
  obtain ⟨S, -, hS, hdim⟩ := exists_isTorus_coveringDim_eq_lieRank hG (⊥ : Subgroup G)
  have h := coveringDim_le_of_le hG hS
  rw [coveringDim_eq_zero_of_finite_of_t1Space (X := ↥(⊥ : Subgroup G)), hdim] at h
  exact Nat.le_zero.1 (by exact_mod_cast h)

/-- **Homogeneous spaces are locally smooth**: at every point `q` of `G/H`, the set `{q}` is a
linear slice with the zero representation. -/
theorem isLocallySmooth_quotient [IsTopologicalGroup G] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) : IsLocallySmooth G (G ⧸ H) := by
  have : IsClosed (H : Set G) := hH
  intro q
  have hS : IsSlice G q {q} := by
    refine (isSlice_iff (mem_singleton q)).2 ⟨fun y _ hy => ?_, ?_, fun h hh s hs => ?_,
      fun g s hs hgs => ?_⟩
    · rwa [closure_singleton] at hy
    · convert isOpen_univ
      refine eq_univ_of_forall fun y => mem_univ_smul_iff.2 ?_
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G y q
      exact ⟨g⁻¹, by rw [inv_inv, hg]; rfl⟩
    · rw [mem_singleton_iff.1 hs]
      exact hh
    · rw [mem_singleton_iff.1 hs] at hgs
      exact hgs
  let _ : Unique (EuclideanSpace ℝ (Fin 0)) := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
  let _ : Unique ({q} : Set (G ⧸ H)) := Set.uniqueSingleton q
  refine ⟨{q}, hS, 0, 1, Homeomorph.homeomorphOfUnique _ _, continuous_const, fun h v => ?_⟩
  have hq : ∀ w : ({q} : Set (G ⧸ H)), (w : G ⧸ H) = q := fun w => w.2
  rw [hq, hq]
  exact h.2.symm

/-- `G/⊥` is homeomorphic to `G` for a compact group. -/
theorem coveringDim_quotient_bot [IsTopologicalGroup G] [T2Space G] :
    coveringDim (G ⧸ (⊥ : Subgroup G)) = coveringDim G := by
  have : IsClosed ((⊥ : Subgroup G) : Set G) := by
    rw [Subgroup.coe_bot]
    exact isClosed_singleton
  have hbij : Function.Bijective (QuotientGroup.mk : G → G ⧸ (⊥ : Subgroup G)) := by
    refine ⟨fun a b h => ?_, QuotientGroup.mk_surjective⟩
    rw [QuotientGroup.eq, Subgroup.mem_bot, inv_mul_eq_one] at h
    exact h
  exact ((continuous_quotient_mk'.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ hbij))).coveringDim_congr.symm

/-- **Corollary IV.5.4** (Bredon, *Introduction to Compact Transformation Groups*, p. 195), for a
connected homogeneous space. Let `H` be a closed subgroup of the compact Lie group `G` such that
`G/H` is connected and `G` acts effectively on `G/H`. Then `rank G + rank H ≤ dim G/H`. A maximal
torus `T` of `H` acts on `G/H` with trivial principal isotropy group (`T` is commutative and the
action is effective), so Theorem IV.5.3 gives `dim (G/H)^T + 2 rank H ≤ dim G/H`; and
`(G/H)^T` contains the orbit `T'(eH)` of a maximal torus `T' ⊇ T` of `G`, of dimension at least
`rank G - rank H`. -/
theorem lieRank_add_lieRank_le_coveringDim_quotient
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H : Subgroup G} (hH : IsClosed (H : Set G))
    [ConnectedSpace (G ⧸ H)] [FaithfulSMul G (G ⧸ H)] :
    ((lieRank (⊤ : Subgroup G) + lieRank H : ℕ) : WithBot ℕ∞) ≤ coveringDim (G ⧸ H) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have : IsClosed (H : Set G) := hH
  obtain ⟨d, hd, hdL⟩ := exists_coveringDim_quotient_eq hG hH
  obtain ⟨hXm, hXs⟩ := metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
    (X := G ⧸ H) fun q => ⟨d, hdL q⟩
  -- a maximal torus `T₀` of `H`
  obtain ⟨T₀, hT₀, -⟩ := exists_isMaximalTorusOf_le_of_isTorus hG hH isTorus_bot bot_le
  have hT₀t := hT₀.isTorus
  have hT₀c : IsClosed (T₀ : Set G) := hT₀.isClosed hG
  have hT₀L := isFiniteDimRealLieGroup_subgroup_of_isClosed hG T₀ hT₀c
  have : CompactSpace T₀ := isCompact_iff_compactSpace.1 hT₀t.isCompact
  have : ConnectedSpace T₀ := isConnected_iff_connectedSpace.1 hT₀t.isConnected
  have : IsMulCommutative T₀ := hT₀t.isMulCommutative
  have hXT := (isLocallySmooth_quotient hH).subgroup hG T₀ hT₀c
  have : FaithfulSMul T₀ (G ⧸ H) :=
    ⟨fun {a b} h => Subtype.ext (eq_of_smul_eq_smul (α := G ⧸ H) fun q => h q)⟩
  have hbot := isPrincipalIsotropy_bot_of_commute hT₀L hXT fun a b => mul_comm' a b
  have hmain := coveringDim_fixedPoints_add_le hT₀L hXT hdL hbot isMaximalTorus_top
  rw [lieRank_bot hT₀L, coveringDim_quotient_bot] at hmain
  have hT₀rank : coveringDim T₀ = lieRank H := hT₀.coveringDim_eq_lieRank hG hH
  have hR₀ : lieRank H ≤ lieRank (⊤ : Subgroup T₀) := by
    rw [← lieRank_map_subtype, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    have := coveringDim_le_lieRank hG hT₀t le_rfl
    rw [hT₀rank] at this
    exact_mod_cast this
  -- a maximal torus `T'` of `G` containing `T₀`, and its orbit through `eH`
  obtain ⟨T', hT', hT₀T'⟩ := exists_isMaximalTorusOf_le_of_isTorus hG isClosed_univ hT₀t le_top
  have hT't := hT'.isTorus
  have hT'c : IsClosed (T' : Set G) := hT'.isClosed hG
  have hT'L := isFiniteDimRealLieGroup_subgroup_of_isClosed hG T' hT'c
  have : CompactSpace T' := isCompact_iff_compactSpace.1 hT't.isCompact
  set q₀ : G ⧸ H := ((1 : G) : G ⧸ H)
  have horb : orbit T' q₀ ⊆ fixedPoints (⊤ : Subgroup T₀) (G ⧸ H) := by
    rintro _ ⟨t, rfl⟩ ⟨s, -⟩
    have hc : (s : G) * t = t * s := congrArg Subtype.val
      (hT't.isMulCommutative.is_comm.comm ⟨s, hT₀T' s.2⟩ ⟨t, t.2⟩)
    have hs : (s : G) • q₀ = q₀ := by
      rw [MulAction.Quotient.smul_coe, QuotientGroup.eq]
      simpa using H.inv_mem (hT₀.le s.2)
    change (s : G) • ((t : G) • q₀) = (t : G) • q₀
    rw [← mul_smul, hc, mul_smul, hs]
  have hSc : IsClosed (stabilizer T' q₀ : Set T') := isClosed_stabilizer_of_continuousSMul q₀
  obtain ⟨a, b, ha, hb, hab⟩ := exists_isLocallyEuclideanAt_subgroup_quotient hT'L hSc
  obtain ⟨b', hb', hb'L⟩ := exists_coveringDim_quotient_eq hT'L hSc
  obtain ⟨c, hc, hcL⟩ := exists_coveringDim_subgroup_eq hG hT'c
  obtain ⟨a', ha', ha'L⟩ := exists_coveringDim_subgroup_eq hT'L hSc
  have e1 : b' = b := (hb'L ((1 : T') : T' ⧸ stabilizer T' q₀)).eq (hb _)
  have e2 : c = a + b := (hcL 1).eq (hab 1)
  have e3 : a' = a := (ha'L 1).eq (ha 1)
  have hrankG : lieRank (⊤ : Subgroup G) = a + b := by
    have := hT'.coveringDim_eq_lieRank hG isClosed_univ
    rw [hc, e2] at this
    exact_mod_cast this.symm
  set A := (stabilizer T' q₀).map T'.subtype
  have hAH : A ≤ H := by
    rintro _ ⟨s, hs, rfl⟩
    have hs' : (s : G) • q₀ = q₀ := hs
    rw [MulAction.Quotient.smul_coe, QuotientGroup.eq, smul_eq_mul, mul_one] at hs'
    simpa using hs'
  have hAc : IsClosed (A : Set G) := by
    rw [Subgroup.coe_map]
    exact (hSc.isCompact.image continuous_subtype_val).isClosed
  have hle := coveringDim_le_lieRank_of_isMulCommutative hG hAc
    (isMulCommutative_of_le hT't.isMulCommutative (Subgroup.map_subtype_le _)) hAH
  rw [coveringDim_map_subtype, ha', e3] at hle
  have hle' : a ≤ lieRank H := by exact_mod_cast hle
  have hfix : (b : WithBot ℕ∞) ≤ coveringDim (fixedPoints (⊤ : Subgroup T₀) (G ⧸ H)) := by
    rw [← e1, ← hb', ← coveringDim_orbit]
    exact (IsEmbedding.inclusion horb).coveringDim_le
  have hsum : ((b + lieRank H + lieRank (⊤ : Subgroup T₀) : ℕ) : WithBot ℕ∞) ≤ d := by
    calc ((b + lieRank H + lieRank (⊤ : Subgroup T₀) : ℕ) : WithBot ℕ∞)
        ≤ coveringDim (fixedPoints (⊤ : Subgroup T₀) (G ⧸ H)) + coveringDim T₀ +
          lieRank (⊤ : Subgroup T₀) := by
          rw [hT₀rank]
          push_cast
          gcongr
      _ ≤ _ := by simpa using hmain
  have hsum' : b + lieRank H + lieRank (⊤ : Subgroup T₀) ≤ d := by exact_mod_cast hsum
  rw [hd]
  exact_mod_cast (by omega : lieRank (⊤ : Subgroup G) + lieRank H ≤ d)

end Corollary

end TopComb
