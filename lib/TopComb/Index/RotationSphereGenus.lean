module

public import TopComb.CompactLie.SpecialOrthogonalTorus
public import TopComb.Connectivity.DifferentiableImageComplement
public import TopComb.EquivariantHomotopy.HomotopyRep.JoinSpheres
public import TopComb.Index.PrincipalGenusBound
public import TopComb.TransformationGroups.ClosedSubgroupInduction
public import TopComb.TransformationGroups.TwoOrbitExamples.QuaternionicGroup

/-!
# The genus of the free part of representation spheres of `SO(2m + 1)`

Let `ρ` be an orthogonal representation of the rotation group `G = SO(2m + 1)`, `m ≥ 1`, on a
finite-dimensional space `V`, and let `d` be a bound for the dimensions of the fixed spaces
`V^g`, `g ≠ 1`. The points of the unit sphere `S(V)` with nontrivial isotropy group form a closed
invariant set `A`, whose cone has dimension at most `2m² + d`: a point of `A` is fixed by a rotation
of finite order, these rotations are conjugate to elements of a countable set by the elements of
countably many pieces of dimension `2m²`. Hence the genus of the free part satisfies

`dim V ≤ gen (S(V) ∖ A) (m (2m + 1) + 1) + 2m² + d`.

This is the argument of A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for
Equivariant Maps*, Theorem 5.3, for an arbitrary representation.

* `TopComb.freeLocus`: the invariant subset of the points with trivial isotropy group;
* `TopComb.isClosed_compl_freeLocus`: it is open for actions of compact Lie groups;
* `TopComb.BlockTorus.isDiffImage_linearCone_compl_freeLocus`: the dimension of the cone;
* `TopComb.BlockTorus.finrank_le_genus_freeLocus`: the bound for the genus.
-/

@[expose] public section

noncomputable section

open Set Metric Module Topology TopologicalSpace MulAction Matrix NormedSpace

namespace TopComb

section FreeLocus

variable (G X : Type*) [Group G] [MulAction G X]

/-- The invariant subset of the points with trivial isotropy group. -/
def freeLocus : SubMulAction G X where
  carrier := {x | stabilizer G x = ⊥}
  smul_mem' g x hx := by
    rw [mem_ofPred_eq] at hx ⊢
    rw [stabilizer_smul_eq_stabilizer_map_conj, hx, Subgroup.map_bot]

variable {G X}

theorem mem_freeLocus {x : X} : x ∈ freeLocus G X ↔ stabilizer G x = ⊥ := Iff.rfl

theorem isFreeAction_freeLocus : IsFreeAction G (freeLocus G X) := by
  intro g x h
  have h1 : g ∈ stabilizer G (x : X) := congrArg Subtype.val h
  rwa [mem_freeLocus.1 x.2, Subgroup.mem_bot] at h1

/-- The points with nontrivial isotropy group form a closed set, for an action of a compact Lie
group. -/
theorem isClosed_compl_freeLocus [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
    [T2Space X] [ContinuousSMul G X] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    IsClosed (freeLocus G X : Set X)ᶜ := by
  obtain ⟨U, hU, hUG⟩ := hG.hasNoSmallSubgroups
  have h1 : IsClosed {p : G × X | p.1 ∈ (interior U)ᶜ ∧ p.1 • p.2 = p.2} :=
    (isOpen_interior.isClosed_compl.preimage continuous_fst).inter
      (isClosed_eq continuous_smul continuous_snd)
  convert isClosedMap_snd_of_compactSpace _ h1 using 1
  ext x
  refine ⟨fun hx => ?_, ?_⟩
  · have h2 : ¬ ((stabilizer G x : Subgroup G) : Set G) ⊆ interior U := fun h =>
      hx (hUG _ (h.trans interior_subset))
    obtain ⟨g, hg, hgU⟩ := not_subset.1 h2
    exact ⟨(g, x), ⟨hgU, hg⟩, rfl⟩
  · rintro ⟨⟨g, x⟩, ⟨hgU, hg⟩, rfl⟩ hx
    have h2 : g ∈ stabilizer G x := hg
    rw [mem_freeLocus.1 hx, Subgroup.mem_bot] at h2
    exact hgU (h2 ▸ mem_interior_iff_mem_nhds.2 hU)

/-- A nontrivial isotropy group of an action of a compact Lie group contains an element of prime
order. -/
theorem exists_prime_orderOf_smul_eq [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
    [T1Space X] [ContinuousSMul G X] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {x : X}
    (hx : x ∉ freeLocus G X) : ∃ g : G, (orderOf g).Prime ∧ g • x = x := by
  have hc : IsClosed (stabilizer G x : Set G) := isClosed_stabilizer_of_continuousSMul x
  have : CompactSpace (stabilizer G x) := isCompact_iff_compactSpace.1 hc.isCompact
  have : Nontrivial (stabilizer G x) := (Subgroup.nontrivial_iff_ne_bot _).2 hx
  obtain ⟨g, hg⟩ := exists_prime_orderOf_of_isFiniteDimRealLieGroup
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hc)
  exact ⟨g, by rwa [Subgroup.orderOf_coe], g.2⟩

end FreeLocus

namespace BlockTorus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem isFiniteDimRealLieGroup_specialOrthogonalGroup :
    TopologicalGroup.IsFiniteDimRealLieGroup (specialOrthogonalGroup ι ℝ) := by
  let ρ : specialOrthogonalGroup ι ℝ →* ((ι → ℝ) →L[ℝ] (ι → ℝ)) :=
    { toFun := fun g => LinearMap.toContinuousLinearMap (toLin' (g : Matrix ι ι ℝ))
      map_one' := by ext; simp
      map_mul' := fun g h => by ext; simp }
  refine isFiniteDimRealLieGroup_of_faithful ρ ?_ fun g h hgh => ?_
  · let L : Matrix ι ι ℝ →ₗ[ℝ] ((ι → ℝ) →L[ℝ] (ι → ℝ)) :=
      LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ toLin'.toLinearMap
    exact L.continuous_of_finiteDimensional.comp continuous_subtype_val
  · exact Subtype.ext (toLin'.injective (LinearMap.toContinuousLinearMap.injective hgh))

variable {m : ℕ} (σ : ι ≃ Option (Fin m × Bool))
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : specialOrthogonalGroup ι ℝ →* (V ≃ₗᵢ[ℝ] V)} {Φ : Matrix ι ι ℝ × V → V}

omit [FiniteDimensional ℝ V] in
theorem fact_continuous (hΦ : Differentiable ℝ Φ)
    (hρ : ∀ (g : specialOrthogonalGroup ι ℝ) (v : V), Φ ((g : Matrix ι ι ℝ), v) = ρ g v) :
    Fact (Continuous fun p : specialOrthogonalGroup ι ℝ × V => ρ p.1 p.2) := by
  refine ⟨?_⟩
  simp only [← hρ]
  exact hΦ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

include σ in
/-- **The dimension of the singular part.** Let `ρ` be an orthogonal representation of `SO(2m + 1)`
with differentiable action and fixed spaces of the rotations `≠ 1` of dimension at most `d`. The
cone over the set of the points of the unit sphere with nontrivial isotropy group is a
differentiable image of dimension `2m² + d`. -/
theorem isDiffImage_linearCone_compl_freeLocus (hΦ : Differentiable ℝ Φ)
    (hρ : ∀ (g : specialOrthogonalGroup ι ℝ) (v : V), Φ ((g : Matrix ι ι ℝ), v) = ρ g v) {d : ℕ}
    (hd : ∀ g : specialOrthogonalGroup ι ℝ, g ≠ 1 →
      finrank ℝ (LinearMap.eqLocus (ρ g).toLinearEquiv.toLinearMap LinearMap.id) ≤ d) :
    IsDiffImage (2 * m ^ 2 + d) (linearCone (V := V)
      ((freeLocus (specialOrthogonalGroup ι ℝ) (RepSphere ρ) : Set (RepSphere ρ))ᶜ)) := by
  obtain ⟨s, t, hs, ht, ht1, hst⟩ := exists_countable_conj σ
  have := hs.to_subtype
  have := ht.to_subtype
  have := fact_continuous hΦ hρ
  have h0 : IsDiffImage (2 * m ^ 2 + d) ({0} : Set V) :=
    (isDiffImage_singleton 0).mono_dim (Nat.zero_le _)
  let F (k : specialOrthogonalGroup ι ℝ) : Submodule ℝ V :=
    LinearMap.eqLocus (ρ k).toLinearEquiv.toLinearMap LinearMap.id
  open scoped Matrix.Norms.Operator in
  have h1 (r : s) (k : t) : IsDiffImage (2 * m ^ 2 + d)
      (range fun p : offAlgebra σ × F k =>
        Φ ((r : specialOrthogonalGroup ι ℝ).1 * exp p.1.1, p.2.1)) := by
    refine .of_countable (ι := Unit) (E := offAlgebra σ × F k) ?_ (fun _ => univ)
      (fun _ p => Φ ((r : specialOrthogonalGroup ι ℝ).1 * exp p.1.1, p.2.1)) (fun _ => ?_) ?_
    · rw [finrank_prod]
      exact Nat.add_le_add finrank_offAlgebra_le (hd k fun h => ht1 (h ▸ k.2))
    · have hexp : Differentiable ℝ (exp : Matrix ι ι ℝ → Matrix ι ι ℝ) := by
        exact fun x => (exp_analytic (𝕂 := ℝ) x).differentiableAt
      have h2 : Differentiable ℝ fun p : offAlgebra σ × F k =>
          (r : specialOrthogonalGroup ι ℝ).1 * exp (p.1 : Matrix ι ι ℝ) :=
        (hexp.comp ((offAlgebra σ).subtypeL.differentiable.comp differentiable_fst)).const_mul _
      exact (hΦ.comp (h2.prodMk ((F k).subtypeL.differentiable.comp
        differentiable_snd))).differentiableOn
    · rintro _ ⟨p, rfl⟩
      exact mem_iUnion.2 ⟨(), p, mem_univ _, rfl⟩
  have : T2Space (RepSphere ρ) := inferInstanceAs (T2Space (sphere (0 : V) 1))
  refine (h0.union (isDiffImage_iUnion fun r => isDiffImage_iUnion (h1 r))).mono ?_
  rintro v (rfl | ⟨a, ha, hv⟩)
  · exact Or.inl rfl
  obtain ⟨g, hg, hga⟩ := exists_prime_orderOf_smul_eq
    (isFiniteDimRealLieGroup_specialOrthogonalGroup (ι := ι)) (X := RepSphere ρ) (x := a) ha
  have hg1 : g ≠ 1 := fun h => hg.ne_one (h ▸ orderOf_one)
  obtain ⟨r, hr, X, hX, k, hk, hgk⟩ := hst g hg1 (orderOf_pos_iff.1 hg.pos)
  set h := r * rot X hX.1
  have hgv : ρ g v = v := by
    have h2 : ρ g (a : V) = a := congrArg Subtype.val hga
    rw [hv, map_smul, h2]
  refine Or.inr (mem_iUnion₂.2 ⟨⟨r, hr⟩, ⟨k, hk⟩, (⟨X, hX⟩, ⟨ρ h⁻¹ v, ?_⟩), ?_⟩)
  · change ρ k (ρ h⁻¹ v) = ρ h⁻¹ v
    have h3 : k * h⁻¹ = h⁻¹ * g := by rw [hgk]; group
    calc ρ k (ρ h⁻¹ v) = ρ (k * h⁻¹) v := by rw [map_mul]; rfl
      _ = ρ h⁻¹ (ρ g v) := by rw [h3, map_mul]; rfl
      _ = _ := by rw [hgv]
  · change Φ ((h : Matrix ι ι ℝ), ρ h⁻¹ v) = v
    rw [hρ]
    calc ρ h (ρ h⁻¹ v) = ρ (h * h⁻¹) v := by rw [map_mul ρ h]; rfl
      _ = v := by rw [mul_inv_cancel, map_one]; rfl

include σ in
/-- **The genus of the free part of a representation sphere of `SO(2m + 1)`**, `m ≥ 1`. If the fixed
spaces of the rotations `≠ 1` have dimension at most `d`, then
`dim V ≤ gen (S(V) ∖ A) (m (2m + 1) + 1) + 2m² + d`, where `A` is the set of the points with
nontrivial isotropy group (A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for
Equivariant Maps*, Theorem 5.3, for the representations on spherical harmonics). -/
theorem finrank_le_genus_freeLocus (hm : 0 < m) (hΦ : Differentiable ℝ Φ)
    (hρ : ∀ (g : specialOrthogonalGroup ι ℝ) (v : V), Φ ((g : Matrix ι ι ℝ), v) = ρ g v) {d : ℕ}
    (hd : ∀ g : specialOrthogonalGroup ι ℝ, g ≠ 1 →
      finrank ℝ (LinearMap.eqLocus (ρ g).toLinearEquiv.toLinearMap LinearMap.id) ≤ d) :
    (finrank ℝ V : ℕ∞) ≤ PrincipalGenus.genus (specialOrthogonalGroup ι ℝ)
      (freeLocus (specialOrthogonalGroup ι ℝ) (RepSphere ρ)) * (m * (2 * m + 1) + 1 : ℕ) +
        (2 * m ^ 2 + d : ℕ) := by
  have := fact_continuous hΦ hρ
  have hL := isFiniteDimRealLieGroup_specialOrthogonalGroup (ι := ι)
  have : Nontrivial (specialOrthogonalGroup ι ℝ) := ⟨signRot σ fun _ => -1, 1,
    signRot_ne_one fun h => absurd (congrFun h ⟨0, hm⟩) (show ¬ (-1 : ℤˣ) = 1 by decide)⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_of_isFiniteDimRealLieGroup hL
  have : Finite (Subgroup.zpowers g) := Nat.finite_of_card_ne_zero (by
    rw [Nat.card_zpowers]; exact hg.ne_zero)
  have : Nontrivial (Subgroup.zpowers g) := Finite.one_lt_card_iff_nontrivial.1 (by
    rw [Nat.card_zpowers]; exact hg.one_lt)
  by_cases ht : PrincipalGenus.genus (specialOrthogonalGroup ι ℝ)
      (freeLocus (specialOrthogonalGroup ι ℝ) (RepSphere ρ)) = ⊤
  · rw [ht, ENat.top_mul (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)), top_add]
    exact le_top
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.1 ht
  rw [← hr]
  norm_cast
  by_contra hlt
  have : MetrizableSpace (RepSphere ρ) := inferInstanceAs (MetrizableSpace (sphere (0 : V) 1))
  have : MetrizableSpace (freeLocus (specialOrthogonalGroup ι ℝ) (RepSphere ρ)) :=
    IsEmbedding.subtypeVal.metrizableSpace
  have hA : IsClosed
      ((freeLocus (specialOrthogonalGroup ι ℝ) (RepSphere ρ) : Set (RepSphere ρ))ᶜ) :=
    isClosed_compl_freeLocus hL
  have hX : IsConnBelow (r * (m * (2 * m + 1) + 1)) 
      (freeLocus (specialOrthogonalGroup ι ℝ) (RepSphere ρ)) := by
    have h1 : IsConnBelow (r * (m * (2 * m + 1) + 1))
        ↥(((freeLocus (specialOrthogonalGroup ι ℝ) (RepSphere ρ) : Set (RepSphere ρ))ᶜ)ᶜ) :=
      (isDiffImage_linearCone_compl_freeLocus σ hΦ hρ hd).isConnBelow_sphere_compl hA
      (n := r * (m * (2 * m + 1) + 1)) (by omega)
    rw [compl_compl] at h1
    exact h1
  exact ((PrincipalGenus.genus_le_iff.1 hr.ge).lt_mul_of_isConnBelow isFreeAction_freeLocus
    (hasCoveringDimLE_specialOrthogonalGroup (σ := σ)) hX (Subgroup.zpowers g)).false

end BlockTorus

end TopComb
