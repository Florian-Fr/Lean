module

public import KushkuleyBalanov.Chapter1.Sphere

/-!
# Extension for arbitrary actions on a sphere

For the comparison argument of Kushkuley and Balanov, Chapter 2, Lemma 2.2,
Corollary 1.4 can be applied to a union of closed invariant subsets. Only
the second subset needs a dimension bound. The local result is used to extend
this map further into an invariant neighborhood.
-/

@[expose] public section

open Set Topology TopologicalSpace Metric Module MulAction TopComb

namespace KushkuleyBalanov

variable {G X V : Type*} [Group G] [Finite G] [TopologicalSpace X] [MetrizableSpace X]
  [MulAction G X] [ContinuousConstSMul G X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MulAction G (sphere (0 : V) 1)]
  [ContinuousConstSMul G (sphere (0 : V) 1)] {n : ℕ}

/-- Extend a sphere-valued equivariant map across a closed invariant set of
dimension at most that of the sphere. The given domain may have larger dimension. -/
theorem exists_extension_on_union_sphere
    (hv : n < finrank ℝ V) {A B : Set X} (ha : IsClosed A) (hi : ∀ g : G, ∀ a ∈ A, g • a ∈ A)
    (hfree : ∀ x ∉ A, ∀ g : G, g • x = x → g = 1)
    (hb : IsClosed B) (hj : ∀ g : G, ∀ b ∈ B, g • b ∈ B) (hd : HasCoveringDimLE B n)
    (f : C(A, sphere (0 : V) 1))
    (hf : ∀ g : G, ∀ a : A, f ⟨g • (a : X), hi g a a.2⟩ = g • f a) :
    ∃ (hu : ∀ g : G, ∀ a ∈ A ∪ B, g • a ∈ A ∪ B) (F : C(↥(A ∪ B), sphere (0 : V) 1)),
      (∀ g : G, ∀ x : ↥(A ∪ B), F ⟨g • (x : X), hu g x x.2⟩ = g • F x) ∧
      ∀ a : A, F ⟨a, Or.inl a.2⟩ = f a := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace G := Finite.compactSpace
  have : ContinuousSMul G X :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  have : ContinuousSMul G (sphere (0 : V) 1) :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  have hG := TopologicalGroup.isFiniteDimRealLieGroup_of_discreteTopology G
  have hu (g : G) (a : X) (h : a ∈ A ∪ B) : g • a ∈ A ∪ B := h.imp (hi g a) (hj g a)
  let S : SubMulAction G X := ⟨A ∪ B, hu⟩
  have hs : IsClosedEmbedding ((↑) : S → X) := (ha.union hb).isClosedEmbedding_subtypeVal
  have : MetrizableSpace S := hs.isEmbedding.metrizableSpace
  let D : Set S := ((↑) : S → X) ⁻¹' A
  have hd' : HasCoveringDimLE (Dᶜ : Set S) n := by
    have he : IsEmbedding (fun x : ↥(Dᶜ : Set S) => (x.val : X)) :=
      hs.isEmbedding.comp IsEmbedding.subtypeVal
    exact (he.codRestrict B fun x => Or.resolve_left x.val.2 x.2).hasCoveringDimLE hd
  have hdi (g : G) (a : S) (h : a ∈ D) : g • a ∈ D := hi g a h
  let p : C(D, A) := ⟨fun x => ⟨x.val, x.2⟩, by fun_prop⟩
  have hsfree (x : S) (hx : x ∉ D) : stabilizer G x = ⊥ := by
    refine bot_unique fun g hg => Subgroup.mem_bot.mpr (hfree x hx g ?_)
    exact congrArg Subtype.val (mem_stabilizer_iff.mp hg)
  obtain ⟨F, hF, hFa⟩ := corollary_1_4_lie hG
    (hasCoveringDimLE_free_image hG hdi hsfree hd') hv (ha.preimage hs.continuous) hdi hsfree
    (f.comp p) (fun g a => hf g (p a))
  exact ⟨hu, F, hF, fun a => hFa ⟨⟨a, Or.inl a.2⟩, a.2⟩⟩

/-- Equivariant neighborhood extension with an arbitrary sphere action. There
is no comparison between the two dimensions in this local version. -/
theorem exists_sphere_extension_near (hv : 0 < finrank ℝ V) {A : Set X} (ha : IsClosed A)
    (hi : ∀ g : G, ∀ a ∈ A, g • a ∈ A)
    (hfree : ∀ x ∉ A, ∀ g : G, g • x = x → g = 1)
    (hd : HasCoveringDimLE (Aᶜ : Set X) n) (f : C(A, sphere (0 : V) 1))
    (hf : ∀ g : G, ∀ a : A, f ⟨g • (a : X), hi g a a.2⟩ = g • f a) :
    ∃ (U : Set X) (_ : IsOpen U) (hu : A ⊆ U) (hiu : ∀ g : G, ∀ x ∈ U, g • x ∈ U)
      (F : C(U, sphere (0 : V) 1)),
      (∀ g : G, ∀ x : U, F ⟨g • (x : X), hiu g x x.2⟩ = g • F x) ∧
      ∀ a : A, F (inclusion hu a) = f a := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace G := Finite.compactSpace
  have : ContinuousSMul G X :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  have : ContinuousSMul G (sphere (0 : V) 1) :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  have hG := TopologicalGroup.isFiniteDimRealLieGroup_of_discreteTopology G
  have hfree' (x : X) (hx : x ∉ A) : stabilizer G x = ⊥ :=
    bot_unique fun g hg => Subgroup.mem_bot.mpr (hfree x hx g (mem_stabilizer_iff.mp hg))
  have hfin : (orbitTypeOf G '' Aᶜ).Finite := toFinite _
  refine theorem_1_3_local hG ha hi hfin ?_ f hf
  rintro H ⟨x, hx, rfl⟩
  rw [hfree' x hx]
  have he : pointsOfType G (⊥ : Subgroup G) \ A = Aᶜ := by
    ext y
    exact ⟨fun h => h.2, fun hy => ⟨congrArg OrbitType.mk (hfree' y hy), hy⟩⟩
  rw [he]
  let e := fixedSubMulActionBotHomeomorph G (sphere (0 : V) 1)
  have hE := (isEuclideanNeighborhoodRetract_sphere V hv).of_homeomorph e.symm
  have := hE.nonempty
  exact ⟨⟨n, hasCoveringDimLE_free_image hG hi hfree' hd⟩, isENR_iff.mpr hE⟩

end KushkuleyBalanov
