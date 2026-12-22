module

public import KushkuleyBalanov.Chapter1.Free
public import TopComb.Dimension.Sphere
public import TopComb.TransformationGroups.SphereAction
import Mathlib.Topology.Separation.PerfectlyNormal

/-!
# Extension into a representation sphere

Kushkuley and Balanov, Chapter 1, §1.3, Corollary 1.4 (p. 27). The dimension of
the ambient representation exceeds the covering dimension of the free complement.
The sphere can carry any continuous action for the extension argument.
-/

@[expose] public section

open Set Module Metric TopologicalSpace MulAction TopComb

namespace KushkuleyBalanov

variable {G X V : Type*} [Group G] [TopologicalSpace X] [MetrizableSpace X]
  [MulAction G X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {A : Set X} {n : ℕ}

/-- Corollary 1.4 with the compact Lie group and orbit dimension hypotheses
of Lemma 1.17, allowing any continuous action on the target sphere. -/
theorem corollary_1_4_lie [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [ContinuousSMul G X] [MulAction G (sphere (0 : V) 1)]
    [ContinuousSMul G (sphere (0 : V) 1)] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hdim : HasCoveringDimLE (Quotient.mk (orbitRel G X) '' Aᶜ : Set (orbitRel.Quotient G X)) n)
    (hv : n < finrank ℝ V) (ha : IsClosed A) (hi : ∀ g : G, ∀ a ∈ A, g • a ∈ A)
    (hfree : ∀ x ∉ A, stabilizer G x = ⊥) (f : C(A, sphere (0 : V) 1))
    (hf : ∀ g : G, ∀ a : A, f ⟨g • (a : X), hi g a a.2⟩ = g • f a) :
    ∃ F : C(X, sphere (0 : V) 1), (∀ g : G, ∀ x, F (g • x) = g • F x) ∧
      ∀ a : A, F a = f a := by
  have hn := isConnBelow_sphere_of_finrank hv
  have := hn.1
  exact lemma_1_17 hG ha hi hfree
    (isENR_iff.mpr (isEuclideanNeighborhoodRetract_sphere V (by omega))) hn f hf hdim

variable [Finite G] [ContinuousConstSMul G X]

/-- Corollary 1.4 assuming a dimension bound only off the prescribed closed set. -/
theorem corollary_1_4_compl (hdim : HasCoveringDimLE (Aᶜ : Set X) n)
    (hv : n < finrank ℝ V) (ρ : G →* (V ≃L[ℝ] V)) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
    (ha : IsClosed A) (hi : ∀ g : G, ∀ a ∈ A, g • a ∈ A)
    (hfree : ∀ x ∉ A, ∀ g : G, g • x = x → g = 1) (f : C(A, sphere (0 : V) 1))
    (hf : ∀ g : G, ∀ a : A, (f ⟨g • (a : X), hi g a a.2⟩ : V) = ρ g (f a)) :
    ∃ F : C(X, sphere (0 : V) 1), (∀ g x, (F (g • x) : V) = ρ g (F x)) ∧
      ∀ a : A, F a = f a := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace G := Finite.compactSpace
  have : ContinuousSMul G X :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  let _ : MulAction G (sphere (0 : V) 1) := MulAction.compHom _ (sphereActionHom ρ hρ)
  have : ContinuousSMul G (sphere (0 : V) 1) :=
    ⟨continuous_prod_of_discrete_left.mpr (continuous_sphereActionHom ρ hρ)⟩
  have hn := isConnBelow_sphere_of_finrank hv
  have := hn.1
  have hfree' (x : X) (hx : x ∉ A) : stabilizer G x = ⊥ :=
    bot_unique fun g hg => Subgroup.mem_bot.mpr (hfree x hx g (mem_stabilizer_iff.mp hg))
  obtain ⟨F, hF, hFa⟩ := lemma_1_17_of_dim
    (TopologicalGroup.isFiniteDimRealLieGroup_of_discreteTopology G) ha hi hfree'
    (isENR_iff.mpr (isEuclideanNeighborhoodRetract_sphere V (by omega))) hn f
    (fun g a => Subtype.ext (hf g a)) hdim
  exact ⟨F, fun g x => congrArg Subtype.val (hF g x), hFa⟩

/-- **Corollary 1.4** (p. 27). Every equivariant map into a representation sphere
extends when the action is free off its domain and the sphere has dimension at
least that of the metrizable source. -/
theorem corollary_1_4 (hdim : HasCoveringDimLE X n) (hv : n < finrank ℝ V)
    (ρ : G →* (V ≃L[ℝ] V)) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
    (ha : IsClosed A) (hi : ∀ g : G, ∀ a ∈ A, g • a ∈ A)
    (hfree : ∀ x ∉ A, ∀ g : G, g • x = x → g = 1) (f : C(A, sphere (0 : V) 1))
    (hf : ∀ g : G, ∀ a : A, (f ⟨g • (a : X), hi g a a.2⟩ : V) = ρ g (f a)) :
    ∃ F : C(X, sphere (0 : V) 1), (∀ g x, (F (g • x) : V) = ρ g (F x)) ∧
      ∀ a : A, F a = f a :=
  corollary_1_4_compl (Topology.IsEmbedding.subtypeVal.hasCoveringDimLE hdim)
    hv ρ hρ ha hi hfree f hf

/-- The empty-domain form of Corollary 1.4 gives an equivariant map on a free space. -/
theorem corollary_1_4_free (hdim : HasCoveringDimLE X n) (hv : n < finrank ℝ V)
    (ρ : G →* (V ≃L[ℝ] V)) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
    (hfree : ∀ x : X, ∀ g : G, g • x = x → g = 1) :
    ∃ F : C(X, sphere (0 : V) 1), ∀ g x, (F (g • x) : V) = ρ g (F x) := by
  obtain ⟨F, hF, -⟩ := corollary_1_4 hdim hv ρ hρ (isClosed_empty (X := X))
    (fun _ _ h => h.elim) (fun x _ => hfree x) ⟨isEmptyElim, continuous_of_discreteTopology⟩
    fun _ a => isEmptyElim a
  exact ⟨F, hF⟩

/-- A prescribed nonnegative invariant radius can vanish on a set with arbitrary
isotropy. Positive radii require only a free action on their locus. -/
theorem corollary_1_4_radius (hdim : HasCoveringDimLE X n) (hv : n < finrank ℝ V)
    (ρ : G →* (V ≃L[ℝ] V)) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
    (r : C(X, ℝ)) (hr : ∀ x, 0 ≤ r x) (hi : ∀ (g : G) x, r (g • x) = r x)
    (hfree : ∀ x, r x ≠ 0 → ∀ g : G, g • x = x → g = 1) :
    ∃ F : C(X, V), (∀ g x, F (g • x) = ρ g (F x)) ∧ ∀ x, ‖F x‖ = r x := by
  classical
  let S : SubMulAction G X :=
    ⟨{x | r x ≠ 0}, fun g x hx => show r (g • x) ≠ 0 by rw [hi]; exact hx⟩
  have hs : Topology.IsEmbedding ((↑) : S → X) := Topology.IsEmbedding.subtypeVal
  have : MetrizableSpace S := hs.metrizableSpace
  have : ContinuousConstSMul G S := ⟨fun g =>
    ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨f, hf⟩ := corollary_1_4_free (hs.hasCoveringDimLE hdim) hv ρ hρ
    fun x g hg => hfree x x.2 g (congrArg Subtype.val hg)
  let F (x : X) := if hx : x ∈ S then r x • (f ⟨x, hx⟩ : V) else 0
  have hmem (x : S) : F x = r x • (f x : V) := dite_eq_left x.2
  have hout (x : X) (hx : r x = 0) : F x = 0 :=
    dite_eq_right (show x ∉ S from fun h => h hx)
  have hn (x : X) : ‖F x‖ = r x := by
    by_cases hx : r x = 0
    · rw [hout x hx, norm_zero, hx]
    rw [hmem ⟨x, hx⟩, norm_smul, mem_sphere_zero_iff_norm.mp (f ⟨x, hx⟩).2,
      mul_one, Real.norm_eq_abs, abs_of_nonneg (hr x)]
  have hc : ContinuousOn F (S : Set X) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((r.continuous.comp continuous_subtype_val).smul
      (continuous_subtype_val.comp f.continuous)).congr fun x => (hmem x).symm
  have hc' : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : r x = 0
    · rw [ContinuousAt, hout x hx, tendsto_zero_iff_norm_tendsto_zero]
      simpa only [Function.comp_def, hn, hx] using (r.continuous.tendsto x)
    exact hc.continuousAt ((isOpen_ne_fun r.continuous continuous_const).mem_nhds hx)
  refine ⟨⟨F, hc'⟩, fun g x => ?_, hn⟩
  change F (g • x) = ρ g (F x)
  by_cases hx : r x = 0
  · rw [hout x hx, hout _ ((hi g x).trans hx), map_zero]
  let y : S := ⟨x, hx⟩
  have hy : F (g • x) = r (g • x) • (f (g • y) : V) := hmem (g • y)
  rw [hy, hi, hf, show F x = r x • (f y : V) from hmem y, map_smul]

/-- Any closed invariant subset containing every nonfree point is exactly the
zero set of an equivariant map into the closed unit ball in this dimension range. -/
theorem corollary_1_4_prescribed_zeros (hdim : HasCoveringDimLE X n) (hv : n < finrank ℝ V)
    (ρ : G →* (V ≃L[ℝ] V)) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
    (ha : IsClosed A) (hi : ∀ g : G, ∀ a ∈ A, g • a ∈ A)
    (hfree : ∀ x ∉ A, ∀ g : G, g • x = x → g = 1) :
    ∃ F : C(X, V), (∀ g x, F (g • x) = ρ g (F x)) ∧ (∀ x, ‖F x‖ ≤ 1) ∧ F ⁻¹' {0} = A := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace G := Finite.compactSpace
  have : ContinuousSMul G X :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  let π : C(X, orbitRel.Quotient G X) := ⟨Quotient.mk (orbitRel G X), continuous_quotient_mk'⟩
  obtain ⟨r, he, hr⟩ := perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.mp
    (inferInstanceAs (PerfectlyNormalSpace (orbitRel.Quotient G X))) (π '' A)
    (isClosedMap_orbitRel_mk _ ha)
  have hz (x : X) : r (π x) = 0 ↔ x ∈ A := by
    change π x ∈ r ⁻¹' {0} ↔ x ∈ A
    rw [← he]
    refine ⟨?_, fun h => mem_image_of_mem _ h⟩
    rintro ⟨a, ha', hax⟩
    obtain ⟨g, hg⟩ : a ∈ orbit G x := Quotient.exact hax
    simpa [← hg] using hi g⁻¹ a ha'
  obtain ⟨F, hF, hn⟩ := corollary_1_4_radius hdim hv ρ hρ (r.comp π)
    (fun x => (hr (π x)).1) (fun g x => congrArg r (show π (g • x) = π x from
      Quotient.sound ⟨g, rfl⟩)) (fun x hx => hfree x fun h => hx ((hz x).mpr h))
  refine ⟨F, hF, fun x => (hn x).le.trans (hr (π x)).2, ?_⟩
  ext x
  exact norm_eq_zero.symm.trans (by rw [hn]; exact hz x)

end KushkuleyBalanov
