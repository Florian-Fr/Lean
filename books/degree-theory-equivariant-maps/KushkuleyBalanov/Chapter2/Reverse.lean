module

public import KushkuleyBalanov.Chapter1.Sphere
public import KushkuleyBalanov.Chapter2.Topological
public import TopComb.Dimension.FreeTarget
public import TopComb.Dimension.ManifoldDimension
public import TopComb.Dimension.Sphere
public import TopComb.TransformationGroups.OrbitDivisor

/-!
# Chapter 2, §2.2. Equivariant maps from a sphere to a free manifold

A reverse map reduces the degree calculation to comparison with the identity
on the sphere. In particular, the action on the manifold can be topological.
-/

@[expose] public section

noncomputable section

open TopComb Module Metric TauCeti TopologicalSpace

namespace KushkuleyBalanov

variable {G : Type} [Group G] {M E V : Type} [TopologicalSpace M] [CompactSpace M]
  [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Corollary 2.7** (p. 38), dimension bound for a nontrivial compact Lie group.
Dold's theorem only requires freeness on the target, and the action on the sphere
can be arbitrary. -/
theorem corollary_2_7_dimension [TopologicalSpace G] [CompactSpace G] [Nontrivial G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {k m : ℕ}
    (hE : finrank ℝ E = m) (hV : finrank ℝ V = k + 1)
    [MulAction G M] [ContinuousConstSMul G M]
    [MulAction G (sphere (0 : V) 1)] [ContinuousConstSMul G (sphere (0 : V) 1)]
    (hfree : ∀ x : M, ∀ g : G, g • x = x → g = 1)
    (f : C(sphere (0 : V) 1, M)) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    k ≤ m := by
  by_contra! h
  have hc := isConnBelow_sphere_of_finrank (V := V) (n := m + 1) (by omega)
  have : Nonempty M := hc.1.map f
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_lindelof E M
  have hd : HasCoveringDimLE M m :=
    coveringDim_le_iff.mp (by rw [coveringDim_eq_of_chartedSpace (E := E), hE])
  exact (GIndex.isEmpty_equivariantMap_of_hasCoveringDimLE_lie hG hc
    (fun {g x} => hfree x g) hd).false ⟨f, hf⟩

variable {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)]
  (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
  [MulAction G (sphere (0 : V) 1)] [ContinuousConstSMul G (sphere (0 : V) 1)]

/-- **Corollary 2.1** (p. 36) for an arbitrary sphere action when the
complement of the prescribed set is free. -/
theorem corollary_2_1 [Finite G] (f : C(sphere (0 : V) 1, sphere (0 : V) 1))
    (hf : ∀ (g : G) x, f (g • x) = g • f x)
    {N : Set (sphere (0 : V) 1)} (hi : ∀ (g : G) x, x ∈ N → g • x ∈ N)
    (hfree : ∀ x ∉ N, ∀ g : G, g • x = x → g = 1)
    (H : C(N × unitInterval, sphere (0 : V) 1))
    (hH : ∀ (g : G) (x : N) t, H (⟨g • x.val, hi g x x.2⟩, t) = g • H (x, t))
    (h₀ : ∀ x : N, H (x, 0) = f x) (h₁ : ∀ x : N, H (x, 1) = x) :
    oS.degree oS finrank_euclideanSpace_fin f ≡ 1 [ZMOD (Nat.card G : ℤ)] := by
  have : ConnectedSpace (sphere (0 : V) 1) := BoundaryDegree.connectedSpace_sphere (m := m)
  have hd := theorem_2_1_topological finrank_euclideanSpace_fin f
    (ContinuousMap.id _) hf (fun _ _ => rfl) hi hfree H hH h₀ h₁ oS oS
  rwa [HomologicalOrientation.degree_id] at hd

/-- **Corollary 2.1**, free finite action. -/
theorem corollary_2_1_free [Finite G]
    (hfree : ∀ x : sphere (0 : V) 1, ∀ g : G, g • x = x → g = 1)
    (f : C(sphere (0 : V) 1, sphere (0 : V) 1))
    (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    oS.degree oS finrank_euclideanSpace_fin f ≡ 1 [ZMOD (Nat.card G : ℤ)] :=
  corollary_2_1 oS f hf (N := ∅) (by simp) (fun x _ => hfree x)
    (f.comp ⟨fun z => z.1.val, by fun_prop⟩) (fun _ x => x.property.elim)
    (fun x => x.property.elim) (fun x => x.property.elim)

variable [ConnectedSpace M] [MulAction G M]
  (o : HomologicalOrientation M E (m + 1)) (hE : finrank ℝ E = m + 1)
  (f : C(sphere (0 : V) 1, M)) (hf : ∀ (g : G) x, f (g • x) = g • f x)

include hf in
/-- With an equivariant reverse map, the two degrees are inverses modulo the
group order. This requires only the sphere action to be free. -/
theorem degree_mul_degree_modEq_one [Finite G]
    (hfree : ∀ x : sphere (0 : V) 1, ∀ g : G, g • x = x → g = 1)
    (F : C(M, sphere (0 : V) 1)) (hF : ∀ (g : G) x, F (g • x) = g • F x) :
    o.degree oS hE F * oS.degree o finrank_euclideanSpace_fin f ≡ 1
      [ZMOD (Nat.card G : ℤ)] := by
  have h := corollary_2_1_free oS hfree (F.comp f)
    (fun g x => by simp only [ContinuousMap.comp_apply, hf, hF])
  rwa [oS.degree_comp o oS finrank_euclideanSpace_fin hE finrank_euclideanSpace_fin
    F.continuous.isProperMap f.continuous.isProperMap] at h

variable [ContinuousConstSMul G M]

include hf hE in
/-- **Corollary 2.7** (p. 38), equal dimensions and a finite group. The sphere action
is automatically free because the target action is free. -/
theorem corollary_2_7_finite [Finite G] (hfree : ∀ x : M, ∀ g : G, g • x = x → g = 1) :
    IsCoprime (oS.degree o finrank_euclideanSpace_fin f) (Nat.card G : ℤ) := by
  obtain ⟨hmetr, hsc⟩ := metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
    (fun x : M => ⟨_, isLocallyEuclideanAt_of_chartedSpace (E := E) x⟩)
  have hd : HasCoveringDimLE M (m + 1) :=
    coveringDim_le_iff.mp (by rw [coveringDim_eq_of_chartedSpace (E := E), hE])
  have hv : m + 1 < finrank ℝ V := by rw [Fact.out (p := finrank ℝ V = m + 1 + 1)]; omega
  obtain ⟨_, F₀, hF₀, -⟩ := exists_extension_on_union_sphere (V := V) hv
    (isClosed_empty (X := M)) (fun (_ : G) _ h => h.elim) (fun x _ => hfree x)
    isClosed_univ (fun _ _ _ => Set.mem_univ _)
    (Topology.IsEmbedding.subtypeVal.hasCoveringDimLE hd)
    ⟨isEmptyElim, continuous_of_discreteTopology⟩ (fun _ a => isEmptyElim a)
  let j : C(M, ↥((∅ : Set M) ∪ Set.univ)) :=
    ⟨fun x => ⟨x, Or.inr (Set.mem_univ x)⟩, by fun_prop⟩
  let F := F₀.comp j
  have hF (g : G) (x : M) : F (g • x) = g • F x := hF₀ g (j x)
  have hs (x : sphere (0 : V) 1) (g : G) (hg : g • x = x) : g = 1 :=
    hfree (f x) g ((hf g x).symm.trans (congrArg f hg))
  have he := degree_mul_degree_modEq_one oS o hE f hf hs F hF
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp he
  refine ⟨o.degree oS hE F, c, ?_⟩
  rw [mul_comm c, ← hc, add_sub_cancel]

include hf hE in
/-- Restriction to a freely acting subgroup of a possibly nonfree group. -/
theorem isCoprime_degree_of_free_subgroup (H : Subgroup G) [Finite H]
    (hfree : ∀ x : M, ∀ g : H, g • x = x → g = 1) :
    IsCoprime (oS.degree o finrank_euclideanSpace_fin f) (Nat.card H : ℤ) := by
  have : ContinuousConstSMul H M := ⟨fun g => continuous_const_smul (g : G)⟩
  exact corollary_2_7_finite (G := H) oS o hE f
    (fun g x => hf g x) hfree

include hf hE in
/-- **Corollary 2.7** (p. 38), equal dimensions and an infinite compact Lie group.
Apply the finite case to cyclic subgroups of all positive orders. -/
theorem corollary_2_7_infinite [TopologicalSpace G] [CompactSpace G] [Infinite G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hfree : ∀ x : M, ∀ g : G, g • x = x → g = 1) :
    oS.degree o finrank_euclideanSpace_fin f = 1 ∨ oS.degree o finrank_euclideanSpace_fin f = -1 :=
  Int.isUnit_iff.mp (isUnit_of_isCoprime_finite_subgroup_card hG fun H _ =>
    isCoprime_degree_of_free_subgroup oS o hE f hf H
      (fun x g hx => Subtype.ext (hfree x g hx)))

include hf hE in
/-- **Corollary 2.7** (p. 38), degree conclusion. For infinite groups the group
cardinal is represented by zero, so coprimality means the degree is a unit. -/
theorem corollary_2_7 [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hfree : ∀ x : M, ∀ g : G, g • x = x → g = 1) :
    IsCoprime (oS.degree o finrank_euclideanSpace_fin f) (Nat.card G : ℤ) := by
  rcases finite_or_infinite G with h | h
  · exact corollary_2_7_finite oS o hE f hf hfree
  rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero, isCoprime_zero_right, Int.isUnit_iff]
  exact corollary_2_7_infinite oS o hE f hf hG hfree

include hf hE in
/-- **Corollary 2.8** (p. 38) when some nontrivial subgroup acts freely on the manifold.
The family may contain a representative of every orbit type, with repetitions allowed. -/
theorem corollary_2_8_of_free_subgroup [Finite G] (H : Subgroup G) [Nontrivial H]
    (hfree : ∀ x : M, ∀ g : H, g • x = x → g = 1) {ι : Type*} [Fintype ι] (x : ι → M) :
    ¬ oS.degree o finrank_euclideanSpace_fin f ≡ 0
      [ZMOD (↑(Finset.univ.gcd (fun i => (MulAction.stabilizer G (x i)).index) : ℕ) : ℤ)] := by
  have h := isCoprime_degree_of_free_subgroup oS o hE f hf H hfree
  have hd := card_dvd_gcd_stabilizer_index_of_free_subgroup H hfree x
  intro he
  rw [Int.modEq_iff_dvd, zero_sub, dvd_neg] at he
  have hu := h.symm.isUnit_of_dvd ((Int.natCast_dvd_natCast.mpr hd).trans he)
  have hlt : 1 < Nat.card H := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  rw [Int.isUnit_iff] at hu
  omega

end KushkuleyBalanov
