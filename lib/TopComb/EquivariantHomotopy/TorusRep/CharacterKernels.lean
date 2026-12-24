module

public import TopComb.EquivariantHomotopy.HomotopyRepresentation
public import TopComb.EquivariantHomotopy.TorusKernels
public import TopComb.TransformationGroups.ClosedSubgroupInduction
public import TopComb.TransformationGroups.PrincipalOrbit
public import TopComb.GCW.Topology

/-!
# Kernels of characters of a torus and finite complexes

* `TopComb.TorusRep.finite_kernels`: a proper closed subgroup of a torus contains only finitely many
  kernels of nontrivial characters;
* `TopComb.TorusRep.finite_stabilizers`: finitely many orbit types of an abelian group are finitely
  many isotropy groups;
* `TopComb.TorusRep.compactSpace_of_finiteComplex`: finite complexes of a compact group are compact;
* `TopComb.TorusRep.exists_sum_eq`: triangular systems of equations over a finite ordered set.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

namespace TopComb.TorusRep

section Kernels

variable {T : Type*} [CommGroup T] [TopologicalSpace T] [CompactSpace T]

/-- **Kernels of characters**: a proper closed subgroup `P` of a compact abelian Lie group contains
only finitely many kernels of characters onto the circle. -/
theorem finite_kernels (hT : TopologicalGroup.IsFiniteDimRealLieGroup T) {P : Subgroup T}
    (hP : IsClosed (P : Set T)) (hne : P ≠ ⊤) :
    {S : Subgroup T | (∃ χ : T →ₜ* Circle, Function.Surjective χ ∧ S = χ.toMonoidHom.ker) ∧
      S ≤ P}.Finite := by
  have hPL := isFiniteDimRealLieGroup_subgroup_of_isClosed hT P hP
  have := hT.isTopologicalGroup
  have : CompactSpace P := isCompact_iff_compactSpace.mp hP.isCompact
  have := locallyConnectedSpace_of_isFiniteDimRealLieGroup hPL
  let N : Subgroup P := Subgroup.connectedComponentOfOne P
  have hN : IsClosed (N : Set P) := isClosed_connectedComponent
  have : N.FiniteIndex := (finiteIndex_iff_connectedComponentOfOne_le hN).mpr le_rfl
  have : Finite (Ici N) := Finite.of_equiv _ (QuotientGroup.comapMk'OrderIso N).toEquiv
  have hle (S : Subgroup T) (χ : T →ₜ* Circle) (hχ : Function.Surjective χ)
      (hS : S = χ.toMonoidHom.ker) (hSP : S ≤ P) : N ≤ S.subgroupOf P := by
    have : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
    have : ConnectedSpace N := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
    let ψ : N →ₜ* Circle :=
      { toMonoidHom := χ.toMonoidHom.comp (P.subtype.comp N.subtype)
        continuous_toFun := χ.continuous.comp (continuous_subtype_val.comp continuous_subtype_val) }
    by_contra h
    have hψ : ψ ≠ 1 := fun h1 => h fun g hg => by
      change (g : T) ∈ S
      rw [hS]
      exact DFunLike.congr_fun h1 ⟨g, hg⟩
    refine hne (eq_top_iff.mpr fun t _ => ?_)
    obtain ⟨g, hg⟩ := TorusWeights.surjective_of_ne_one hψ (χ t)
    have h1 : t * (g : P)⁻¹ ∈ S := by
      rw [hS]
      change χ (t * ((g : P) : T)⁻¹) = 1
      rw [map_mul, map_inv, show χ ((g : P) : T) = χ t from hg, mul_inv_cancel]
    simpa using P.mul_mem (hSP h1) (g : P).2
  refine Set.Finite.of_finite_image (f := fun S => S.subgroupOf P)
    ((toFinite (Ici N)).subset ?_) ?_
  · rintro _ ⟨S, ⟨⟨χ, hχ, hS⟩, hSP⟩, rfl⟩
    exact hle S χ hχ hS hSP
  · rintro S ⟨-, hS⟩ S' ⟨-, hS'⟩ h
    rw [← Subgroup.map_subgroupOf_eq_of_le hS, ← Subgroup.map_subgroupOf_eq_of_le hS']
    exact congrArg _ h

end Kernels

section Spaces

variable {T X : Type*} [CommGroup T] [TopologicalSpace X] [MulAction T X]

omit [TopologicalSpace X] in
/-- For an abelian group the orbit types are the isotropy groups. -/
theorem finite_stabilizers (h : (range (orbitTypeOf T : X → OrbitType T)).Finite) :
    (range fun x : X => stabilizer T x).Finite := by
  refine Set.Finite.of_finite_image (f := OrbitType.mk) (h.subset ?_) ?_
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩
  · rintro H - K - h
    obtain ⟨a, rfl⟩ := orbitType_mk_eq_mk_iff.mp h
    ext g
    simp [Subgroup.mem_map]

variable [TopologicalSpace T] [CompactSpace T] [ContinuousSMul T X]

/-- **Finite complexes are compact.** -/
theorem compactSpace_of_finiteComplex (h : HomotopyRep.FiniteComplex T X) : CompactSpace X := by
  obtain ⟨K, hK⟩ := h
  have hf (n : ℕ) : Finite (K.cell n) :=
    Finite.of_injective (fun j => (⟨n, j⟩ : Σ n, K.cell n)) sigma_mk_injective
  have hc (n : ℕ) : IsCompact (K.skeletonLT n) := by
    induction n with
    | zero => rw [K.skeletonLT_zero]; exact isCompact_empty
    | succ n ih =>
      have := hf n
      have h1 : IsCompact (⋃ j : K.cell n, range fun p : T × CubeDisk n =>
          p.1 • K.charMap n j p.2) := isCompact_iUnion fun j =>
        isCompact_range (continuous_fst.smul (((K.cells n).charMap j).continuous.comp
          continuous_snd))
      refine (ih.union h1).of_isClosed_subset (K.isClosed_skeletonLT _) fun y hy => ?_
      by_cases hyA : y ∈ K.skeletonLT n
      · exact .inl hyA
      · obtain ⟨j, g, x, -, hx⟩ := (K.cells n).exists_eq y hy hyA
        exact .inr (mem_iUnion.mpr ⟨j, (g, x), hx⟩)
  have hN : ∃ N, ∀ c : Σ n, K.cell n, c.1 < N := by
    obtain ⟨N, hN⟩ := (finite_range fun c : Σ n, K.cell n => c.1).bddAbove
    exact ⟨N + 1, fun c => Nat.lt_succ_of_le (hN ⟨c, rfl⟩)⟩
  obtain ⟨N, hN⟩ := hN
  have key (m : ℕ) : K.skeletonLT m ⊆ K.skeletonLT N := by
    induction m with
    | zero => rw [K.skeletonLT_zero]; exact empty_subset _
    | succ m ih =>
      intro y hy
      by_cases hyA : y ∈ K.skeletonLT m
      · exact ih hyA
      · obtain ⟨j, -⟩ := (K.cells m).exists_eq y hy hyA
        exact K.skeletonLT_mono (hN ⟨m, j⟩) hy
  refine ⟨(hc N).of_isClosed_subset isClosed_univ fun x _ => ?_⟩
  have hx : x ∈ ⋃ n, K.skeletonLT n := by rw [K.iUnion_skeletonLT]; trivial
  obtain ⟨m, hm⟩ := mem_iUnion.mp hx
  exact key m hm

end Spaces

section Triangular

open scoped Classical in
/-- **Triangular systems** over a finite set in a partial order. -/
theorem exists_sum_eq {P : Type*} [PartialOrder P] (D : Finset P) (g : P → ℤ) :
    ∃ n : P → ℤ, ∀ S ∈ D, g S = ∑ S' ∈ D with S ≤ S', n S' := by
  induction D using Finset.strongInduction with
  | H D ih =>
    rcases D.eq_empty_or_nonempty with rfl | hD
    · exact ⟨0, fun S h => (Finset.notMem_empty S h).elim⟩
    obtain ⟨S₀, hS₀, hmin⟩ := D.exists_minimal hD
    obtain ⟨n, hn⟩ := ih (D.erase S₀) (Finset.erase_ssubset hS₀)
    let c : ℤ := g S₀ - ∑ S' ∈ D.erase S₀ with S₀ ≤ S', n S'
    have h0 (S : P) : ∑ S' ∈ D.erase S₀ with S ≤ S', Function.update n S₀ c S' =
        ∑ S' ∈ D.erase S₀ with S ≤ S', n S' := Finset.sum_congr rfl fun S' h =>
      Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_filter.mp h).1) _ _
    refine ⟨Function.update n S₀ c, fun S hS => ?_⟩
    rw [← Finset.insert_erase hS₀, Finset.filter_insert]
    by_cases h : S = S₀
    · subst h
      rw [ite_eq_left le_rfl, Finset.sum_insert (by simp), h0, Function.update_self]
      ring
    · rw [ite_eq_right fun hle => h (le_antisymm hle (hmin hS hle)), h0]
      exact hn S (Finset.mem_erase.mpr ⟨h, hS⟩)

end Triangular

end TopComb.TorusRep
