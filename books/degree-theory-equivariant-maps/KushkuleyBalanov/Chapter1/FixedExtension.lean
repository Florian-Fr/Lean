module

public import KushkuleyBalanov.Chapter1.Kuratowski
public import TopComb.TransformationGroups.StratumSections

/-!
# Extension from bounds on dimensions of fixed sets

Kushkuley and Balanov, Chapter 1, §1.3, Theorem 1.3, for a finite group.
For extension from A across B, local sections of the relative stratum of type H
take values in B ∩ Xᴴ. Thus the dimension bound concerns only this intersection,
even when the prescribed set A has larger dimension.
-/

@[expose] public section

open Set Topology TopologicalSpace MulAction TopComb

namespace KushkuleyBalanov

variable {G X Y : Type*} [Group G] [Finite G] [TopologicalSpace X] [MetrizableSpace X]
  [MulAction G X] [ContinuousConstSMul G X] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousConstSMul G Y] {A : Set X}

/-- An equivariant map on a closed invariant set extends to an invariant neighbourhood
when the source fixed sets are finite-dimensional and the relevant target fixed sets
are ENRs. No connectivity bound is needed. -/
theorem exists_extension_near_fixed (n : Subgroup G → ℕ)
    (hd : ∀ H : Subgroup G, HasCoveringDimLE (fixedSubMulAction H X) (n H))
    (ha : IsClosed A) (hi : ∀ g : G, ∀ a ∈ A, g • a ∈ A)
    (hy : ∀ x ∉ A, IsENR (fixedSubMulAction (stabilizer G x) Y))
    (f : C(A, Y)) (hf : ∀ g : G, ∀ a : A, f ⟨g • (a : X), hi g a a.2⟩ = g • f a) :
    ∃ (U : Set X) (_ : IsOpen U) (hu : A ⊆ U) (hiu : ∀ g : G, ∀ a ∈ U, g • a ∈ U)
      (F : C(U, Y)), (∀ g : G, ∀ x : U, F ⟨g • (x : X), hiu g x x.2⟩ = g • F x) ∧
      ∀ a : A, F (inclusion hu a) = f a := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace G := Finite.compactSpace
  have : ContinuousSMul G X :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  have : ContinuousSMul G Y :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  have hG := TopologicalGroup.isFiniteDimRealLieGroup_of_discreteTopology G
  refine theorem_1_3_local hG ha hi (toFinite _) ?_ f hf
  rintro H ⟨x, hx, rfl⟩
  refine ⟨⟨_, hasCoveringDimLE_orbit_image_of_fixedSubMulAction
    (S := pointsOfType G (stabilizer G x) \ A) ?_ hG
    (fun _ h => orbitTypeOf_eq_mk_iff_isOrbitOfType.mp h.1) (hd (stabilizer G x))⟩, hy x hx⟩
  intro g y h
  exact ⟨smul_mem_pointsOfType g h.1, fun hk => h.2 (by simpa using hi g⁻¹ _ hk)⟩

/-- Extend an equivariant map across a second closed invariant set B, with a separate
dimension and connectivity bound for each orbit type. -/
theorem exists_extension_on_union_fixed (n : Subgroup G → ℕ)
    (ha : IsClosed A) (hi : ∀ g : G, ∀ a ∈ A, g • a ∈ A)
    (hy : ∀ x ∉ A, let H := stabilizer G x
      CompactSpace (fixedSubMulAction H Y) ∧ IsENR (fixedSubMulAction H Y) ∧
      IsConnBelow (n H) (fixedSubMulAction H Y))
    {B : Set X} (hb : IsClosed B) (hj : ∀ g : G, ∀ b ∈ B, g • b ∈ B)
    (hd : ∀ H : Subgroup G, HasCoveringDimLE (B ∩ (fixedSubMulAction H X : Set X) : Set X) (n H))
    (f : C(A, Y)) (hf : ∀ g : G, ∀ a : A, f ⟨g • (a : X), hi g a a.2⟩ = g • f a) :
    ∃ (hu : ∀ g : G, ∀ a ∈ A ∪ B, g • a ∈ A ∪ B) (F : C(↥(A ∪ B), Y)),
      (∀ g : G, ∀ x : ↥(A ∪ B), F ⟨g • (x : X), hu g x x.2⟩ = g • F x) ∧
      ∀ a : A, F ⟨a, Or.inl a.2⟩ = f a := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace G := Finite.compactSpace
  have : ContinuousSMul G X :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  have : ContinuousSMul G Y :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  have hG := TopologicalGroup.isFiniteDimRealLieGroup_of_discreteTopology G
  have hu (g : G) (a : X) (h : a ∈ A ∪ B) : g • a ∈ A ∪ B := h.imp (hi g a) (hj g a)
  let S : SubMulAction G X := ⟨A ∪ B, hu⟩
  have hs : IsClosedEmbedding ((↑) : S → X) := (ha.union hb).isClosedEmbedding_subtypeVal
  have : MetrizableSpace S := hs.isEmbedding.metrizableSpace
  let D : Set S := ((↑) : S → X) ⁻¹' A
  have hdi (g : G) (a : S) (h : a ∈ D) : g • a ∈ D := hi g a h
  let p : C(D, A) := ⟨fun x => ⟨x.val, x.2⟩, by fun_prop⟩
  suffices ∃ F : C(S, Y), (∀ g : G, ∀ x : S, F (g • x) = g • F x) ∧
      ∀ a : D, F a = (f.comp p) a by
    obtain ⟨F, hF, hFa⟩ := this
    exact ⟨hu, F, hF, fun a => hFa ⟨⟨a, Or.inl a.2⟩, a.2⟩⟩
  refine theorem_1_3 hG (ha.preimage hs.continuous) hdi (toFinite _) ?_
    (f.comp p) (fun g a => hf g (p a))
  rintro H ⟨x, hx, he⟩
  have he' : stabilizer G (x : X) = H := by
    rw [← he]
    ext g
    simp only [mem_stabilizer_iff, Subtype.ext_iff, SubMulAction.val_smul]
  have htarget := hy x hx
  rw [he'] at htarget
  refine ⟨n H, ?_, htarget⟩
  have hinv (g : G) (y : S) (h : y ∈ pointsOfType G H \ D) : g • y ∈ pointsOfType G H \ D :=
    ⟨smul_mem_pointsOfType g h.1, fun hk => h.2 (by simpa using hdi g⁻¹ _ hk)⟩
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := S)
  refine hasCoveringDimLE_of_forall_exists_isOpen fun q => ?_
  obtain ⟨U, ho, hq, s, hsec⟩ := exists_local_fixed_section_of_stratum hinv hG
    (H := H) (fun _ h => orbitTypeOf_eq_mk_iff_isOrbitOfType.mp h.1) q
  refine ⟨U, ho, hq, ?_⟩
  have hemb : IsEmbedding s := by
    let π := Quotient.mk (orbitRel G S)
    apply IsEmbedding.of_comp s.continuous (show Continuous π from continuous_quot_mk)
    rw [show π ∘ s = fun u : U => u.1.1 from funext fun u => (hsec u).2.2]
    exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  refine ((hs.isEmbedding.comp hemb).codRestrict _ ?_).hasCoveringDimLE (hd H)
  intro u
  exact ⟨Or.resolve_left (s u).2 (hsec u).1.2,
    fun g hg => congrArg Subtype.val ((hsec u).2.1 g hg)⟩

/-- Global extension under fixed-set dimension bounds. Only stabilizers occurring
outside the prescribed domain impose conditions on the target. -/
theorem exists_extension_fixed (n : Subgroup G → ℕ)
    (hd : ∀ H : Subgroup G, HasCoveringDimLE (fixedSubMulAction H X) (n H))
    (ha : IsClosed A) (hi : ∀ g : G, ∀ a ∈ A, g • a ∈ A)
    (hy : ∀ x ∉ A, let H := stabilizer G x
      CompactSpace (fixedSubMulAction H Y) ∧ IsENR (fixedSubMulAction H Y) ∧
      IsConnBelow (n H) (fixedSubMulAction H Y))
    (f : C(A, Y)) (hf : ∀ g : G, ∀ a : A, f ⟨g • (a : X), hi g a a.2⟩ = g • f a) :
    ∃ F : C(X, Y), (∀ g : G, ∀ x, F (g • x) = g • F x) ∧ ∀ a : A, F a = f a := by
  obtain ⟨_, F, hF, hFa⟩ := exists_extension_on_union_fixed n ha hi hy isClosed_univ
    (fun _ _ _ => mem_univ _) (fun H => by rw [univ_inter]; exact hd H) f hf
  let i : C(X, ↥(A ∪ univ)) := ⟨fun x => ⟨x, Or.inr (mem_univ x)⟩, by fun_prop⟩
  exact ⟨F.comp i, fun g x => hF g (i x), hFa⟩

/-- If each source fixed set has dimension at most n H and the corresponding
target fixed set is a compact ENR connected below n H, extend the empty map. -/
theorem exists_equivariant_map_of_fixed (n : Subgroup G → ℕ)
    (hd : ∀ H : Subgroup G, HasCoveringDimLE (fixedSubMulAction H X) (n H))
    (hy : ∀ x : X, let H := stabilizer G x
      CompactSpace (fixedSubMulAction H Y) ∧ IsENR (fixedSubMulAction H Y) ∧
      IsConnBelow (n H) (fixedSubMulAction H Y)) :
    ∃ F : C(X, Y), ∀ (g : G) x, F (g • x) = g • F x := by
  let f : C(↥(∅ : Set X), Y) := ⟨fun x => False.elim x.2, continuous_of_discreteTopology⟩
  obtain ⟨F, hF, _⟩ := exists_extension_fixed n hd isClosed_empty (fun _ _ h => False.elim h)
    (fun x _ => hy x) f (fun _ x => False.elim x.2)
  exact ⟨F, hF⟩

omit [Finite G] in
/-- Fixed sets of actions by homeomorphisms on compact Hausdorff spaces are compact. -/
theorem compactSpace_fixedSubMulAction (H : Subgroup G) (Y : Type*) [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [MulAction G Y] [ContinuousConstSMul G Y] :
    CompactSpace (fixedSubMulAction H Y) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : ContinuousSMul G Y :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  exact isCompact_iff_compactSpace.mp (isClosed_fixedSubMulAction (H := H) (X := Y)).isCompact

end KushkuleyBalanov
