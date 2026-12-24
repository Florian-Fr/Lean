module

public import TopComb.CechBorel.ProjectiveFixedSet
public import TopComb.Cech.ZeroConnected

/-!
# Fixed sets of `p`-groups on cohomology projective spaces

The inductive application of Theorem VII.3.1 (G. E. Bredon, *Introduction to Compact
Transformation Groups*, Academic Press, 1972, p. 394): if a finite `p`-group `Q` acts on the
finitistic space `X ∼_p Pʰ(n)`, `n ≥ 1`, then every component `S` of `X^Q` satisfies
`S ∼_p Pᵏ(m)` with `1 ≤ m ≤ n`, and `Ȟⁿ(X; ℤ_p) → Ȟⁿ(S; ℤ_p)` is an isomorphism if `m = n` and
`k ≥ 1` (`TopComb.CechBorel.exists_isProjectivePiece_pGroup`). For `k = 0`, that is for acyclic
components, the number `m` is arbitrary.
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum MulAction Set

universe u

namespace TopComb.Cech

/-- Truncated generators are carried to truncated generators by isomorphisms. -/
theorem _root_.TopComb.IsTruncatedGenerator.map_algEquiv {R A B : Type*} [CommRing R] [Ring A]
    [Algebra R A] [Ring B] [Algebra R B] {h : ℕ} {b : A} (hb : IsTruncatedGenerator R h b)
    (e : A ≃ₐ[R] B) : IsTruncatedGenerator R h (e b) := by
  obtain ⟨f, hf⟩ := hb
  exact ⟨f.trans e, congrArg e hf⟩

variable {R : Type} [CommRing R] {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]

/-- The homomorphism induced by `e⁻¹` is inverse to the one induced by the homeomorphism `e`. -/
theorem groupMap_homeomorph_symm_apply (e : Y ≃ₜ Z) (n : ℕ) (x : CohomologyGroup R Z n) :
    groupMap e.symm.continuous n (groupMap e.continuous n x) = x := by
  rw [← groupMap_comp e.symm.continuous e.continuous (e.continuous.comp e.symm.continuous)]
  have h : (e : Y → Z) ∘ e.symm = id := e.self_comp_symm
  have h1 : ∀ (f : Z → Z) (hf : Continuous f), f = id → groupMap hf n x = x := by
    rintro f hf rfl
    exact groupMap_id hf x
  exact h1 _ _ h

/-- Homeomorphisms induce isomorphisms. -/
theorem bijective_groupMap_homeomorph (e : Y ≃ₜ Z) (n : ℕ) :
    Function.Bijective (groupMap (R := R) e.continuous n) :=
  Function.bijective_iff_has_inverse.2 ⟨groupMap e.symm.continuous n,
    groupMap_homeomorph_symm_apply e n, groupMap_homeomorph_symm_apply e.symm n⟩

/-- **Cohomology projective spaces are invariant under homeomorphisms.** -/
theorem IsCohomologyProjectiveSpace.of_homeomorph {h n : ℕ}
    (hZ : IsCohomologyProjectiveSpace R Z h n) (e : Y ≃ₜ Z) :
    IsCohomologyProjectiveSpace R Y h n := by
  obtain ⟨a, ha⟩ := hZ
  have hinv : ∀ {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] (e : Y ≃ₜ Z)
      (x : CohomologyRing R Z),
      cohomologyRingMap e.symm.continuous (cohomologyRingMap e.continuous x) = x :=
    fun e x => DFinsupp.ext fun i => by
      rw [cohomologyRingMap_apply, cohomologyRingMap_apply, groupMap_homeomorph_symm_apply]
  let E : CohomologyRing R Z ≃ₐ[R] CohomologyRing R Y :=
    AlgEquiv.ofAlgHom (cohomologyRingMap e.continuous) (cohomologyRingMap e.symm.continuous)
      (AlgHom.ext fun x => hinv e.symm x) (AlgHom.ext fun x => hinv e x)
  refine ⟨groupMap e.continuous n a, ?_⟩
  rw [← cohomologyRingMap_of]
  exact ha.map_algEquiv E

/-- For `h = 0` the degree of the generator is arbitrary. -/
theorem IsCohomologyProjectiveSpace.zero_degree {k : Type} [Field k] {n : ℕ}
    (hY : IsCohomologyProjectiveSpace k Y 0 n) (m : ℕ) : IsCohomologyProjectiveSpace k Y 0 m := by
  obtain ⟨a, ha⟩ := hY
  exact isTruncatedPolynomial_zero m ha.finrank_eq

end TopComb.Cech

namespace TopComb.CechBorel

variable (p : ℕ) [Fact p.Prime]

/-- **Pieces of a cohomology projective space** `X ∼_p Pʰ(n)`: a map `f : Z → X` with
`Z ∼_p Pᵏ(m)`, `1 ≤ m ≤ n`, with `m` even if `p` is odd and `n` is even, such that
`f^* : Ȟⁿ(X; ℤ_p) → Ȟⁿ(Z; ℤ_p)` is an isomorphism if `m = n` and `k ≥ 1`. -/
structure IsProjectivePiece {Z X : Type u} [TopologicalSpace Z] [TopologicalSpace X] {f : Z → X}
    (hf : Continuous f) (n k m : ℕ) : Prop where
  one_le : 1 ≤ m
  le : m ≤ n
  projective : Cech.IsCohomologyProjectiveSpace (ZMod p) Z k m
  even : p ≠ 2 → Even n → Even m
  bijective : 1 ≤ k → m = n → Function.Bijective (Cech.groupMap (R := ZMod p) hf n)

variable {p}

omit [Fact p.Prime] in
/-- The cohomology of `Y ∼_p P⁰(m)` vanishes in positive degrees. -/
theorem subsingleton_of_projective_zero {Y : Type u} [TopologicalSpace Y] {m n : ℕ}
    (hY : Cech.IsCohomologyProjectiveSpace (ZMod p) Y 0 m) (hn : 1 ≤ n) :
    Subsingleton (Cech.CohomologyGroup (ZMod p) Y n) := by
  obtain ⟨a, ha⟩ := hY
  exact subsingleton_of_bijective_powers ha.bijective fun j hj hij => by
    rw [Nat.le_zero.1 hj, zero_mul] at hij
    omega

variable {W Z X : Type u} [TopologicalSpace W] [TopologicalSpace Z] [TopologicalSpace X]

/-- **Pieces of pieces are pieces.** -/
theorem IsProjectivePiece.comp {f : Z → X} {hf : Continuous f} {n k m k' m' : ℕ}
    (h : IsProjectivePiece p hf n k m) {g : W → Z} {hg : Continuous g}
    (h' : IsProjectivePiece p hg m k' m') : IsProjectivePiece p (hf.comp hg) n k' m' where
  one_le := h'.one_le
  le := h'.le.trans h.le
  projective := h'.projective
  even hp hn := h'.even hp (h.even hp hn)
  bijective hk' hm' := by
    have hm : m = n := le_antisymm h.le (hm' ▸ h'.le)
    subst hm
    subst hm'
    have h1 := h'.bijective hk' rfl
    have hk : 1 ≤ k := by
      by_contra hk
      obtain rfl : k = 0 := by omega
      have := subsingleton_of_projective_zero h.projective h'.one_le
      have h2 := finrank_cohomologyGroup_eq_one h'.projective hk' h'.one_le
      have := h1.2.subsingleton
      rw [Module.finrank_zero_of_subsingleton] at h2
      omega
    have h3 := h1.comp (h.bijective hk rfl)
    refine (congrArg Function.Bijective (funext fun x => ?_)).mp h3
    exact (Cech.groupMap_comp hg hf (hf.comp hg) x).symm

omit [Fact p.Prime] in
/-- Pieces may be replaced by homeomorphic spaces. -/
theorem IsProjectivePiece.of_homeomorph {f : Z → X} {hf : Continuous f} {n k m : ℕ}
    (h : IsProjectivePiece p hf n k m) (e : W ≃ₜ Z) {g : W → X} (hg : Continuous g)
    (hgf : ∀ w, g w = f (e w)) : IsProjectivePiece p hg n k m where
  one_le := h.one_le
  le := h.le
  projective := h.projective.of_homeomorph e
  even := h.even
  bijective hk hm := by
    obtain rfl : g = f ∘ e := funext hgf
    refine (congrArg Function.Bijective (funext fun x => ?_)).mp
      ((Cech.bijective_groupMap_homeomorph e n).comp (h.bijective hk hm))
    exact (Cech.groupMap_comp e.continuous hf hg x).symm

/-- **Cohomology projective spaces are connected** if the generator has positive degree. -/
theorem connectedSpace_of_projective {Y : Type u} [TopologicalSpace Y] {h n : ℕ} (hn : 1 ≤ n)
    (hY : Cech.IsCohomologyProjectiveSpace (ZMod p) Y h n) : PreconnectedSpace Y := by
  by_contra hc
  have h1 := Cech.two_le_rankENat_cohomology_zero_of_not_preconnected p hc
  obtain ⟨a, ha⟩ := hY
  have ha' := ha.bijective
  have hle : Module.finrank (ZMod p) (Cech.CohomologyGroup (ZMod p) Y 0) ≤ 1 := by
    refine finrank_le_one (Cech.one PUnit.{1} Y (ZMod p)) fun y => ?_
    obtain ⟨c, hc⟩ := ha'.2 (DirectSum.of (Cech.CohomologyGroup (ZMod p) Y) 0 y)
    refine ⟨c 0, DirectSum.of_injective 0 ?_⟩
    have h2 := degreePart_sum_pow (R := ZMod p) a hn c 0
    rw [zero_mul, dite_eq_left (Nat.succ_pos h), pow_zero] at h2
    exact ((DirectSum.lof (ZMod p) ℕ (Cech.CohomologyGroup (ZMod p) Y) 0).map_smul _ _).trans
      (h2.symm.trans ((congrArg _ hc).trans (degreePart_of_same (R := ZMod p) 0 y)))
  have hfd : FiniteDimensional (ZMod p) (Cech.CohomologyRing (ZMod p) Y) :=
    Module.Finite.equiv (LinearEquiv.ofBijective (Fintype.linearCombination (ZMod p)
      fun j : Fin (h + 1) => DirectSum.of (Cech.CohomologyGroup (ZMod p) Y) n a ^ (j : ℕ)) ha')
  have : FiniteDimensional (ZMod p) (Cech.CohomologyGroup (ZMod p) Y 0) := 
    finiteDimensional_degree 0
  rw [rankENat_eq_finrank (M := Cech.CohomologyGroup (ZMod p) Y 0)] at h1
  have h2 : (2 : ℕ) ≤ Module.finrank (ZMod p) (Cech.CohomologyGroup (ZMod p) Y 0) := by
    exact_mod_cast h1
  omega

/-- **Components along embeddings**: if `ι : A → B` is an embedding with `ι(F) ⊆ F'` and the
component of `ι a` in `F'` lies in `ι(F)`, then it is the image of the component of `a` in `F`. -/
theorem image_connectedComponentIn {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {ι : A → B} (hι : Topology.IsEmbedding ι) {F : Set A} {F' : Set B} {a : A} (ha : a ∈ F)
    (hF : ι '' F ⊆ F') (hc : connectedComponentIn F' (ι a) ⊆ ι '' F) :
    ι '' connectedComponentIn F a = connectedComponentIn F' (ι a) := by
  apply Subset.antisymm
  · refine IsPreconnected.subset_connectedComponentIn
      (isPreconnected_connectedComponentIn.image ι hι.continuous.continuousOn)
      (mem_image_of_mem ι (mem_connectedComponentIn ha))
      ((image_mono (connectedComponentIn_subset F a)).trans hF)
  · have h1 : ι '' (ι ⁻¹' connectedComponentIn F' (ι a)) = connectedComponentIn F' (ι a) :=
      image_preimage_eq_of_subset (hc.trans (image_subset_range ι F))
    rw [← h1]
    refine image_mono (IsPreconnected.subset_connectedComponentIn ?_
      (mem_connectedComponentIn (hF (mem_image_of_mem ι ha))) ?_)
    · rw [← hι.isInducing.isPreconnected_image, h1]
      exact isPreconnected_connectedComponentIn
    · rw [← image_subset_image_iff hι.injective, h1]
      exact hc

/-- **The first step**: for an action of a group of prime order `p`, the component of a fixed point
in the fixed set is a piece of `X`. -/
theorem exists_isProjectivePiece_prime {G : Type} [Group G] (hG : Nat.card G = p) [T2Space X]
    [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X] (hX : Cech.Finitistic X)
    {h n : ℕ} (hn : 1 ≤ n) (hP : Cech.IsCohomologyProjectiveSpace (ZMod p) X h n)
    (C : ConnectedComponents (fixedPoints G X)) :
    ∃ k m, IsProjectivePiece p (continuous_subtype_val.comp continuous_subtype_val : Continuous
      ((Subtype.val : fixedPoints G X → X) ∘
        (Subtype.val : Cech.componentSet C → fixedPoints G X))) n k m := by
  obtain ⟨y, -⟩ := Cech.nonempty_componentSet C
  rcases exists_fixed_projective_components hG hX hn hP with h0 | h0
  · exact absurd (h0 ▸ y.2 : (y : X) ∈ (∅ : Set X)) (notMem_empty _)
  obtain ⟨-, -, -, k, m, h1, -, h2, -, h3, h4, h5⟩ := h0
  rcases Nat.eq_zero_or_pos (k C) with hk | hk
  · exact ⟨0, n, hn, le_rfl, (hk ▸ h1 C).zero_degree n, fun _ => id, fun h => by omega⟩
  · exact ⟨k C, m C, h4 C hk, h2 C, h1 C, fun hp hn' => h3 hp hn' C, h5 C⟩

/-- **Fixed sets of `p`-groups on cohomology projective spaces, by induction on the order.** -/
theorem exists_isProjectivePiece_of_card (N : ℕ) : ∀ {Q : Type} [Group Q] [Finite Q],
    Nat.card Q = N → IsPGroup p Q → ∀ {X : Type u} [TopologicalSpace X] [T2Space X]
      [ParacompactSpace X] [MulAction Q X] [ContinuousConstSMul Q X], Cech.Finitistic X →
      ∀ {h n : ℕ}, 1 ≤ n → Cech.IsCohomologyProjectiveSpace (ZMod p) X h n →
      ∀ x ∈ fixedPoints Q X, ∃ k m, IsProjectivePiece p (continuous_subtype_val :
        Continuous (Subtype.val : connectedComponentIn (fixedPoints Q X) x → X)) n k m := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro Q _ _ hN hQ X _ _ _ _ _ hX h n hn hP x hx
  rcases subsingleton_or_nontrivial Q with hsub | hnt
  · have := connectedSpace_of_projective hn hP
    have hF : fixedPoints Q X = univ := eq_univ_of_forall fun y g => by
      rw [Subsingleton.elim g 1, one_smul]
    have hS : connectedComponentIn (fixedPoints Q X) x = univ := by
      rw [hF, connectedComponentIn_univ]
      exact PreconnectedSpace.connectedComponent_eq_univ x
    have h1 : IsProjectivePiece p (continuous_id : Continuous (id : X → X)) n h n :=
      ⟨hn, le_rfl, hP, fun _ => id, fun _ _ =>
        (congrArg Function.Bijective (funext fun y => (Cech.groupMap_id _ y).symm)).mp
          Function.bijective_id⟩
    exact ⟨h, n, h1.of_homeomorph ((Homeomorph.setCongr hS).trans (Homeomorph.Set.univ X)) _
      fun _ => rfl⟩
  · obtain ⟨H, hHn, hHp⟩ := Smith.exists_normal_subgroup_card_eq_prime hQ
    let Y := fixedPoints H X
    let y : Y := ⟨x, fun g => hx g⟩
    have hy : ∀ q : Q ⧸ H, q • y = y := fun q => by
      induction q using QuotientGroup.induction_on with | H g => ?_
      exact Subtype.ext (hx g)
    let C : ConnectedComponents Y := ConnectedComponents.mk y
    have hC : Cech.componentSet C = connectedComponent y := Cech.componentSet_mk y
    let D : SubMulAction (Q ⧸ H) Y :=
      ⟨Cech.componentSet C, fun q z hz => by
        rw [hC] at hz ⊢
        have h1 := (continuous_const_smul q).image_connectedComponent_subset y ⟨z, hz, rfl⟩
        rwa [hy q] at h1⟩
    have hmem : ∀ w : Y, w ∈ connectedComponent y → w ∈ D := fun w hw => by
      change w ∈ Cech.componentSet C
      rwa [hC]
    have hDc : IsClosed (D : Set Y) := Cech.isClosed_componentSet C
    have hD1 : ParacompactSpace D := hDc.isClosedEmbedding_subtypeVal.paracompactSpace
    have hD2 : ContinuousConstSMul (Q ⧸ H) D := ⟨fun q =>
      ((continuous_const_smul q).comp continuous_subtype_val).subtype_mk _⟩
    have hD3 : Cech.Finitistic D := hX.fixedPoints.subtype_of_isClosed hDc
    obtain ⟨k₁, m₁, h₁⟩ := exists_isProjectivePiece_prime hHp hX hn hP C
    let d : D := ⟨y, hmem _ mem_connectedComponent⟩
    have hd : d ∈ fixedPoints (Q ⧸ H) D := fun q => Subtype.ext (hy q)
    obtain ⟨k₂, m₂, h₂⟩ := ih _ (hN ▸ Cech.card_quotient_lt_of_card_eq_prime H hHp) rfl
      (hQ.to_quotient H) hD3 h₁.one_le h₁.projective d hd
    let ι : D → X := fun z => ((z : Y) : X)
    have hι : Topology.IsEmbedding ι :=
      Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
    have hF : ι '' fixedPoints (Q ⧸ H) D ⊆ fixedPoints Q X := by
      rintro _ ⟨z, hz, rfl⟩ g
      exact congrArg ι (hz (QuotientGroup.mk g))
    have hYQ : fixedPoints Q X ⊆ Y := fun z hz g => hz g
    have hc : connectedComponentIn (fixedPoints Q X) x ⊆ ι '' fixedPoints (Q ⧸ H) D := by
      intro z hz
      have hzQ := connectedComponentIn_subset _ _ hz
      have h1 := connectedComponentIn_mono x hYQ hz
      rw [connectedComponentIn_eq_image (hYQ hx)] at h1
      obtain ⟨w, hw, rfl⟩ := h1
      refine ⟨⟨w, hmem w hw⟩, fun q => ?_, rfl⟩
      induction q using QuotientGroup.induction_on with | H g => ?_
      exact Subtype.ext (Subtype.ext (hzQ g))
    have hS := image_connectedComponentIn hι hd hF hc
    let e := (hι.homeomorphImage (connectedComponentIn (fixedPoints (Q ⧸ H) D) d)).trans
      (Homeomorph.setCongr hS)
    refine ⟨k₂, m₂, (h₁.comp h₂).of_homeomorph e.symm _ fun w => ?_⟩
    exact (congrArg Subtype.val (e.apply_symm_apply w)).symm

/-- **Fixed sets of `p`-groups on cohomology projective spaces** (Bredon, *Introduction to Compact
Transformation Groups*, p. 394: the inductive application of Theorem VII.3.1). Let a finite
`p`-group `Q` act on the finitistic space `X ∼_p Pʰ(n)`, `n ≥ 1`, and let `S` be the component of
the fixed point `x` in `X^Q`. Then `S ∼_p Pᵏ(m)` with `1 ≤ m ≤ n`, where `m` is even if `p` is
odd and `n` is even, and `Ȟⁿ(X; ℤ_p) → Ȟⁿ(S; ℤ_p)` is an isomorphism if `m = n` and `k ≥ 1`. -/
theorem exists_isProjectivePiece_pGroup {Q : Type} [Group Q] [Finite Q] (hQ : IsPGroup p Q)
    [T2Space X] [ParacompactSpace X] [MulAction Q X] [ContinuousConstSMul Q X]
    (hX : Cech.Finitistic X) {h n : ℕ} (hn : 1 ≤ n)
    (hP : Cech.IsCohomologyProjectiveSpace (ZMod p) X h n) {x : X} (hx : x ∈ fixedPoints Q X) :
    ∃ k m, IsProjectivePiece p (continuous_subtype_val :
      Continuous (Subtype.val : connectedComponentIn (fixedPoints Q X) x → X)) n k m :=
  exists_isProjectivePiece_of_card _ rfl hQ hX hn hP x hx

end TopComb.CechBorel
