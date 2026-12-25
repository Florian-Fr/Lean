module

public import TopComb.TransformationGroups.StratumExtension
public import TopComb.TransformationGroups.TrivialFixed

/-!
# Extension of maps between fixed sets of a self-normalizing subgroup

Let a finite group `G` act on a metrizable space `X` such that every isotropy group is trivial or
conjugate to a subgroup `Q` which is equal to its normalizer. The translates of the fixed set `X^Q`
are then pairwise disjoint or equal, and every map `X^Q → Y^Q` extends to an equivariant map on
their union, and to `X` if `Y` is sufficiently connected. This is the argument for part (a) of
Propositions 5.4 and 5.5 in Kushkuley and Balanov, *Geometric Methods in Degree Theory for
Equivariant Maps*, pp. 115–116.

* `TopComb.exists_equivariant_extension_saturation`: the extension to the union of the translates.
* `TopComb.exists_equivariant_extension_of_selfNormalizing`: the extension to `X`.
-/

@[expose] public section

open Set Topology TopologicalSpace MulAction

namespace TopComb

variable {G X Y : Type*} [Group G] [Finite G] [MulAction G X] [MulAction G Y] {Q : Subgroup G}

omit [Finite G] in
/-- The isotropy group of a translate, as an image under conjugation. -/
theorem stabilizer_smul_eq_map_conj (g : G) (x : X) :
    stabilizer G (g • x) = (stabilizer G x).map (MulAut.conj g).toMonoidHom := by
  ext a
  rw [mem_stabilizer_iff, Subgroup.mem_map]
  constructor
  · intro h
    refine ⟨g⁻¹ * a * g, ?_, by simp [mul_assoc]⟩
    rw [mem_stabilizer_iff, mul_smul, mul_smul, h, inv_smul_smul]
  · rintro ⟨b, hb, rfl⟩
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply]
    rw [mul_smul, mul_smul, inv_smul_smul, mem_stabilizer_iff.mp hb]

/-- If the isotropy groups are trivial or conjugate to `Q ≠ 1`, the isotropy group of every point
fixed by `Q` is `Q`. -/
theorem stabilizer_eq_of_fixed (hQ : Q ≠ ⊥)
    (hs : ∀ x : X, stabilizer G x = ⊥ ∨ ∃ g : G, Q.map (MulAut.conj g).toMonoidHom = stabilizer G x)
    {x : X} (hx : ∀ g ∈ Q, g • x = x) : stabilizer G x = Q := by
  have hle : Q ≤ stabilizer G x := fun g hg => hx g hg
  rcases hs x with h | ⟨g, h⟩
  · exact (hQ (eq_bot_iff.mpr (h ▸ hle))).elim
  · refine (Subgroup.eq_of_le_of_card_ge hle ?_).symm
    rw [← h]
    exact (Subgroup.card_map_of_injective (MulAut.conj g).injective).le

/-- If `Q` is equal to its normalizer, only the elements of `Q` map a point fixed by `Q` to a point
fixed by `Q`. -/
theorem mem_of_smul_fixed (hQ : Q ≠ ⊥) (hN : Subgroup.normalizer (Q : Set G) = Q)
    (hs : ∀ x : X, stabilizer G x = ⊥ ∨ ∃ g : G, Q.map (MulAut.conj g).toMonoidHom = stabilizer G x)
    {x : X} (hx : ∀ g ∈ Q, g • x = x) {k : G} (hk : ∀ g ∈ Q, g • k • x = k • x) : k ∈ Q := by
  have h₁ := stabilizer_eq_of_fixed hQ hs hx
  have h₂ := stabilizer_eq_of_fixed hQ hs hk
  rw [stabilizer_smul_eq_map_conj, h₁] at h₂
  rw [← hN, Subgroup.mem_normalizer_iff]
  intro y
  constructor
  · intro hy
    rw [← SetLike.mem_coe, ← h₂]
    exact ⟨y, hy, rfl⟩
  · intro hy
    have : k * y * k⁻¹ ∈ Q.map (MulAut.conj k).toMonoidHom := h₂.symm ▸ hy
    obtain ⟨z, hz, he⟩ := this
    rwa [← (MulAut.conj k).injective he]

variable [TopologicalSpace X] [ContinuousConstSMul G X] [TopologicalSpace Y]
  [ContinuousConstSMul G Y]
  (hQ : Q ≠ ⊥) (hN : Subgroup.normalizer (Q : Set G) = Q)
  (hs : ∀ x : X, stabilizer G x = ⊥ ∨ ∃ g : G, Q.map (MulAut.conj g).toMonoidHom = stabilizer G x)
  (f : C(fixedSubMulAction Q X, fixedSubMulAction Q Y))

include hQ hN hs

/-- **Extension to the translates of the fixed set.** If every isotropy group is trivial or
conjugate to the self-normalizing subgroup `Q`, a map `X^Q → Y^Q` extends to an equivariant map on
the closed set of the points with nontrivial isotropy group. -/
theorem exists_equivariant_extension_saturation [T2Space X] :
    ∃ (_ : IsClosed {x : X | stabilizer G x ≠ ⊥})
      (hi : ∀ g : G, ∀ x ∈ {x : X | stabilizer G x ≠ ⊥}, g • x ∈ {x : X | stabilizer G x ≠ ⊥})
      (F : C({x : X | stabilizer G x ≠ ⊥}, Y)),
      (∀ (g : G) (x : {x : X | stabilizer G x ≠ ⊥}), F ⟨g • (x : X), hi g x x.2⟩ = g • F x) ∧
      ∀ (x : fixedSubMulAction Q X) (hx : (x : X) ∈ {x : X | stabilizer G x ≠ ⊥}),
        F ⟨x, hx⟩ = f x := by
  classical
  let A : Set X := {x : X | stabilizer G x ≠ ⊥}
  let C (g : G) : Set X := (fun x => g⁻¹ • x) ⁻¹' {x | ∀ h ∈ Q, h • x = x}
  have hC (g : G) : IsClosed (C g) := by
    refine IsClosed.preimage (continuous_const_smul _) ?_
    rw [show {x : X | ∀ h ∈ Q, h • x = x} = ⋂ h ∈ Q, {x | h • x = x} by ext; simp]
    exact isClosed_iInter fun h => isClosed_iInter fun _ =>
      isClosed_eq (continuous_const_smul h) continuous_id
  have hAC : A = ⋃ g, C g := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      obtain ⟨g, hg⟩ := (hs x).resolve_left hx
      refine ⟨g, fun h hh => ?_⟩
      have : g * h * g⁻¹ ∈ stabilizer G x := hg ▸ ⟨h, hh, rfl⟩
      have h' := mem_stabilizer_iff.mp this
      change h • g⁻¹ • x = g⁻¹ • x
      conv_rhs => rw [← h']
      simp only [mul_smul, inv_smul_smul]
    · rintro ⟨g, hg⟩ h
      have h₁ := stabilizer_eq_of_fixed hQ hs hg
      rw [stabilizer_smul_eq_map_conj, h, Subgroup.map_bot] at h₁
      exact hQ h₁.symm
  have hAi (g : G) (x : X) (hx : x ∈ A) : g • x ∈ A := by
    intro h
    rw [stabilizer_smul_eq_map_conj, Subgroup.map_eq_bot_iff_of_injective _
      (MulAut.conj g).injective] at h
    exact hx h
  -- the value at a point does not depend on the translate
  have key {g h : G} {x : X} (hg : x ∈ C g) (hh : x ∈ C h) :
      g • (f ⟨g⁻¹ • x, hg⟩ : Y) = h • (f ⟨h⁻¹ • x, hh⟩ : Y) := by
    have he : (h⁻¹ * g) • g⁻¹ • x = h⁻¹ • x := by
      rw [← mul_smul, mul_assoc, mul_inv_cancel, mul_one]
    have hk : h⁻¹ * g ∈ Q := mem_of_smul_fixed hQ hN hs (x := g⁻¹ • x) hg (by rw [he]; exact hh)
    have hx : g⁻¹ • x = h⁻¹ • x := (hg _ hk).symm.trans he
    have hy := (f ⟨g⁻¹ • x, hg⟩).2 _ hk
    rw [show (⟨h⁻¹ • x, hh⟩ : fixedSubMulAction Q X) = ⟨g⁻¹ • x, hg⟩ from Subtype.ext hx.symm]
    calc g • (f ⟨g⁻¹ • x, hg⟩ : Y) = h • (h⁻¹ * g) • (f ⟨g⁻¹ • x, hg⟩ : Y) := by
          rw [← mul_smul, mul_inv_cancel_left]
      _ = _ := congrArg _ hy
  have hcov (x : A) : ∃ g, (x : X) ∈ C g := mem_iUnion.mp (hAC ▸ x.2)
  choose γ hγ using hcov
  let F (x : A) : Y := γ x • (f ⟨(γ x)⁻¹ • (x : X), hγ x⟩ : Y)
  have hF (x : A) (g : G) (hg : (x : X) ∈ C g) : F x = g • (f ⟨g⁻¹ • (x : X), hg⟩ : Y) :=
    key (hγ x) hg
  have hFc : Continuous F := by
    refine (locallyFinite_of_finite fun g => ((↑) : A → X) ⁻¹' C g).continuous
      (eq_univ_of_forall fun x => mem_iUnion.mpr ⟨γ x, hγ x⟩)
      (fun g => (hC g).preimage continuous_subtype_val) fun g => ?_
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun x : ((↑) : A → X) ⁻¹' C g =>
        g • (f ⟨g⁻¹ • (x.1 : X), x.2⟩ : Y) :=
      (continuous_subtype_val.comp (f.continuous.comp (Continuous.subtype_mk
        ((continuous_subtype_val.comp continuous_subtype_val).const_smul g⁻¹) _))).const_smul g
    exact hc.congr fun x => (hF x.1 g x.2).symm
  refine ⟨?_, hAi, ⟨F, hFc⟩, fun g x => ?_, fun x hx => ?_⟩
  · change IsClosed A
    rw [hAC]
    exact isClosed_iUnion_of_finite hC
  · have hg : g • (x : X) ∈ C (g * γ x) := by
      intro h hh
      change h • (g * γ x)⁻¹ • g • (x : X) = (g * γ x)⁻¹ • g • (x : X)
      rw [mul_inv_rev, mul_smul, inv_smul_smul]
      exact hγ x h hh
    refine (hF ⟨g • (x : X), hAi g x x.2⟩ (g * γ x) hg).trans ?_
    have he : (⟨(g * γ x)⁻¹ • g • (x : X), hg⟩ : fixedSubMulAction Q X) =
        ⟨(γ x)⁻¹ • (x : X), hγ x⟩ :=
      Subtype.ext (by
        change (g * γ x)⁻¹ • g • (x : X) = _
        rw [mul_inv_rev, mul_smul, inv_smul_smul])
    change (g * γ x) • (f ⟨(g * γ x)⁻¹ • g • (x : X), hg⟩ : Y) =
      g • γ x • (f ⟨(γ x)⁻¹ • (x : X), hγ x⟩ : Y)
    rw [he, mul_smul]
  · have h1 : (x : X) ∈ C 1 := by
      intro h hh
      change h • (1 : G)⁻¹ • (x : X) = (1 : G)⁻¹ • (x : X)
      rw [inv_one, one_smul]
      exact x.2 h hh
    refine (hF ⟨x, hx⟩ 1 h1).trans ?_
    rw [one_smul]
    congr 2
    exact Subtype.ext (by change (1 : G)⁻¹ • (x : X) = x; rw [inv_one, one_smul])

/-- **Extension from the fixed set of a self-normalizing subgroup** (Kushkuley and Balanov,
Propositions 5.4 (a) and 5.5 (a), pp. 115–116). Let every isotropy group of the metrizable space `X`
of dimension at most `n` be trivial or conjugate to the self-normalizing subgroup `Q`, and let `Y`
be a compact Euclidean neighborhood retract which is connected below `n`. Every map `X^Q → Y^Q`
extends to an equivariant map `X → Y`. -/
theorem exists_equivariant_extension_of_selfNormalizing [MetrizableSpace X] [CompactSpace Y]
    [T2Space Y] {n : ℕ} (hd : HasCoveringDimLE X n) (hy : IsENR Y) (hc : IsConnBelow n Y) :
    ∃ F : C(X, Y), (∀ (g : G) x, F (g • x) = g • F x) ∧
      ∀ x : fixedSubMulAction Q X, F x = f x := by
  obtain ⟨hA, hi, F₀, h₀, hf₀⟩ := exists_equivariant_extension_saturation hQ hN hs f
  let e := fixedSubMulActionBotHomeomorph G Y
  obtain ⟨F, hF, hFA⟩ := exists_equivariant_extension_of_orbitTypes hA hi (fun _ => n)
    (fun x _ => IsEmbedding.subtypeVal.hasCoveringDimLE hd)
    (fun x hx => by
      rw [show stabilizer G x = ⊥ from not_not.mp hx]
      exact ⟨IsENR.of_homeomorph hy e.symm, (IsConnBelow.homeomorph_iff e _).mpr hc⟩) F₀ h₀
  refine ⟨F, hF, fun x => ?_⟩
  have hx : (x : X) ∈ {x : X | stabilizer G x ≠ ⊥} := by
    intro h
    exact hQ ((stabilizer_eq_of_fixed hQ hs x.2).symm.trans h)
  exact (hFA ⟨x, hx⟩).trans (hf₀ x hx)

end TopComb
