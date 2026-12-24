/-
Copyright (c) 2026 TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TopComb.TransformationGroups.SmoothBundles.UnitaryRepresentations

/-!
# The fixed points of the classifying space of equivariant vector bundles

Let `Γ` be a compact Lie group, `X → B` a universal `(Γ, U(n))`-bundle and `E = X ×_{U(n)} ℂⁿ` the
universal `n`-dimensional complex `Γ`-vector bundle over `B`. For a closed subgroup `Λ` of `Γ` the
fibres of `E` over the fixed point set `B^Λ` are representations of `Λ`. After T. tom Dieck,
*Transformation Groups* (de Gruyter, 1987), Section I.9, pp. 69-70:

* `IsTwistedBundle.IsUniversal.joined_iff_fiberRep`: two points of `B^Λ` lie in one path component
  if and only if the fibres of `E` over them are isomorphic representations of `Λ`;
* `IsTwistedBundle.IsUniversal.exists_fiberRep_equiv`: every `n`-dimensional representation of `Λ`
  is isomorphic to such a fibre;
* `IsTwistedBundle.IsUniversal.exists_componentsEquiv_representations`: the path components of
  `B^Λ` correspond to the isomorphism classes of `n`-dimensional representations of `Λ`;
* for `Λ` normal, `B^Λ` is a `Γ`-subspace, `normalFixedSubspace`, and the restriction of `E` to
  `B^Λ` is universal for the numerable `n`-dimensional complex `Γ`-vector bundles with trivial
  action of `Λ` on the base: `IsTwistedBundle.IsUniversal.exists_isBundleMap_normalFixedSubspace`,
  `IsTwistedBundle.IsUniversal.homotopic_of_isBundleMap_normalFixedSubspace`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Bundle Matrix

namespace TopComb

open LinearBundle TwistedBundle EquivariantVectorBundle

universe u u' v v' w t

/-- Isomorphism of the continuous complex representations of `K` on `ℂⁿ`. -/
def continuousRepSetoid (K : Type*) [Group K] [TopologicalSpace K] (n : ℕ) :
    Setoid {τ : Representation ℂ K (Fin n → ℂ) //
      Continuous fun q : K × (Fin n → ℂ) => τ q.1 q.2} where
  r τ τ' := Nonempty (τ.1.Equiv τ'.1)
  iseqv := ⟨fun τ => ⟨.refl τ.1⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩

/-! ### The fibres of the universal bundle -/

namespace IsTwistedBundle

section Fibers

variable {Γ : Type t} [Group Γ] [TopologicalSpace Γ] {Λ : Subgroup Γ} {n : ℕ} {X : Type u}
  [TopologicalSpace X] [MulAction (unitaryGroup (Fin n) ℂ) X] [MulAction Γ X] {B : Type v}
  [TopologicalSpace B] [MulAction Γ B] {p : X → B}

/-- If `Λ` acts on `x ∈ X` through `ρ : Λ → U(n)`, `a x = ρ(a)⁻¹ x`, then the fibre of
`X ×_{U(n)} ℂⁿ` over `p x` is the representation of `ρ`. -/
theorem nonempty_unitaryHomRep_equiv_fiberRep
    (h : IsTwistedBundle (1 : Γ →* MulAut (unitaryGroup (Fin n) ℂ)) p) {x : X}
    {ρ : Λ →ₜ* unitaryGroup (Fin n) ℂ} (hρ : ∀ a : Λ, a • x = (ρ a)⁻¹ • x)
    (hx : ∀ a : Λ, Λ.subtype a • p x = p x) :
    Nonempty ((unitaryHomRep ρ).Equiv (h.unitaryBundle.fiberRep Λ.subtype (p x) hx)) := by
  obtain ⟨L, hL⟩ := h.exists_vectorPoint_equiv (unitaryRep n) (continuous_unitaryRep n) x
  refine ⟨.mk L fun a => LinearMap.ext fun v => TotalSpace.mk_injective (F := Unit) (p x) ?_⟩
  refine Eq.trans ?_ (h.unitaryBundle.mk_fiberRep Λ.subtype (p x) hx a (L v)).symm
  refine (hL (unitaryRep n (ρ a) v)).symm.trans (Eq.trans ?_ (congrArg ((a : Γ) • ·) (hL v)))
  refine Eq.trans ?_ (h.smul_vectorPoint _ _ (a : Γ) x v).symm
  rw [show (a : Γ) • x = (ρ a)⁻¹ • x from hρ a]
  have h1 := h.vectorPoint_smul (unitaryRep n) (continuous_unitaryRep n) (ρ a)⁻¹ x
    (unitaryRep n (ρ a) v)
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one] at h1
  exact h1.symm

end Fibers

namespace IsUniversal

variable {Γ : Type t} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  {Λ : Subgroup Γ} {n : ℕ} {X : Type u} [TopologicalSpace X]
  [MulAction (unitaryGroup (Fin n) ℂ) X] [MulAction Γ X] {B : Type v} [TopologicalSpace B]
  [MulAction Γ B] {p : X → B} {h : IsTwistedBundle (1 : Γ →* MulAut (unitaryGroup (Fin n) ℂ)) p}

/-- **Components and fibres** (tom Dieck, *Transformation Groups*, p. 70). Two points of `B^Λ` lie
in one path component if and only if the fibres of the universal bundle over them are isomorphic
representations of `Λ`. -/
theorem joined_iff_fiberRep (hu : h.IsUniversal) (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hΛ : IsClosed (Λ : Set Γ)) (b c : {b : B // ∀ a : Λ, a • b = b}) :
    Joined b c ↔ Nonempty ((h.unitaryBundle.fiberRep Λ.subtype b.1 b.2).Equiv
      (h.unitaryBundle.fiberRep Λ.subtype c.1 c.2)) := by
  have : T2Space Γ := hΓ.1
  have : CompactSpace Λ := isCompact_iff_compactSpace.1 hΛ.isCompact
  have hL := isFiniteDimRealLieGroup_subgroup_of_isClosed hΓ Λ hΛ
  have h' : IsTwistedBundle (1 : Λ →* MulAut (unitaryGroup (Fin n) ℂ)) p := h.restrictActing Λ
  have hu' : h'.IsUniversal := hu.restrictActing hΓ hΛ
  obtain ⟨b, hb⟩ := b
  obtain ⟨c, hc⟩ := c
  obtain ⟨x, rfl⟩ := h.principal.surjective b
  obtain ⟨y, rfl⟩ := h.principal.surjective c
  obtain ⟨ρ, hρ⟩ := h'.exists_homomorphism hb
  obtain ⟨σ, hσ⟩ := h'.exists_homomorphism hc
  obtain ⟨e⟩ := h.nonempty_unitaryHomRep_equiv_fiberRep hρ hb
  obtain ⟨e'⟩ := h.nonempty_unitaryHomRep_equiv_fiberRep hσ hc
  rw [hu'.joined_iff hL hb hc hρ hσ, ← nonempty_unitaryHomRep_equiv_iff]
  exact ⟨fun ⟨i⟩ => ⟨(e.symm.trans i).trans e'⟩, fun ⟨i⟩ => ⟨(e.trans i).trans e'.symm⟩⟩

/-- **Each representation occurs** (tom Dieck, *Transformation Groups*, p. 70). Every continuous
`n`-dimensional complex representation of `Λ` is isomorphic to a fibre of the universal bundle over
a point of `B^Λ`. -/
theorem exists_fiberRep_equiv (hu : h.IsUniversal) (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hΛ : IsClosed (Λ : Set Γ)) {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V]
    (hV : Module.finrank ℂ V = n) (τ : Representation ℂ Λ V)
    (hτ : Continuous fun q : Λ × V => τ q.1 q.2) :
    ∃ b : {b : B // ∀ a : Λ, a • b = b},
      Nonempty ((h.unitaryBundle.fiberRep Λ.subtype b.1 b.2).Equiv τ) := by
  have : T2Space Γ := hΓ.1
  have : CompactSpace Λ := isCompact_iff_compactSpace.1 hΛ.isCompact
  have hL := isFiniteDimRealLieGroup_subgroup_of_isClosed hΓ Λ hΛ
  have h' : IsTwistedBundle (1 : Λ →* MulAut (unitaryGroup (Fin n) ℂ)) p := h.restrictActing Λ
  have hu' : h'.IsUniversal := hu.restrictActing hΓ hΛ
  obtain ⟨ρ, ⟨e⟩⟩ := exists_unitaryHomRep_equiv hL hV τ hτ
  obtain ⟨⟨x, hx⟩, -⟩ := hu'.exists_path_of_homomorphism hL ρ
  have hb (a : Λ) : a • p x = p x := by rw [← h'.proj_smul, hx, h.principal.proj_smul]
  obtain ⟨e'⟩ := h.nonempty_unitaryHomRep_equiv_fiberRep hx hb
  exact ⟨⟨p x, hb⟩, ⟨e'.symm.trans e⟩⟩

/-- **The path components of `B^Λ`** (tom Dieck, *Transformation Groups*, p. 70) correspond to the
isomorphism classes of the `n`-dimensional complex representations of `Λ`. The component of `b`
corresponds to the class of the fibre of the universal bundle over `b`. -/
theorem exists_componentsEquiv_representations (hu : h.IsUniversal)
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) (hΛ : IsClosed (Λ : Set Γ)) :
    ∃ Φ : ZerothHomotopy {b : B // ∀ a : Λ, a • b = b} ≃ Quotient (continuousRepSetoid Λ n),
      ∀ b τ, Φ (Quotient.mk _ b) = Quotient.mk _ τ ↔
        Nonempty ((h.unitaryBundle.fiberRep Λ.subtype b.1 b.2).Equiv τ.1) := by
  have hex (b : {b : B // ∀ a : Λ, a • b = b}) : ∃ τ : {τ : Representation ℂ Λ (Fin n → ℂ) //
      Continuous fun q : Λ × (Fin n → ℂ) => τ q.1 q.2},
        Nonempty ((h.unitaryBundle.fiberRep Λ.subtype b.1 b.2).Equiv τ.1) := by
    have h' : IsTwistedBundle (1 : Λ →* MulAut (unitaryGroup (Fin n) ℂ)) p := h.restrictActing Λ
    obtain ⟨b, hb⟩ := b
    obtain ⟨x, rfl⟩ := h.principal.surjective b
    obtain ⟨ρ, hρ⟩ := h'.exists_homomorphism hb
    obtain ⟨e⟩ := h.nonempty_unitaryHomRep_equiv_fiberRep hρ hb
    exact ⟨⟨unitaryHomRep ρ, continuous_unitaryHomRep ρ⟩, ⟨e.symm⟩⟩
  choose f hf using hex
  have key (b τ) : (Quotient.mk (continuousRepSetoid Λ n) (f b) = Quotient.mk _ τ) ↔
      Nonempty ((h.unitaryBundle.fiberRep Λ.subtype b.1 b.2).Equiv τ.1) := by
    obtain ⟨e⟩ := hf b
    refine Quotient.eq.trans ⟨fun ⟨i⟩ => ⟨e.trans i⟩, fun ⟨i⟩ => ⟨e.symm.trans i⟩⟩
  have hj (b b') : Joined b b' ↔ Quotient.mk (continuousRepSetoid Λ n) (f b) =
      Quotient.mk _ (f b') := by
    obtain ⟨e⟩ := hf b'
    rw [hu.joined_iff_fiberRep hΓ hΛ, key]
    exact ⟨fun ⟨i⟩ => ⟨i.trans e⟩, fun ⟨i⟩ => ⟨i.trans e.symm⟩⟩
  let k : ZerothHomotopy {b : B // ∀ a : Λ, a • b = b} → Quotient (continuousRepSetoid Λ n) :=
    Quotient.lift (fun b => Quotient.mk _ (f b)) fun b b' hb => (hj b b').1 hb
  refine ⟨Equiv.ofBijective k ⟨?_, ?_⟩, key⟩
  · rintro ⟨b⟩ ⟨b'⟩ hb
    exact Quotient.sound ((hj b b').2 hb)
  · rintro ⟨τ⟩
    obtain ⟨b, hb⟩ := hu.exists_fiberRep_equiv hΓ hΛ (Module.finrank_fin_fun ℂ) τ.1 τ.2
    exact ⟨Quotient.mk _ b, (key b τ).2 hb⟩

end IsUniversal

end IsTwistedBundle

/-! ### Numerability of induced bundles -/

/-- Bundles induced from a numerable bundle are numerable. -/
theorem EquivariantVectorBundle.IsNumerable.induced {𝕜 : Type w} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {Γ : Type t} [Group Γ] [TopologicalSpace Γ] {X Y : Type u}
    [TopologicalSpace X] [MulAction Γ X] [ContinuousSMul Γ X] [TopologicalSpace Y] [MulAction Γ Y]
    [ContinuousSMul Γ Y] {E : EquivariantVectorBundle.{u, v, w, t} 𝕜 Γ X} (hE : E.IsNumerable)
    (f : EquivariantMap Γ Y X) : (E.induced f).IsNumerable := by
  obtain ⟨J, U, s, hU, hs, hinv, ht⟩ := hE
  refine ⟨J, fun j => preimageSubset f (U j),
    { toFun := fun j => (s j).comp f.toContinuousMap
      locallyFinite' := s.locallyFinite.preimage_continuous f.continuous
      nonneg' := fun j y => s.nonneg j (f y)
      sum_eq_one' := fun y _ => s.sum_eq_one (mem_univ (f y))
      sum_le_one' := fun y => s.sum_le_one (f y) },
    fun j => (hU j).preimage f.continuous, fun j y hy => hs j hy, fun j g y => ?_,
    fun j => (ht j).induced f⟩
  change s j (f (g • y)) = s j (f y)
  rw [f.map_smul, hinv]

/-- A bundle map over a composition `g ∘ f` factors through the bundle induced along `g`. -/
theorem IsBundleMap.exists_factor {Γ : Type t} [Group Γ] [TopologicalSpace Γ] {X : Type u}
    [TopologicalSpace X] [MulAction Γ X] {Y : Type u'} [TopologicalSpace Y] [MulAction Γ Y]
    [ContinuousSMul Γ Y] {Z : Type w} [TopologicalSpace Z] [MulAction Γ Z]
    {F : EquivariantVectorBundle.{w, v', 0, t} ℂ Γ Z}
    {E : EquivariantVectorBundle.{u, v, 0, t} ℂ Γ X}
    {f : EquivariantMap Γ Z Y} {g : EquivariantMap Γ Y X} {T : F.Total → E.Total}
    (hT : IsBundleMap T (g.comp f)) :
    ∃ T' : F.Total → (E.induced g).Total, IsBundleMap T' f ∧ ∀ e, E.inducedTo g (T' e) = T e := by
  have hp (e : F.Total) : (T e).proj = g (f e.proj) := (hT.linearEquivAt e.proj).linearAt.proj
  let T' (e : F.Total) : (E.induced g).Total := E.toInduced g (f e.proj) (T e) (hp e)
  have hT' (e : F.Total) : E.inducedTo g (T' e) = T e := inducedTo_toInduced ..
  refine ⟨T', ⟨continuous_induced_iff.2 ⟨f.continuous.comp F.continuous_proj,
    hT.continuous.congr fun e => (hT' e).symm⟩, fun z => ?_, fun γ e => ?_⟩, hT'⟩
  · obtain ⟨L, hL⟩ := hT.linearEquivAt z
    obtain ⟨M, hM⟩ := E.linearEquivAt_inducedTo g (f z)
    refine ⟨L.trans M.symm, fun v => induced_ext rfl ?_⟩
    refine (hT' _).trans ((hL v).trans (Eq.trans ?_ (hM _).symm))
    exact congrArg (TotalSpace.mk (g (f z))) (M.apply_symm_apply _).symm
  · refine induced_ext ?_ ?_
    · exact (congrArg f (F.proj_smul γ e)).trans (f.map_smul γ e.proj)
    · rw [hT', inducedTo_smul, hT', hT.map_smul]

/-! ### The restriction to the fixed points of a normal subgroup -/

section Normal

variable {Γ : Type t} [Group Γ] (Λ : Subgroup Γ) [Λ.Normal] (B : Type*) [MulAction Γ B]

/-- The fixed point set `B^Λ` of a normal subgroup `Λ` of `Γ`, as a `Γ`-subspace of `B`. -/
def normalFixedSubspace : SubMulAction Γ B where
  carrier := {b | ∀ a ∈ Λ, a • b = b}
  smul_mem' γ b hb a ha := by
    have h1 := hb _ (‹Λ.Normal›.conj_mem a ha γ⁻¹)
    rw [inv_inv, mul_smul, mul_smul, inv_smul_eq_iff] at h1
    exact h1

variable {Λ B}

@[simp]
theorem mem_normalFixedSubspace {b : B} : b ∈ normalFixedSubspace Λ B ↔ ∀ a ∈ Λ, a • b = b :=
  Iff.rfl

end Normal

namespace IsTwistedBundle.IsUniversal

variable {Γ : Type t} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  {Λ : Subgroup Γ} [Λ.Normal] {n : ℕ}

/-- **The restriction to `B^Λ` is universal, existence** (tom Dieck, *Transformation Groups*,
p. 70). Every numerable `n`-dimensional complex `Γ`-vector bundle with trivial action of the normal
subgroup `Λ` on the base has a bundle map to the restriction of the universal bundle to `B^Λ`. -/
theorem exists_isBundleMap_normalFixedSubspace {X : Type u} [TopologicalSpace X]
    [MulAction (unitaryGroup (Fin n) ℂ) X] [MulAction Γ X] {B : Type v} [TopologicalSpace B]
    [MulAction Γ B] [ContinuousSMul Γ B] {p : X → B}
    {h : IsTwistedBundle (1 : Γ →* MulAut (unitaryGroup (Fin n) ℂ)) p}
    (hu : h.IsUniversal) (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) {C : Type u'}
    [TopologicalSpace C] [MulAction Γ C] [ContinuousSMul Γ C] (hC : ∀ a ∈ Λ, ∀ c : C, a • c = c)
    {E : EquivariantVectorBundle.{u', v', 0, t} ℂ Γ C} (hn : E.IsNumerable)
    (hE : ∀ x, Module.finrank ℂ (E.Fiber x) = n) :
    ∃ (f : EquivariantMap Γ C (normalFixedSubspace Λ B))
      (T : E.Total → (h.unitaryBundle.restrict (normalFixedSubspace Λ B)).Total),
        IsBundleMap T f := by
  obtain ⟨f, T, hT⟩ := hu.exists_isBundleMap hΓ hn hE
  let f' : EquivariantMap Γ C (normalFixedSubspace Λ B) :=
    ⟨⟨fun c => ⟨f c, fun a ha => by rw [← f.map_smul, hC a ha]⟩, f.continuous.subtype_mk _⟩,
      fun γ c => Subtype.ext (f.map_smul γ c)⟩
  obtain ⟨T', hT', -⟩ := IsBundleMap.exists_factor (f := f') (g := subspaceInclusion _) hT
  exact ⟨f', T', hT'⟩

variable {X B : Type t} [TopologicalSpace X] [MulAction (unitaryGroup (Fin n) ℂ) X] [MulAction Γ X]
  [TopologicalSpace B] [MulAction Γ B] [ContinuousSMul Γ B] {p : X → B}
  {h : IsTwistedBundle (1 : Γ →* MulAut (unitaryGroup (Fin n) ℂ)) p}

/-- **The restriction to `B^Λ` is universal, uniqueness** (tom Dieck, *Transformation Groups*,
p. 70). Two `Γ`-maps `C → B^Λ` which are covered by bundle maps of a numerable complex `Γ`-vector
bundle to the restriction of the universal bundle to `B^Λ` are `Γ`-homotopic. -/
theorem homotopic_of_isBundleMap_normalFixedSubspace (hu : h.IsUniversal)
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) {C : Type u'} [TopologicalSpace C]
    [MulAction Γ C] [ContinuousSMul Γ C] (hC : ∀ a ∈ Λ, ∀ c : C, a • c = c)
    {E : EquivariantVectorBundle.{u', v', 0, t} ℂ Γ C} (hn : E.IsNumerable)
    {f₀ f₁ : EquivariantMap Γ C (normalFixedSubspace Λ B)}
    {T₀ T₁ : E.Total → (h.unitaryBundle.restrict (normalFixedSubspace Λ B)).Total}
    (h₀ : IsBundleMap T₀ f₀) (h₁ : IsBundleMap T₁ f₁) : EquivariantHomotopic f₀ f₁ := by
  have hi := isBundleMap_inducedTo (E' := h.unitaryBundle)
    (subspaceInclusion (normalFixedSubspace Λ B))
  obtain ⟨H⟩ := hu.homotopic_of_isBundleMap hΓ hn (hi.comp h₀) (hi.comp h₁)
  have hH (t : unitInterval) (γ : Γ) (c : C) :
      H.toHomotopy (t, γ • c) = γ • H.toHomotopy (t, c) := H.prop' t γ c
  refine ⟨⟨⟨⟨fun z => ⟨H.toHomotopy z, fun a ha => ?_⟩, ?_⟩, fun c => ?_, fun c => ?_⟩,
    fun t γ c => Subtype.ext (hH t γ c)⟩⟩
  · rw [← hH z.1 a z.2, hC a ha]
  · exact H.toHomotopy.continuous.subtype_mk _
  · exact Subtype.ext (H.toHomotopy.apply_zero c)
  · exact Subtype.ext (H.toHomotopy.apply_one c)

omit [CompactSpace Γ] in
/-- The restriction of the universal bundle to `B^Λ` is numerable. -/
theorem isNumerable_normalFixedSubspace (hu : h.IsUniversal) :
    (h.unitaryBundle.restrict (normalFixedSubspace Λ B)).IsNumerable :=
  IsNumerable.induced (hu.isNumerable.vectorBundle _ _) _

end IsTwistedBundle.IsUniversal

end TopComb
