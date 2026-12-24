module

public import TopComb.EquivariantRetracts.Extension
public import TopComb.EquivariantRetracts.Products

/-!
# Pullbacks of `G`-ENRs over homogeneous spaces

Let `G` be a compact Lie group, `T` a homogeneous `G`-space, and `f : A → T`, `h : B → T` two
`G`-maps from `G`-ENRs. Then the pullback `A ×_T B` is a `G`-ENR (`TopComb.IsGENR.pullback`).

The proof uses a map `u` on a neighbourhood of the diagonal of `T × T` with values in `G` such that
`u (t, t') • t = t'`, `u (t, t) = 1` and `u (g • t, g • t') = g * u (t, t') * g⁻¹`
(`TopComb.exists_transport_near_diagonal`): the map `(a, b) ↦ (u (f a, h b) • a, b)` retracts a
neighbourhood of the pullback in `A × B` equivariantly onto the pullback. To construct `u` for
`T = G/K`, the identity of `K` is extended to a map from a neighbourhood of `K` in `G` to `K` which
is equivariant under left and right translation by `K`
(`TopComb.exists_biequivariant_retraction_subgroup`).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

namespace TopComb

section TwoSided

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The action of `L × L` on `G` along a homomorphism `φ : L → G`, by translation from both sides:
`(k, k') • x = φ k * x * (φ k')⁻¹`. -/
@[instance_reducible]
def leftRightTranslation {L : Type*} [Group L] (φ : L →* G) : MulAction (L × L) G where
  smul p x := φ p.1 * x * (φ p.2)⁻¹
  one_smul x := by
    change φ 1 * x * (φ 1)⁻¹ = x
    simp
  mul_smul p q x := by
    change φ (p.1 * q.1) * x * (φ (p.2 * q.2))⁻¹ = φ p.1 * (φ q.1 * x * (φ q.2)⁻¹) * (φ p.2)⁻¹
    simp [mul_assoc]

variable [CompactSpace G]

/-- A compact Lie group is an equivariant Euclidean neighbourhood retract for the translations from
both sides. -/
theorem isGENR_leftRightTranslation (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    letI := leftRightTranslation (MonoidHom.id G)
    IsGENR (G × G) G := by
  let _ := leftRightTranslation (MonoidHom.id G)
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have : ContinuousSMul (G × G) G :=
    ⟨show Continuous fun p : (G × G) × G ↦ p.1.1 * p.2 * p.1.2⁻¹ by fun_prop⟩
  have : IsPretransitive (G × G) G := ⟨fun x y ↦ ⟨(y * x⁻¹, 1), by
    change y * x⁻¹ * x * 1⁻¹ = y
    simp⟩⟩
  exact isGENR_of_isPretransitive (isFiniteDimRealLieGroup_prod hG hG)

/-- **A biequivariant retraction near a closed subgroup.** Let `K` be a closed subgroup of a compact
Lie group `G`. There are a neighbourhood `U` of `K` in `G`, invariant under translation by `K` from
both sides, and a map `R : U → K` which restricts to the identity of `K` and satisfies
`R (k * x * k') = k * R x * k'` for `k, k' ∈ K`. -/
theorem exists_biequivariant_retraction_subgroup
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (K : Subgroup G)
    (hK : IsClosed (K : Set G)) :
    ∃ (U : Set G) (R : G → G), IsOpen U ∧ (K : Set G) ⊆ U ∧
      (∀ k ∈ K, ∀ k' ∈ K, ∀ x ∈ U, k * x * k' ∈ U) ∧ ContinuousOn R U ∧ (∀ x ∈ U, R x ∈ K) ∧
        (∀ k ∈ K, ∀ k' ∈ K, ∀ x ∈ U, R (k * x * k') = k * R x * k') ∧ ∀ k ∈ K, R k = k := by
  classical
  have := hG.isTopologicalGroup
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have hKL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG K hK
  have hKK := isFiniteDimRealLieGroup_prod hKL hKL
  let _ : MulAction (K × K) G := leftRightTranslation K.subtype
  let _ : MulAction (K × K) K := leftRightTranslation (MonoidHom.id K)
  have h1 : IsGENR (K × K) G := by
    let _ : MulAction (G × G) G := leftRightTranslation (MonoidHom.id G)
    exact (isGENR_leftRightTranslation hG).of_monoidHom (K.subtype.prodMap K.subtype)
      (by change Continuous fun p : K × K ↦ ((p.1 : G), (p.2 : G)); fun_prop) fun _ _ ↦ rfl
  have h2 : IsGENR (K × K) K := isGENR_leftRightTranslation hKL
  have := h1.continuousSMul
  have := h2.continuousSMul
  have := h1.isENR.metrizableSpace
  obtain ⟨n, hn⟩ := h1.isENR.exists_hasCoveringDimLE
  obtain ⟨U, hU, hKU, hUi, F, hF, hFK⟩ := exists_equivariant_extension_near hKK hn
    (h1.finite_range_orbitTypeOf hKK) hK
    (fun p x hx ↦ K.mul_mem (K.mul_mem p.1.2 hx) (K.inv_mem p.2.2))
    (fun x _ ↦ (h2.fixedPoints (stabilizer (K × K) x)).isENR) (ContinuousMap.id K)
    (fun _ _ ↦ rfl)
  let R : G → G := fun x ↦ if h : x ∈ U then (F ⟨x, h⟩ : G) else 1
  have hR : ∀ x (hx : x ∈ U), R x = F ⟨x, hx⟩ :=
    fun x hx ↦ dite_eq_left hx
  have hUi' : ∀ k ∈ K, ∀ k' ∈ K, ∀ x ∈ U, k * x * k' ∈ U := fun k hk k' hk' x hx ↦ by
    have h := hUi (⟨k, hk⟩, ⟨k', hk'⟩⁻¹) x hx
    change k * x * (k'⁻¹)⁻¹ ∈ U at h
    rwa [inv_inv] at h
  refine ⟨U, R, hU, hKU, hUi', ?_, fun x hx ↦ ?_, fun k hk k' hk' x hx ↦ ?_, fun k hk ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp F.continuous using 1
    exact funext fun v ↦ hR v v.2
  · rw [hR x hx]
    exact (F ⟨x, hx⟩).2
  · rw [hR x hx, hR _ (hUi' k hk k' hk' x hx)]
    have h := congrArg (Subtype.val : K → G) (hF (⟨k, hk⟩, ⟨k', hk'⟩⁻¹) ⟨x, hx⟩)
    change ((F ⟨k * x * (k'⁻¹)⁻¹, _⟩ : K) : G) = k * F ⟨x, hx⟩ * (k'⁻¹)⁻¹ at h
    simpa only [inv_inv] using h
  · rw [hR k (hKU hk)]
    exact congrArg Subtype.val (hFK ⟨k, hk⟩)

/-- **Transport near the diagonal of a homogeneous space.** Let the compact Lie group `G` act
transitively on the Hausdorff space `T`. On an invariant neighbourhood `W` of the diagonal of
`T × T` there is a map `u : W → G` with `u (t, t') • t = t'`, with `u (t, t) = 1`, and with
`u (g • t, g • t') = g * u (t, t') * g⁻¹`. -/
theorem exists_transport_near_diagonal (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {T : Type*} [TopologicalSpace T] [T2Space T] [MulAction G T] [ContinuousSMul G T]
    [IsPretransitive G T] :
    ∃ (W : Set (T × T)) (u : T × T → G), IsOpen W ∧ (∀ t, (t, t) ∈ W) ∧
      (∀ g : G, ∀ p ∈ W, g • p ∈ W) ∧ ContinuousOn u W ∧ (∀ p ∈ W, u p • p.1 = p.2) ∧
        (∀ t, u (t, t) = 1) ∧ ∀ g : G, ∀ p ∈ W, u (g • p) = g * u p * g⁻¹ := by
  classical
  have := hG.isTopologicalGroup
  rcases isEmpty_or_nonempty T with hT | ⟨⟨t₀⟩⟩
  · exact ⟨∅, fun _ ↦ 1, isOpen_empty, fun t ↦ hT.elim t, fun _ p _ ↦ hT.elim p.1,
      continuousOn_empty _, fun p _ ↦ hT.elim p.1, fun t ↦ hT.elim t, fun _ p _ ↦ hT.elim p.1⟩
  have hK : IsClosed ((stabilizer G t₀ : Subgroup G) : Set G) :=
    isClosed_stabilizer_of_continuousSMul t₀
  obtain ⟨U, R, hU, hKU, hUi, hRc, hRK, hRi, hR1⟩ :=
    exists_biequivariant_retraction_subgroup hG (stabilizer G t₀) hK
  let q : G × G → T × T := fun x ↦ (x.1 • t₀, x.2 • t₀)
  have hqc : Continuous q := by fun_prop
  have hqs : Function.Surjective q := fun p ↦ by
    obtain ⟨x, hx⟩ := exists_smul_eq G t₀ p.1
    obtain ⟨y, hy⟩ := exists_smul_eq G t₀ p.2
    exact ⟨(x, y), Prod.ext hx hy⟩
  have hq : IsQuotientMap q := hqc.isClosedMap.isQuotientMap hqc hqs
  let v : G × G → G := fun x ↦ x.2 * (R (x.1⁻¹ * x.2))⁻¹ * x.1⁻¹
  have key : ∀ x y : G × G, q x = q y → x.1⁻¹ * x.2 ∈ U → y.1⁻¹ * y.2 ∈ U ∧ v y = v x := by
    rintro ⟨x, x'⟩ ⟨y, y'⟩ hxy hx
    have h1 : x⁻¹ * y ∈ stabilizer G t₀ := by
      rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
      exact (congrArg Prod.fst hxy).symm
    have h2 : x'⁻¹ * y' ∈ stabilizer G t₀ := by
      rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
      exact (congrArg Prod.snd hxy).symm
    have h3 : y⁻¹ * y' = (x⁻¹ * y)⁻¹ * (x⁻¹ * x') * (x'⁻¹ * y') := by group
    refine ⟨?_, ?_⟩
    · change y⁻¹ * y' ∈ U
      rw [h3]
      exact hUi _ (inv_mem h1) _ h2 _ hx
    · change y' * (R (y⁻¹ * y'))⁻¹ * y⁻¹ = x' * (R (x⁻¹ * x'))⁻¹ * x⁻¹
      rw [h3, hRi _ (inv_mem h1) _ h2 _ hx]
      group
  let s : T × T → G × G := Function.surjInv hqs
  have hs : ∀ p, q (s p) = p := Function.surjInv_eq hqs
  let W : Set (T × T) := {p | (s p).1⁻¹ * (s p).2 ∈ U}
  have hW : ∀ x, q x ∈ W ↔ x.1⁻¹ * x.2 ∈ U := fun x ↦
    ⟨fun h ↦ (key _ x (hs _) h).1, fun h ↦ (key x _ (hs _).symm h).1⟩
  have huv : ∀ x, q x ∈ W → v (s (q x)) = v x := fun x h ↦
    (key x _ (hs _).symm ((hW x).1 h)).2
  have hpre : q ⁻¹' W = (fun x : G × G ↦ x.1⁻¹ * x.2) ⁻¹' U := Set.ext hW
  have hWo : IsOpen W := by
    rw [← hq.isOpen_preimage, hpre]
    exact hU.preimage (by fun_prop)
  have hqg : ∀ (g : G) (x : G × G), g • q x = q (g * x.1, g * x.2) := fun g x ↦
    Prod.ext (mul_smul g x.1 t₀).symm (mul_smul g x.2 t₀).symm
  have hqW : ∀ (g : G) (x : G × G), q x ∈ W → q (g * x.1, g * x.2) ∈ W := fun g x h ↦ by
    rw [hW] at h ⊢
    have h3 : (g * x.1)⁻¹ * (g * x.2) = x.1⁻¹ * x.2 := by group
    exact h3 ▸ h
  refine ⟨W, fun p ↦ v (s p), hWo, fun t ↦ ?_, fun g p hp ↦ ?_, ?_, fun p hp ↦ ?_, fun t ↦ ?_,
    fun g p hp ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := exists_smul_eq G t₀ t
    refine (hW (x, x)).2 ?_
    rw [inv_mul_cancel]
    exact hKU (one_mem _)
  · obtain ⟨x, rfl⟩ := hqs p
    rw [hqg]
    exact hqW g x hp
  · rw [hq.continuousOn_isOpen_iff hWo]
    refine ContinuousOn.congr (f := v) ?_ fun x hx ↦ huv x hx
    rw [hpre]
    have h1 : ContinuousOn (fun x : G × G ↦ R (x.1⁻¹ * x.2))
        ((fun x : G × G ↦ x.1⁻¹ * x.2) ⁻¹' U) :=
      hRc.comp (Continuous.continuousOn (by fun_prop)) fun _ hx ↦ hx
    exact (continuous_snd.continuousOn.mul h1.inv).mul continuous_fst.inv.continuousOn
  · have h1 : R ((s p).1⁻¹ * (s p).2) • t₀ = t₀ := hRK _ hp
    have h2 : p = q (s p) := (hs p).symm
    change ((s p).2 * (R ((s p).1⁻¹ * (s p).2))⁻¹ * (s p).1⁻¹) • p.1 = p.2
    rw [congrArg Prod.fst h2, congrArg Prod.snd h2]
    change _ • (s p).1 • t₀ = (s p).2 • t₀
    rw [mul_smul, inv_smul_smul, mul_smul, inv_smul_eq_iff.2 h1.symm]
  · obtain ⟨x, rfl⟩ := exists_smul_eq G t₀ t
    have h1 : q (x, x) ∈ W := (hW (x, x)).2 (by
      rw [inv_mul_cancel]
      exact hKU (one_mem _))
    refine (huv (x, x) h1).trans ?_
    change x * (R (x⁻¹ * x))⁻¹ * x⁻¹ = 1
    rw [inv_mul_cancel, hR1 1 (one_mem _)]
    group
  · obtain ⟨x, rfl⟩ := hqs p
    change v (s (g • q x)) = g * v (s (q x)) * g⁻¹
    rw [hqg, huv _ (hqW g x hp), huv _ hp]
    change g * x.2 * (R ((g * x.1)⁻¹ * (g * x.2)))⁻¹ * (g * x.1)⁻¹ =
      g * (x.2 * (R (x.1⁻¹ * x.2))⁻¹ * x.1⁻¹) * g⁻¹
    have h3 : (g * x.1)⁻¹ * (g * x.2) = x.1⁻¹ * x.2 := by group
    rw [h3]
    group

end TwoSided

section Pullback

variable {G : Type*} [Group G] {A B T : Type*} [MulAction G A] [MulAction G B] [MulAction G T]

/-- The pullback `A ×_T B` of two `G`-maps `f : A → T` and `h : B → T`, as an invariant subset of
`A × B`. -/
def equivariantPullback (f : A → T) (h : B → T) (hf : ∀ (g : G) a, f (g • a) = g • f a)
    (hh : ∀ (g : G) b, h (g • b) = g • h b) : SubMulAction G (A × B) where
  carrier := {p | f p.1 = h p.2}
  smul_mem' g p hp := by
    change f (g • p.1) = h (g • p.2)
    rw [hf, hh]
    exact congrArg (g • ·) hp

variable [TopologicalSpace G] [CompactSpace G] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace T] [T2Space T]

omit [TopologicalSpace G] [CompactSpace G] in
/-- The pullback of two compact `G`-spaces over a Hausdorff `G`-space is compact. -/
theorem compactSpace_equivariantPullback [CompactSpace A] [CompactSpace B] {f : A → T} {h : B → T}
    (hfc : Continuous f) (hhc : Continuous h) (hf : ∀ (g : G) a, f (g • a) = g • f a)
    (hh : ∀ (g : G) b, h (g • b) = g • h b) :
    CompactSpace (equivariantPullback f h hf hh) :=
  isCompact_iff_compactSpace.mp
    (isClosed_eq (hfc.comp continuous_fst) (hhc.comp continuous_snd)).isCompact

/-- **Pullbacks of `G`-ENRs over homogeneous spaces.** Let `G` be a compact Lie group which acts
transitively on the Hausdorff space `T`, for example `T = G/K` for a closed subgroup `K`. If `A` and
`B` are `G`-ENRs and `f : A → T` and `h : B → T` are `G`-maps, then the pullback `A ×_T B` is a
`G`-ENR. -/
theorem IsGENR.pullback (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [ContinuousSMul G T]
    [IsPretransitive G T] (hA : IsGENR G A) (hB : IsGENR G B) {f : A → T} {h : B → T}
    (hfc : Continuous f) (hhc : Continuous h) (hf : ∀ (g : G) a, f (g • a) = g • f a)
    (hh : ∀ (g : G) b, h (g • b) = g • h b) : IsGENR G (equivariantPullback f h hf hh) := by
  obtain ⟨W, u, hW, hΔ, hWi, huc, hu, hu1, hui⟩ := exists_transport_near_diagonal hG (T := T)
  have := hA.continuousSMul
  let S : SubMulAction G (A × B) :=
    { carrier := {p | (f p.1, h p.2) ∈ W}
      smul_mem' := fun g p hp ↦ by
        change (f (g • p.1), h (g • p.2)) ∈ W
        rw [hf, hh]
        exact hWi g _ hp }
  have hS : IsOpen (S : Set (A × B)) :=
    hW.preimage ((hfc.comp continuous_fst).prodMk (hhc.comp continuous_snd))
  have hSu : Continuous fun p : S ↦ u (f p.1.1, h p.1.2) :=
    huc.comp_continuous (by fun_prop) fun p ↦ p.2
  have hSc : Continuous fun p : S ↦ (u (f p.1.1, h p.1.2) • p.1.1, p.1.2) :=
    (hSu.smul (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  have hSp : ∀ p : S, (u (f p.1.1, h p.1.2) • p.1.1, p.1.2) ∈ equivariantPullback f h hf hh :=
    fun p ↦ by
      change f (u (f p.1.1, h p.1.2) • p.1.1) = h p.1.2
      rw [hf]
      exact hu _ p.2
  refine ((hA.prod hG hB).of_isOpen hG S hS).of_retract
    (i := fun p ↦ ⟨p.1, by
      change (f p.1.1, h p.1.2) ∈ W
      rw [show f p.1.1 = h p.1.2 from p.2]
      exact hΔ _⟩)
    (p := fun p ↦ ⟨(u (f p.1.1, h p.1.2) • p.1.1, p.1.2), hSp p⟩) (by fun_prop) (hSc.subtype_mk hSp)
    (fun p ↦ Subtype.ext (Prod.ext ?_ rfl))
    (fun g p ↦ rfl) (fun g p ↦ Subtype.ext (Prod.ext ?_ rfl))
  · change u (f p.1.1, h p.1.2) • p.1.1 = p.1.1
    rw [show f p.1.1 = h p.1.2 from p.2, hu1, one_smul]
  · change u (f (g • p.1.1), h (g • p.1.2)) • g • p.1.1 = g • u (f p.1.1, h p.1.2) • p.1.1
    have h1 := hui g _ p.2
    rw [hf, hh, show ((g • f p.1.1, g • h p.1.2) : T × T) = g • (f p.1.1, h p.1.2) from rfl, h1,
      smul_smul, smul_smul]
    congr 1
    group

end Pullback

end TopComb
