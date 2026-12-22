module

public import TopComb.TransformationGroups.TorusCircleActions
public import TopComb.TransformationGroups.ToralFixedSets
public import TopComb.CompactLie.SemisimpleCover
public import TopComb.CompactLie.SemisimpleCoverLie

/-!
# Compact connected groups acting effectively on tori are tori

Theorem IV.9.3 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 216: if a compact connected Lie group `G` acts effectively on `Tᵏ`, then `G` is a torus
(the freeness of the action is `TopComb.Torus.eq_one_of_smul_eq`).

The proof follows the book's outline with two changes. The book lifts the action to a covering
group `G'` of `G` acting on `ℝᵏ`, takes a compact subgroup of `G'` and a cyclic subgroup of prime
order in it, which has a stationary point by Theorem III.7.11; the conclusion then comes from
Theorem 0.6.10. Here:

* the universal covering group `G̃` acts on `ℝᵏ` through the lift of `(g̃, y) ↦ p(g̃) • π(y)`
  (`TopComb.Torus.exists_lift_prod`), with `ℤᵏ`-equivariant maps;
* `G̃` contains a compact subgroup `K` containing every commutator and meeting `ker(G̃ → G)` in
  a finite set (`TopComb.SemisimpleCover.exists_isCompact_subgroup`, the Haar averaging argument
  behind Theorem 0.6.10); the finite group `K ∩ ker` acts trivially on `ℝᵏ`, so the image `Q` of
  `K` in `G` acts effectively on `ℝᵏ` with orbits of bounded diameter, which Corollary III.9.7
  (`TopComb.Cech.false_of_forall_dist_le`) excludes unless `Q` is trivial, that is, unless `G` is
  commutative.

* `TopComb.Torus.mul_comm_of_faithfulSMul`: `G` is commutative.
* `TopComb.Torus.exists_continuousMulEquiv_pi_circle_of_faithfulSMul`: `G ≅ (S¹)ʳ`.
-/

@[expose] public section

noncomputable section

open Set Topology Function TauCeti

open scoped Manifold

namespace TopComb.Torus

variable {k : ℕ}

/-- **The action of a covering group.** For a topological group `G` acting continuously on `Tᵏ`
and a homomorphism `p : E → G` from a connected topological group, a lift `Φ` of
`(e, y) ↦ p(e) • π(y)` with `Φ (1, y) = y` is an action of `E` on `ℝᵏ`. -/
theorem lift_mul {G E : Type*} [Group G] [TopologicalSpace G]
    [MulAction G (Fin k → AddCircle (1 : ℝ))] [ContinuousSMul G (Fin k → AddCircle (1 : ℝ))]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [ConnectedSpace E] (p : E →* G)
    (Φ : C(E × EuclideanSpace ℝ (Fin k), EuclideanSpace ℝ (Fin k))) (hΦ1 : ∀ y, Φ (1, y) = y)
    (hΦp : ∀ s y, cover k (Φ (s, y)) = p s • cover k y) (a b : E) (y : EuclideanSpace ℝ (Fin k)) :
    Φ (a * b, y) = Φ (a, Φ (b, y)) := by
  have := isCoveringMap_cover.eq_of_comp_eq
    (g₁ := fun q : E × E × EuclideanSpace ℝ (Fin k) ↦ Φ (q.1 * q.2.1, q.2.2))
    (g₂ := fun q ↦ Φ (q.1, Φ (q.2.1, q.2.2))) (by fun_prop) (by fun_prop)
    (funext fun q ↦ by simp [hΦp, mul_smul]) (1, 1, 0) (by simp [hΦ1])
  exact congrFun this (a, b, y)

/-- **Theorem IV.9.3, commutativity.** A compact connected Lie group `G` acting effectively on
`Tᵏ` is commutative. The universal covering group `G̃` acts on `ℝᵏ` covering the action
(`lift_mul`); the compact subgroup `K ⊂ G̃` of `SemisimpleCover.exists_isCompact_subgroup`
contains every commutator, and the finite group `K ∩ ker(G̃ → G)` acts trivially on `ℝᵏ` (each
element acts by a translation by `ℤᵏ`, and translations of finite order vanish). So the image `Q`
of `K` in `G`, a closed subgroup, acts effectively on `ℝᵏ` with orbits of bounded diameter, and
Corollary III.9.7 (`Cech.false_of_forall_dist_le`) forces `Q = 1`. -/
theorem mul_comm_of_faithfulSMul {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    [ConnectedSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [MulAction G (Fin k → AddCircle (1 : ℝ))] [ContinuousSMul G (Fin k → AddCircle (1 : ℝ))]
    [FaithfulSMul G (Fin k → AddCircle (1 : ℝ))] (a b : G) : a * b = b * a := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨-, d, cs, -⟩ := id hG
  let _ := cs
  have : LocallyPathConnectedSpace G :=
    𝓘(ℝ, EuclideanSpace ℝ (Fin d)).locallyPathConnectedSpace_of_chartedSpace G
  have := semilocallySimplyConnectedSpace_of_isFiniteDimRealLieGroup hG
  have : FirstCountableTopology G :=
    SemisimpleCover.firstCountableTopology_of_chartedSpace (H := EuclideanSpace ℝ (Fin d))
  let p : UniversalCover (1 : G) →* G := UniversalCover.projHom (G := G)
  have hp : IsCoveringMap p := UniversalCover.isCoveringMap_projHom
  obtain ⟨K, hKc, hcomm, hKfin⟩ := SemisimpleCover.exists_isCompact_subgroup hp
  obtain ⟨Φ, hΦ1, hΦp', hΦm⟩ := exists_lift_prod (k := k) (G := G) ⟨p, hp.continuous⟩
    (s₀ := 1) (map_one p)
  have hΦp : ∀ s y, cover k (Φ (s, y)) = p s • cover k y := hΦp'
  have hΦmul := lift_mul p Φ hΦ1 hΦp
  -- the finite group `K ∩ ker p` acts trivially on `ℝᵏ`
  have hker : ∀ e ∈ K, p e = 1 → ∀ y, Φ (e, y) = y := by
    let D : Subgroup (UniversalCover (1 : G)) := K ⊓ p.ker
    have : Finite D := hKfin.to_subtype
    have hdisp : ∀ e : D, ∀ y, Φ ((e : UniversalCover (1 : G)), y) = y + Φ (e, 0) := by
      intro e y
      have h := lift_sub_lift (f₁ := fun y ↦ Φ ((e : UniversalCover (1 : G)), y)) (f₂ := id)
        (by fun_prop) continuous_id (fun y ↦ by
          rw [hΦp, MonoidHom.mem_ker.1 e.2.2, one_smul, id]) y
      simp only [id, sub_zero] at h
      rw [← h]
      abel
    have hlat : ∀ e : D, cover k (Φ ((e : UniversalCover (1 : G)), 0)) = 0 := fun e ↦ by
      rw [hΦp, MonoidHom.mem_ker.1 e.2.2, one_smul, map_zero]
    have hpow : ∀ e : D, ∀ n : ℕ, Φ (((e ^ n : D) : UniversalCover (1 : G)), 0) =
        n • Φ ((e : UniversalCover (1 : G)), 0) := by
      intro e n
      induction n with
      | zero => simp [hΦ1]
      | succ n ih =>
        have h := hΦm ((e ^ n : D) : UniversalCover (1 : G)) 0 _ (hlat e)
        rw [zero_add] at h
        rw [pow_succ, Subgroup.coe_mul, hΦmul, h, ih, succ_nsmul]
    intro e heK he y
    let e' : D := ⟨e, heK, he⟩
    have h0 : Φ (e, 0) = 0 := by
      have h := hpow e' (orderOf e')
      rw [pow_orderOf_eq_one, Subgroup.coe_one, hΦ1] at h
      rw [← Nat.cast_smul_eq_nsmul ℝ] at h
      exact (smul_eq_zero.1 h.symm).resolve_left (Nat.cast_ne_zero.2 (orderOf_pos e').ne')
    rw [hdisp e' y]
    simp [e', h0]
  have hwd : ∀ e₁ ∈ K, ∀ e₂ ∈ K, p e₁ = p e₂ → ∀ y, Φ (e₁, y) = Φ (e₂, y) := by
    intro e₁ h₁ e₂ h₂ he y
    have h := hker (e₂⁻¹ * e₁) (K.mul_mem (K.inv_mem h₂) h₁) (by simp [he]) y
    calc Φ (e₁, y) = Φ (e₂ * (e₂⁻¹ * e₁), y) := by rw [mul_inv_cancel_left]
      _ = Φ (e₂, y) := by rw [hΦmul, h]
  by_contra hab
  let Q : Subgroup G := K.map p
  have hQc : IsCompact (Q : Set G) := hKc.image hp.continuous
  have : CompactSpace Q := isCompact_iff_compactSpace.mp hQc
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have hQ := isFiniteDimRealLieGroup_subgroup_of_isClosed hG Q hQc.isClosed
  have hlift : ∀ q : Q, ∃ e ∈ K, p e = q := fun q ↦ q.2
  choose κ hκK hκp using hlift
  have : Nontrivial Q := by
    obtain ⟨a', rfl⟩ := SemisimpleCover.surjective hp a
    obtain ⟨b', rfl⟩ := SemisimpleCover.surjective hp b
    refine ⟨⟨⟨p (a' * b' * a'⁻¹ * b'⁻¹), a' * b' * a'⁻¹ * b'⁻¹, hcomm a' b', rfl⟩, 1, ?_⟩⟩
    intro h
    apply hab
    have h' : p a' * p b' * (p a')⁻¹ * (p b')⁻¹ = 1 := by
      simpa using congrArg Subtype.val h
    exact mul_inv_eq_one.1 (by rw [mul_inv_rev, ← mul_assoc]; exact h')
  let f : Q → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) := fun q y ↦ Φ (κ q, y)
  -- continuity through the closed surjection `K × ℝᵏ → Q × ℝᵏ`
  let π : K → Q := fun e ↦ ⟨p e, e, e.2, rfl⟩
  have hπ : Continuous π := (hp.continuous.comp continuous_subtype_val).subtype_mk _
  have hπs : Surjective π := fun q ↦ ⟨⟨κ q, hκK q⟩, Subtype.ext (hκp q)⟩
  have hquot : Topology.IsQuotientMap (Prod.map π (id : EuclideanSpace ℝ (Fin k) → _)) :=
    IsClosedMap.isQuotientMap ((hπ.isProperMap.prodMap isProperMap_id).isClosedMap)
      (hπ.prodMap continuous_id) (hπs.prodMap surjective_id)
  have hfc : Continuous fun q : Q × EuclideanSpace ℝ (Fin k) ↦ f q.1 q.2 := by
    refine hquot.continuous_iff.2 ?_
    have : (fun q : Q × EuclideanSpace ℝ (Fin k) ↦ f q.1 q.2) ∘
        Prod.map π (id : EuclideanSpace ℝ (Fin k) → _) =
        fun q : K × EuclideanSpace ℝ (Fin k) ↦ Φ ((q.1 : UniversalCover (1 : G)), q.2) := by
      funext q
      exact hwd _ (hκK _) _ q.1.2 (hκp _) _
    rw [this]
    fun_prop
  have hf1 : ∀ y, f 1 y = y := fun y ↦ hker _ (hκK 1) (hκp 1) y
  have hfm : ∀ g h y, f (g * h) y = f g (f h y) := by
    intro g h y
    simp only [f]
    rw [← hΦmul]
    exact hwd _ (hκK _) _ (K.mul_mem (hκK g) (hκK h)) (by simp [hκp]) y
  have hff : ∀ g h, (∀ y, f g y = f h y) → g = h := by
    intro g h hgh
    refine Subtype.ext (FaithfulSMul.eq_of_smul_eq_smul
      (α := Fin k → AddCircle (1 : ℝ)) fun x ↦ ?_)
    obtain ⟨y, rfl⟩ := surjective_cover (k := k) x
    rw [← hκp g, ← hκp h, ← hΦp, ← hΦp]
    exact congrArg _ (hgh y)
  obtain ⟨C, hC⟩ := exists_forall_dist_le f hfc fun g y m hm ↦ hΦm _ y m hm
  exact Cech.false_of_forall_dist_le Q hQ f hf1 hfm hfc hff C hC

/-- **Theorem IV.9.3, torus conclusion.** A compact connected Lie group `G` acting effectively on
the torus `Tᵏ` is a torus: `G ≅ (S¹)ʳ` as topological groups for some `r`
(Bredon, *Introduction to Compact Transformation Groups*, Theorem IV.9.3 (p. 216)). It is
commutative (`mul_comm_of_faithfulSMul`), and compact connected commutative Lie groups are tori
(Theorem 0.5.4). -/
theorem exists_continuousMulEquiv_pi_circle_of_faithfulSMul {G : Type} [Group G]
    [TopologicalSpace G] [CompactSpace G] [ConnectedSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [MulAction G (Fin k → AddCircle (1 : ℝ))] [ContinuousSMul G (Fin k → AddCircle (1 : ℝ))]
    [FaithfulSMul G (Fin k → AddCircle (1 : ℝ))] :
    ∃ r : ℕ, Nonempty (G ≃ₜ* (Fin r → Circle)) := by
  have : IsMulCommutative G := ⟨⟨mul_comm_of_faithfulSMul (k := k) hG⟩⟩
  exact exists_continuousMulEquiv_pi_circle hG

end TopComb.Torus
