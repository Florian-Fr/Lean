module

public import TopComb.Dimension.Sphere
public import TopComb.Kneser.CompleteBox
public import TopComb.Volovikov.FreeRepresentation
public import TopComb.Volovikov.Ozaydin
public import TopComb.Volovikov.Representation

@[expose] public section

/-!
# Representations with the Borsuk–Ulam property

Let `E` be a real representation of dimension `N` of a finite group `G`, and let `E_N(G)` be the
join of `N + 1` copies of `G`, here the deleted join `groupDeletedJoin G (Fin (N + 1))`. The
representation has the *Borsuk–Ulam property* if every continuous `G`-map `E_N(G) → E` has a zero
(`HasBorsukUlamProperty`). This file proves results of K. S. Sarkaria, *Tverberg partitions and
Borsuk–Ulam theorems*, Pacific J. Math. 196 (2000), 231–241.

* `hasBorsukUlamProperty_of_free`: 2.5, for `G ≠ 1` acting freely on `E ∖ 0` (Liulevicius, Dold).
* `hasBorsukUlamProperty_of_elementaryAbelian`: Theorem 4, for `G = (ℤ/p)^k` and representations
  without nonzero fixed vectors.
* `finrank_le_of_sphereMap`: 2.8.3, there is no equivariant map `S(F) → S(E)` of representation
  spheres of `(ℤ/p)^k` if `dim F > dim E` and `E` has no nonzero fixed vectors.

The linear case 2.4, for all finite groups, is `exists_zero_of_affine_groupDeletedJoin`.
-/

noncomputable section

open Finset Module

namespace TopComb

section

variable {G : Type} [Group G] [Fintype G] {E : Type*} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E]

/-- The representation `E` of `G` has the Borsuk–Ulam property: with `N = dim E`, every continuous
`G`-map from the join `E_N(G)` of `N + 1` copies of `G` to `E` has a zero. -/
def HasBorsukUlamProperty (ρ : Representation ℝ G E) : Prop :=
  ∀ f : (G → Fin (finrank ℝ E + 1) → ℝ) → E,
    ContinuousOn f (groupDeletedJoin G (Fin (finrank ℝ E + 1))) →
    (∀ g, ∀ x ∈ groupDeletedJoin G (Fin (finrank ℝ E + 1)), f (partShift g x) = ρ g (f x)) →
    ∃ x ∈ groupDeletedJoin G (Fin (finrank ℝ E + 1)), f x = 0

/-- A `G`-map from `E_n(G)`, `n ≥ 1`, to `E` has a zero if this holds for all `G`-maps from
`(n - 1)`-connected spaces. -/
theorem exists_zero_of_connected (ρ : Representation ℝ G E) {n : ℕ} (hn : 1 ≤ n)
    (H : ∀ (X : Type) [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X],
      TopologicalSpace.IsNConnected (n - 1) X → ∀ Φ : X → E, Continuous Φ →
        (∀ (g : G) (x : X), Φ (g • x) = ρ g (Φ x)) → ∃ x, Φ x = 0)
    (f : (G → Fin (n + 1) → ℝ) → E) (hf : ContinuousOn f (groupDeletedJoin G (Fin (n + 1))))
    (hfe : ∀ g, ∀ x ∈ groupDeletedJoin G (Fin (n + 1)), f (partShift g x) = ρ g (f x)) :
    ∃ x ∈ groupDeletedJoin G (Fin (n + 1)), f x = 0 := by
  classical
  set r := Fintype.card G with hr
  let e : G ≃ Fin r := Fintype.equivFin G
  let ψ : G →* Equiv.Perm (Fin r) :=
    { toFun := fun g => (e.symm.trans (Equiv.mulLeft g)).trans e
      map_one' := by ext i; simp
      map_mul' := fun g h => by ext i; simp }
  let _ : MulAction (Equiv.Perm (Fin r)) (joinCx r n).Realization :=
    (joinCx r n).realizationMulAction _
  have : ContinuousConstSMul (Equiv.Perm (Fin r)) (joinCx r n).Realization :=
    (joinCx r n).continuousConstSMul_realization _
  let _ : MulAction G (joinCx r n).Realization := MulAction.compHom _ ψ
  have : ContinuousConstSMul G (joinCx r n).Realization := ⟨fun g => continuous_const_smul (ψ g)⟩
  let Z : (joinCx r n).Realization → G → Fin (n + 1) → ℝ := fun x g => joinToJ x (e g)
  have hZ : ∀ x, Z x ∈ groupDeletedJoin G (Fin (n + 1)) := fun x => by
    obtain ⟨h0, h1, h2⟩ := joinToJ_mem_J x
    refine ⟨fun g v => h0 _ v, ?_, fun g h hgh => h2 _ _ fun h' => hgh (e.injective h')⟩
    rw [← h1]
    exact Fintype.sum_equiv e _ _ fun g => rfl
  have hZc : Continuous Z := continuous_pi fun g =>
    (continuous_apply (e g)).comp continuous_joinToJ
  have hZe : ∀ (g : G) x, Z (g • x) = partShift g (Z x) := fun g x => by
    have h := joinToJ_eq_tupAct (ψ g) x (ψ g • x)
      (AbstractSimplicialComplex.realizationMulAction_smul_val _ (ψ g) x)
    funext h' v
    change joinToJ (ψ g • x) (e h') v = joinToJ x (e (g⁻¹ * h')) v
    have hs : (MulAction.toPerm (ψ g)).symm (e h') = e (g⁻¹ * h') := by
      rw [Equiv.symm_apply_eq]
      change e h' = e (g * e.symm (e (g⁻¹ * h')))
      rw [e.symm_apply_apply, mul_inv_cancel_left]
    rw [h, tupAct_apply, hs]
  have hconn : TopologicalSpace.IsNConnected (n - 1) (joinCx r n).Realization := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, ← isConnBelow_succ_iff_isNConnected]
    exact isConnBelow_joinCx Fintype.card_pos
  obtain ⟨x, hx⟩ := H _ hconn (fun x => f (Z x)) (hf.comp_continuous hZc hZ) fun g x => by
    rw [hZe, hfe g _ (hZ x)]
  exact ⟨Z x, hZ x, hx⟩

/-- The Borsuk–Ulam property from the property for all highly connected spaces. -/
theorem hasBorsukUlamProperty_of_connected (ρ : Representation ℝ G E) [FiniteDimensional ℝ E]
    (H : 1 ≤ finrank ℝ E → ∀ (X : Type) [TopologicalSpace X] [MulAction G X]
      [ContinuousConstSMul G X], TopologicalSpace.IsNConnected (finrank ℝ E - 1) X →
        ∀ Φ : X → E, Continuous Φ → (∀ (g : G) (x : X), Φ (g • x) = ρ g (Φ x)) → ∃ x, Φ x = 0) :
    HasBorsukUlamProperty ρ := by
  classical
  intro f hf hfe
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | h1
  · have : Subsingleton E := finrank_zero_iff.1 h0
    refine ⟨groupJoinVertex 1 0, ?_, Subsingleton.elim _ _⟩
    simpa using convexHull_groupJoinVertex_subset (G := G) (fun _ : Fin (finrank ℝ E + 1) => 1)
      (subset_convexHull ℝ _ ⟨0, rfl⟩)
  · exact exists_zero_of_connected ρ h1 (H h1) f hf hfe

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]

/-- **Free representations** (2.5 of K. S. Sarkaria, Pacific J. Math. 196 (2000), after Liulevicius
and Dold): if `G ≠ 1` acts freely on `E ∖ 0`, then `E` has the Borsuk–Ulam property. -/
theorem hasBorsukUlamProperty_of_free [Nontrivial G] (ρ : Representation ℝ G E)
    (hfree : ∀ (g : G) (v : E), v ≠ 0 → ρ g v = v → g = 1) : HasBorsukUlamProperty ρ :=
  hasBorsukUlamProperty_of_connected ρ fun h1 _ _ _ _ hX _ hΦ hΦe =>
    exists_eq_zero_of_freeRepresentation ρ hfree (by omega) hX hΦ hΦe

/-- **Theorem 4** of K. S. Sarkaria, *Tverberg partitions and Borsuk–Ulam theorems*, Pacific J.
Math. 196 (2000): every representation of an elementary abelian group `(ℤ/p)^k` that does not
contain the trivial representation has the Borsuk–Ulam property. -/
theorem hasBorsukUlamProperty_of_elementaryAbelian {p : ℕ} [Fact p.Prime]
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1) (ρ : Representation ℝ G E)
    (hfix : ∀ v, (∀ g, ρ g v = v) → v = 0) : HasBorsukUlamProperty ρ :=
  hasBorsukUlamProperty_of_connected ρ fun _ _ _ _ _ hX _ hΦ hΦe =>
    exists_eq_zero_of_representation hcomm hexp ρ hfix hX hΦ hΦe

end

/-- **Maps of representation spheres** (2.8.3 of K. S. Sarkaria, Pacific J. Math. 196 (2000)). Let
`(ℤ/p)^k` act linearly on `E` without nonzero fixed vectors and by linear isometries on `F`. If
there is a continuous equivariant map from the unit sphere of `F` to `E ∖ 0`, then `dim F ≤ dim E`.
-/
theorem finrank_le_of_sphereMap {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] (ρ : Representation ℝ G E)
    (hfix : ∀ v, (∀ g, ρ g v = v) → v = 0)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (τ : Representation ℝ G F) (hτ : ∀ g v, ‖τ g v‖ = ‖v‖) (f : F → E)
    (hf : ContinuousOn f (Metric.sphere 0 1)) (hf0 : ∀ v ∈ Metric.sphere (0 : F) 1, f v ≠ 0)
    (hfe : ∀ g, ∀ v ∈ Metric.sphere (0 : F) 1, f (τ g v) = ρ g (f v)) :
    finrank ℝ F ≤ finrank ℝ E := by
  by_contra! hlt
  let _ : MulAction G (Metric.sphere (0 : F) 1) :=
    { smul := fun g v => ⟨τ g v, by
        rw [mem_sphere_zero_iff_norm, hτ]
        exact mem_sphere_zero_iff_norm.1 v.2⟩
      one_smul := fun v => Subtype.ext (by change τ 1 v = v; simp)
      mul_smul := fun g h v => Subtype.ext (by change τ (g * h) v = τ g (τ h v); simp) }
  have : ContinuousConstSMul G (Metric.sphere (0 : F) 1) := ⟨fun g =>
    ((τ g).continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _⟩
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | h1
  · have : Subsingleton E := finrank_zero_iff.1 h0
    have : Nontrivial F := (finrank_pos_iff (R := ℝ)).1 (by omega)
    obtain ⟨v, hv⟩ := NormedSpace.sphere_nonempty (E := F) (x := 0) |>.2 zero_le_one
    exact hf0 v hv (Subsingleton.elim _ _)
  have hconn : TopologicalSpace.IsNConnected (finrank ℝ E - 1) (Metric.sphere (0 : F) 1) := by
    rw [← isConnBelow_succ_iff_isNConnected]
    exact isConnBelow_sphere_of_finrank (by omega)
  obtain ⟨x, hx⟩ := exists_eq_zero_of_representation hcomm hexp ρ hfix hconn
    (Φ := fun x => f x) (hf.comp_continuous continuous_subtype_val fun x => x.2)
    fun g x => hfe g x x.2
  exact hf0 x x.2 hx

end TopComb
