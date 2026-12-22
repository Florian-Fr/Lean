module

public import KushkuleyBalanov.Chapter3.JoinComparison
public import KushkuleyBalanov.Chapter1.Sphere
public import TopComb.Dimension.ManifoldDimension

/-!
# Chapter 3, §3.1. Two orbit types on representation spheres

For a finite group acting freely on the normal spheres, an equivariant map
between the normal spheres exists by Corollary 1.4. Its degree defines
the coefficient α modulo the group order. Composition with a reverse map
shows that the residue is a unit. The same α works for all maps of the
two joins, including maps which do not preserve the join coordinate.
-/

@[expose] public section

noncomputable section

open Set Module TauCeti TopComb TopComb.Examples TopComb.EquivHopf TopologicalSpace

namespace KushkuleyBalanov

variable {a b : ℕ} {G : Type*} [Group G] [Finite G]

local notation "R" n => (EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
local notation "O" n => HomologicalOrientation (Sphere n) (EuclideanSpace ℝ (Fin n)) n

variable (σ : G →* R b) (hs : ∀ k v, ‖σ k v‖ = ‖v‖)
  (σ' : G →* R b) (hs' : ∀ k v, ‖σ' k v‖ = ‖v‖)
  (hfree : ∀ k x, sphereActionHom σ hs k x = x → k = 1)
  (hfree' : ∀ k x, sphereActionHom σ' hs' k x = x → k = 1)
  (hb : 0 < b) (p : O b)

include hfree hb

/-- The normal sphere pair admits an equivariant map in equal dimensions. -/
theorem exists_normal_sphere_map :
    ∃ u : C(Sphere b, Sphere b), ∀ k x,
      u (sphereActionHom σ hs k x) = sphereActionHom σ' hs' k (u x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1 + 1))) = m + 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace (Sphere (m + 1)) := BoundaryDegree.connectedSpace_sphere (m := m)
  let _ : MulAction G (Sphere (m + 1)) := MulAction.compHom _ (sphereActionHom σ hs)
  have : ContinuousConstSMul G (Sphere (m + 1)) := ⟨continuous_sphereActionHom σ hs⟩
  have hd : HasCoveringDimLE (Sphere (m + 1)) (m + 1) := by
    apply coveringDim_le_iff.mp
    rw [coveringDim_eq_of_chartedSpace (E := EuclideanSpace ℝ (Fin (m + 1))),
      finrank_euclideanSpace_fin]
  obtain ⟨u, hu⟩ := corollary_1_4_free hd
    (by rw [finrank_euclideanSpace_fin]; exact Nat.lt_succ_self _) σ' hs' (fun x k => hfree k x)
  exact ⟨u, fun k x => Subtype.ext (hu k x)⟩

/-- The residue of the normal degree is independent of the choice of map. -/
theorem normal_degree_modEq
    (u v : C(Sphere b, Sphere b))
    (hu : ∀ k x, u (sphereActionHom σ hs k x) = sphereActionHom σ' hs' k (u x))
    (hv : ∀ k x, v (sphereActionHom σ hs k x) = sphereActionHom σ' hs' k (v x)) :
    p.degree p finrank_euclideanSpace_fin u ≡ p.degree p finrank_euclideanSpace_fin v
      [ZMOD (Nat.card G : ℤ)] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1 + 1))) = m + 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace (Sphere (m + 1)) := BoundaryDegree.connectedSpace_sphere (m := m)
  exact corollary_2_4_free p finrank_euclideanSpace_fin p (sphereActionHom σ hs) σ' u v
    (contMDiff_sphereActionHom σ hs) hs' (fun k x => congrArg Subtype.val (hu k x))
    (fun k x => congrArg Subtype.val (hv k x)) (fun x k => hfree k x)

include hfree'

/-- **Corollary 3.7** (pp. 51–52), coprimality of the normal coefficient. -/
theorem corollary_3_7_coprime (u : C(Sphere b, Sphere b))
    (hu : ∀ k x, u (sphereActionHom σ hs k x) = sphereActionHom σ' hs' k (u x)) :
    IsCoprime (p.degree p finrank_euclideanSpace_fin u) (Nat.card G : ℤ) := by
  have : ConnectedSpace (Sphere b) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1 + 1))) = m + 1 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    exact BoundaryDegree.connectedSpace_sphere (m := m)
  obtain ⟨v, hv⟩ := exists_normal_sphere_map σ' hs' σ hs hfree' hb
  have h := normal_degree_modEq σ hs σ hs hfree hb p (v.comp u) (.id _)
    (fun k x => by simp only [ContinuousMap.comp_apply, hu, hv]) (fun _ _ => rfl)
  rw [p.degree_comp p p finrank_euclideanSpace_fin finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin v.continuous.isProperMap u.continuous.isProperMap,
    p.degree_id] at h
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp h
  exact ⟨p.degree p finrank_euclideanSpace_fin v, c, by rw [mul_comm c, ← hc, add_sub_cancel]⟩


variable (τ : G →* R a) (ht : ∀ k v, ‖τ k v‖ = ‖v‖)
  (τ' : G →* R a) (ht' : ∀ k v, ‖τ' k v‖ = ‖v‖)
  (hfix : ∃ k ≠ (1 : G), ∀ x, sphereActionHom τ ht k x = x)
  (ha : 0 < a) (o : O a) (q : O (a + b + 1)) (y : Sphere b)

local notation "J" => sphereActionHom (joinRepresentation τ σ) (norm_joinRepresentation τ σ ht hs)
local notation "J'" => sphereActionHom (joinRepresentation τ' σ')
  (norm_joinRepresentation τ' σ' ht' hs')

include hfix ha

/-- **Corollaries 3.1 and 3.7** for orthogonal joins, adjoining a free normal
sphere.
One normal map works simultaneously for every equivariant map. Its degree
is a unit modulo the group order. The free term is a multiple of the group order. -/
theorem corollary_3_1_free_block :
    ∃ u : C(Sphere b, Sphere b),
      (∀ k x, u (sphereActionHom σ hs k x) = sphereActionHom σ' hs' k (u x)) ∧
      IsCoprime (p.degree p finrank_euclideanSpace_fin u) (Nat.card G : ℤ) ∧
      ∀ φ : C(Sphere (a + b + 1), Sphere (a + b + 1)), (∀ k z, φ (J k z) = J' k (φ z)) →
      ∃ f : C(Sphere a, Sphere a), (∀ x, φ (joinFace a y x) = joinFace a y (f x)) ∧
        (∀ k x, f (sphereActionHom τ ht k x) = sphereActionHom τ' ht' k (f x)) ∧
        ∃ c : ℤ, q.degree q finrank_euclideanSpace_fin φ =
          c * (Nat.card G : ℤ) +
          p.degree p finrank_euclideanSpace_fin u * o.degree o finrank_euclideanSpace_fin f := by
  obtain ⟨u, hu⟩ := exists_normal_sphere_map σ hs σ' hs' hfree hb
  refine ⟨u, hu, corollary_3_7_coprime σ hs σ' hs' hfree hfree' hb p u hu, ?_⟩
  intro φ hφ
  obtain ⟨f, hf, -⟩ := existsUnique_joinFace_restriction τ σ ht hs τ' σ' ht' hs'
    hfix hfree' φ hφ y
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace G := Finite.compactSpace
  have h := corollary_3_7_join τ σ ht hs τ' σ' ht' hs' hfree f u φ hu hφ y hf ha hb o p q
    (TopologicalGroup.isFiniteDimRealLieGroup_of_discreteTopology G)
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp h.symm
  refine ⟨f, hf, ?_, c, ?_⟩
  · intro k x
    apply joinFace_injective y
    rw [← hf, ← joinFace_equivariant τ σ ht hs, hφ, hf, joinFace_equivariant τ' σ' ht' hs']
  rw [mul_comm c, ← hc, mul_comm (p.degree _ _ _), sub_add_cancel]

omit hfix in
include p in
/-- A case of Theorem 3.1 (p. 48): two orbit types on orthogonal joins with
free normal factors.
The same integer d occurs in both rows. The coefficient α depends only
on the actions and the chosen orientations. -/
theorem theorem_3_1_semifree [Nontrivial G] (htfix : ∀ k x, sphereActionHom τ ht k x = x) :
    ∃ α : ℤ, IsCoprime α (Nat.card G : ℤ) ∧
      ∀ φ ψ : C(Sphere (a + b + 1), Sphere (a + b + 1)),
        (∀ k z, φ (J k z) = J' k (φ z)) → (∀ k z, ψ (J k z) = J' k (ψ z)) →
        ∃ (f g : C(Sphere a, Sphere a)) (c d : ℤ),
          (∀ x, φ (joinFace a y x) = joinFace a y (f x)) ∧
          (∀ x, ψ (joinFace a y x) = joinFace a y (g x)) ∧
          o.degree o finrank_euclideanSpace_fin f - o.degree o finrank_euclideanSpace_fin g = d ∧
          q.degree q finrank_euclideanSpace_fin φ - q.degree q finrank_euclideanSpace_fin ψ =
            c * (Nat.card G : ℤ) + α * d := by
  obtain ⟨k, hk⟩ := exists_ne (1 : G)
  obtain ⟨u, -, hu, h⟩ :=
    corollary_3_1_free_block σ hs σ' hs' hfree hfree' hb p τ ht τ' ht' ⟨k, hk, htfix k⟩ ha o q y
  refine ⟨_, hu, ?_⟩
  intro φ ψ hφ hψ
  obtain ⟨f, hf, -, c, hc⟩ := h φ hφ
  obtain ⟨g, hg, -, d, hd⟩ := h ψ hψ
  refine ⟨f, g, c - d, _, hf, hg, rfl, ?_⟩
  rw [hc, hd]
  ring

end KushkuleyBalanov
