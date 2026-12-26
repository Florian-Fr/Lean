module

public import TopComb.FramedSurgery.Embeddings
public import TopComb.FramedSurgery.FillingReplacement
public import TopComb.FramedSurgery.FiniteGeneration
public import TopComb.FramedSurgery.FramedTubes
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import TauCeti.Geometry.Manifold.LocallyContractible
public import TauCeti.Geometry.Manifold.Morse.CWModel
public import TauCeti.Geometry.Manifold.Morse.Exhaustion
public import TauCeti.Geometry.Manifold.Morse.Generic.Strong

@[expose] public section

/-!
# Highly connected framed fillings

* `TopComb.FramedSurgery.exists_collar_retraction`: a manifold with an open collar is deformed into
  the complement of a smaller collar;
* `TopComb.FramedSurgery.fg_homotopyGroup_of_deformation`: let `X` be an `n`-connected manifold that
  can be deformed into a compact set; then `π_{n+1}(X)` is finitely generated;
* `TopComb.FramedSurgery.FramedFilling.exists_isNConnected`: a path connected framed filling of
  dimension `d + 1 > 2 k + 1` can be replaced by a `k`-connected one with the same framed collar;
* `TopComb.FramedSurgery.FramedFilling.exists_isNConnected_index`: in dimension `2 k`, `k` even,
  by a `(k - 1)`-connected one with the same framed collar and the same index.
-/

noncomputable section

open Set Function Topology Manifold TauCeti Metric Module TopologicalSpace CategoryTheory
  AlgebraicTopology

open TopComb.SimplexCochains TopComb.FramedManifolds

open scoped ContDiff Manifold EuclideanSpace Topology.Homotopy

namespace TopComb.FramedSurgery

/-- **The deformation along a collar** into the complement of the collar of half the length. -/
theorem exists_collar_retraction {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
    (c : OpenCollar X S) : ∃ ρ : C(X, X), (ContinuousMap.id X).Homotopic ρ ∧
      ∀ x, c.size / 2 ≤ c.dist (ρ x) := by
  classical
  have hc := c.size_pos
  let τ : unitInterval × X → ℝ := fun p ↦
    (1 - (p.1 : ℝ)) * c.dist p.2 + p.1 * max (c.dist p.2) (c.size / 2)
  have hτc : Continuous τ := by
    have := c.continuous_dist
    fun_prop
  have hτ : ∀ p : unitInterval × X, c.dist p.2 < c.size → 0 < τ p ∧ τ p < c.size := fun p hp ↦ by
    have h2 := convex_Ioo 0 c.size ⟨c.dist_pos p.2, hp⟩
      ⟨(half_pos hc).trans_le (le_max_right (c.dist p.2) _), max_lt hp (half_lt_self hc)⟩
      (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel _ _)
    exact h2
  have hτ' : ∀ p : unitInterval × X, c.size / 2 ≤ c.dist p.2 → τ p = c.dist p.2 := fun p hp ↦ by
    change (1 - (p.1 : ℝ)) * c.dist p.2 + p.1 * max (c.dist p.2) (c.size / 2) = _
    rw [max_eq_left hp]
    ring
  let H : unitInterval × X → X := fun p ↦
    if c.dist p.2 < c.size then c.param (τ p, c.proj p.2) else p.2
  have hH : ∀ p : unitInterval × X, c.size / 2 ≤ c.dist p.2 → H p = p.2 := fun p hp ↦ by
    by_cases h1 : c.dist p.2 < c.size
    · refine (ite_eq_left h1).trans ?_
      rw [hτ' p hp, c.param_dist _ h1]
    · exact ite_eq_right h1
  have hHc : Continuous H := by
    refine continuous_iff_continuousAt.2 fun p ↦ ?_
    rcases lt_or_ge (c.dist p.2) c.size with h1 | h1
    · have ho : IsOpen {p : unitInterval × X | c.dist p.2 < c.size} :=
        isOpen_lt (c.continuous_dist.comp continuous_snd) continuous_const
      have h2 : ContinuousOn (fun p : unitInterval × X ↦ c.param (τ p, c.proj p.2))
          {p | c.dist p.2 < c.size} :=
        c.continuousOn_param.comp (hτc.continuousOn.prodMk
          (c.continuousOn_proj.comp continuousOn_snd fun _ hp ↦ hp)) fun p hp ↦ hτ p hp
      exact (h2.continuousAt (ho.mem_nhds h1)).congr
        (Filter.eventually_of_mem (ho.mem_nhds h1) fun q hq ↦ (ite_eq_left hq).symm)
    · have ho : IsOpen {p : unitInterval × X | c.size / 2 < c.dist p.2} :=
        isOpen_lt continuous_const (c.continuous_dist.comp continuous_snd)
      exact continuousAt_snd.congr (Filter.eventually_of_mem
        (ho.mem_nhds ((half_lt_self hc).trans_le h1)) fun q hq ↦ (hH q (le_of_lt hq)).symm)
  refine ⟨⟨fun x ↦ H (1, x), hHc.comp (by fun_prop)⟩, ⟨{ toFun := H, continuous_toFun := hHc
                                                         map_zero_left := fun x ↦ ?_
                                                         map_one_left := fun _ ↦ rfl }⟩, ?_⟩
  · by_cases h1 : c.dist x < c.size
    · refine (ite_eq_left h1).trans ?_
      rw [show τ (0, x) = c.dist x by simp [τ], c.param_dist _ h1]
      rfl
    · exact ite_eq_right h1
  · intro x
    change _ ≤ c.dist (H (1, x))
    by_cases h1 : c.dist x < c.size
    · rw [show H (1, x) = _ from ite_eq_left h1, c.dist_param _ _ (hτ (1, x) h1).1 (hτ (1, x) h1).2,
        show τ (1, x) = max (c.dist x) (c.size / 2) by simp [τ]]
      exact le_max_right _ _
    · rw [show H (1, x) = x from ite_eq_right h1]
      exact (half_lt_self hc).le.trans (not_lt.1 h1)

section Finiteness

variable (E : Type) {X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]
  [SecondCountableTopology X]

include E

/-- **Compact sets in subspaces of finite CW type**: a compact subset of a manifold lies in a
regular sublevel set of a proper Morse function. -/
theorem exists_superset_finiteCWType {K : Set X} (hK : IsCompact K) :
    ∃ Y : Set X, K ⊆ Y ∧ FiniteCWType Y := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  obtain ⟨g, hgm, hgp, m, hm⟩ := exists_isMorse_isProperMap_bddBelow (I := 𝓘(ℝ, E)) (M := X)
  have hm' : ∀ x, m ≤ g x := fun x ↦ hm (mem_range_self x)
  obtain ⟨B, hB⟩ := (hK.image g.contMDiff.continuous).bddAbove
  obtain ⟨b, ⟨hb1, -⟩, hb⟩ := hgm.exists_isRegularValue_mem_Ioo (lt_add_one (max B m))
    (hgp.isCompact_preimage isCompact_Icc)
  have ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) g (m - 1) := isRegularValue_iff.2 fun x hx ↦ by
    linarith [hm' x]
  have he : IsEmpty {x | g x ≤ m - 1} := ⟨fun x ↦ by linarith [hm' x.1, x.2.out]⟩
  obtain ⟨C, _, _, _, hC, ⟨e⟩, -⟩ := hgm.exists_cwComplex_homotopyEquiv_sublevel
    (by linarith [le_max_right B m] : m - 1 ≤ b) (hgp.isCompact_preimage isCompact_Icc) ha hb
    PEmpty.{1} Homeomorph.empty.toHomotopyEquiv
  refine ⟨{x | g x ≤ b}, fun x hx ↦ ?_,
    (e.symm.trans (Homeomorph.Set.univ C).symm.toHomotopyEquiv).finiteCWType⟩
  exact (hB ⟨x, hx, rfl⟩).trans ((le_max_left B m).trans hb1.le)

/-- **Finitely generated homology** of a manifold that can be deformed into a compact set. -/
theorem finite_homology_of_deformation {K : Set X} (hK : IsCompact K) {ρ : C(X, X)}
    (hρ : (ContinuousMap.id X).Homotopic ρ) (hρK : ∀ x, ρ x ∈ K) (n : ℕ) :
    Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) := by
  obtain ⟨Y, hKY, hY⟩ := exists_superset_finiteCWType E hK
  let r : C(X, Y) := ⟨fun x ↦ ⟨ρ x, hKY (hρK x)⟩, ρ.continuous.subtype_mk _⟩
  have h1 := finite_singularHomology_of_finiteCWType Y (ModuleCat.of ℤ ℤ) n
  rw [singularHomologyFunctor_obj_obj] at h1 ⊢
  refine Module.Finite.of_surjective (ContinuousMap.singularHomologyMap ℤ n
    (ContinuousMap.subtypeVal Y)) fun z ↦ ⟨ContinuousMap.singularHomologyMap ℤ n r z, ?_⟩
  rw [← ContinuousMap.singularHomologyMap_comp]
  refine (ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ n hρ.symm ▸ ?_ :
    ContinuousMap.singularHomologyMap ℤ n ρ z = z)
  rw [ContinuousMap.singularHomologyMap_id]

/-- **Finitely generated homotopy groups.** Let `X` be an `n`-connected manifold that can be
deformed into a compact set. Then `π_{n+1}(X)` is finitely generated. -/
theorem fg_homotopyGroup_of_deformation {n : ℕ} (hX : IsNConnected n X) {K : Set X}
    (hK : IsCompact K) {ρ : C(X, X)} (hρ : (ContinuousMap.id X).Homotopic ρ)
    (hρK : ∀ x, ρ x ∈ K) (x : X) : Group.FG (HomotopyGroup (Fin (n + 1)) X x) := by
  have := hX.pathConnectedSpace
  cases n with
  | zero =>
    have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
    have : StronglyLocallyContractibleSpace E :=
      ModelWithCorners.stronglyLocallyContractibleSpace 𝓘(ℝ, E)
    have : StronglyLocallyContractibleSpace X := ChartedSpace.stronglyLocallyContractibleSpace E X
    have h1 := fg_fundamentalGroup (fun x ↦ by
      obtain ⟨V, hV, hVc⟩ := (contractible_basis x).ex_mem
      exact ⟨V, hV, inferInstance⟩) hK hρ hρK x
    exact Group.fg_of_surjective (f := HomotopyGroup.pi1MulEquivFundamentalGroup.symm.toMonoidHom)
      (MulEquiv.surjective _)
  | succ n =>
    have h1 := finite_homology_of_deformation E hK hρ hρK (n + 2)
    have h2 : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x) := fun k hk ↦
      (isNConnected_iff.1 hX).2 k (by omega) x
    have h3 : AddGroup.FG (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) := Module.Finite.iff_addGroup_fg.1 (by
      convert h1
      exact Subsingleton.elim _ _)
    exact GroupFG.iff_add_fg.2 (AddGroup.fg_of_surjective
      (f := (HomotopyGroup.hurewiczAddEquiv h2).symm.toAddMonoidHom) (AddEquiv.surjective _))

end Finiteness

/-- A homomorphic image with one generator less, if the generator is sent to 1. -/
theorem exists_generators_of_surjective {G G' : Type} [Group G] [Group G'] {ψ : G →* G'}
    (hψ : Surjective ψ) {T : Finset G} (hT : Subgroup.closure (T : Set G) = ⊤) {g : G} (hg : g ∈ T)
    (h1 : ψ g = 1) {N : ℕ} (hN : T.card ≤ N + 1) :
    ∃ T' : Finset G', T'.card ≤ N ∧ Subgroup.closure (T' : Set G') = ⊤ := by
  classical
  refine ⟨(T.erase g).image ψ, Finset.card_image_le.trans ?_, ?_⟩
  · rw [Finset.card_erase_of_mem hg]
    omega
  · rw [eq_top_iff, ← MonoidHom.range_eq_top.2 hψ, MonoidHom.range_eq_map, ← hT,
      MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨a, ha, rfl⟩
    by_cases hag : a = g
    · rw [hag, h1]
      exact one_mem _
    · exact Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_image_of_mem _
        (Finset.mem_erase.2 ⟨hag, ha⟩)))

variable {F H S : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  [TopologicalSpace S] [ChartedSpace H S] {J : ModelWithCorners ℝ F H} {d : ℕ}
  {u : AbsHomology S d} {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ W]

namespace FramedFilling

/-- **One step.** Let `P` be a path connected framed filling of dimension `d + 1`, let `2 i < d`,
and let `g` be an element of `π_i(P)`. There is a framed filling `Q` with the same framed collar and
a surjection `π_i(P) → π_i(Q)` that sends `g` to 1; if `P` is `n`-connected, `n ≤ i`, so is
`Q`. -/
theorem exists_kill [Nontrivial V] (P : FramedFilling J u V W) [PathConnectedSpace P.carrier]
    {i : ℕ} [NeZero i] (hid : 2 * i < d) (x : P.carrier) (g : HomotopyGroup (Fin i) P.carrier x) :
    ∃ (Q : FramedFilling J u V W) (y : Q.carrier)
      (ψ : HomotopyGroup (Fin i) P.carrier x →* HomotopyGroup (Fin i) Q.carrier y),
      Q.Agree P ∧ Surjective ψ ∧ ψ g = 1 ∧
      ∀ n ≤ i, IsNConnected n P.carrier → IsNConnected n Q.carrier := by
  obtain ⟨l, rfl⟩ : ∃ l, d = i + l := ⟨d - i, by omega⟩
  have hi : i ≠ 0 := NeZero.ne i
  obtain ⟨p, rfl⟩ := Quotient.exists_rep g
  obtain ⟨γ, hγp, hγ, hγi, hγ', hγx⟩ := exists_sphere_embedding
    (E := EuclideanSpace ℝ (Fin (i + l + 1))) (by rw [finrank_euclideanSpace_fin]; omega)
    (GenLoop.toSphere p) (countable_singleton x)
  obtain ⟨φ, h, hφ, hφγ, K, hK, -, hφK⟩ := exists_framed_tube (l := l) (by simp) hi (by omega)
    P.isFraming hγ hγi hγ' isOpen_univ fun _ ↦ mem_univ _
  obtain ⟨Q, s₁, s₂, r, hQ⟩ := P.exists_replacement hi h hφ hK hφK
  have hx : x ∈ h.compl := fun ⟨y, hy⟩ ↦ hγx y ((hφγ y).symm.trans hy)
  obtain ⟨ψ, hψ, -, hψ1⟩ := r.exists_quotient (by omega) ⟨x, hx⟩
  refine ⟨Q, s₁ ⟨x, hx⟩, ψ, hQ, hψ, hψ1 p ?_, fun n hn hP ↦ r.isNConnected hi hP hn (by omega)⟩
  rwa [show h.core = γ from ContinuousMap.ext hφγ]

/-- **Killing a homotopy group** with `N` generators in `N` steps. -/
theorem exists_kill_all [Nontrivial V] {i : ℕ} (hid : 2 * (i + 1) < d) (N : ℕ) :
    ∀ P : FramedFilling J u V W, IsNConnected i P.carrier → ∀ x : P.carrier,
      (∃ T : Finset (HomotopyGroup (Fin (i + 1)) P.carrier x), T.card ≤ N ∧
        Subgroup.closure (T : Set (HomotopyGroup (Fin (i + 1)) P.carrier x)) = ⊤) →
      ∃ Q : FramedFilling J u V W, Q.Agree P ∧ IsNConnected (i + 1) Q.carrier := by
  have h0 : ∀ P : FramedFilling J u V W, IsNConnected i P.carrier → ∀ x : P.carrier,
      Subgroup.closure (∅ : Set (HomotopyGroup (Fin (i + 1)) P.carrier x)) = ⊤ →
      IsNConnected (i + 1) P.carrier := fun P hP x hT ↦ by
    have := hP.pathConnectedSpace
    rw [Subgroup.closure_empty] at hT
    have h1 : ∀ a : HomotopyGroup (Fin (i + 1)) P.carrier x, a = 1 := fun a ↦
      Subgroup.mem_bot.1 (hT ▸ Subgroup.mem_top a)
    have h2 : Subsingleton (HomotopyGroup (Fin (i + 1)) P.carrier x) :=
      ⟨fun a b ↦ (h1 a).trans (h1 b).symm⟩
    refine isNConnected_iff.2 ⟨⟨x⟩, fun k hk y ↦ ?_⟩
    rcases Nat.le_succ_iff.1 hk with hk | rfl
    · exact (isNConnected_iff.1 hP).2 k hk y
    · exact (homotopyGroupEquivOfPath (PathConnectedSpace.somePath x y)).symm.subsingleton
  induction N with
  | zero =>
    rintro P hP x ⟨T, hT, hT'⟩
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hT), Finset.coe_empty] at hT'
    exact ⟨P, .refl P, h0 P hP x hT'⟩
  | succ N ih =>
    rintro P hP x ⟨T, hT, hT'⟩
    have := hP.pathConnectedSpace
    rcases T.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
    · rw [Finset.coe_empty] at hT'
      exact ⟨P, .refl P, h0 P hP x hT'⟩
    · obtain ⟨Q, y, ψ, hQ, hψ, hψg, hn⟩ := P.exists_kill hid x g
      obtain ⟨Q', hQ', hc⟩ := ih Q (hn i (Nat.le_succ i) hP) y
        (exists_generators_of_surjective hψ hT' hg hψg hT)
      exact ⟨Q', hQ'.trans hQ, hc⟩

/-- **Connected fillings below the middle dimension.** Let `P` be a path connected framed filling of
`S` of dimension `d + 1`, and let `2 k < d`. There is a `k`-connected framed filling of `S` whose
framing agrees with the one of `P` on a collar. -/
theorem exists_isNConnected [Nontrivial V] (P : FramedFilling J u V W)
    [PathConnectedSpace P.carrier] {k : ℕ} (hk : 2 * k < d) :
    ∃ Q : FramedFilling J u V W, Q.Agree P ∧ IsNConnected k Q.carrier := by
  induction k with
  | zero => exact ⟨P, .refl P, isNConnected_zero_iff_pathConnectedSpace.2 ‹_›⟩
  | succ k ih =>
    obtain ⟨Q, hQ, hc⟩ := ih (by omega)
    obtain ⟨x⟩ : Nonempty Q.carrier := hc.pathConnectedSpace.nonempty
    obtain ⟨ρ, hρ, hρc⟩ := exists_collar_retraction Q.collar
    have h1 := fg_homotopyGroup_of_deformation (EuclideanSpace ℝ (Fin (d + 1))) hc
      (Q.collar.isCompact _ (half_pos Q.collar.size_pos)) hρ hρc x
    obtain ⟨N, T, hN, hT⟩ := Group.fg_iff'.1 h1
    obtain ⟨Q', hQ', hc'⟩ := exists_kill_all hk N Q hc x ⟨T, hN.le, hT⟩
    exact ⟨Q', hQ'.trans hQ, hc'⟩

/-- **Fillings that are connected up to the middle dimension.** Let `P` be a path connected framed
filling of `S` of dimension `2 k`, `k` even, and let `H^{k-1}(S; ℝ) = Hᵏ(S; ℝ) = 0`. There is a
`(k - 1)`-connected framed filling of `S` whose framing agrees with the one of `P` on a collar, with
the same index. -/
theorem exists_isNConnected_index [Nontrivial V] [IsManifold J ∞ S] [Nonempty S]
    (P : FramedFilling J u V W) [PathConnectedSpace P.carrier] {j k : ℕ}
    (hj : j + 1 = k) (hk : k + k = d + 1) (he : Even k) (S₁ : Subsingleton (AbsH ℝ S j))
    (S₂ : Subsingleton (AbsH ℝ S k)) :
    ∃ Q : FramedFilling J u V W, Q.Agree P ∧ IsNConnected j Q.carrier ∧
      Q.index hk = P.index hk := by
  obtain ⟨Q, hQ, hc⟩ := P.exists_isNConnected (k := j) (by omega)
  exact ⟨Q, hQ, hc, Q.index_eq_index P hQ hj hk he S₁ S₂⟩

end FramedFilling

end TopComb.FramedSurgery
