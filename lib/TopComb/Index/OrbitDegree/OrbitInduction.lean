module

public import TopComb.Index.OrbitDegree.LocalChange
public import TopComb.Index.EquivHopf.OrbitTypeComparison

/-!
# The difference of the degrees as a sum over orbits

Let a finite group `G` act on a compact space `M` with linear tubes, and let `φ` and `ψ` be
equivariant maps from `M` to the unit sphere of an orthogonal representation `V`. Let `N` be a
closed invariant set on which `φ` and `ψ` are related by an equivariant homotopy. If for the
isotropy groups `K` of the points outside `N` the dimension of `M^K` is at most that of the unit
sphere of `V^K`, the differences of the degrees of `φ` and `ψ` on all fixed sets `M^H` are given by
finitely many orbits outside `N` with integral multiplicities: the multiplicities do not depend
on `H`. Only the orbits for which the two dimensions are equal contribute.

This is the form of Theorem 3.1 of Kushkuley and Balanov, *Geometric Methods in Degree Theory for
Equivariant Maps* (p. 48), in which the orbits of one type are not yet collected. The homotopy is
extended from one orbit type to the next, from large to small isotropy groups, and the map `ψ` is
changed near finitely many orbits at each step.

* `TopComb.OrbitDegree.Related N φ ψ`: the homotopies with values in `V` without zeros on `N`;
* `TopComb.OrbitDegree.HasOrbitCoeff a κ`: the local data at a point `a`;
* `TopComb.OrbitDegree.exists_degree_sub_eq_sum_orbits`: the formula.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction
open scoped unitInterval

namespace TopComb.OrbitDegree

section Dimension

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem hasCoveringDimLE_prod_unitInterval {C : Set E} {n : ℕ}
    (h : HasCoveringDimLE (C ×ˢ (Icc (0 : ℝ) 1) : Set (E × ℝ)) n) :
    HasCoveringDimLE (C ×ˢ (univ : Set I) : Set (E × I)) n := by
  have h₁ : IsEmbedding (fun x : (C ×ˢ (univ : Set I) : Set (E × I)) =>
      ((x.1.1, (x.1.2 : ℝ)) : E × ℝ)) :=
    (IsEmbedding.id.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal
  exact (h₁.codRestrict (C ×ˢ Icc (0 : ℝ) 1) fun x => ⟨x.2.1, x.1.2.2⟩).hasCoveringDimLE h

/-- A ball times the unit interval has at most the dimension of the space plus one. -/
theorem hasCoveringDimLE_closedBall_prod (R : ℝ) :
    HasCoveringDimLE (closedBall (0 : E) R ×ˢ (univ : Set I) : Set (E × I)) (finrank ℝ E + 1) := by
  refine hasCoveringDimLE_prod_unitInterval (hasCoveringDimLE_of_dimH_le ?_)
  refine (dimH_mono (subset_univ _)).trans ?_
  rw [Real.dimH_univ_eq_finrank, Module.finrank_prod, finrank_self]

/-- A sphere times the unit interval has at most the dimension of the space. -/
theorem hasCoveringDimLE_sphere_prod {R : ℝ} (hR : 0 < R) :
    HasCoveringDimLE (sphere (0 : E) R ×ˢ (univ : Set I) : Set (E × I)) (finrank ℝ E) := by
  refine hasCoveringDimLE_prod_unitInterval (hasCoveringDimLE_of_interior_eq_empty (fun x => ?_)
    (isClosed_sphere.prod isClosed_Icc) ?_)
  · let e : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) ≃L[ℝ] E × ℝ :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
    exact ⟨e, e.toHomeomorph.isOpenEmbedding, e.surjective x⟩
  · rw [interior_prod_eq, interior_sphere _ hR.ne', empty_prod]

end Dimension

variable {G : Type*} [Group G] {M V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [MulAction G M] [ContinuousConstSMul G M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ρ : G →* (V ≃ₗᵢ[ℝ] V)}

variable (ρ) in
/-- Two maps to the unit sphere of `V` are related on a set `N` if there is an equivariant homotopy
between them with values in the vector space `V` which has no zeros on `N`. -/
def Related (N : Set M) (φ ψ : C(M, sphere (0 : V) 1)) : Prop :=
  ∃ F : C(M × I, V), (∀ (g : G) x s, F (g • x, s) = ρ g (F (x, s))) ∧ (∀ x, F (x, 0) = φ x) ∧
    (∀ x, F (x, 1) = ψ x) ∧ ∀ x ∈ N, ∀ s, F (x, s) ≠ 0

omit [T2Space M] [CompactSpace M] [ContinuousConstSMul G M] [FiniteDimensional ℝ V] in
/-- Any two equivariant maps are related on the empty set. -/
theorem related_empty {φ ψ : C(M, sphere (0 : V) 1)} (hφ : IsEquiv ρ φ) (hψ : IsEquiv ρ ψ) :
    Related ρ ∅ φ ψ :=
  ⟨⟨fun p => (1 - (p.2 : ℝ)) • (φ p.1 : V) + (p.2 : ℝ) • (ψ p.1 : V), by fun_prop⟩,
    fun g x s => by
      change (1 - (s : ℝ)) • (φ (g • x) : V) + (s : ℝ) • (ψ (g • x) : V) =
        ρ g ((1 - (s : ℝ)) • (φ x : V) + (s : ℝ) • (ψ x : V))
      rw [hφ, hψ, map_add, map_smul, map_smul],
    fun x => by simp, fun x => by simp, fun _ h => h.elim⟩

variable (ρ) in
/-- **The local data at a point `a`** with isotropy group `K`: there is a linear tube at `a`, and
either the dimension of `T^K × ℝ` is less than that of `V^K`, and `κ` is zero, or there is a normal
model at `a`, and `κ` is the coefficient of the orbit of `a` in the degrees on the fixed sets. -/
def HasOrbitCoeff (a : M) (κ : ∀ H : Subgroup G, FixedRow ρ M H → ℤ) : Prop :=
  ∃ (T : Type) (_ : NormedAddCommGroup T) (_ : InnerProductSpace ℝ T) (_ : FiniteDimensional ℝ T)
    (_ : Finite G) (τ : LinearTube M T (stabilizer G a) a), τ.IsTube ∧
    ((finrank ℝ τ.fix + 1 < finrank ℝ (fixedVec ρ (stabilizer G a)) ∧ κ = fun _ _ => 0) ∨
      ∃ D : NormalModel τ ρ, κ = fun _ r => r.orbitCoeff D)

variable [Finite G]

/-- The step of the induction for one ball in the directions along the fixed set. -/
private theorem exists_related_union {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] {a : M} {τ : LinearTube M T (stabilizer G a) a} (hτ : τ.IsTube)
    {κ : ∀ H : Subgroup G, FixedRow ρ M H → ℤ}
    (hκ : (finrank ℝ τ.fix + 1 < finrank ℝ (fixedVec ρ (stabilizer G a)) ∧ κ = fun _ _ => 0) ∨
      ∃ D : NormalModel τ ρ, κ = fun _ r => r.orbitCoeff D)
    {φ ψ : C(M, sphere (0 : V) 1)} (hψ : IsEquiv ρ ψ) {N : Set M} (hN : IsClosed N)
    (hNi : ∀ g : G, ∀ x ∈ N, g • x ∈ N) (h : Related ρ N φ ψ) {R : ℝ} (hR : 0 < R)
    (hNR : ∀ t : T, ‖t‖ ≤ 3 * R → τ.e t ∈ N → t ∈ τ.fix) :
    ∃ (ψ' : C(M, sphere (0 : V) 1)) (hψ' : IsEquiv ρ ψ'),
      Related ρ (N ∪ {x | ∃ (g : G) (u : τ.fix), ‖u‖ ≤ R ∧ x = g • τ.e u}) φ ψ' ∧
      ∃ c : ℤ, ∀ (H : Subgroup G) (r : FixedRow ρ M H),
        r.deg ψ hψ - r.deg ψ' hψ' = c * κ H r := by
  obtain ⟨F, hF, h0, h1, hFN⟩ := h
  have h0' (x) : F (x, 0) ≠ 0 := by rw [h0]; exact ne_zero_of_mem_unit_sphere _
  have h1' (x) : F (x, 1) ≠ 0 := by rw [h1]; exact ne_zero_of_mem_unit_sphere _
  have hNR' (t : T) (ht : ‖t‖ ≤ 2 * R) : τ.e t ∈ N → t ∈ τ.fix := hNR t (by linarith)
  have hball {F' : C(M × I, V)} (hF' : ∀ (g : G) x s, F' (g • x, s) = ρ g (F' (x, s)))
      (hN' : ∀ x ∈ N, ∀ s, F' (x, s) ≠ 0) (hu : ∀ u : τ.fix, ‖u‖ ≤ R → ∀ s, F' (τ.e u, s) ≠ 0)
      (x) (hx : x ∈ N ∪ {x | ∃ (g : G) (u : τ.fix), ‖u‖ ≤ R ∧ x = g • τ.e u}) (s) :
      F' (x, s) ≠ 0 := by
    rcases hx with hx | ⟨g, u, hu', rfl⟩
    · exact hN' x hx s
    · rw [hF', ne_eq, map_eq_zero_iff _ (ρ g).injective]
      exact hu u hu' s
  rcases hκ with ⟨hd, rfl⟩ | ⟨D, rfl⟩
  · obtain ⟨F', hF', h0'', h1'', hN', hu⟩ := exists_ne_zero_on hτ hF h0' h1' hN hNi hFN hR hNR'
      (isCompact_closedBall (0 : τ.fix) R) (fun u hu => by simpa using hu)
      (hasCoveringDimLE_closedBall_prod R) hd
    refine ⟨ψ, hψ, ⟨F', hF', fun x => (h0'' x).trans (h0 x), fun x => (h1'' x).trans (h1 x),
      hball hF' (fun x hx s => by rw [hN' x hx]; exact hFN x hx s) fun u hu' =>
        hu u (by simpa using hu')⟩, 0, fun H r => by simp⟩
  · have hd : finrank ℝ τ.fix < finrank ℝ (fixedVec ρ (stabilizer G a)) := by
      rw [← D.A.toLinearEquiv.finrank_eq, Module.finrank_prod, finrank_self]
      exact Nat.lt_succ_self _
    obtain ⟨F', hF', h0'', h1'', hN', hu⟩ := exists_ne_zero_on hτ hF h0' h1' hN hNi hFN hR hNR'
      (isCompact_sphere (0 : τ.fix) R) (fun u hu => (mem_sphere_zero_iff_norm.mp hu).le)
      (hasCoveringDimLE_sphere_prod hR) hd
    obtain ⟨ψ', hψ', F'', hF'', h0₂, h1₂, hN₂, hu₂, c, hc⟩ := exists_change_over_ball hτ D hψ F' hF'
      (fun x => (h0'' x).trans (h0 x)) (fun x => (h1'' x).trans (h1 x)) hN hNi
      (fun x hx s => by rw [hN' x hx]; exact hFN x hx s) hR hNR
      fun u hu' => hu u (mem_sphere_zero_iff_norm.mpr hu')
    exact ⟨ψ', hψ', ⟨F'', hF'', h0₂, h1₂, hball hF'' hN₂ hu₂⟩, c, hc⟩

omit [CompactSpace M] in
/-- The points whose isotropy group has at least `j` elements form a closed set. -/
theorem isClosed_le_card_stabilizer (j : ℕ) :
    IsClosed {x : M | j ≤ Nat.card (stabilizer G x)} := by
  have h : {x : M | j ≤ Nat.card (stabilizer G x)} =
      ⋃ L : {L : Subgroup G // j ≤ Nat.card L}, (fixedSubMulAction L.1 M : Set M) := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      exact ⟨⟨stabilizer G x, hx⟩, fun g hg => hg⟩
    · rintro ⟨⟨L, hL⟩, hx⟩
      exact hL.trans (Subgroup.card_le_of_le fun g hg => hx g hg)
  rw [h]
  exact isClosed_iUnion_of_finite fun L => isClosed_fixedSet L.1

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ContinuousConstSMul G M] [Finite G] in
theorem card_stabilizer_smul (g : G) (x : M) :
    Nat.card (stabilizer G (g • x)) = Nat.card (stabilizer G x) := by
  rw [stabilizer_smul_eq_stabilizer_map_conj]
  exact Nat.card_congr ((stabilizer G x).equivMapOfInjective _
    (MulAut.conj g).injective).toEquiv.symm

/-- **The difference of the degrees as a sum over orbits.** Let `φ` and `ψ` be equivariant maps to
the unit sphere of `V` which are related on a closed invariant set `N`, and let there be local data
with coefficients `κ a` at all points `a` outside `N`. There are finitely many points `a` outside
`N` and integers `c a` such that for every subgroup `H` the difference of the degrees of `ψ` and `φ`
on the `H`-fixed points is the sum of the products `c a · κ a H`. The local data are given at some
point `g a` of the orbit of `a`. -/
theorem exists_degree_sub_eq_sum_orbits {φ ψ : C(M, sphere (0 : V) 1)} (hφ : IsEquiv ρ φ)
    (hψ : IsEquiv ρ ψ) {N : Set M} (hN : IsClosed N) (hNi : ∀ g : G, ∀ x ∈ N, g • x ∈ N)
    (h : Related ρ N φ ψ) (κ : M → ∀ H : Subgroup G, FixedRow ρ M H → ℤ)
    (hκ : ∀ a ∉ N, ∃ g : G, HasOrbitCoeff ρ (g • a) (κ a)) :
    ∃ c : M →₀ ℤ, (∀ a ∈ N, c a = 0) ∧ ∀ (H : Subgroup G) (r : FixedRow ρ M H),
      r.deg ψ hψ - r.deg φ hφ = c.sum fun a n => n * κ a H r := by
  classical
  let A (j : ℕ) : Set M := N ∪ {x : M | j ≤ Nat.card (stabilizer G x)}
  have hA (j) : IsClosed (A j) := hN.union (isClosed_le_card_stabilizer j)
  have hAi (j) (g : G) (x) (hx : x ∈ A j) : g • x ∈ A j :=
    hx.imp (hNi g x) fun h => by
      change j ≤ Nat.card (stabilizer G (g • x))
      rwa [card_stabilizer_smul]
  let P (N' : Set M) : Prop := ∃ (ψ' : C(M, sphere (0 : V) 1)) (hψ' : IsEquiv ρ ψ'),
    Related ρ N' φ ψ' ∧ ∃ c : M →₀ ℤ, (∀ a ∈ N, c a = 0) ∧
      ∀ (H : Subgroup G) (r : FixedRow ρ M H),
        r.deg ψ hψ - r.deg ψ' hψ' = c.sum fun a n => n * κ a H r
  have hPmono {N₁ N₂ : Set M} (h : N₁ ⊆ N₂) (h₂ : P N₂) : P N₁ := by
    obtain ⟨ψ', hψ', ⟨F, hF, h0, h1, hFN⟩, hc⟩ := h₂
    exact ⟨ψ', hψ', ⟨F, hF, h0, h1, fun x hx => hFN x (h hx)⟩, hc⟩
  -- the step from isotropy groups with more than `j` elements to those with `j` elements
  have step (j : ℕ) (hj : P (A (j + 1))) : P (A j) := by
    obtain ⟨ψ₁, hψ₁, ⟨F, hF, h0, h1, hFA⟩, c₁, hc₁N, hc₁⟩ := hj
    let L : Set M := {x : M | j ≤ Nat.card (stabilizer G x)}
    have hL : IsClosed L := isClosed_le_card_stabilizer j
    have hLi (g : G) (x) (hx : x ∈ L) : g • x ∈ L := by
      change j ≤ Nat.card (stabilizer G (g • x))
      rwa [card_stabilizer_smul]
    -- a closed invariant neighbourhood without zeros
    let U : Set M := {x | ∀ s, F (x, s) ≠ 0}
    have hU : IsOpen U := by
      have : U = (Prod.fst '' (F ⁻¹' {0}))ᶜ := by
        ext x
        constructor
        · rintro hx ⟨⟨y, s⟩, hy, rfl⟩
          exact hx s hy
        · exact fun hx s hs => hx ⟨(x, s), hs, rfl⟩
      rw [this]
      exact ((isClosed_singleton.preimage F.continuous).isCompact.image
        continuous_fst).isClosed.isOpen_compl
    obtain ⟨W, hW, hAW, hWU, hWi⟩ := EquivHopf.exists_invariant_closed_nhds (hA (j + 1)) hU
      (fun x hx => hFA x hx) fun g x hx s => by
        rw [hF, ne_eq, map_eq_zero_iff _ (ρ g).injective]
        exact hx s
    let C : Set M := L \ interior W
    have hC : IsCompact C := (hL.sdiff isOpen_interior).isCompact
    -- the change near one orbit
    have hloc (a : M) (ha : a ∈ C) : ∃ O B : Set M, O ∈ 𝓝 a ∧ IsClosed B ∧
        (∀ g : G, ∀ x ∈ B, g • x ∈ B) ∧ B ⊆ L ∧ L ∩ O ⊆ B ∧
        ∀ N' : Set M, IsClosed N' → (∀ g : G, ∀ x ∈ N', g • x ∈ N') → N' ⊆ A (j + 1) ∪ L →
          ∀ (ψ₂ : C(M, sphere (0 : V) 1)) (hψ₂ : IsEquiv ρ ψ₂), Related ρ N' φ ψ₂ →
          ∃ (ψ' : C(M, sphere (0 : V) 1)) (hψ' : IsEquiv ρ ψ'), Related ρ (N' ∪ B) φ ψ' ∧
            ∃ c : ℤ, ∀ (H : Subgroup G) (r : FixedRow ρ M H),
              r.deg ψ₂ hψ₂ - r.deg ψ' hψ' = c * κ a H r := by
      have haA : a ∉ A (j + 1) := fun h => ha.2 (hAW h)
      have hcard' : Nat.card (stabilizer G a) = j :=
        le_antisymm (Nat.le_of_lt_succ (not_le.mp fun h => haA (Or.inr h))) ha.1
      obtain ⟨g₀, T, _, _, _, _, τ, hτ, hτκ⟩ := hκ a fun h => haA (Or.inl h)
      have hO : τ.e ⁻¹' (A (j + 1))ᶜ ∈ 𝓝 (0 : T) :=
        ((hA _).isOpen_compl.preimage τ.e.continuous).mem_nhds (by
          rw [mem_preimage, τ.apply_zero]
          exact fun h => haA (by simpa using hAi (j + 1) g₀⁻¹ _ h))
      have hcard : Nat.card (stabilizer G (g₀ • a)) = j := (card_stabilizer_smul g₀ a).trans hcard'
      obtain ⟨R₀, hR₀, hR₀O⟩ := Metric.mem_nhds_iff.mp hO
      let R := R₀ / 4
      have hR : 0 < R := by positivity
      have hRA (t : T) (ht : ‖t‖ ≤ 3 * R) : τ.e t ∉ A (j + 1) :=
        hR₀O (mem_ball_zero_iff.mpr (by linarith [show 4 * R = R₀ by simp [R]; ring]))
      -- points of the tube with `j` elements in the isotropy group
      have hfix (t : T) (ht : τ.e t ∈ L) : t ∈ τ.fix := by
        have hle : stabilizer G (τ.e t) ≤ stabilizer G (g₀ • a) := fun g hg => hτ g t t hg
        have he : stabilizer G (τ.e t) = stabilizer G (g₀ • a) :=
          Subgroup.eq_of_le_of_card_ge hle (hcard.trans_le ht)
        refine LinearTube.mem_fix.mpr fun k => τ.isOpenEmbedding.injective ?_
        rw [τ.apply_smul]
        exact (he.ge k.2 : (k : G) ∈ stabilizer G (τ.e t))
      refine ⟨(fun x => g₀ • x) ⁻¹' (τ.e '' ball 0 R),
        {x | ∃ (g : G) (u : τ.fix), ‖u‖ ≤ R ∧ x = g • τ.e u}, ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · have h := τ.isOpenEmbedding.image_mem_nhds.mpr (ball_mem_nhds (0 : T) hR)
        rw [τ.apply_zero] at h
        exact (continuous_const_smul g₀).continuousAt.preimage_mem_nhds h
      · have : {x | ∃ (g : G) (u : τ.fix), ‖u‖ ≤ R ∧ x = g • τ.e u} =
            ⋃ g : G, (fun u : τ.fix => g • τ.e u) '' closedBall 0 R := by
          ext x
          simp only [mem_ofPred_eq, mem_iUnion, mem_image, mem_closedBall_zero_iff, eq_comm]
        rw [this]
        refine isClosed_iUnion_of_finite fun g => ((isCompact_closedBall _ _).image ?_).isClosed
        exact (continuous_const_smul g).comp (by fun_prop)
      · rintro g x ⟨g', u, hu, rfl⟩
        exact ⟨g * g', u, hu, (mul_smul _ _ _).symm⟩
      · rintro x ⟨g, u, -, rfl⟩
        refine hLi g _ (hcard.symm.trans_le (Subgroup.card_le_of_le fun k hk => ?_))
        change k • τ.e u = τ.e u
        rw [← τ.apply_smul ⟨k, hk⟩, LinearTube.mem_fix.mp u.2]
      · rintro x ⟨hx, t, ht, hxt⟩
        have hx' : τ.e t ∈ L := by rw [hxt]; exact hLi g₀ x hx
        exact ⟨g₀⁻¹, ⟨t, hfix t hx'⟩, (mem_ball_zero_iff.mp ht).le, by simp [hxt]⟩
      · intro N' hN' hN'i hN'A ψ₂ hψ₂ h₂
        exact exists_related_union hτ hτκ hψ₂ hN' hN'i h₂ hR fun t ht htN =>
          hfix t ((hN'A htN).resolve_left (hRA t ht))
    choose! O B hO hB hBi hBL hOB hchange using hloc
    obtain ⟨t, ht, htC⟩ := hC.elim_nhds_subcover O hO
    let N₁ : Set M := A (j + 1) ∪ (W ∩ L)
    have hsum (t : Finset M) (ht : ∀ a ∈ t, a ∈ C) : P (N₁ ∪ ⋃ a ∈ t, B a) := by
      induction t using Finset.induction_on with
      | empty =>
        refine ⟨ψ₁, hψ₁, ⟨F, hF, h0, h1, fun x hx => ?_⟩, c₁, hc₁N, hc₁⟩
        simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty] at hx
        exact hx.elim (hFA x) fun h => hWU h.1
      | insert a t hat ih =>
        obtain ⟨ψ₂, hψ₂, h₂, c₂, hc₂N, hc₂⟩ := ih fun b hb => ht b (Finset.mem_insert_of_mem hb)
        have ha := ht a (Finset.mem_insert_self a t)
        have ht' (b) (hb : b ∈ t) : b ∈ C := ht b (Finset.mem_insert_of_mem hb)
        have hinv (g : G) (x) (hx : x ∈ N₁ ∪ ⋃ b ∈ t, B b) : g • x ∈ N₁ ∪ ⋃ b ∈ t, B b := by
          rcases hx with (hx | hx) | hx
          · exact Or.inl (Or.inl (hAi _ g x hx))
          · exact Or.inl (Or.inr ⟨hWi g x hx.1, hLi g x hx.2⟩)
          · obtain ⟨b, hb, hx⟩ := mem_iUnion₂.mp hx
            exact Or.inr (mem_iUnion₂.mpr ⟨b, hb, hBi b (ht' b hb) g x hx⟩)
        have hsub : N₁ ∪ ⋃ b ∈ t, B b ⊆ A (j + 1) ∪ L := by
          intro x hx
          rcases hx with (hx | hx) | hx
          · exact Or.inl hx
          · exact Or.inr hx.2
          · obtain ⟨b, hb, hx⟩ := mem_iUnion₂.mp hx
            exact Or.inr (hBL b (ht' b hb) hx)
        obtain ⟨ψ₃, hψ₃, h₃, n, hn⟩ := hchange a ha (N₁ ∪ ⋃ b ∈ t, B b)
          (((hA _).union (hW.inter hL)).union (t.finite_toSet.isClosed_biUnion fun b hb =>
            hB b (ht' b hb))) hinv hsub ψ₂ hψ₂ h₂
        refine ⟨ψ₃, hψ₃, ?_, c₂ + Finsupp.single a n, fun b hb => ?_, fun H r => ?_⟩
        · rwa [Finset.set_biUnion_insert, union_comm (B a), ← union_assoc]
        · have hba : a ≠ b := by
            rintro rfl
            exact ha.2 (hAW (Or.inl hb))
          rw [Finsupp.add_apply, hc₂N b hb, Finsupp.single_eq_of_ne' hba, add_zero]
        · rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
            Finsupp.sum_single_index (zero_mul _), ← hc₂, ← hn]
          ring
    refine hPmono (fun x hx => ?_) (hsum t ht)
    rcases hx with hx | hx
    · exact Or.inl (Or.inl (Or.inl hx))
    · by_cases hxW : x ∈ interior W
      · exact Or.inl (Or.inr ⟨interior_subset hxW, hx⟩)
      · obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp (htC ⟨hx, hxW⟩)
        exact Or.inr (mem_iUnion₂.mpr ⟨b, hb, hOB b (ht b hb) ⟨hx, hxb⟩⟩)
  have hall : ∀ k : ℕ, P (A (Nat.card G + 1 - k)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨ψ, hψ, ?_, 0, fun _ _ => rfl, fun H r => by simp⟩
      have : A (Nat.card G + 1) = N := by
        refine union_eq_left.mpr fun x hx => ?_
        exact absurd (hx.trans (Subgroup.card_le_card_group _)) (by omega)
      rw [Nat.sub_zero, this]
      exact h
    | succ k ih =>
      by_cases hk : k < Nat.card G + 1
      · refine step _ ?_
        rwa [show Nat.card G + 1 - (k + 1) + 1 = Nat.card G + 1 - k by omega]
      · rwa [show Nat.card G + 1 - (k + 1) = Nat.card G + 1 - k by omega]
  obtain ⟨ψ', hψ', ⟨F, hF, h0, h1, hFN⟩, c, hcN, hc⟩ := hall (Nat.card G + 1)
  refine ⟨c, hcN, fun H r => ?_⟩
  rw [← hc H r, r.deg_eq_of_ne_zero hφ hψ' F hF h0 h1 fun x s => hFN x (Or.inr (by simp)) s]

end TopComb.OrbitDegree
