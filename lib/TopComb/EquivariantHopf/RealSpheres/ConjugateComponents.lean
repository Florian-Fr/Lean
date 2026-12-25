module

public import TopComb.EquivariantHopf.RealSpheres.PGroupMaps
public import TopComb.GroupTheory.IsometryComponents

/-!
# Maps of degree prime to `p` and conjugate irreducible components

Let `V` and `W` be orthogonal or unitary representations of a finite `p`-group `G`. There is a
`G`-map `S(V) → S(W)` of degree prime to `p` if and only if the irreducible components of `V` and
`W` are conjugate in pairs, by elements of the Galois group of the field of the `|G|`-th roots of
unity (A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
Theorem 5.7; for unitary representations see also M. F. Atiyah and D. O. Tall, *Group
representations, λ-rings and the J-homomorphism*).

For orthogonal representations the results are in the namespace `TopComb.RepSphere`, for unitary
representations in the namespace `TopComb.UnitaryRep`.

* `exists_not_dvd_degree_iff_conjugateInPairs`: the equivalence;
* `exists_not_dvd_degree_iff_exists_equiv`: the equivalence for given decompositions into
  irreducible components;
* `exists_decomposition_maps`: a decomposition into summands with maps of degree prime to `p`, such
  that the normal subgroups which act nontrivially on a summand have no fixed points on its sphere;
* `eq_one_of_smul_eq`, `isCyclic_of_fixedPoints_eq_empty`: free actions of commutative groups.
-/

@[expose] public section

noncomputable section

open Set Metric Module MulAction

namespace TopComb

namespace RepSphere

section Fixed

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)}

/-- A subgroup has no fixed points on the unit sphere if and only if it has no nonzero fixed
vectors. -/
theorem fixedPoints_eq_empty_iff {H : Subgroup G} :
    fixedPoints H (RepSphere ρ) = ∅ ↔ IsometryRep.fixed ρ H = ⊥ := by
  constructor
  · refine fun h => eq_bot_iff.mpr fun v hv => (Submodule.mem_bot ℝ).mpr ?_
    by_contra h0
    have h1 : ((‖v‖⁻¹ : ℝ) : ℝ) • v ∈ IsometryRep.fixed ρ H := Submodule.smul_mem _ _ hv
    have h2 : ((‖v‖⁻¹ : ℝ) : ℝ) • v ∈ sphere (0 : V) 1 := by
      rw [mem_sphere_zero_iff_norm]
      exact norm_smul_inv_norm (𝕜 := ℝ) h0
    have h3 : (⟨_, h2⟩ : RepSphere ρ) ∈ fixedPoints H (RepSphere ρ) :=
      fun g => Subtype.ext (h1 g g.2)
    rwa [h] at h3
  · refine fun h => eq_empty_of_forall_notMem fun x hx => ?_
    have h1 : (x.1 : V) ∈ IsometryRep.fixed ρ H :=
      fun g hg => congrArg Subtype.val (hx ⟨g, hg⟩)
    rw [h, Submodule.mem_bot] at h1
    exact ne_zero_of_mem_unit_sphere x h1

/-- A subgroup which fixes all vectors fixes all points of the unit sphere. -/
theorem fixedPoints_eq_univ {H : Subgroup G} (h : IsometryRep.fixed ρ H = ⊤) :
    fixedPoints H (RepSphere ρ) = univ :=
  eq_univ_of_forall fun x g =>
    Subtype.ext ((h ▸ Submodule.mem_top : (x.1 : V) ∈ IsometryRep.fixed ρ H) g g.2)

/-- **Free actions of commutative groups.** If no nontrivial subgroup of a commutative group has
fixed points on the unit sphere, the group acts freely on the unit sphere. -/
theorem eq_one_of_smul_eq {G : Type*} [CommGroup G] {ρ : G →* (V ≃ₗᵢ[ℝ] V)}
    (h : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → fixedPoints N (RepSphere ρ) = ∅) {g : G}
    {x : RepSphere ρ} (hx : g • x = x) : g = 1 := by
  by_contra hg
  have h1 : x ∈ fixedPoints (Subgroup.zpowers g) (RepSphere ρ) := fun ⟨a, ha⟩ =>
    (Subgroup.zpowers_le.mpr (show g ∈ stabilizer G x from hx)) ha
  rw [h _ inferInstance fun h0 => hg (Subgroup.zpowers_eq_bot.mp h0)] at h1
  exact h1

/-- **Cyclic groups.** If no nontrivial subgroup of a finite commutative group has fixed points on
the nonempty unit sphere, the group is cyclic. -/
theorem isCyclic_of_fixedPoints_eq_empty {G : Type*} [CommGroup G] [Finite G] [Nontrivial V]
    [FiniteDimensional ℝ V] {ρ : G →* (V ≃ₗᵢ[ℝ] V)}
    (h : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → fixedPoints N (RepSphere ρ) = ∅) : IsCyclic G := by
  refine IsometryRep.isCyclic_of_free ρ fun g v hv hg => ?_
  by_contra h1
  have h2 := fixedPoints_eq_empty_iff.mp
    (h (Subgroup.zpowers g) inferInstance fun h0 => h1 (Subgroup.zpowers_eq_bot.mp h0))
  refine hv ((Submodule.mem_bot ℝ).mp (h2 ▸ fun a ha => ?_ : v ∈ (⊥ : Submodule ℝ V)))
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  let P : Subgroup G :=
    { carrier := {a | ρ a v = v}
      one_mem' := by change ρ 1 v = v; rw [map_one]; rfl
      mul_mem' := fun {a b} ha hb => by
        change ρ a v = v at ha
        change ρ b v = v at hb
        change ρ (a * b) v = v
        rw [map_mul]
        exact (congrArg (ρ a) hb).trans ha
      inv_mem' := fun {a} ha => by
        change ρ a v = v at ha
        change ρ a⁻¹ v = v
        rw [map_inv]
        exact (ρ a).symm_apply_eq.mpr ha.symm }
  exact (P.zpow_mem (show g ∈ P from hg) n : g ^ n ∈ P)

end Fixed

variable {G V W : Type} [Group G] [Finite G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {σ : G →* (W ≃ₗᵢ[ℝ] W)}

/-- The dimensions of the fixed spaces and conjugate irreducible components. -/
theorem conjugateInPairs_iff :
    IsometryRep.ConjugateInPairs ρ σ ↔ ∀ H, dim ρ H = dim σ H :=
  IsometryRep.conjugateInPairs_iff

variable {p : ℕ} [Fact p.Prime]

/-- **Maps of degree prime to `p` and conjugate components.** For orthogonal representations `V` and
`W` of a finite `p`-group there is a `G`-map `S(V) → S(W)` of degree prime to `p` if and only if the
irreducible components of `V` and `W` are conjugate in pairs (A. Kushkuley and Z. Balanov,
*Geometric Methods in Degree Theory for Equivariant Maps*, Theorem 5.7). -/
theorem exists_not_dvd_degree_iff_conjugateInPairs (hG : IsPGroup p G) :
    (∃ f : GMap G (RepSphere ρ) (RepSphere σ), ¬ (p : ℤ) ∣ degree f) ↔
      IsometryRep.ConjugateInPairs ρ σ :=
  (exists_not_dvd_degree_iff hG).trans conjugateInPairs_iff.symm

/-- The equivalence for arbitrary decompositions of `V` and `W` into irreducible components. -/
theorem exists_not_dvd_degree_iff_exists_equiv (hG : IsPGroup p G) {ι κ : Type*} [Finite ι]
    [Finite κ] [DecidableEq ι] [DecidableEq κ]
    (A : IrreducibleDecomposition (IsometryRep.toRep ρ) ι)
    (B : IrreducibleDecomposition (IsometryRep.toRep σ) κ) :
    (∃ f : GMap G (RepSphere ρ) (RepSphere σ), ¬ (p : ℤ) ∣ degree f) ↔
      ∃ e : ι ≃ κ, ∀ i, IsGaloisConjugate (A.component i).toRepresentation.character
        (B.component (e i)).toRepresentation.character :=
  (exists_not_dvd_degree_iff hG).trans (IsometryRep.finrank_fixed_eq_iff A B)

/-- **Decomposition of a map of degree prime to `p`.** Let `V` and `W` be orthogonal representations
of a finite `p`-group with a `G`-map `S(V) → S(W)` of degree prime to `p`. There are orthogonal
decompositions `V = V₁ ⊕ ⋯ ⊕ Vₙ` and `W = W₁ ⊕ ⋯ ⊕ Wₙ` into subrepresentations with
`dim Vᵢ = dim Wᵢ`, there are `G`-maps `S(Vᵢ) → S(Wᵢ)` of degree prime to `p`, and there are normal
subgroups `Nᵢ` which act trivially on `S(Vᵢ)` and `S(Wᵢ)` such that every normal subgroup which is
not contained in `Nᵢ` has no fixed points on `S(Vᵢ)` and on `S(Wᵢ)`. -/
theorem exists_decomposition_maps (hG : IsPGroup p G)
    (h : ∃ f : GMap G (RepSphere ρ) (RepSphere σ), ¬ (p : ℤ) ∣ degree f) :
    ∃ (n : ℕ) (A : Fin n → Subrepresentation (IsometryRep.toRep ρ))
      (B : Fin n → Subrepresentation (IsometryRep.toRep σ)) (N : Fin n → Subgroup G),
      (OrthogonalFamily ℝ (fun i => (A i).toSubmodule)
          (fun i => (A i).toSubmodule.subtypeₗᵢ) ∧
        DirectSum.IsInternal fun i => (A i).toSubmodule) ∧
      (OrthogonalFamily ℝ (fun i => (B i).toSubmodule)
          (fun i => (B i).toSubmodule.subtypeₗᵢ) ∧
        DirectSum.IsInternal fun i => (B i).toSubmodule) ∧
      ∀ i, finrank ℝ (A i).toSubmodule = finrank ℝ (B i).toSubmodule ∧
        (∃ f : GMap G (RepSphere (IsometryRep.restrict (A i)))
          (RepSphere (IsometryRep.restrict (B i))), ¬ (p : ℤ) ∣ degree f) ∧
        (N i).Normal ∧ fixedPoints (N i) (RepSphere (IsometryRep.restrict (A i))) = univ ∧
        fixedPoints (N i) (RepSphere (IsometryRep.restrict (B i))) = univ ∧
        ∀ M : Subgroup G, M.Normal → ¬ M ≤ N i →
          fixedPoints M (RepSphere (IsometryRep.restrict (A i))) = ∅ ∧
          fixedPoints M (RepSphere (IsometryRep.restrict (B i))) = ∅ := by
  obtain ⟨n, A, B, N, hA, hB, hAB⟩ :=
    IsometryRep.exists_decomposition_fixed_eq_bot ((exists_not_dvd_degree_iff hG).mp h)
  refine ⟨n, A, B, N, hA, hB, fun i => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hAB i
  refine ⟨?_, (exists_not_dvd_degree_iff hG).mpr h1, h2, fixedPoints_eq_univ h3,
    fixedPoints_eq_univ h4, fun M hM hle => ?_⟩
  · have h6 := h1 ⊥
    rwa [IsometryRep.fixed_bot, IsometryRep.fixed_bot, finrank_top, finrank_top] at h6
  · exact ⟨fixedPoints_eq_empty_iff.mpr (h5 M hM hle).1,
      fixedPoints_eq_empty_iff.mpr (h5 M hM hle).2⟩

end RepSphere

namespace UnitaryRep

section Fixed

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)}

/-- A subgroup has no fixed points on the unit sphere if and only if it has no nonzero fixed
vectors. -/
theorem fixedPoints_eq_empty_iff {H : Subgroup G} :
    fixedPoints H (Sphere ρ) = ∅ ↔ IsometryRep.fixed ρ H = ⊥ := by
  constructor
  · refine fun h => eq_bot_iff.mpr fun v hv => (Submodule.mem_bot ℂ).mpr ?_
    by_contra h0
    have h1 : ((‖v‖⁻¹ : ℝ) : ℂ) • v ∈ IsometryRep.fixed ρ H := Submodule.smul_mem _ _ hv
    have h2 : ((‖v‖⁻¹ : ℝ) : ℂ) • v ∈ sphere (0 : V) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
    have h3 : (⟨_, h2⟩ : Sphere ρ) ∈ fixedPoints H (Sphere ρ) :=
      fun g => Subtype.ext (h1 g g.2)
    rwa [h] at h3
  · refine fun h => eq_empty_of_forall_notMem fun x hx => ?_
    have h1 : (x.1 : V) ∈ IsometryRep.fixed ρ H :=
      fun g hg => congrArg Subtype.val (hx ⟨g, hg⟩)
    rw [h, Submodule.mem_bot] at h1
    exact ne_zero_of_mem_unit_sphere x h1

/-- A subgroup which fixes all vectors fixes all points of the unit sphere. -/
theorem fixedPoints_eq_univ {H : Subgroup G} (h : IsometryRep.fixed ρ H = ⊤) :
    fixedPoints H (Sphere ρ) = univ :=
  eq_univ_of_forall fun x g =>
    Subtype.ext ((h ▸ Submodule.mem_top : (x.1 : V) ∈ IsometryRep.fixed ρ H) g g.2)

/-- **Free actions of commutative groups.** If no nontrivial subgroup of a commutative group has
fixed points on the unit sphere, the group acts freely on the unit sphere. -/
theorem eq_one_of_smul_eq {G : Type*} [CommGroup G] {ρ : G →* (V ≃ₗᵢ[ℂ] V)}
    (h : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → fixedPoints N (Sphere ρ) = ∅) {g : G}
    {x : Sphere ρ} (hx : g • x = x) : g = 1 := by
  by_contra hg
  have h1 : x ∈ fixedPoints (Subgroup.zpowers g) (Sphere ρ) := fun ⟨a, ha⟩ =>
    (Subgroup.zpowers_le.mpr (show g ∈ stabilizer G x from hx)) ha
  rw [h _ inferInstance fun h0 => hg (Subgroup.zpowers_eq_bot.mp h0)] at h1
  exact h1

/-- **Cyclic groups.** If no nontrivial subgroup of a finite commutative group has fixed points on
the nonempty unit sphere, the group is cyclic. -/
theorem isCyclic_of_fixedPoints_eq_empty {G : Type*} [CommGroup G] [Finite G] [Nontrivial V]
    [FiniteDimensional ℂ V] {ρ : G →* (V ≃ₗᵢ[ℂ] V)}
    (h : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → fixedPoints N (Sphere ρ) = ∅) : IsCyclic G := by
  refine IsometryRep.isCyclic_of_free ρ fun g v hv hg => ?_
  by_contra h1
  have h2 := fixedPoints_eq_empty_iff.mp
    (h (Subgroup.zpowers g) inferInstance fun h0 => h1 (Subgroup.zpowers_eq_bot.mp h0))
  refine hv ((Submodule.mem_bot ℂ).mp (h2 ▸ fun a ha => ?_ : v ∈ (⊥ : Submodule ℂ V)))
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  let P : Subgroup G :=
    { carrier := {a | ρ a v = v}
      one_mem' := by change ρ 1 v = v; rw [map_one]; rfl
      mul_mem' := fun {a b} ha hb => by
        change ρ a v = v at ha
        change ρ b v = v at hb
        change ρ (a * b) v = v
        rw [map_mul]
        exact (congrArg (ρ a) hb).trans ha
      inv_mem' := fun {a} ha => by
        change ρ a v = v at ha
        change ρ a⁻¹ v = v
        rw [map_inv]
        exact (ρ a).symm_apply_eq.mpr ha.symm }
  exact (P.zpow_mem (show g ∈ P from hg) n : g ^ n ∈ P)

end Fixed

variable {G V W : Type} [Group G] [Finite G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)}

/-- The dimensions of the fixed spaces and conjugate irreducible components. -/
theorem conjugateInPairs_iff :
    IsometryRep.ConjugateInPairs ρ σ ↔ ∀ H, finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H) :=
  IsometryRep.conjugateInPairs_iff

variable {p : ℕ} [Fact p.Prime]

/-- **Maps of degree prime to `p` and conjugate components.** For unitary representations `V` and
`W` of a finite `p`-group there is a `G`-map `S(V) → S(W)` of degree prime to `p` if and only if the
irreducible components of `V` and `W` are conjugate in pairs (A. Kushkuley and Z. Balanov,
*Geometric Methods in Degree Theory for Equivariant Maps*, Theorem 5.7). -/
theorem exists_not_dvd_degree_iff_conjugateInPairs (hG : IsPGroup p G) :
    (∃ f : EquivariantMap G (Sphere ρ) (Sphere σ), ¬ (p : ℤ) ∣ degree f) ↔
      IsometryRep.ConjugateInPairs ρ σ :=
  (exists_not_dvd_degree_iff hG).trans conjugateInPairs_iff.symm

/-- The equivalence for arbitrary decompositions of `V` and `W` into irreducible components. -/
theorem exists_not_dvd_degree_iff_exists_equiv (hG : IsPGroup p G) {ι κ : Type*} [Finite ι]
    [Finite κ] [DecidableEq ι] [DecidableEq κ]
    (A : IrreducibleDecomposition (IsometryRep.toRep ρ) ι)
    (B : IrreducibleDecomposition (IsometryRep.toRep σ) κ) :
    (∃ f : EquivariantMap G (Sphere ρ) (Sphere σ), ¬ (p : ℤ) ∣ degree f) ↔
      ∃ e : ι ≃ κ, ∀ i, IsGaloisConjugate (A.component i).toRepresentation.character
        (B.component (e i)).toRepresentation.character :=
  (exists_not_dvd_degree_iff hG).trans (IsometryRep.finrank_fixed_eq_iff A B)

/-- **Decomposition of a map of degree prime to `p`.** Let `V` and `W` be unitary representations
of a finite `p`-group with a `G`-map `S(V) → S(W)` of degree prime to `p`. There are orthogonal
decompositions `V = V₁ ⊕ ⋯ ⊕ Vₙ` and `W = W₁ ⊕ ⋯ ⊕ Wₙ` into subrepresentations with
`dim Vᵢ = dim Wᵢ`, there are `G`-maps `S(Vᵢ) → S(Wᵢ)` of degree prime to `p`, and there are normal
subgroups `Nᵢ` which act trivially on `S(Vᵢ)` and `S(Wᵢ)` such that every normal subgroup which is
not contained in `Nᵢ` has no fixed points on `S(Vᵢ)` and on `S(Wᵢ)`. -/
theorem exists_decomposition_maps (hG : IsPGroup p G)
    (h : ∃ f : EquivariantMap G (Sphere ρ) (Sphere σ), ¬ (p : ℤ) ∣ degree f) :
    ∃ (n : ℕ) (A : Fin n → Subrepresentation (IsometryRep.toRep ρ))
      (B : Fin n → Subrepresentation (IsometryRep.toRep σ)) (N : Fin n → Subgroup G),
      (OrthogonalFamily ℂ (fun i => (A i).toSubmodule)
          (fun i => (A i).toSubmodule.subtypeₗᵢ) ∧
        DirectSum.IsInternal fun i => (A i).toSubmodule) ∧
      (OrthogonalFamily ℂ (fun i => (B i).toSubmodule)
          (fun i => (B i).toSubmodule.subtypeₗᵢ) ∧
        DirectSum.IsInternal fun i => (B i).toSubmodule) ∧
      ∀ i, finrank ℂ (A i).toSubmodule = finrank ℂ (B i).toSubmodule ∧
        (∃ f : EquivariantMap G (Sphere (IsometryRep.restrict (A i)))
          (Sphere (IsometryRep.restrict (B i))), ¬ (p : ℤ) ∣ degree f) ∧
        (N i).Normal ∧ fixedPoints (N i) (Sphere (IsometryRep.restrict (A i))) = univ ∧
        fixedPoints (N i) (Sphere (IsometryRep.restrict (B i))) = univ ∧
        ∀ M : Subgroup G, M.Normal → ¬ M ≤ N i →
          fixedPoints M (Sphere (IsometryRep.restrict (A i))) = ∅ ∧
          fixedPoints M (Sphere (IsometryRep.restrict (B i))) = ∅ := by
  obtain ⟨n, A, B, N, hA, hB, hAB⟩ :=
    IsometryRep.exists_decomposition_fixed_eq_bot ((exists_not_dvd_degree_iff hG).mp h)
  refine ⟨n, A, B, N, hA, hB, fun i => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hAB i
  refine ⟨?_, (exists_not_dvd_degree_iff hG).mpr h1, h2, fixedPoints_eq_univ h3,
    fixedPoints_eq_univ h4, fun M hM hle => ?_⟩
  · have h6 := h1 ⊥
    rwa [IsometryRep.fixed_bot, IsometryRep.fixed_bot, finrank_top, finrank_top] at h6
  · exact ⟨fixedPoints_eq_empty_iff.mpr (h5 M hM hle).1,
      fixedPoints_eq_empty_iff.mpr (h5 M hM hle).2⟩

end UnitaryRep

end TopComb
