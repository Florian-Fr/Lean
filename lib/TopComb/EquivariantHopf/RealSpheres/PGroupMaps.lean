module

public import TopComb.EquivariantHomotopy.HomotopyRepDegree.PGroupDimensions
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.PrimeDegrees
public import TopComb.EquivariantHopf.OrientedEquivalences.UnitaryHopf
public import TopComb.EquivariantHopf.RealSpheres.UnitSphereDegree

/-!
# Equivariant maps of degree prime to `p` between representation spheres

Let `V` and `W` be orthogonal representations of a finite `p`-group `G`. There is a `G`-map
`S(V) → S(W)` of degree prime to `p` if and only if `dim V^H = dim W^H` for all subgroups `H`
(A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
Lemma 5.3). For the existence of the map `G` can be an arbitrary finite group, and the degree can be
chosen prime to a given number.

* `TopComb.RepSphere.degree`: the degree of a `G`-map `S(V) → S(W)`, defined up to sign;
* `TopComb.RepSphere.exists_isCoprime_degree`: maps of degree prime to a given number;
* `TopComb.RepSphere.dim_eq_of_not_dvd_degree`: the dimensions of the fixed spaces;
* `TopComb.RepSphere.exists_not_dvd_degree_iff`: the equivalence for `p`-groups;
* `TopComb.RepSphere.isotropyTypes_eq`: representations with equal dimensions of the fixed spaces
  have the same isotropy groups on the unit spheres;
* `TopComb.UnitaryRep.exists_not_dvd_degree_iff`: the equivalence for unitary representations.
-/

@[expose] public section

noncomputable section

open Set Metric Module MulAction

namespace TopComb

open HomotopySphere ConeCohomology HomotopyRep

namespace RepSphere

variable {G V W : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {σ : G →* (W ≃ₗᵢ[ℝ] W)}

/-- The degree of a `G`-map `S(V) → S(W)` between the unit spheres of orthogonal representations of
the same dimension. It is defined up to sign; see `TopComb.unitSphereDegree`. -/
def degree (f : GMap G (RepSphere ρ) (RepSphere σ)) : ℤ :=
  unitSphereDegree (V := V) (W := W) f.1

/-- The degree of the map between the fixed points of the trivial group is the degree. -/
theorem natAbs_coneDegree_fixedPointsMap_bot (h : finrank ℝ W = finrank ℝ V) {n : ℕ}
    (hn : finrank ℝ V = n) (a : ConeOrientation (fixedPoints (⊥ : Subgroup G) (RepSphere ρ)) n)
    (b : ConeOrientation (fixedPoints (⊥ : Subgroup G) (RepSphere σ)) n)
    (f : GMap G (RepSphere ρ) (RepSphere σ)) :
    (coneDegree a b (fixedPointsMap f.1 f.2 ⊥)).natAbs = (degree f).natAbs := by
  let e {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (τ : G →* (U ≃ₗᵢ[ℝ] U)) :
      fixedPoints (⊥ : Subgroup G) (RepSphere τ) ≃ₜ RepSphere τ :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, fun g => by
        obtain ⟨g, hg⟩ := g
        obtain rfl := Subgroup.mem_bot.mp hg
        exact one_smul G x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  let a' := a.push (e ρ).toHomotopyEquiv
  let b' := b.push (e σ).toHomotopyEquiv
  have h1 : (e σ).toHomotopyEquiv.toFun.comp (fixedPointsMap f.1 f.2 ⊥) =
      f.1.comp (e ρ).toHomotopyEquiv.toFun := rfl
  have h2 := congrArg (coneDegree a b') h1
  rw [coneDegree_comp a b b', coneDegree_comp a a' b', a.coneDegree_push, b.coneDegree_push,
    one_mul, mul_one] at h2
  rw [h2]
  exact natAbs_coneDegree_eq (V := V) (W := W) h hn a' b' f.1

omit [FiniteDimensional ℝ V] in
/-- The trivial group fixes all vectors. -/
theorem dim_bot : dim ρ (⊥ : Subgroup G) = finrank ℝ V := by
  have h : fixedSpace ρ (⊥ : Subgroup G) = ⊤ := eq_top_iff.mpr fun v _ g hg => by
    rw [Subgroup.mem_bot.mp hg, map_one]
    rfl
  rw [dim, h, finrank_top]

/-- The degree is `0`, by convention, if the dimensions are different. -/
theorem finrank_eq_of_degree_ne_zero {f : GMap G (RepSphere ρ) (RepSphere σ)}
    (h : degree f ≠ 0) : finrank ℝ W = finrank ℝ V := by
  by_contra hd
  exact h (dite_eq_right hd)

variable [Finite G]

/-- **Maps of degree prime to a given number.** Let `V` and `W` be orthogonal representations of a
finite group with `dim V^H = dim W^H` for all subgroups `H`. For every `c ≠ 0` there is a
`G`-map `S(V) → S(W)` of degree prime to `c`. -/
theorem exists_isCoprime_degree (h : ∀ H, dim ρ H = dim σ H) {c : ℕ} (hc : c ≠ 0) :
    ∃ f : GMap G (RepSphere ρ) (RepSphere σ), IsCoprime (degree f) (c : ℤ) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hX : Geometric (RepSphere ρ) (dim ρ) := (ordinary_repSphere ρ).toGeometric
  have hY : Geometric (RepSphere σ) (dim ρ) :=
    (funext h : dim ρ = dim σ) ▸ (ordinary_repSphere σ).toGeometric
  obtain ⟨oX⟩ := exists_repOrientation' hX
  obtain ⟨oY⟩ := exists_repOrientation' hY
  obtain ⟨f, hf⟩ := exists_isCoprime_degreeFunction hX hY oX oY hc
  refine ⟨f, ?_⟩
  have hd : finrank ℝ W = finrank ℝ V := by rw [← dim_bot (ρ := ρ), ← dim_bot (ρ := σ), h]
  rcases Nat.eq_zero_or_eq_succ_pred (dim ρ (⊥ : Subgroup G)) with h0 | h0
  · rw [dim_bot] at h0
    have h1 : degree f = 1 := unitSphereDegree_of_finrank_eq_zero h0 (hd.trans h0) _
    rw [h1]
    exact isCoprime_one_left
  · have h1 := hf ⊥
    rw [degreeFunction_eq _ _ _ h0, Int.isCoprime_iff_nat_coprime,
      natAbs_coneDegree_fixedPointsMap_bot hd (dim_bot.symm.trans h0)] at h1
    exact Int.isCoprime_iff_nat_coprime.mpr h1

/-- **Dimensions of the fixed spaces.** If a `G`-map `S(V) → S(W)` has degree prime to `p`, then
`dim V^H = dim W^H` for every `p`-subgroup `H`. -/
theorem dim_eq_of_not_dvd_degree {p : ℕ} [Fact p.Prime] {f : GMap G (RepSphere ρ) (RepSphere σ)}
    (hf : ¬ (p : ℤ) ∣ degree f) {H : Subgroup G} (hH : IsPGroup p H) : dim ρ H = dim σ H := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hX : Geometric (RepSphere ρ) (dim ρ) := (ordinary_repSphere ρ).toGeometric
  have hY : Geometric (RepSphere σ) (dim σ) := (ordinary_repSphere σ).toGeometric
  have hd : finrank ℝ W = finrank ℝ V :=
    finrank_eq_of_degree_ne_zero fun h => hf (h ▸ dvd_zero _)
  rcases Nat.eq_zero_or_eq_succ_pred (finrank ℝ V) with h0 | h0
  · have h1 : dim ρ H ≤ 0 := (Submodule.finrank_le _).trans h0.le
    have h2 : dim σ H ≤ 0 := (Submodule.finrank_le _).trans (hd.trans h0).le
    omega
  · have h1 := (dim_bot (ρ := ρ)).trans h0
    have h2 := (dim_bot (ρ := σ)).trans (hd.trans h0)
    have hsX := hX.spheres ⊥ (isClosed_discrete _)
    have hsY := hY.spheres ⊥ (isClosed_discrete _)
    rw [h1] at hsX
    rw [h2] at hsY
    obtain ⟨a⟩ := nonempty_equiv_int hsX
    obtain ⟨b⟩ := nonempty_equiv_int hsY
    refine (dim_eq_and_not_dvd_of_isPGroup hX hY f h1 h2 a b ?_ hH).1
    rwa [← Int.natAbs_dvd_natAbs, natAbs_coneDegree_fixedPointsMap_bot hd h0,
      Int.natAbs_dvd_natAbs]

/-- **Maps of degree prime to `p` for `p`-groups.** For orthogonal representations `V` and `W` of a
finite `p`-group there is a `G`-map `S(V) → S(W)` of degree prime to `p` if and only if
`dim V^H = dim W^H` for all subgroups `H` (A. Kushkuley and Z. Balanov, *Geometric Methods in
Degree Theory for Equivariant Maps*, Lemma 5.3). -/
theorem exists_not_dvd_degree_iff {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) :
    (∃ f : GMap G (RepSphere ρ) (RepSphere σ), ¬ (p : ℤ) ∣ degree f) ↔
      ∀ H, dim ρ H = dim σ H := by
  refine ⟨fun ⟨f, hf⟩ H => dim_eq_of_not_dvd_degree hf (hG.to_subgroup H), fun h => ?_⟩
  obtain ⟨f, hf⟩ := exists_isCoprime_degree h (Fact.out : p.Prime).ne_zero
  exact ⟨f, fun hd => (Nat.prime_iff_prime_int.mp Fact.out).not_isUnit
    (hf.isUnit_of_dvd' hd dvd_rfl)⟩

/-- An isotropy group of `S(V)` is an isotropy group of `S(W)` if `dim V^H = dim W^H` for all `H`:
the isotropy groups are the groups `H` with `V^H ≠ 0` such that `dim V^K < dim V^H` for all larger
groups `K`. -/
theorem isotropyTypes_subset (h : ∀ H, dim ρ H = dim σ H) :
    isotropyTypes G (RepSphere ρ) ⊆ isotropyTypes G (RepSphere σ) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  rintro _ ⟨x, rfl⟩
  have hY := (ordinary_repSphere σ).spheres (stabilizer G x) (isClosed_discrete _)
  have hne : Nonempty (fixedPoints (stabilizer G x) (RepSphere σ)) := by
    by_contra hE
    have h1 := hY.zero_iff.mpr (not_nonempty_iff.mp hE)
    have h2 := (ordinary_repSphere ρ).spheres (stabilizer G x) (isClosed_discrete _)
    exact (h2.zero_iff.mp ((h _).trans h1)).false ⟨x, fun g => g.2⟩
  obtain ⟨y, hy⟩ := hne
  obtain ⟨z, hz, -, hd⟩ := (ordinary_repSphere σ).exists_stabilizer (H := stabilizer G x) (x := y)
    fun g hg => hy ⟨g, hg⟩
  refine ⟨z, ?_⟩
  by_contra hne
  have h3 := (ordinary_repSphere ρ).strict x _ (isClosed_discrete _)
    (lt_of_le_of_ne hz (Ne.symm hne))
  rw [h, h] at h3
  exact h3.ne hd.symm

/-- **Isotropy groups.** If `dim V^H = dim W^H` for all subgroups `H`, the unit spheres `S(V)` and
`S(W)` have the same isotropy groups. -/
theorem isotropyTypes_eq (h : ∀ H, dim ρ H = dim σ H) :
    isotropyTypes G (RepSphere ρ) = isotropyTypes G (RepSphere σ) :=
  (isotropyTypes_subset h).antisymm (isotropyTypes_subset fun H => (h H).symm)

end RepSphere

namespace UnitaryRep

attribute [local instance] InnerProductSpace.complexToReal

variable {G V W : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)}

/-- An equivariant map between the unit spheres of unitary representations as a map between the unit
spheres of the underlying orthogonal representations. -/
def realMap (f : EquivariantMap G (Sphere ρ) (Sphere σ)) :
    GMap G (RepSphere (realRep ρ)) (RepSphere (realRep σ)) :=
  ⟨toSphereMap f, f.map_smul⟩

/-- The degree for the canonical orientations agrees up to sign with the degree for the underlying
orthogonal representations. -/
theorem natAbs_degree_realMap (h : finrank ℂ W = finrank ℂ V)
    (f : EquivariantMap G (Sphere ρ) (Sphere σ)) :
    (RepSphere.degree (realMap f)).natAbs = (degree f).natAbs :=
  (natAbs_complexSphereDegree h (toSphereMap f)).symm

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- The dimensions of the fixed spaces over the real and over the complex numbers. -/
theorem dim_realRep_eq_iff (H : Subgroup G) :
    RepSphere.dim (realRep ρ) H = RepSphere.dim (realRep σ) H ↔
      finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H) := by
  have h1 : RepSphere.dim (realRep ρ) H = realDim ρ H := rfl
  have h2 : RepSphere.dim (realRep σ) H = realDim σ H := rfl
  rw [h1, h2, realDim_eq, realDim_eq]
  omega

/-- The degree is `0`, by convention, if the dimensions are different. -/
theorem finrank_eq_of_degree_ne_zero {f : EquivariantMap G (Sphere ρ) (Sphere σ)}
    (h : degree f ≠ 0) : finrank ℂ W = finrank ℂ V := by
  by_contra hd
  exact h (RadialMap.complexDegree_of_finrank_ne hd _)

variable [Finite G]

/-- **Maps of degree prime to `p` for `p`-groups.** For unitary representations `V` and `W` of a
finite `p`-group there is a `G`-map `S(V) → S(W)` of degree prime to `p` if and only if
`dim V^H = dim W^H` for all subgroups `H` (A. Kushkuley and Z. Balanov, *Geometric Methods in
Degree Theory for Equivariant Maps*, Lemma 5.3). -/
theorem exists_not_dvd_degree_iff {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) :
    (∃ f : EquivariantMap G (Sphere ρ) (Sphere σ), ¬ (p : ℤ) ∣ degree f) ↔
      ∀ H, finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  have h1 (f : EquivariantMap G (Sphere ρ) (Sphere σ)) (h : finrank ℂ W = finrank ℂ V) :
      (p : ℤ) ∣ RepSphere.degree (realMap f) ↔ (p : ℤ) ∣ degree f := by
    rw [← Int.natAbs_dvd_natAbs, natAbs_degree_realMap h, Int.natAbs_dvd_natAbs]
  constructor
  · rintro ⟨f, hf⟩ H
    have h := finrank_eq_of_degree_ne_zero fun h => hf (h ▸ dvd_zero _)
    exact (dim_realRep_eq_iff H).mp ((RepSphere.exists_not_dvd_degree_iff hG).mp
      ⟨realMap f, fun hd => hf ((h1 f h).mp hd)⟩ H)
  · intro h
    obtain ⟨f, hf⟩ := (RepSphere.exists_not_dvd_degree_iff (ρ := realRep ρ) (σ := realRep σ)
      hG).mpr fun H => (dim_realRep_eq_iff H).mpr (h H)
    have hd : finrank ℂ W = finrank ℂ V := by
      have h2 := h ⊥
      rw [fixed_bot, fixed_bot, finrank_top, finrank_top] at h2
      exact h2.symm
    exact ⟨⟨f.1, f.2⟩, fun h3 => hf ((h1 ⟨f.1, f.2⟩ hd).mpr h3)⟩

/-- **Isotropy groups.** If `dim V^H = dim W^H` for all subgroups `H`, the unit spheres `S(V)` and
`S(W)` have the same isotropy groups. -/
theorem isotropyTypes_eq (h : ∀ H, finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H)) :
    isotropyTypes G (Sphere ρ) = isotropyTypes G (Sphere σ) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  exact RepSphere.isotropyTypes_eq (ρ := realRep ρ) (σ := realRep σ)
    fun H => (dim_realRep_eq_iff H).mpr (h H)

end UnitaryRep

end TopComb
