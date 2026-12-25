module

public import KushkuleyBalanov.Chapter3.DegreeFormula
public import KushkuleyBalanov.Chapter3.MaximalRank
public import TopComb.Index.OrbitDegreeCompact.HomotopyExtension
public import TopComb.Index.OrbitDegreeCompact.MaximalTorusDegree
public import TopComb.Index.OrbitDegreeCompact.NormalModelCompact

/-!
# Chapter 3, §3.1. The degrees of equivariant maps for compact Lie groups

Corollaries 3.3, 3.4, 3.5 and Theorems 3.2, 3.2′ of Kushkuley and Balanov, *Geometric Methods in
Degree Theory for Equivariant Maps* (pp. 49–50, 53–54). A compact Lie group `G` acts on a closed
manifold `M` and on the unit sphere `S = S(V)` of an orthogonal representation, and `T` is a maximal
torus of `G`.

* `corollary_3_3`: the degrees of equivariant maps for a torus;
* `corollary_3_4`, `corollary_3_4_types`: the formula on `M^H` for a subgroup `H` with finite Weyl
  group;
* `theorem_3_2_a`, `theorem_3_2_b`, `theorem_3_2_c`: the three parts of Theorem 3.2;
* `corollary_3_5`: the degree modulo the greatest common divisor of the numbers `χ(G/H_i)`;
* `theorem_3_2'_a`, `theorem_3_2'_b`, `theorem_3_2'_c`: the form relative to a closed invariant set
  `A` on which the maps are equivariantly homotopic;
* `exists_normalMap_of_fixedRow`: existence of the normal maps, from which the coefficients
  `α(K, H)` are defined.

## Comparison with the printed statements

* *Dimensions.* As in `KushkuleyBalanov.theorem_3_1`, the statements here assume
  `dim M^K ≤ dim S^K`, here for the isotropy groups `K` which contain the subgroup of the row, that
  is `H` in Corollary 3.4 and `T` in Theorem 3.2. These groups have finite Weyl groups. Parts (a) of
  Theorems 3.2 and 3.2′ need only the condition on `M^T`.
* *The orbit type of the torus.* A maximal torus need not be an isotropy group of `M`. As in the
  note after Theorem 3.2 the condition `(T) ∈ O_**(M, S)` is expressed by the fixed sets: `M^T` and
  `S^T` have the same dimension, and there is a normal map for `T`. The condition `(T) ∉ O_**(M, S)`
  is expressed by `dim M^T < dim S^T`, or `M^T = ∅`. If the dimensions are equal, and if
  `dim M^L ≤ dim S^L` for the isotropy groups `L` of the action of `T`, the normal map exists by
  `exists_normalMap_of_fixedRow`.
* *Finiteness.* In Corollary 3.4 the Weyl group of `H` itself is assumed to be finite, as in
  Remark 3.1. Then the numbers `|N(H, K)|` are finite.
* *Multiplicities.* In Corollary 3.4 and in part (c) the sum is over the isotropy groups `K ≥ H` up
  to conjugation by elements of `N(H)`, with the printed multiplicity `|N(H, K)|`. It is a sum over
  orbit types if the points of `G / K` fixed by `H` form one orbit of `N(H)`, see
  `corollary_3_4_types`. For `H = T` this holds by Lemma 3.9, and the sum in part (b) is over orbit
  types as in the printed formula. The integers `b(K)` in these statements depend on the row.

The action on `M` is assumed to be locally smooth. The fixed sets in the rows of the formula are
closed connected oriented manifolds of positive dimension, as recorded in
`TopComb.OrbitDegree.FixedRow`, on which `N(H)` acts concordantly (p. 45). The coefficient
`α(K, H)` is `KushkuleyBalanov.alpha`, computed with these orientations.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Module Metric MulAction TauCeti TopComb TopComb.OrbitDegree
  TopComb.OrbitDegreeCompact
open TauCeti.Lie (IsTorus IsMaximalTorus)

namespace KushkuleyBalanov

variable {G : Type} [Group G] [TopologicalSpace G]
  {M V : Type} [TopologicalSpace M] [T2Space M] [MulAction G M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MulAction G (sphere (0 : V) 1)] {ρ : G →* (V ≃ₗᵢ[ℝ] V)}
  (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)

/-! ### Dimensions and orbit types -/

omit [TopologicalSpace G] [T2Space M] in
include hρ in
private theorem nat_bound {K : Subgroup G}
    (h : coveringDim (fixedSubMulAction K M) ≤ coveringDim (fixedSubMulAction K (sphere (0 : V) 1)))
    (n : ℕ) (hn : (n : WithBot ℕ∞) ≤ coveringDim (fixedSubMulAction K M)) :
    n + 1 ≤ finrank ℝ (fixedVec ρ K) :=
  (le_coveringDim_fixedSphere_iff hρ).mp (hn.trans h)

omit [TopologicalSpace G] [T2Space M] in
include hρ in
private theorem nat_bound_lt {K : Subgroup G}
    (h : coveringDim (fixedSubMulAction K M) < coveringDim (fixedSubMulAction K (sphere (0 : V) 1)))
    (n : ℕ) (hn : (n : WithBot ℕ∞) ≤ coveringDim (fixedSubMulAction K M)) :
    n + 1 < finrank ℝ (fixedVec ρ K) := by
  have h₁ : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ coveringDim (fixedSubMulAction K (sphere (0 : V) 1)) := by
    have h₂ := hn.trans_lt h
    generalize coveringDim (fixedSubMulAction K (sphere (0 : V) 1)) = c at h₂
    induction c with
    | bot => exact (not_lt_bot h₂).elim
    | coe c =>
      have h₃ : (n : ℕ∞) < c := WithBot.coe_lt_coe.mp h₂
      exact WithBot.coe_le_coe.mpr (by exact_mod_cast Order.add_one_le_of_lt h₃)
  exact (le_coveringDim_fixedSphere_iff hρ).mp h₁

omit [TopologicalSpace G] [T2Space M] in
include hρ in
private theorem coveringDim_eq_of_nat {K : Subgroup G}
    (h : coveringDim (fixedSubMulAction K M) ≤ coveringDim (fixedSubMulAction K (sphere (0 : V) 1)))
    {n : ℕ} (hn : (n : WithBot ℕ∞) ≤ coveringDim (fixedSubMulAction K M))
    (hV : finrank ℝ (fixedVec ρ K) = n + 1) :
    coveringDim (fixedSubMulAction K M) =
      coveringDim (fixedSubMulAction K (sphere (0 : V) 1)) :=
  h.antisymm ((coveringDim_fixedSphere hρ hV).trans_le hn)

/-- The orbit types in `O_*(M, S, B)` of the points of `M` outside `A`, denoted by
`O_*(M \ A, S, B)` on p. 54. -/
def equalDimensionTypesOff (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X]
    [MulAction G Y] (A : Set X) (B : Subgroup G) : Set (OrbitType G) :=
  equalDimensionTypes X Y B ∩ orbitTypeOf G '' Aᶜ

/-- **Equivariant homotopy over a closed invariant set `A`** (p. 53): an equivariant homotopy
`A × [0, 1] → S` between the restrictions of `Φ` and `Ψ`. -/
def EquivariantlyHomotopicOver {A : Set M} (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (Φ Ψ : C(M, sphere (0 : V) 1)) : Prop :=
  ∃ F : C(A × unitInterval, sphere (0 : V) 1),
    (∀ (g : G) (x : A) s, F (⟨g • (x : M), hA g x x.2⟩, s) = g • F (x, s)) ∧
      (∀ x : A, F (x, 0) = Φ x) ∧ ∀ x : A, F (x, 1) = Ψ x

omit [TopologicalSpace G] [MulAction G (sphere (0 : V) 1)] in
/-- The coefficient `α(K, H)` for `H ≤ K`. -/
private theorem alpha_eq [CompactSpace M] [ContinuousConstSMul G M] {K H : Subgroup G}
    (X : NormalMap ρ M K) (r : FixedRow ρ M H)
    (h : ∀ x ∈ H, (1 : G)⁻¹ * x * 1 ∈ K) : alpha X r = r.coeff X.model h :=
  dite_eq_left h

private theorem map_conj_map_conj {G : Type*} [Group G] (K : Subgroup G) (m n : G) :
    (K.map (MulAut.conj n).toMonoidHom).map (MulAut.conj m).toMonoidHom =
      K.map (MulAut.conj (m * n)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext x
  simp [mul_assoc]

variable [CompactSpace G] [CompactSpace M] [ContinuousSMul G M]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsLocallySmooth G M)
  (hc : Continuous fun p : G × V => ρ p.1 p.2)

include hG hM in
omit [T2Space M] in
/-- The set `O_*(M, S, B)` is finite. -/
theorem finite_equalDimensionTypes [T1Space M] (Y : Type*) [TopologicalSpace Y] [MulAction G Y]
    (B : Subgroup G) : (equalDimensionTypes M Y B).Finite :=
  equalDimensionTypes_finite_of_finite_range M Y
    (by simpa only [image_univ] using hM.finite_image_orbitTypeOf hG isCompact_univ) B

omit [TopologicalSpace G] [TopologicalSpace M] [T2Space M] [MulAction G M] [CompactSpace G]
  [CompactSpace M] [ContinuousSMul G M] in
/-- An orbit type above `(H)` has a representative which contains `H`. -/
theorem exists_representative {H : Subgroup G} {L : OrbitType G} (h : OrbitType.mk H ≤ L) :
    ∃ K : Subgroup G, OrbitType.mk K = L ∧ H ≤ K := by
  rw [← OrbitType.mk_out L, orbitType_mk_le_mk_iff] at h
  obtain ⟨g, hg⟩ := h
  refine ⟨L.out.map (MulAut.conj g⁻¹).toMonoidHom, ?_, fun x hx => ?_⟩
  · conv_rhs => rw [← OrbitType.mk_out L]
    exact (orbitType_mk_eq_mk_iff.mpr ⟨g⁻¹, rfl⟩).symm
  · exact ⟨g * x * g⁻¹, hg ⟨x, hx, rfl⟩, by simp [mul_assoc]⟩

/-! ### Existence of the normal maps -/

include hρ hG hM hc in
/-- **Existence of the normal maps** (p. 46, observation 3) on p. 45) for a closed subgroup `K` of a
compact Lie group. Let `M^K` and `S^K` be connected oriented manifolds of the same positive
dimension, and let `dim M^L ≤ dim S^L` for the isotropy groups `L = K ∩ G_y` of the action of `K` on
`M`. Then there is a normal map for `K`. -/
theorem exists_normalMap_of_fixedRow {K : Subgroup G} (hK : IsClosed (K : Set G))
    (r : FixedRow ρ M K)
    (hd : ∀ y : M, coveringDim (fixedSubMulAction (K ⊓ stabilizer G y) M) ≤
      coveringDim (fixedSubMulAction (K ⊓ stabilizer G y) (sphere (0 : V) 1))) :
    Nonempty (NormalMap ρ M K) := by
  have := r.connectedSpace
  obtain ⟨a, ha⟩ := (inferInstance : Nonempty (fixedSubMulAction K M))
  obtain ⟨S, _, _, _, ⟨τ⟩⟩ := exists_linearTube_of_mem hG hM hK ha
  obtain ⟨D⟩ := exists_normalModel_of_dim hG hK hc hM τ isOpen_univ (mem_univ a)
    (r.finrank_fix_add_one τ) fun y _ => nat_bound hρ (hd y)
  exact ⟨{ a := a, T := S, tube := τ, model := D }⟩

/-! ### Corollary 3.3 -/

section TorusAction

variable {G' : Type} [CommGroup G'] [TopologicalSpace G'] [CompactSpace G'] [ConnectedSpace G']
  [MulAction G' M] [ContinuousSMul G' M] [MulAction G' (sphere (0 : V) 1)]
  {σ : G' →* (V ≃ₗᵢ[ℝ] V)}
  (hσ : ∀ (g : G') (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = σ g x)
  (hG' : TopologicalGroup.IsFiniteDimRealLieGroup G') (hM' : IsLocallySmooth G' M)
  (hσc : Continuous fun p : G' × V => σ p.1 p.2)

include hG' hM' hσc

/-- **Corollary 3.3** (p. 49), under the condition `dim M^K ≤ dim S^K` for the isotropy groups `K`
of the points of `M`. Let the torus `T` act on `M` and on `S`, and let `M` be a closed connected
oriented manifold of the same positive dimension as `S`.

(a) If `(T)` does not belong to `O_*(M, S)`, any two equivariant maps from `M` to `S` have the same
degree.

(b) If `(T)` belongs to `O_*(M, S)`, and if `M^T` and `S^T` are connected oriented manifolds of
positive dimension, there is an integer `a`, which does not depend on the maps, such that
`deg Φ - deg Ψ = a (deg(Φ | M^T) - deg(Ψ | M^T))` for any two equivariant maps, and
`deg Φ = a deg(Φ | M^T)` for each equivariant map.

The sets of orbit types `O_*` and `O_**` agree under the condition on the dimensions. -/
theorem corollary_3_3 (hd : ∀ x : M, coveringDim (fixedSubMulAction (stabilizer G' x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G' x) (sphere (0 : V) 1)))
    (r : FixedRow σ M ⊥) :
    (OrbitType.mk ⊤ ∉ equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G') →
      ∀ (Φ Ψ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G') x, Φ (g • x) = g • Φ x)
        (hΨ : ∀ (g : G') x, Ψ (g • x) = g • Ψ x),
        r.deg Φ (isEquiv_of_smul hσ hΦ) = r.deg Ψ (isEquiv_of_smul hσ hΨ)) ∧
    (OrbitType.mk ⊤ ∈ equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G') →
      ∀ r' : FixedRow σ M ⊤, ∃ a : ℤ,
        (∀ (Φ Ψ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G') x, Φ (g • x) = g • Φ x)
          (hΨ : ∀ (g : G') x, Ψ (g • x) = g • Ψ x),
          r.deg Φ (isEquiv_of_smul hσ hΦ) - r.deg Ψ (isEquiv_of_smul hσ hΨ) =
            a * (r'.deg Φ (isEquiv_of_smul hσ hΦ) - r'.deg Ψ (isEquiv_of_smul hσ hΨ))) ∧
        ∀ (Φ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G') x, Φ (g • x) = g • Φ x),
          r.deg Φ (isEquiv_of_smul hσ hΦ) = a * r'.deg Φ (isEquiv_of_smul hσ hΦ)) := by
  have := continuousConstSMul_unitSphere hσ
  constructor
  · intro ht Φ Ψ hΦ hΨ
    refine degree_eq_of_dim_fixed_lt hG' hM' hσc _ _ isClosed_empty (fun _ _ h => h.elim)
      (related_empty (isEquiv_of_smul hσ hΦ) (isEquiv_of_smul hσ hΨ)) r fun x _ hx => ?_
    have hst : stabilizer G' x = ⊤ := top_le_iff.mp fun g hg => hx g hg
    have hle := hd x
    rw [hst] at hle
    refine nat_bound_lt hσ (hle.lt_of_ne fun he => ht ?_)
    exact (mem_equalDimensionTypes_iff M _).mpr ⟨orbitType_mk_mono bot_le, ⟨x, hst⟩, he⟩
  · intro _ r'
    obtain ⟨X⟩ := exists_normalMap_of_fixedRow hσ hG' hM' hσc isClosed_univ r' fun y => by
      rw [top_inf_eq]
      exact hd y
    have key (Φ Ψ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G') x, Φ (g • x) = g • Φ x)
        (hΨ : ∀ (g : G') x, Ψ (g • x) = g • Ψ x) :=
      degree_sub_eq_mul_degree_fixed hG' hM' hσc (isEquiv_of_smul hσ hΨ) (isEquiv_of_smul hσ hΦ)
        isClosed_empty (fun _ _ h => h.elim)
        (related_empty (isEquiv_of_smul hσ hΨ) (isEquiv_of_smul hσ hΦ)) r r' X.model
    refine ⟨_, key, fun Φ hΦ => ?_⟩
    -- the comparison with a constant map
    have : Nontrivial (fixedVec σ (⊤ : Subgroup G')) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [r'.fact.out]; exact Nat.succ_pos _)
    obtain ⟨y, hy⟩ : (sphere (0 : fixedVec σ (⊤ : Subgroup G')) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    let z : sphere (0 : V) 1 := ⟨y, mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp hy)⟩
    have h := key Φ (ContinuousMap.const M z) hΦ fun g _ =>
      Subtype.ext ((hσ g z).trans (y.2 g (Subgroup.mem_top g))).symm
    rwa [FixedRow.deg_const, FixedRow.deg_const, sub_zero, sub_zero] at h

end TorusAction

/-! ### Corollary 3.4 -/

section Rows

variable {H : Subgroup G} (hH : IsClosed (H : Set G)) {A : Set M}

include hG hM hH in
omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- **The isotropy groups up to conjugation by `N(H)`.** Let the Weyl group of `H` be finite. There
is a finite family of isotropy groups `K i` which contain `H`, with `dim M^{K i} = dim S^{K i}`,
such that each isotropy group of this kind is conjugate to exactly one `K i` by an element of
`N(H)`. Only the isotropy groups of points outside `A` are considered. -/
theorem exists_isotropy_representatives [Finite (WeylGroup H)]
    (A : Set M) : ∃ (n : ℕ) (K : Fin n → Subgroup G),
      (∀ i, H ≤ K i ∧ (∃ x ∉ A, stabilizer G x = K i) ∧ coveringDim (fixedSubMulAction (K i) M) =
        coveringDim (fixedSubMulAction (K i) (sphere (0 : V) 1))) ∧
      ∀ x ∉ A, H ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) =
        coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) →
          ∃! i, ∃ n ∈ Subgroup.normalizer (H : Set G), stabilizer G (n • x) = K i := by
  classical
  let Q : Set (Subgroup G) := {K | H ≤ K ∧ (∃ x ∉ A, stabilizer G x = K) ∧
    coveringDim (fixedSubMulAction K M) = coveringDim (fixedSubMulAction K (sphere (0 : V) 1))}
  have hQ : Q.Finite := (finite_isotropy_fixed hG hM hH).subset fun K hK => by
    obtain ⟨x, -, rfl⟩ := hK.2.1
    exact ⟨x, fun h hh => hK.1 hh, rfl⟩
  have := hQ.to_subtype
  let s : Setoid Q :=
    { r := fun K L => ∃ n ∈ Subgroup.normalizer (H : Set G),
        K.1.map (MulAut.conj n).toMonoidHom = L.1
      iseqv := by
        refine ⟨fun K => ⟨1, one_mem _, ?_⟩, ?_, ?_⟩
        · rw [map_one]
          exact Subgroup.map_id _
        · rintro K L ⟨n, hn, h⟩
          refine ⟨n⁻¹, inv_mem hn, ?_⟩
          rw [← h, map_conj_map_conj, inv_mul_cancel, map_one]
          exact Subgroup.map_id _
        · rintro K L P ⟨n, hn, h⟩ ⟨m, hm, h'⟩
          refine ⟨m * n, mul_mem hm hn, ?_⟩
          rw [← h', ← h, map_conj_map_conj] }
  have : Finite (Quotient s) := inferInstance
  let e := Finite.equivFin (Quotient s)
  refine ⟨_, fun i => (e.symm i).out.1, fun i => (e.symm i).out.2, fun x hxA hx hdim => ?_⟩
  let K : Q := ⟨stabilizer G x, hx, ⟨x, hxA, rfl⟩, hdim⟩
  refine ⟨e ⟦K⟧, ?_, fun i hi => ?_⟩
  · obtain ⟨n, hn, h⟩ := Setoid.symm (Quotient.mk_out (s := s) K)
    refine ⟨n, hn, ?_⟩
    change _ = (e.symm (e ⟦K⟧)).out.1
    rw [stabilizer_smul_eq_stabilizer_map_conj, Equiv.symm_apply_apply]
    exact h
  · obtain ⟨n, hn, h⟩ := hi
    rw [stabilizer_smul_eq_stabilizer_map_conj] at h
    rw [← Equiv.symm_apply_eq, ← Quotient.out_eq (e.symm i)]
    exact Quotient.sound (Setoid.symm ⟨n, hn, h⟩)

include hρ hG hM hH

/-- The formula of Corollary 3.4 for maps which are related on `A`. -/
private theorem degree_sub_of_related [Finite (WeylGroup H)] (hA : IsClosed A)
    (hAi : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hd : ∀ x ∉ A, H ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    {ι : Type*} [Fintype ι] {K : ι → Subgroup G} (hKc : ∀ i, IsClosed (K i : Set G))
    (hHK : ∀ i, H ≤ K i) (hK : ∀ i, IsPreconnected (fixedSubMulAction (K i) M : Set M))
    (hcov : ∀ x ∉ A, H ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) =
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) →
        ∃ i, ∃ n ∈ Subgroup.normalizer (H : Set G), stabilizer G (n • x) = K i)
    (X : ∀ i, NormalMap ρ M (K i)) (Φ Ψ : C(M, sphere (0 : V) 1))
    (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x)
    (h : Related ρ A Ψ Φ) :
    ∃ b : ι → ℤ, ∀ r : FixedRow ρ M H, r.NormalizerConcordant →
      r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
        ∑ i, alpha (X i) r * b i * Nat.card (normalizerCosets H (K i)) := by
  have hg (i : ι) : ∀ x ∈ H, (1 : G)⁻¹ * x * 1 ∈ K i := fun x hx => by simpa using hHK i hx
  obtain ⟨b, hb⟩ := exists_degree_sub_eq_sum_of_finite_weyl hG hM hH (isEquiv_of_smul hρ hΨ)
    (isEquiv_of_smul hρ hΦ) hA hAi h (fun y hy hyH => nat_bound hρ (hd y hy fun g hg => hyH g hg))
    hKc hHK (fun i => (X i).model) hK (fun y hy hyH hn => by
      obtain ⟨n, hn, hV⟩ := hn
      have hle : H ≤ stabilizer G y := fun g hg => hyH g hg
      exact hcov y hy hle (coveringDim_eq_of_nat hρ (hd y hy hle) hn hV)) hg
  refine ⟨b, fun r hr => (hb r hr).trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  rw [alpha_eq (X i) r (hg i), card_normalizerCosets]
  ring

/-- **Corollary 3.4** (p. 49), under the condition `dim M^K ≤ dim S^K` for the isotropy groups
`K ≥ H`. Let `H` be a closed subgroup of the compact Lie group `G` with finite Weyl group `W(H)`.
Let `K i` represent the isotropy groups in `O_*(M, S, H)` which contain `H`, up to conjugation by
elements of `N(H)`; see `exists_isotropy_representatives` for the existence of this finite family.
For equivariant maps `Φ` and `Ψ` from `M` to `S` there are integers `b(K i)` such that

`deg(Φ | M^H) - deg(Ψ | M^H) = ∑ α(K i, H) b(K i) |N(H, K i)|`,

if `M^H` and `S^H` are connected oriented manifolds of the same positive dimension on which `N(H)`
acts concordantly. -/
theorem corollary_3_4 [Finite (WeylGroup H)]
    (hd : ∀ x : M, H ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    {ι : Type*} [Fintype ι] {K : ι → Subgroup G} (hKc : ∀ i, IsClosed (K i : Set G))
    (hHK : ∀ i, H ≤ K i) (hK : ∀ i, IsPreconnected (fixedSubMulAction (K i) M : Set M))
    (hcov : ∀ x : M, H ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) =
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) →
        ∃ i, ∃ n ∈ Subgroup.normalizer (H : Set G), stabilizer G (n • x) = K i)
    (X : ∀ i, NormalMap ρ M (K i)) (Φ Ψ : C(M, sphere (0 : V) 1))
    (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) :
    ∃ b : ι → ℤ, ∀ r : FixedRow ρ M H, r.NormalizerConcordant →
      r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
        ∑ i, alpha (X i) r * b i * Nat.card (normalizerCosets H (K i)) :=
  degree_sub_of_related hρ hG hM hH isClosed_empty (fun _ _ h => h.elim) (fun x _ => hd x) hKc hHK
    hK (fun x _ => hcov x) X Φ Ψ hΦ hΨ
    (related_empty (isEquiv_of_smul hρ hΨ) (isEquiv_of_smul hρ hΦ))

/-- **Corollary 3.4 with a sum over orbit types** (p. 49), under the condition `dim M^K ≤ dim S^K`
for the isotropy groups `K ≥ H`. Let `H` be a closed subgroup with finite Weyl group, and let
`K L ≥ H` be a representative of each orbit type `L` in `O_*(M, S, H)`. Suppose that the points of
`G / K L` which are fixed by `H` form the orbit of the coset `K L` under `N(H)`. Then there are
integers `b(K)` with

`deg(Φ | M^H) - deg(Ψ | M^H) = ∑ α(K, H) b(K) |N(H, K)|`,

where the sum is over the orbit types `(K)` in `O_*(M, S, H)`. -/
theorem corollary_3_4_types [Finite (WeylGroup H)]
    (hd : ∀ x : M, H ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    [Fintype (equalDimensionTypes M (sphere (0 : V) 1) H)]
    {K : equalDimensionTypes M (sphere (0 : V) 1) H → Subgroup G}
    (hKL : ∀ L, OrbitType.mk (K L) = L.1) (hHK : ∀ L, H ≤ K L)
    (hK : ∀ L, IsPreconnected (fixedSubMulAction (K L) M : Set M))
    (hN : ∀ L, range (normalizerCosetMap H (K L)) = fixedPoints H (G ⧸ K L))
    (X : ∀ L, NormalMap ρ M (K L)) (Φ Ψ : C(M, sphere (0 : V) 1))
    (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) :
    ∃ b : equalDimensionTypes M (sphere (0 : V) 1) H → ℤ,
      ∀ r : FixedRow ρ M H, r.NormalizerConcordant →
        r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
          ∑ L, alpha (X L) r * b L * Nat.card (normalizerCosets H (K L)) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := continuousConstSMul_unitSphere hρ
  refine corollary_3_4 hρ hG hM hH hd (fun L => ?_) hHK hK (fun x hx hdim => ?_) X Φ Ψ hΦ hΨ
  · obtain ⟨-, ⟨x, hx⟩, -⟩ := L.2
    obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp (hx.trans (hKL L).symm)
    rw [← hg, ← stabilizer_smul_eq_stabilizer_map_conj]
    exact TauCeti.isClosed_stabilizer (x := g • x) (continuous_id.smul continuous_const)
  · refine ⟨⟨orbitTypeOf G x, (mem_equalDimensionTypes_iff M _).mpr
      ⟨orbitType_mk_mono hx, ⟨x, rfl⟩, hdim⟩⟩,
      exists_normalizer_stabilizer_eq hx (hKL ⟨orbitTypeOf G x, _⟩).symm fun g hg => ?_⟩
    have h := (mk_mem_fixedPoints_iff g).mpr hg
    rw [← hN] at h
    obtain ⟨q, hq⟩ := h
    induction q using QuotientGroup.induction_on with | H n => ?_
    exact ⟨n, n.2, hq⟩

end Rows

/-! ### Theorem 3.2 -/

section MaximalTorus

variable {T : Subgroup G} {A : Set M}

include hG hM hc

private theorem degree_eq_of_related (hT : IsTorus T) (hA : IsClosed A)
    (hAi : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hd : ∀ x ∉ A, T ≤ stabilizer G x → coveringDim (fixedSubMulAction T M) <
      coveringDim (fixedSubMulAction T (sphere (0 : V) 1)))
    (r : FixedRow ρ M ⊥) (Φ Ψ : C(M, sphere (0 : V) 1))
    (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x)
    (h : Related ρ A Φ Ψ) :
    r.deg Φ (isEquiv_of_smul hρ hΦ) = r.deg Ψ (isEquiv_of_smul hρ hΨ) :=
  degree_eq_of_isTorus hG hM hc _ _ hA hAi h hT r fun x hx hxT =>
    nat_bound_lt hρ (hd x hx fun g hg => hxT g hg)

/-- The formula of Theorem 3.2(b) for maps which are related on `A`. -/
private theorem degree_sub_of_related_torus (hT : IsMaximalTorus T) (hA : IsClosed A)
    (hAi : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hd : ∀ x ∉ A, T ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    {O : Set (OrbitType G)} [Fintype O] (hO : O ⊆ range (orbitTypeOf G : M → OrbitType G))
    (hcov : ∀ x ∉ A, orbitTypeOf G x ∈ equalDimensionTypes M (sphere (0 : V) 1) T →
      orbitTypeOf G x ∈ O)
    {K : O → Subgroup G} (hKL : ∀ L, OrbitType.mk (K L) = L.1) (hTK : ∀ L, T ≤ K L)
    (hK : ∀ L, IsPreconnected (fixedSubMulAction (K L) M : Set M))
    (X₀ : NormalMap ρ M T) (X : ∀ L, NormalMap ρ M (K L)) (r : FixedRow ρ M ⊥)
    (r' : FixedRow ρ M T) (hr' : r'.NormalizerConcordant) (Φ Ψ : C(M, sphere (0 : V) 1))
    (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x)
    (h : Related ρ A Ψ Φ) :
    ∃ b : O → ℤ, r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
      alpha X₀ r' * alpha X₀ r * ∑ L, alpha (X L) r' * b L * Cech.eulerChar (G ⧸ K L) ∅ := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := continuousConstSMul_unitSphere hρ
  have hKc (L : O) : IsClosed (K L : Set G) := by
    obtain ⟨x, hx⟩ := hO L.2
    obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp (hx.trans (hKL L).symm)
    rw [← hg, ← stabilizer_smul_eq_stabilizer_map_conj]
    exact TauCeti.isClosed_stabilizer (x := g • x) (continuous_id.smul continuous_const)
  have h₀ : ∀ x ∈ (⊥ : Subgroup G), (1 : G)⁻¹ * x * 1 ∈ T := fun x hx => by
    rw [Subgroup.mem_bot.mp hx]
    simp
  have h₁ : ∀ x ∈ T, (1 : G)⁻¹ * x * 1 ∈ T := fun x hx => by simpa using hx
  have hg (L : O) : ∀ x ∈ T, (1 : G)⁻¹ * x * 1 ∈ K L := fun x hx => by simpa using hTK L hx
  obtain ⟨b, hb⟩ := exists_degree_sub_eq_sum_of_isMaximalTorus hG hM hc (isEquiv_of_smul hρ hΨ)
    (isEquiv_of_smul hρ hΦ) hA hAi h hT r r' hr' X₀.model h₀ h₁
    (fun y hy hyT => nat_bound hρ (hd y hy fun g hg => hyT g hg)) hKc hTK
    (fun L => (X L).model) hK (fun y hy hyT hn => by
      obtain ⟨n, hn, hV⟩ := hn
      have hle : T ≤ stabilizer G y := fun g hg => hyT g hg
      exact ⟨⟨orbitTypeOf G y, hcov y hy ((mem_equalDimensionTypes_iff M _).mpr
        ⟨orbitType_mk_mono hle, ⟨y, rfl⟩, coveringDim_eq_of_nat hρ (hd y hy hle) hn hV⟩)⟩,
        (hKL ⟨orbitTypeOf G y, _⟩).symm⟩) hg
  refine ⟨b, hb.trans ?_⟩
  rw [alpha_eq X₀ r' h₁, alpha_eq X₀ r h₀]
  congr 1
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [alpha_eq (X L) r' (hg L), lemma_3_9_cech hG hT (hKc L) (hTK L)]
  ring

/-- **Theorem 3.2(a)** (p. 50). Let `T` be a torus in the compact Lie group `G`, for example a
maximal torus, such that `dim M^T < dim S^T` or `M^T = ∅`. Any two equivariant maps from `M` to `S`
have the same degree. -/
theorem theorem_3_2_a (hT : IsTorus T)
    (hd : (fixedSubMulAction T M : Set M).Nonempty → coveringDim (fixedSubMulAction T M) <
      coveringDim (fixedSubMulAction T (sphere (0 : V) 1)))
    (r : FixedRow ρ M ⊥) (Φ Ψ : C(M, sphere (0 : V) 1))
    (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) :
    r.deg Φ (isEquiv_of_smul hρ hΦ) = r.deg Ψ (isEquiv_of_smul hρ hΨ) :=
  degree_eq_of_related hρ hG hM hc hT isClosed_empty (fun _ _ h => h.elim)
    (fun x _ hx => hd ⟨x, fun _ hg => hx hg⟩) r Φ Ψ hΦ hΨ
    (related_empty (isEquiv_of_smul hρ hΦ) (isEquiv_of_smul hρ hΨ))

/-- **Theorem 3.2(b)** (p. 50), under the condition `dim M^K ≤ dim S^K` for the isotropy groups `K`
which contain the maximal torus `T`. Suppose that there is a normal map for `T`, and that `M^T` and
`S^T` are connected oriented manifolds of the same positive dimension on which `N(T)` acts
concordantly. Let `K L ≥ T` be a representative of each orbit type `L` in `O_*(M, S, T)`, with a
normal map. There is an integer `a`, which does not depend on the maps, such that for equivariant
maps `Φ` and `Ψ` there are integers `b(K)` with

`deg Φ - deg Ψ = a ∑ α(K, T) b(K) χ(G / K)`,

where the sum is over the orbit types `(K)` in `O_*(M, S, T)`. -/
theorem theorem_3_2_b (hT : IsMaximalTorus T)
    (hd : ∀ x : M, T ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    [Fintype (equalDimensionTypes M (sphere (0 : V) 1) T)]
    {K : equalDimensionTypes M (sphere (0 : V) 1) T → Subgroup G}
    (hKL : ∀ L, OrbitType.mk (K L) = L.1) (hTK : ∀ L, T ≤ K L)
    (hK : ∀ L, IsPreconnected (fixedSubMulAction (K L) M : Set M))
    (X₀ : NormalMap ρ M T) (X : ∀ L, NormalMap ρ M (K L)) (r : FixedRow ρ M ⊥)
    (r' : FixedRow ρ M T) (hr' : r'.NormalizerConcordant) :
    ∃ a : ℤ, ∀ (Φ Ψ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
      (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x),
      ∃ b : equalDimensionTypes M (sphere (0 : V) 1) T → ℤ,
        r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
          a * ∑ L, alpha (X L) r' * b L * Cech.eulerChar (G ⧸ K L) ∅ :=
  ⟨alpha X₀ r' * alpha X₀ r, fun Φ Ψ hΦ hΨ =>
    degree_sub_of_related_torus hρ hG hM hc hT isClosed_empty (fun _ _ h => h.elim)
      (fun x _ => hd x) (O := equalDimensionTypes M (sphere (0 : V) 1) T)
      (fun _ hL => And.left (And.right hL)) (fun _ _ h => h) hKL hTK hK X₀ X r r' hr' Φ Ψ hΦ hΨ
      (related_empty (isEquiv_of_smul hρ hΨ) (isEquiv_of_smul hρ hΦ))⟩

omit hc in
/-- **Theorem 3.2(c)** (p. 50), under the condition `dim M^K ≤ dim S^K` for the isotropy groups
`K ≥ H`. Let the closed subgroup `H` of `G` have maximal rank, that is, let it contain a maximal
torus. For equivariant maps `Φ` and `Ψ` there are integers `b(K i)` with

`deg(Φ | M^H) - deg(Ψ | M^H) = ∑ α(K i, H) b(K i) |N(H, K i)|`,

where the groups `K i` represent the isotropy groups in `O_*(M, S, H)` which contain `H`, up to
conjugation by elements of `N(H)`, as in `corollary_3_4`. -/
theorem theorem_3_2_c {H : Subgroup G} (hH : IsClosed (H : Set G)) (hT : IsMaximalTorus T)
    (hTH : T ≤ H)
    (hd : ∀ x : M, H ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    {ι : Type*} [Fintype ι] {K : ι → Subgroup G} (hKc : ∀ i, IsClosed (K i : Set G))
    (hHK : ∀ i, H ≤ K i) (hK : ∀ i, IsPreconnected (fixedSubMulAction (K i) M : Set M))
    (hcov : ∀ x : M, H ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) =
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) →
        ∃ i, ∃ n ∈ Subgroup.normalizer (H : Set G), stabilizer G (n • x) = K i)
    (X : ∀ i, NormalMap ρ M (K i)) (Φ Ψ : C(M, sphere (0 : V) 1))
    (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) :
    ∃ b : ι → ℤ, ∀ r : FixedRow ρ M H, r.NormalizerConcordant →
      r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
        ∑ i, alpha (X i) r * b i * Nat.card (normalizerCosets H (K i)) :=
  have := remark_3_1_maximalRank hG hT hH hTH
  corollary_3_4 hρ hG hM hH hd hKc hHK hK hcov X Φ Ψ hΦ hΨ

/-- **Corollary 3.5** (p. 50), under the condition `dim M^K ≤ dim S^K` for the isotropy groups `K`
which contain the maximal torus `T`. Let `K L ≥ T` be a representative of each orbit type `L` of
maximal rank in `O_*(M, S)`. The degree of an equivariant map from `M` to `S` is uniquely determined
modulo the greatest common divisor of the Euler characteristics `χ(G / K L)`. If there is no such
orbit type, the greatest common divisor is zero and the degree is uniquely determined.

It is assumed that `dim M^T < dim S^T` or `M^T = ∅`, or that `M^T` and `S^T` are as in
`theorem_3_2_b`. -/
theorem corollary_3_5 (hT : IsMaximalTorus T)
    (hd : ∀ x : M, T ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    [Fintype (equalDimensionTypes M (sphere (0 : V) 1) T)]
    {K : equalDimensionTypes M (sphere (0 : V) 1) T → Subgroup G}
    (hKL : ∀ L, OrbitType.mk (K L) = L.1) (hTK : ∀ L, T ≤ K L)
    (hK : ∀ L, IsPreconnected (fixedSubMulAction (K L) M : Set M))
    (X : ∀ L, NormalMap ρ M (K L)) (r : FixedRow ρ M ⊥)
    (h : ((fixedSubMulAction T M : Set M).Nonempty → coveringDim (fixedSubMulAction T M) <
        coveringDim (fixedSubMulAction T (sphere (0 : V) 1))) ∨
      ∃ r' : FixedRow ρ M T, r'.NormalizerConcordant ∧ Nonempty (NormalMap ρ M T))
    (Φ Ψ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
    (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) :
    r.deg Φ (isEquiv_of_smul hρ hΦ) ≡ r.deg Ψ (isEquiv_of_smul hρ hΨ)
      [ZMOD Finset.univ.gcd fun L => Cech.eulerChar (G ⧸ K L) ∅] := by
  rcases h with h | ⟨r', hr', ⟨X₀⟩⟩
  · rw [theorem_3_2_a hρ hG hM hc hT.isTorus h r Φ Ψ hΦ hΨ]
  · obtain ⟨a, ha⟩ := theorem_3_2_b hρ hG hM hc hT hd hKL hTK hK X₀ X r r' hr'
    obtain ⟨b, hb⟩ := ha Φ Ψ hΦ hΨ
    refine (Int.modEq_iff_dvd.mpr ?_).symm
    rw [hb]
    exact Dvd.dvd.mul_left (Finset.dvd_sum fun L hL => Dvd.dvd.mul_left (Finset.gcd_dvd hL) _) _

/-- **Corollary 3.5, the case of uniqueness** (p. 50), in the situation of `corollary_3_5`. If no
orbit type of maximal rank belongs to `O_*(M, S)`, in particular if no isotropy group has maximal
rank, any two equivariant maps from `M` to `S` have the same degree. -/
theorem corollary_3_5_unique (hT : IsMaximalTorus T)
    (hd : ∀ x : M, T ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    (he : equalDimensionTypes M (sphere (0 : V) 1) T = ∅) (r : FixedRow ρ M ⊥)
    (h : ((fixedSubMulAction T M : Set M).Nonempty → coveringDim (fixedSubMulAction T M) <
        coveringDim (fixedSubMulAction T (sphere (0 : V) 1))) ∨
      ∃ r' : FixedRow ρ M T, r'.NormalizerConcordant ∧ Nonempty (NormalMap ρ M T))
    (Φ Ψ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
    (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) :
    r.deg Φ (isEquiv_of_smul hρ hΦ) = r.deg Ψ (isEquiv_of_smul hρ hΨ) := by
  have : IsEmpty (equalDimensionTypes M (sphere (0 : V) 1) T) := isEmpty_coe_sort.mpr he
  let : Fintype (equalDimensionTypes M (sphere (0 : V) 1) T) := Fintype.ofIsEmpty
  have h := corollary_3_5 hρ hG hM hc hT hd (K := fun _ => ⊤) (fun L => isEmptyElim L)
    (fun L => isEmptyElim L) (fun L => isEmptyElim L) (fun L => isEmptyElim L) r h Φ Ψ hΦ hΨ
  rwa [Finset.univ_eq_empty, Finset.gcd_empty, Int.modEq_zero_iff] at h

/-! ### Theorem 3.2′ -/

include hρ in
omit hG hM [T2Space M] [CompactSpace M] in
/-- An equivariant homotopy over `A` relates the maps on `A`. -/
private theorem related_of_homotopicOn [T2Space M] [CompactSpace M] [IsTopologicalGroup G]
    (hA : IsClosed A) (hAi : ∀ g : G, ∀ x ∈ A, g • x ∈ A) {Φ Ψ : C(M, sphere (0 : V) 1)}
    (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x)
    (h : EquivariantlyHomotopicOver hAi Φ Ψ) : Related ρ A Φ Ψ := by
  obtain ⟨F, hF, h₀, h₁⟩ := h
  exact related_of_homotopy hc (isEquiv_of_smul hρ hΦ) (isEquiv_of_smul hρ hΨ) hA hAi F
    (fun _ _ _ => by rw [hF, hρ]) h₀ h₁

/-- **Theorem 3.2′(a)** (p. 54). Let `T` be a torus in the compact Lie group `G`, for example a
maximal torus, and let `Φ` and `Ψ` be equivariantly homotopic over the closed invariant set `A`. If
`M^T ⊆ A` or `dim M^T < dim S^T`, the maps `Φ` and `Ψ` have the same degree. -/
theorem theorem_3_2'_a (hT : IsTorus T) (hA : IsClosed A) (hAi : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hd : (fixedSubMulAction T M : Set M) ⊆ A ∨ coveringDim (fixedSubMulAction T M) <
      coveringDim (fixedSubMulAction T (sphere (0 : V) 1)))
    (r : FixedRow ρ M ⊥) (Φ Ψ : C(M, sphere (0 : V) 1))
    (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x)
    (h : EquivariantlyHomotopicOver hAi Φ Ψ) :
    r.deg Φ (isEquiv_of_smul hρ hΦ) = r.deg Ψ (isEquiv_of_smul hρ hΨ) :=
  have := hG.isTopologicalGroup
  degree_eq_of_related hρ hG hM hc hT hA hAi
    (fun _ hx hxT => hd.resolve_left fun hs => hx (hs fun _ hg => hxT hg)) r Φ Ψ hΦ hΨ
    (related_of_homotopicOn hρ hc hA hAi hΦ hΨ h)

/-- **Theorem 3.2′(b)** (p. 54), under the condition `dim M^K ≤ dim S^K` for the isotropy groups `K`
of points outside `A` which contain the maximal torus `T`. The formula of `theorem_3_2_b` holds for
maps which are equivariantly homotopic over the closed invariant set `A`, with the sum over the
orbit types in `O_*(M \ A, S, T)`. -/
theorem theorem_3_2'_b (hT : IsMaximalTorus T) (hA : IsClosed A)
    (hAi : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hd : ∀ x ∉ A, T ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    [Fintype (equalDimensionTypesOff M (sphere (0 : V) 1) A T)]
    {K : equalDimensionTypesOff M (sphere (0 : V) 1) A T → Subgroup G}
    (hKL : ∀ L, OrbitType.mk (K L) = L.1) (hTK : ∀ L, T ≤ K L)
    (hK : ∀ L, IsPreconnected (fixedSubMulAction (K L) M : Set M))
    (X₀ : NormalMap ρ M T) (X : ∀ L, NormalMap ρ M (K L)) (r : FixedRow ρ M ⊥)
    (r' : FixedRow ρ M T) (hr' : r'.NormalizerConcordant) :
    ∃ a : ℤ, ∀ (Φ Ψ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
      (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x), EquivariantlyHomotopicOver hAi Ψ Φ →
      ∃ b : equalDimensionTypesOff M (sphere (0 : V) 1) A T → ℤ,
        r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
          a * ∑ L, alpha (X L) r' * b L * Cech.eulerChar (G ⧸ K L) ∅ :=
  have := hG.isTopologicalGroup
  ⟨alpha X₀ r' * alpha X₀ r, fun Φ Ψ hΦ hΨ h =>
    degree_sub_of_related_torus hρ hG hM hc hT hA hAi hd
      (O := equalDimensionTypesOff M (sphere (0 : V) 1) A T)
      (fun _ hL => And.left (And.right (And.left hL))) (fun x hx h => ⟨h, ⟨x, hx, rfl⟩⟩)
      hKL hTK hK X₀ X r r' hr' Φ Ψ hΦ hΨ
      (related_of_homotopicOn hρ hc hA hAi hΨ hΦ h)⟩

/-- **Theorem 3.2′(c)** (p. 54), under the condition `dim M^K ≤ dim S^K` for the isotropy groups
`K ≥ H` of points outside `A`. The formula of `theorem_3_2_c` holds for maps which are equivariantly
homotopic over the closed invariant set `A`, where the groups `K i` represent the isotropy groups of
the points outside `A`. -/
theorem theorem_3_2'_c {H : Subgroup G} (hH : IsClosed (H : Set G)) (hT : IsMaximalTorus T)
    (hTH : T ≤ H) (hA : IsClosed A) (hAi : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hd : ∀ x ∉ A, H ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    {ι : Type*} [Fintype ι] {K : ι → Subgroup G} (hKc : ∀ i, IsClosed (K i : Set G))
    (hHK : ∀ i, H ≤ K i) (hK : ∀ i, IsPreconnected (fixedSubMulAction (K i) M : Set M))
    (hcov : ∀ x ∉ A, H ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) =
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) →
        ∃ i, ∃ n ∈ Subgroup.normalizer (H : Set G), stabilizer G (n • x) = K i)
    (X : ∀ i, NormalMap ρ M (K i)) (Φ Ψ : C(M, sphere (0 : V) 1))
    (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x)
    (h : EquivariantlyHomotopicOver hAi Ψ Φ) :
    ∃ b : ι → ℤ, ∀ r : FixedRow ρ M H, r.NormalizerConcordant →
      r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
        ∑ i, alpha (X i) r * b i * Nat.card (normalizerCosets H (K i)) :=
  have := hG.isTopologicalGroup
  have := remark_3_1_maximalRank hG hT hH hTH
  degree_sub_of_related hρ hG hM hH hA hAi hd hKc hHK hK hcov X Φ Ψ hΦ hΨ
    (related_of_homotopicOn hρ hc hA hAi hΨ hΦ h)

end MaximalTorus

end KushkuleyBalanov
