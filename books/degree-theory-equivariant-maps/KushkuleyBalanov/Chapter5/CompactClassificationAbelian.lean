module

public import KushkuleyBalanov.Chapter3.RelativeCorollaries
public import KushkuleyBalanov.Chapter5.AbelianClassification
public import KushkuleyBalanov.Chapter5.CompactClassification
public import TopComb.Index.OrbitDegreeRelative.NilpotentCondition

/-!
# Chapter 5, Corollary 5.4 for compact abelian Lie groups

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
pp. 109–110. Let a compact abelian Lie group `A` act on a closed manifold `M` and orthogonally on
`V`, let `S` be the unit sphere of `V`, and let `S` have a fixed point `y` of `A`. Let `T` be a
closed subgroup of `A` with finite quotient, for example the maximal torus of `A`. Suppose that
`dim M^J ≤ dim S^J + dim W(J)` for the isotropy groups `J` of the points of `M`, and that the orbit
types in `O_**(M, S, T)` form a chain `H 0 > H 1 > … > H n`.

* `corollary_5_4_lie`, parts (a) and (b): there are integers `a l = α(H l, H (l + 1))`, which do not
  depend on the maps, such that the degrees of the equivariant maps `Φ : M → S` on the sets
  `M^{H i}` are the numbers `∑_{j ≤ i} a j ⋯ a (i - 1) b j |A / H j|`, for all families of integers
  `b j`. The numbers `a l` are unique modulo `|H l / H (l + 1)|`.
* `corollary_5_4_c_lie`, part (c): if `dim M^J < dim S^J + dim W(J)` for the isotropy groups `J`
  outside the chain, `Φ` is equivariantly homotopic to the constant map with the value `y` if and
  only if all `b j` are zero.

For finite groups see `KushkuleyBalanov.corollary_5_4` and `KushkuleyBalanov.corollary_5_4_c`.

## The form of the statements

*Orbit types.* The groups `J ≥ T` have finite index in `A`, so the condition of the corollary gives
`dim M^J ≤ dim S^J` for them, and `O_**(M, S, T)` consists of the orbit types `(J) ≥ (T)` of `M`
with `dim M^J = dim S^J`, as in `theorem_5_5_b_lie`.

*Parts (a) and (b).* The assumptions on the chain are those of `corollary_3_10_compact`. The proof
applies the case of finite groups to the action of `A / T` on `M^T` and `V^T`, and extends the maps
from `M^T` to `M` by `theorem_5_5_a_lie`. The integers `a l` can be chosen independently of the
given family `b`.

*Part (c).* The fixed sets `M^J` are connected for all isotropy groups `J` of `M`, and the spheres
`S^J` have positive dimension for those with finite Weyl group, as in `theorem_5_5_d_lie`. The
condition (5.25) holds for abelian groups, as stated in the book, see
`TopComb.OrbitDegree.lieTopDegreeCondition_of_isNilpotent`. The groups `J` outside the chain with
finite Weyl group need not contain `T`.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Module Metric MulAction TauCeti TopComb TopComb.OrbitDegree
open TopComb.OrbitDegreeCompact

namespace KushkuleyBalanov

variable {A : Type} [CommGroup A] [TopologicalSpace A] [CompactSpace A]
  {M V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction A M]
  [ContinuousSMul A M] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : A →* (V ≃ₗᵢ[ℝ] V)} [MulAction A (sphere (0 : V) 1)] {T : Subgroup A}

omit [TopologicalSpace A] [CompactSpace A] in
/-- A subgroup which contains a subgroup `T` with finite Weyl group in a commutative group has
finite index. -/
theorem index_ne_zero_of_finite_weylGroup [Finite (WeylGroup T)] {J : Subgroup A} (h : T ≤ J) :
    J.index ≠ 0 := by
  have h₁ : T.relIndex (Subgroup.normalizer (T : Set A)) ≠ 0 :=
    (Nat.card_pos (α := WeylGroup T)).ne'
  rw [Subgroup.normalizer_eq_top, Subgroup.relIndex_top_right] at h₁
  exact fun h₂ => h₁ (Nat.eq_zero_of_zero_dvd (h₂ ▸ Subgroup.index_dvd_of_le h))

omit [TopologicalSpace A] [CompactSpace A] in
/-- A subgroup which contains a subgroup `T` with finite Weyl group in a commutative group has a
finite Weyl group. -/
theorem finite_weylGroup_of_le [Finite (WeylGroup T)] {J : Subgroup A} (h : T ≤ J) :
    Finite (WeylGroup J) := by
  refine Nat.finite_of_card_ne_zero ?_
  change J.relIndex (Subgroup.normalizer (J : Set A)) ≠ 0
  rw [Subgroup.normalizer_eq_top, Subgroup.relIndex_top_right]
  exact index_ne_zero_of_finite_weylGroup h

/-- **Corollary 5.4(a), (b)** (p. 109) for compact abelian Lie groups. Let the compact abelian Lie
group `A` act locally smoothly on the closed manifold `M` and orthogonally on the unit sphere `S` of
`V`, and let `y` be a point of `S` which is fixed by `A`. Let `T` be a closed subgroup of `A` with
finite quotient, for example the maximal torus. Let `dim M^J ≤ dim S^J + dim W(J)` for the isotropy
groups `J` of the points of `M`. Let the orbit types in `O_**(M, S, T)` be those of a chain of
subgroups `H 0 > H 1 > … > H n` as in `corollary_3_10_compact`. There are integers
`a 0, …, a (n - 1)`, which depend only on the actions, such that

(a) for each equivariant map `Φ : M → S` there are integers `b 0, …, b n` with

`deg(Φ | M^{H i}) = ∑_{j ≤ i} a j ⋯ a (i - 1) b j |A / H j|` for all `i`;

(b) for all integers `b 0, …, b n` there is an equivariant map `Φ : M → S` with these degrees.

The number `a l` is unique modulo `|H l / H (l + 1)|` as in `corollary_3_10_compact`. -/
theorem corollary_5_4_lie (hA : TopologicalGroup.IsFiniteDimRealLieGroup A)
    (hρ : ∀ (g : A) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
    (hρc : Continuous fun p : A × V => ρ p.1 p.2) (hM : IsLocallySmooth A M)
    {y : sphere (0 : V) 1} (hy : ∀ g : A, g • y = y) (hT : IsClosed (T : Set A))
    [Finite (WeylGroup T)]
    (hd : ∀ x : M, coveringDim (fixedSubMulAction (stabilizer A x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer A x) (sphere (0 : V) 1)) +
        coveringDim (WeylGroup (stabilizer A x)))
    {n : ℕ} (H : Fin (n + 1) → Subgroup A) (hH : StrictAnti H)
    (hO : equalDimensionTypes M (sphere (0 : V) 1) T = range fun j => OrbitType.mk (H j))
    (hcmp : ∀ j, ComparableIsotropyAbove M (sphere (0 : V) 1) T (H j) (H 0))
    (r : ∀ i, FixedRow ρ M (H i)) (hr : ∀ i, (r i).NormalizerConcordant) :
    ∃ a : Fin n → ℤ,
      (∀ (Φ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : A) x, Φ (g • x) = g • Φ x),
        ∃ b : Fin (n + 1) → ℤ, ∀ i, (r i).deg Φ (isEquiv_of_smul hρ hΦ) =
          ∑ j with j ≤ i, (∏ l : Fin n with j ≤ l.castSucc ∧ l.castSucc < i, a l) * b j *
            (H j).index) ∧
      (∀ b : Fin (n + 1) → ℤ, ∃ (Φ : C(M, sphere (0 : V) 1))
        (hΦ : ∀ (g : A) x, Φ (g • x) = g • Φ x), ∀ i, (r i).deg Φ (isEquiv_of_smul hρ hΦ) =
          ∑ j with j ≤ i, (∏ l : Fin n with j ≤ l.castSucc ∧ l.castSucc < i, a l) * b j *
            (H j).index) ∧
      ∀ (l : Fin n) (X : NormalMap ρ M (H l.castSucc)),
        a l ≡ alpha X (r l.castSucc) * alpha X (r l.succ)
          [ZMOD (H l.succ).relIndex (H l.castSucc)] := by
  have := hA.isTopologicalGroup
  have := continuousConstSMul_unitSphere hρ
  let _ := weylCommGroup T
  have hloc := isLocallyLinear_weyl hA hM hT
  have : CompactSpace (fixedSubMulAction T M) :=
    isCompact_iff_compactSpace.mp (isClosed_fixedSet T).isCompact
  let _ := sphereAction (weylIsometry T ρ)
  have := continuousConstSMul_unitSphere (ρ := weylIsometry T ρ) fun _ _ => rfl
  have hTH (j : Fin (n + 1)) : T ≤ H j := by
    have h₁ : OrbitType.mk (H j) ∈ equalDimensionTypes M (sphere (0 : V) 1) T :=
      hO ▸ mem_range_self j
    obtain ⟨g, hg⟩ := orbitType_mk_le_mk_iff.mp ((mem_equalDimensionTypes_iff M _).mp h₁).1
    exact fun t ht => hg ⟨t, ht, by simp⟩
  have hK (j : Fin (n + 1)) (g : A) : g ∈ H j ↔ g ∈ weylPreimage T ((H j).map (weylHom T)) := by
    rw [weylPreimage_eq_comap, comap_map_weylHom T (hTH j)]
  have hOL : equalDimensionTypes (fixedSubMulAction T M) (sphere (0 : fixedVec ρ T) 1)
      (⊥ : Subgroup (WeylGroup T)) = range fun j => OrbitType.mk ((H j).map (weylHom T)) := by
    ext L
    obtain ⟨L, rfl⟩ : ∃ L', OrbitType.mk L' = L := ⟨L.out, OrbitType.mk_out L⟩
    have h₁ := mem_equalDimensionTypesOff_weyl hρ (M := M) (B := ∅) (L := L)
    rw [preimage_empty, equalDimensionTypesOff_empty, equalDimensionTypesOff_empty] at h₁
    rw [h₁, hO]
    refine exists_congr fun j => ⟨fun h => ?_, fun h => ?_⟩
    · have h₂ := orbitType_mk_injective_of_commGroup h
      exact congrArg _ (Subgroup.comap_injective (weylHom_surjective T)
        ((comap_map_weylHom T (hTH j)).trans h₂))
    · have h₂ := orbitType_mk_injective_of_commGroup h
      exact congrArg _ ((comap_map_weylHom T (hTH j)).symm.trans (congrArg _ h₂))
  have hyT : (y : V) ∈ fixedVec ρ T := fun g _ => by rw [← hρ, hy]
  let y' : sphere (0 : fixedVec ρ T) 1 :=
    ⟨⟨y, hyT⟩, mem_sphere_zero_iff_norm.mpr (norm_eq_of_mem_sphere y)⟩
  have hy' (γ : WeylGroup T) : γ • y' = y' := by
    obtain ⟨g, rfl⟩ := weylHom_surjective T γ
    exact Subtype.ext (Subtype.ext ((hρ g y).symm.trans (congrArg Subtype.val (hy g))))
  obtain ⟨a, h₁, h₂, h₃⟩ := corollary_5_4 (A := WeylGroup T) (M := fixedSubMulAction T M)
    (V := fixedVec ρ T) (ρ := weylIsometry T ρ) (fun _ _ => rfl) hloc hy' (fun x => by
      rw [coveringDim_weylFix, coveringDim_weylSphere hρ, comap_weylHom_stabilizer]
      have hTx : T ≤ stabilizer A (x : M) := fun g hg => x.2 g hg
      have := finite_weylGroup_of_le hTx
      have h := hd x
      rwa [show coveringDim (WeylGroup (stabilizer A (x : M))) = 0 from
        coveringDim_normalizerQuotient_eq_zero (TauCeti.isClosed_stabilizer (x := (x : M))
          (continuous_id.smul continuous_const)), add_zero] at h)
    (fun j => (H j).map (weylHom T)) (strictAnti_map_weylHom hH hTH) hOL
    (fun j x hx => comparableIsotropyOff_weyl hρ (B := ∅) (hTH j) (hTH 0)
      (fun x _ => hcmp j x) x (notMem_empty _) bot_le hx) (fun i => weylRow (r i) (hK i))
    fun i => weylRow_normalizerConcordant_of_commGroup (r i) (hr i) (hK i)
  refine ⟨a, fun Φ hΦ => ?_, fun b => ?_, fun l X => ?_⟩
  · obtain ⟨b, hb⟩ := h₁ (fixedMap T Φ (isEquiv_of_smul hρ hΦ)) fun γ x =>
      Subtype.ext (isEquiv_fixedMap (isEquiv_of_smul hρ hΦ) γ x)
    refine ⟨b, fun i => ?_⟩
    rw [← weylRow_deg (r i) (hK i) (isEquiv_of_smul hρ hΦ)]
    refine (hb i).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [index_map_weylHom (hTH j)]
  · obtain ⟨Φ₀, hΦ₀, hb⟩ := h₂ b
    -- the extension of the map from `M ^ T` to `M`
    have hAi : ∀ g : A, ∀ x ∈ (fixedSubMulAction T M : Set M), g • x ∈
        (fixedSubMulAction T M : Set M) := fun g x hx k hk => by
      rw [smul_smul, mul_comm, ← smul_smul, hx k hk]
    let f : C((fixedSubMulAction T M : Set M), sphere (0 : V) 1) :=
      ⟨fun x => ⟨((Φ₀ x : fixedVec ρ T) : V),
        mem_sphere_zero_iff_norm.mpr (norm_eq_of_mem_sphere (Φ₀ x))⟩, by fun_prop⟩
    obtain ⟨Φ, hΦ, hf⟩ := theorem_5_5_a_lie hρ hA hM hρc (isClosed_fixedSet T) hAi
      (fun x _ => hd x) f fun g x => Subtype.ext (by
        rw [hρ]
        exact congrArg (fun z : sphere (0 : fixedVec ρ T) 1 => ((z : fixedVec ρ T) : V))
          (hΦ₀ (weylHom T g) x))
    refine ⟨Φ, hΦ, fun i => ?_⟩
    have h₄ : fixedMap T Φ (isEquiv_of_smul hρ hΦ) = Φ₀ := ContinuousMap.ext fun x =>
      Subtype.ext (Subtype.ext (congrArg (fun z : sphere (0 : V) 1 => (z : V)) (hf x)))
    rw [← weylRow_deg (r i) (hK i) (isEquiv_of_smul hρ hΦ)]
    simp only [h₄]
    refine (hb i).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [index_map_weylHom (hTH j)]
  · obtain ⟨X', hX'⟩ := exists_normalMap_weyl (hK l.castSucc) X
    have hm := hH.antitone (Fin.castSucc_lt_succ (i := l)).le
    have h₄ := h₃ l X'
    rw [hX' _ _ (hK l.castSucc) _ le_rfl le_rfl, hX' _ _ (hK l.succ) _ hm (Subgroup.map_mono hm),
      relIndex_map_weylHom (hTH l.succ)] at h₄
    exact h₄

/-- **Corollary 5.4(c)** (pp. 109–110) for compact abelian Lie groups. Let the compact abelian Lie
group `A` act locally smoothly on the closed manifold `M` and orthogonally on the unit sphere `S` of
`V`, let `y` be a point of `S` which is fixed by `A`, and let `T` be a subgroup of `A` with finite
quotient, for example the maximal torus. Let the orbit types in `O_**(M, S, T)` be those of a chain
of subgroups `H 0 > H 1 > … > H n`, and let `dim M^J < dim S^J + dim W(J)` for the isotropy groups
`J` of the points of `M` which do not belong to the chain. Let all fixed sets `M^{H i}` and
`S^{H i}` be connected oriented manifolds of the same positive dimension, with orientations which
are concordant with the action of `A`. Let the fixed sets `M^J` be connected for the isotropy groups
`J` of the points of `M`, and let the spheres `S^J` have positive dimension for those with finite
`W(J)`. Let `Φ : M → S` be an equivariant map, and let `b 0, …, b n` be integers with

`deg(Φ | M^{H i}) = ∑_{j ≤ i} a j ⋯ a (i - 1) b j |A / H j|` for all `i`.

Then `Φ` is equivariantly homotopic to the constant map with the value `y` if and only if `b j = 0`
for all `j`. The manifold `M` has an equivariant cell structure `K`. -/
theorem corollary_5_4_c_lie [ContinuousSMul A (sphere (0 : V) 1)]
    (hA : TopologicalGroup.IsFiniteDimRealLieGroup A)
    (hρ : ∀ (g : A) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
    (K : RelGCWComplex.{0, 0} A (univ : Set M) ∅) (hM : IsLocallySmooth A M)
    {y : sphere (0 : V) 1} (hy : ∀ g : A, g • y = y) [Finite (WeylGroup T)]
    {n : ℕ} (H : Fin (n + 1) → Subgroup A) (hH : StrictAnti H)
    (hO : equalDimensionTypes M (sphere (0 : V) 1) T = range fun j => OrbitType.mk (H j))
    (hd : ∀ x : M, (∀ j, stabilizer A x ≠ H j) →
      coveringDim (fixedSubMulAction (stabilizer A x) M) <
        coveringDim (fixedSubMulAction (stabilizer A x) (sphere (0 : V) 1)) +
          coveringDim (WeylGroup (stabilizer A x)))
    (hconn : ∀ x : M, IsPreconnected (fixedSubMulAction (stabilizer A x) M : Set M))
    (h2 : ∀ x : M, Finite (WeylGroup (stabilizer A x)) →
      2 ≤ finrank ℝ (fixedVec ρ (stabilizer A x)))
    (r : ∀ i, FixedRow ρ M (H i)) (hr : ∀ i, (r i).NormalizerConcordant) (a : Fin n → ℤ)
    (Φ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : A) x, Φ (g • x) = g • Φ x) (b : Fin (n + 1) → ℤ)
    (hb : ∀ i, (r i).deg Φ (isEquiv_of_smul hρ hΦ) =
      ∑ j with j ≤ i, (∏ l : Fin n with j ≤ l.castSucc ∧ l.castSucc < i, a l) * b j *
        (H j).index) :
    IsGHomotopic A Φ (ContinuousMap.const M y) ↔ ∀ j, b j = 0 := by
  have := hA.isTopologicalGroup
  have := hA.t2Space
  let Ψ : GMap A M (sphere (0 : V) 1) := ⟨ContinuousMap.const M y, fun g _ => (hy g).symm⟩
  let Φ' : GMap A M (sphere (0 : V) 1) := ⟨Φ, hΦ⟩
  -- the groups of the chain
  have hHO (j : Fin (n + 1)) := (mem_equalDimensionTypes_iff M (sphere (0 : V) 1)).mp
    (hO ▸ mem_range_self (f := fun j => OrbitType.mk (H j)) j)
  have hTH (j : Fin (n + 1)) : T ≤ H j := by
    obtain ⟨g, hg⟩ := orbitType_mk_le_mk_iff.mp (hHO j).1
    exact fun t ht => hg ⟨t, ht, by simp⟩
  have hW (j : Fin (n + 1)) : Finite (WeylGroup (H j)) := finite_weylGroup_of_le (hTH j)
  have h2' : ∀ L ∈ isotropyTypesOff A (∅ : Set M), Finite (NormalizerQuotient L) →
      2 ≤ finrank ℝ (fixedVec ρ L) := by
    rintro _ ⟨x, -, rfl⟩
    exact h2 x
  have hS (L : Subgroup A) (hL : L ∈ isotropyTypesOff A (∅ : Set M))
      (hW : Finite (NormalizerQuotient L)) : coveringDim (fixedSubMulAction L (sphere (0 : V) 1)) =
        (finrank ℝ (fixedVec ρ L) - 1 : ℕ) :=
    coveringDim_fixedSphere hρ (Nat.sub_add_cancel ((h2' L hL hW).trans' one_le_two)).symm
  have hF (L : Subgroup A) : coveringDim (fixedPoints L M) = coveringDim (fixedSubMulAction L M) :=
    (fixedPointsEquivFixedSubMulAction M L).coveringDim_congr
  -- the strict inequality for the other groups with finite Weyl group
  have hlt (L : Subgroup A) (hL : L ∈ isotropyTypesOff A (∅ : Set M))
      (hW : Finite (NormalizerQuotient L)) (h : ∀ j, L ≠ H j) :
      coveringDim (fixedPoints L M) < (finrank ℝ (fixedVec ρ L) - 1 : ℕ) := by
    rw [hF, ← hS L hL hW]
    obtain ⟨x, -, rfl⟩ := hL
    have h₁ := hd x h
    rwa [show coveringDim (WeylGroup (stabilizer A x)) = 0 from
      coveringDim_normalizerQuotient_eq_zero (TauCeti.isClosed_stabilizer (x := x)
        (continuous_id.smul continuous_const)), add_zero] at h₁
  have hchain (L : Subgroup A) (hL : L ∈ isotropyTypesOff A (∅ : Set M))
      (hW : Finite (NormalizerQuotient L))
      (h : coveringDim (fixedPoints L M) = (finrank ℝ (fixedVec ρ L) - 1 : ℕ)) :
      ∃ j, H j = L := by
    by_contra! hc
    exact (hlt L hL hW fun j => (hc j).symm).ne h
  let R (L : Subgroup A) (hL : L ∈ isotropyTypesOff A (∅ : Set M))
      (hW : Finite (NormalizerQuotient L))
      (h : coveringDim (fixedPoints L M) = (finrank ℝ (fixedVec ρ L) - 1 : ℕ)) :
      FixedRow ρ M L := (hchain L hL hW h).choose_spec ▸ r (hchain L hL hW h).choose
  have hR {L L' : Subgroup A} (e : L = L') (s : FixedRow ρ M L) : ((e ▸ s : FixedRow ρ M L').mapDeg
      hρ (Φ'.fixed L') = (e ▸ s : FixedRow ρ M L').mapDeg hρ (Ψ.fixed L')) ↔
        s.deg Φ (isEquiv_of_smul hρ hΦ) = 0 := by
    subst e
    exact (Eq.congr_right (s.deg_const y (isEquiv_of_smul hρ Ψ.2))).trans Iff.rfl
  have key := isGHomotopic_iff_deg_eq_of_lie (f₁ := Φ') (f₂ := Ψ) hA hM hρ K isClosed_empty
    (fun _ _ h => h.elim) (by rintro _ ⟨x, -, rfl⟩; exact hconn x) h2'
    (fun L hL hW => by
      by_cases h : ∃ j, H j = L
      · obtain ⟨j, rfl⟩ := h
        rw [hF, ← hS _ hL hW]
        exact (hHO j).2.2.le
      · push Not at h
        exact (hlt L hL hW fun j => (h j).symm).le)
    (fun L hL hW' => by
      rw [hF]
      obtain ⟨x, -, rfl⟩ := hL
      refine hd x fun j hj => ?_
      have h := hW j
      rw [← hj] at h
      exact not_finite_iff_infinite.mpr hW' h) R
    (fun L hL hW h => by
      obtain ⟨j, rfl⟩ := hchain L hL hW h
      exact lieTopDegreeCondition_of_isNilpotent hA hρ K hM (r j) (hr j))
    (fun _ h => h.elim)
  refine key.trans ?_
  have h₁ : (∀ i, (r i).deg Φ (isEquiv_of_smul hρ hΦ) = 0) ↔ ∀ j, b j = 0 := by
    have h₂ := forall_sum_mul_eq_zero_iff (ι := (Fin (n + 1))ᵒᵈ)
      (fun j i => if j.ofDual ≤ i.ofDual then
        (∏ l : Fin n with j.ofDual ≤ l.castSucc ∧ l.castSucc < i.ofDual, a l) *
          ((H j.ofDual).index : ℤ) else 0)
      (fun j i h => by
        by_contra h₃
        exact h (ite_eq_right h₃)) (fun j => by
        rw [ite_eq_left le_rfl, Finset.filter_false_of_mem fun l _ h => (h.1.trans_lt h.2).false,
          Finset.prod_empty, one_mul]
        exact_mod_cast index_ne_zero_of_finite_weylGroup (hTH j.ofDual)) (fun j => b j.ofDual)
    refine Iff.trans (forall_congr' fun i => ?_) h₂
    rw [hb i, Finset.sum_filter]
    refine Eq.congr_left (Finset.sum_congr rfl fun j _ => ?_)
    change (if j ≤ i then (∏ l : Fin n with j ≤ l.castSucc ∧ l.castSucc < i, a l) * b j *
      ((H j).index : ℤ) else 0) = b j * (if j ≤ i then
        (∏ l : Fin n with j ≤ l.castSucc ∧ l.castSucc < i, a l) * ((H j).index : ℤ) else 0)
    split_ifs
    · ring
    · rw [mul_zero]
  rw [← h₁]
  constructor
  · intro h i
    obtain ⟨-, ⟨x, hx⟩, hdim⟩ := hHO i
    have hL : H i ∈ isotropyTypesOff A (∅ : Set M) := ⟨x, notMem_empty x, hx⟩
    have hdim' : coveringDim (fixedPoints (H i) M) =
        (finrank ℝ (fixedVec ρ (H i)) - 1 : ℕ) := by rw [hF, hdim, hS _ hL (hW i)]
    have h₃ := (hR _ _).mp (h (H i) hL (hW i) hdim')
    have h₄ : (hchain (H i) hL (hW i) hdim').choose = i :=
      hH.injective (hchain (H i) hL (hW i) hdim').choose_spec
    rwa [h₄] at h₃
  · intro h L hL hW h'
    exact (hR _ _).mpr (h _)

end KushkuleyBalanov
