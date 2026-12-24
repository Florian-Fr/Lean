module

public import TopComb.Smith.TopVanishing
public import TopComb.Smith.VertexOrder
public import TopComb.Cech.ExercisesIIIFiniteGeneration

/-!
# Finite generation of the integral homology of orbit complexes

Bredon, *Introduction to Compact Transformation Groups*, Exercise III.1 (p. 166): if `K` is a
finite-dimensional regular `G`-complex, `G` finite, and `H(K; ℤ)` is finitely generated, then
`H(K/G; ℤ)` is finitely generated (`Smith.module_finite_quotient_homology_int`, for pairs
`(K, L)` with `L` an invariant subcomplex). Since `K` is finite-dimensional, `H_i(K, L; ℤ) = 0`
above the dimension, so `H(K, L; ℤ)` is finitely generated iff every `H_i(K, L; ℤ)` is.

* `H(K, L; 𝔽_q)` has finite total rank for every prime `q`, by the coefficient sequences
  (`Smith.tsum_rankENat_relHomology_lt_top_of_int`).
* For `G` of prime order `p`, `H(K/G, L/G; 𝔽_p)` has finite total rank by Theorem III.4.3; for
  `p`-groups by induction on the order; for finite groups through a Sylow `p`-subgroup and (2.6)
  (`Smith.tsum_rankENat_quotient_lt_top`).
* The `q`-torsion of `H_i(K/G, L/G; ℤ)` is the image of the connecting map of
  `H_{i+1}(K/G, L/G; 𝔽_q)`, a finite group, and `|G| H_i(K/G, L/G; ℤ)` lies in the image of
  `π_*`, since `π_* μ_* = |G|` (2.2); then `Cech.module_finite_of_fg_ker_smul`.
-/

@[expose] public section

noncomputable section

open Finset Finsupp CategoryTheory CategoryTheory.Limits TauCeti AbstractSimplicialComplex

namespace TopComb.Smith

universe u v

section ModRank

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} (q : ℕ) [Fact q.Prime]

omit [Fact q.Prime] in
/-- Multiplication by `q` on the homology of the coefficient sequence. -/
theorem homologyMap_coefficientShortComplex_f (n : ℕ)
    (x : (relChainComplex K L ℤ).homology n) :
    (HomologicalComplex.homologyMap (coefficientShortComplex K L q).f n).hom x = q • x := by
  have hmap : HomologicalComplex.homologyMap (q • 𝟙 (relChainComplex K L ℤ)) n = q • 𝟙 _ := by
    change (HomologicalComplex.homologyFunctor _ _ n).map (q • 𝟙 _) = _
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    rfl
  change (HomologicalComplex.homologyMap (q • 𝟙 (relChainComplex K L ℤ)) n).hom x = _
  rw [hmap]
  rfl

/-- **Finite mod `q` homology from finitely generated integral homology**: if `H_n(K, L; ℤ)` and
`H_{n-1}(K, L; ℤ)` are finitely generated, then `H_n(K, L; 𝔽_q)` is finite-dimensional. -/
theorem rankENat_relHomology_lt_top_of_int
    (hf : ∀ i, Module.Finite ℤ ((relChainComplex K L ℤ).homology i)) (n : ℕ) :
    rankENat (ZMod q) ((relChainComplex K L (ZMod q)).homology n) < ⊤ := by
  have hse := coefficientShortComplex_shortExact (K := K) (L := L) q
  have : Module.Finite ℤ ((modPChainComplex K L q).homology n) := by
    rcases n with _ | m
    · have : Epi ((coefficientShortComplex K L q).g.f 0) :=
        (ModuleCat.epi_iff_surjective _).mpr (reduction_surjective q 0)
      have hepi : Epi (HomologicalComplex.homologyMap (coefficientShortComplex K L q).g 0) :=
        HomologicalComplex.epi_homologyMap_of_epi_of_not_rel _ 0
          (by simp only [ComplexShape.down_Rel]; omega)
      have : Module.Finite ℤ ((coefficientShortComplex K L q).X₂.homology 0) := hf 0
      exact Module.Finite.of_surjective _ ((ModuleCat.epi_iff_surjective _).mp hepi)
    · have : Module.Finite ℤ ((coefficientShortComplex K L q).X₂.homology (m + 1)) := hf (m + 1)
      have : Module.Finite ℤ ((coefficientShortComplex K L q).X₁.homology m) := hf m
      exact Cech.module_finite_of_exact
        ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
          (hse.homology_exact₃ (m + 1) m (by simp)))
  have : Module.Finite ℤ ((restrictModP q).obj ((relChainComplex K L (ZMod q)).homology n)) :=
    Module.Finite.equiv (modPHomologyIso q n).toLinearEquiv
  have hfin : Finite ((restrictModP q).obj ((relChainComplex K L (ZMod q)).homology n)) := by
    refine Module.finite_of_fg_torsion _ fun x => ⟨⟨(q : ℤ), mem_nonZeroDivisors_of_ne_zero
      (by exact_mod_cast (Fact.out : q.Prime).ne_zero)⟩, ?_⟩
    change ((q : ℤ) : ZMod q) • x = 0
    rw [Int.cast_natCast, ZMod.natCast_self, zero_smul]
  have : Finite ((relChainComplex K L (ZMod q)).homology n) := hfin
  rw [rankENat_eq_finrank]
  exact ENat.natCast_lt_top _

/-- **Finite total mod `q` rank** (Bredon, Exercise III.1): for `K` finite-dimensional and
`H_i(K, L; ℤ)` finitely generated for all `i`, `H(K, L; 𝔽_q)` has finite total rank. -/
theorem tsum_rankENat_relHomology_lt_top_of_int (hK : ∃ N, ∀ s ∈ K, s.card ≤ N)
    (hf : ∀ i, Module.Finite ℤ ((relChainComplex K L ℤ).homology i)) :
    ∑' j, rankENat (ZMod q) ((relChainComplex K L (ZMod q)).homology j) < ⊤ := by
  obtain ⟨N, hN⟩ := hK
  rw [tsum_eq_sum (s := Finset.range N) fun j hj => ?_]
  · exact ENat.sum_lt_top.mpr fun j _ => rankENat_relHomology_lt_top_of_int q hf j
  · rw [Finset.mem_range, not_lt] at hj
    have := subsingleton_relHomology (L := L) (ZMod q) hN hj
    exact rankENat_eq_zero

/-- **Finite `q`-torsion**: if `H_{n+1}(K, L; 𝔽_q)` is finite-dimensional, the `q`-torsion of
`H_n(K, L; ℤ)` is finite, being the image of the connecting map. -/
theorem fg_ker_lsmul_of_rankENat_lt_top (n : ℕ)
    (h : rankENat (ZMod q) ((relChainComplex K L (ZMod q)).homology (n + 1)) < ⊤) :
    (LinearMap.ker (LinearMap.lsmul ℤ ((relChainComplex K L ℤ).homology n) (q : ℤ))).FG := by
  have hse := coefficientShortComplex_shortExact (K := K) (L := L) q
  have := finiteDimensional_of_rankENat_lt_top h
  have : Finite ((relChainComplex K L (ZMod q)).homology (n + 1)) :=
    Module.finite_of_finite (ZMod q)
  have : Finite ((restrictModP q).obj ((relChainComplex K L (ZMod q)).homology (n + 1))) := this
  have : Finite ((modPChainComplex K L q).homology (n + 1)) :=
    Finite.of_equiv _ (modPHomologyIso q (n + 1)).toLinearEquiv.toEquiv.symm
  have : Finite ((coefficientShortComplex K L q).X₃.homology (n + 1)) := this
  have hfin : Finite (LinearMap.range (hse.δ (n + 1) n (by simp)).hom) :=
    Set.Finite.to_subtype (Set.finite_range (hse.δ (n + 1) n (by simp)).hom)
  have hk : LinearMap.ker (LinearMap.lsmul ℤ ((relChainComplex K L ℤ).homology n) (q : ℤ)) =
      LinearMap.range (hse.δ (n + 1) n (by simp)).hom := by
    ext z
    rw [LinearMap.mem_ker, LinearMap.lsmul_apply, Nat.cast_smul_eq_nsmul,
      ← homologyMap_coefficientShortComplex_f q n z]
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (hse.homology_exact₁ (n + 1) n (by simp)) z
  rw [hk]
  exact @Cech.fg_of_finite _ _ _ _ hfin

end ModRank

section PrimeOrder

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
  [IsRegularAction K G] [IsInvariant L G] [LinearOrder (MulAction.orbitRel.Quotient G ι)]
  [IsOrbitOrder G ι]

/-- **Finite total rank passes to the orbit complex, `G` of prime order `p`** (Theorem
III.4.3). -/
theorem tsum_rankENat_quotient_lt_top_of_card_eq_prime [Finite G] {p : ℕ} [Fact p.Prime]
    (hLK : L ≤ K.toPreAbstractSimplicialComplex) (hG : Nat.card G = p)
    (hK : ∃ N, ∀ s ∈ K, s.card ≤ N)
    (hfin : ∑' j, rankENat (ZMod p) ((relChainComplex K L (ZMod p)).homology j) < ⊤) :
    ∑' j, rankENat (ZMod p)
      ((relChainComplex (K.quotient G) (preQuotient G L) (ZMod p)).homology j) < ⊤ := by
  have : Fact (Nat.card G).Prime := hG ▸ inferInstance
  obtain ⟨g, hg⟩ := (isCyclic_of_prime_card (p := Nat.card G) rfl).exists_generator
  exact (floyd_euler (SmithHypotheses.of_isRegularAction hG hg) hLK hK hfin).2.1

end PrimeOrder

section PGroup

/-- Ranks do not depend on the vertex order. -/
theorem rankENat_homology_order_switch {κ : Type u} (o₁ o₂ : LinearOrder κ)
    (K : AbstractSimplicialComplex κ) (L : PreAbstractSimplicialComplex κ) {k : Type} [Field k]
    (i : ℕ) : rankENat k ((@relChainComplex κ K L o₁ k _).homology i) =
      rankENat k ((@relChainComplex κ K L o₂ k _).homology i) :=
  rankENat_congr (relHomologyOrderIso k K L o₁ o₂ i).toLinearEquiv

/-- Ranks along isomorphisms of chain complexes. -/
theorem rankENat_homology_of_iso {k : Type} [Field k] {C₁ C₂ : ChainComplex (ModuleCat.{u} k) ℕ}
    (e : C₁ ≅ C₂) (i : ℕ) : rankENat k (C₁.homology i) = rankENat k (C₂.homology i) :=
  rankENat_congr ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.down ℕ)
    i).mapIso e).toLinearEquiv

/-- **Finite total rank passes to the orbit complex of a `p`-group**, with coefficients `𝔽_p`,
for any vertex orders: by induction on `|P|`, with a normal subgroup `Z` of order `p` and
`K/P ≅ (K/Z)/(P/Z)`. -/
theorem tsum_rankENat_quotient_lt_top_of_isPGroup {p : ℕ} [Fact p.Prime] (c : ℕ) :
    ∀ {P : Type*} [Group P] [Finite P], Nat.card P = c → IsPGroup p P →
    ∀ {ι : Type u} [LinearOrder ι] [MulAction P ι] (K : AbstractSimplicialComplex ι)
      [IsRegularAction K P] (L : PreAbstractSimplicialComplex ι) [IsInvariant L P],
      L ≤ K.toPreAbstractSimplicialComplex →
      ∀ [LinearOrder (MulAction.orbitRel.Quotient P ι)], (∃ N, ∀ s ∈ K, s.card ≤ N) →
      ∑' j, rankENat (ZMod p) ((relChainComplex K L (ZMod p)).homology j) < ⊤ →
      ∑' j, rankENat (ZMod p)
        ((relChainComplex (K.quotient P) (preQuotient P L) (ZMod p)).homology j) < ⊤ := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro P _ _ hc hP ι oι _ K _ L _ hLK oQ hK hfin
  rcases subsingleton_or_nontrivial P with hsub | hnt
  · rwa [tsum_congr fun j => rankENat_homology_of_iso (relChainComplexIsoOfEquiv (ZMod p)
      (K.quotient P) (preQuotient P L) K L (trivialOrbitEquiv (G := P)) mem_quotient_trivial_iff
      (mem_preQuotient_trivial_iff L)) j]
  obtain ⟨Z, hZn, hZp⟩ := exists_normal_subgroup_card_eq_prime hP
  let o₁ : LinearOrder ι := orbitLinearOrder Z ι
  let oZ : LinearOrder (MulAction.orbitRel.Quotient Z ι) := orbitQuotientLinearOrder Z ι
  have : @IsOrbitOrder Z ι _ _ o₁ oZ := isOrbitOrder_orbitLinearOrder Z ι
  let oPZ : LinearOrder (MulAction.orbitRel.Quotient (P ⧸ Z) (MulAction.orbitRel.Quotient Z ι)) :=
    orbitQuotientLinearOrder _ _
  have hfin₁ : ∑' j, rankENat (ZMod p) ((@relChainComplex ι K L o₁ (ZMod p) _).homology j) < ⊤ :=
    by rwa [← tsum_congr fun j => rankENat_homology_order_switch oι o₁ K L (k := ZMod p) j]
  have hLK₁ : L ≤ K.toPreAbstractSimplicialComplex := hLK
  have hZ := @tsum_rankENat_quotient_lt_top_of_card_eq_prime ι o₁ K L Z _ _ _ _ oZ this _
    p _ hLK₁ hZp hK hfin₁
  have hcard : Nat.card (P ⧸ Z) < c := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
    rw [hZp, ← hc] at *
    have hpos : 0 < Nat.card (P ⧸ Z) := Nat.card_pos
    have := (Fact.out : p.Prime).one_lt
    nlinarith
  have hLK' : preQuotient Z L ≤ (K.quotient Z).toPreAbstractSimplicialComplex := by
    rw [← preQuotient_self]
    exact preQuotient_mono hLK
  obtain ⟨N, hN⟩ := hK
  have hPZ := @ih _ hcard (P ⧸ Z) _ _ rfl (hP.to_quotient Z) _ oZ _ (K.quotient Z)
    (isRegularAction_quotient Z) (preQuotient Z L) (isInvariant_preQuotient Z L) hLK' oPZ
    ⟨N, card_le_of_mem_quotient hN⟩ hZ
  rwa [tsum_congr fun j => rankENat_homology_of_iso
    (relChainComplexQuotientQuotientIsoRel Z (ZMod p) K L) j] at hPZ

end PGroup

section FiniteGroup

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [Fintype G] [MulAction G ι]
  [IsRegularAction K G] [IsInvariant L G] [LinearOrder (MulAction.orbitRel.Quotient G ι)]
  [IsOrbitOrder G ι] (hLK : L ≤ K.toPreAbstractSimplicialComplex)

include hLK in
/-- **Finite total rank passes to the orbit complex** (Bredon, Exercise III.1, mod `p`): for a
finite group `G`, `K` finite-dimensional and `H(K, L; 𝔽_p)` of finite total rank,
`H(K/G, L/G; 𝔽_p)` has finite total rank, through a Sylow `p`-subgroup and (2.6). -/
theorem tsum_rankENat_quotient_lt_top (p : ℕ) [Fact p.Prime] (hK : ∃ N, ∀ s ∈ K, s.card ≤ N)
    (hfin : ∑' j, rankENat (ZMod p) ((relChainComplex K L (ZMod p)).homology j) < ⊤) :
    ∑' j, rankENat (ZMod p)
      ((relChainComplex (K.quotient G) (preQuotient G L) (ZMod p)).homology j) < ⊤ := by
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  let _ := orbitQuotientLinearOrder (P : Subgroup G) ι
  have hP := tsum_rankENat_quotient_lt_top_of_isPGroup (Nat.card P) rfl P.isPGroup K L hLK hK
    hfin
  have hunit : IsUnit ((P : Subgroup G).index : ZMod p) := by
    rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
    exact P.not_dvd_index
  refine lt_of_le_of_lt (tsum_le_tsum fun j => ?_) hP
  exact OrderHomClass.mono Cardinal.toENat (LinearMap.rank_le_of_surjective _
    (surjective_subgroupQuotientHomologyMap hLK (P : Subgroup G) hunit j))

include hLK in
/-- **Exercise III.1** (Bredon, *Introduction to Compact Transformation Groups*, p. 166): if `K`
is a finite-dimensional regular `G`-complex, `G` finite, `L` an invariant subcomplex and
`H(K, L; ℤ)` is finitely generated, then `H(K/G, L/G; ℤ)` is finitely generated. -/
theorem module_finite_quotient_homology_int (hK : ∃ N, ∀ s ∈ K, s.card ≤ N)
    (hf : ∀ i, Module.Finite ℤ ((relChainComplex K L ℤ).homology i)) (i : ℕ) :
    Module.Finite ℤ ((relChainComplex (K.quotient G) (preQuotient G L) ℤ).homology i) := by
  have := hf i
  refine Cech.module_finite_of_fg_ker_smul (Fintype.card_ne_zero (α := G)) (fun q hq => ?_)
    ((Module.Finite.fg_top (R := ℤ) (M := (relChainComplex K L ℤ).homology i)).map
      (HomologicalComplex.homologyMap
        (quotientChainComplexMap (K := K) (L := L) (G := G) ℤ) i).hom)
    fun z => ⟨(transfer G hLK ℤ i).hom z, Submodule.mem_top, ?_⟩
  · have : Fact q.Prime := ⟨hq⟩
    have htot := tsum_rankENat_quotient_lt_top (G := G) hLK q hK
      (tsum_rankENat_relHomology_lt_top_of_int q hK hf)
    exact fg_ker_lsmul_of_rankENat_lt_top q i ((le_tsum (fun j => rankENat (ZMod q)
      ((relChainComplex (K.quotient G) (preQuotient G L) (ZMod q)).homology j)) (i + 1)).trans_lt
        htot)
  · rw [quotientHomologyMap_transfer hLK ℤ z, Nat.cast_smul_eq_nsmul]

end FiniteGroup

end TopComb.Smith
