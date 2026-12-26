module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic
public import TopComb.CW.FiniteCWTypeUniverse
public import TopComb.SubgroupComplexes.PSubgroups

/-!
# Brown's theorem on the Euler characteristic of the poset of `p`-subgroups

* `TopComb.natCard_dvd_finsum_sub`: let a finite group `G` act on a finite set `S` with an invariant
  weight. If the weights of the points fixed by `H` add up to `c` for all subgroups `H ≠ 1`, then
  the sum of all weights is congruent to `c` modulo `|G|`.
* `TopComb.natCard_dvd_eulerChar_orderComplex_sub_one`: if a finite group `G` acts on a finite poset
  `X` and the order complex of `X^H` has Euler characteristic one for all subgroups `H ≠ 1`, then
  the Euler characteristic of the order complex of `X` is congruent to one modulo `|G|`.
* `TopComb.SubgroupComplexes.contractibleSpace_fixedPoints_pSubgroupPoset`: if a subgroup `K` of `G`
  has a nontrivial normal `p`-subgroup, then the poset of the nontrivial `p`-subgroups of `G` that
  are normalized by `K` is contractible.
* `TopComb.SubgroupComplexes.dvd_eulerChar_pSubgroupPoset_sub_one`: **Brown's theorem**: the Euler
  characteristic of `S_p(G)` is congruent to one modulo the order of a Sylow `p`-subgroup of `G`.
* `TopComb.SubgroupComplexes.nonempty_homotopyEquiv_primeOrderSubgroups` and
  `TopComb.SubgroupComplexes.natCard_primeOrderSubgroups_modEq_one`: if every elementary abelian
  `p`-subgroup of `G` has order at most `p`, then `S_p(G)` is homotopy equivalent to the discrete
  set of the subgroups of order `p`, and the number of these subgroups is congruent to one modulo
  the order of a Sylow `p`-subgroup.

## References

* K. S. Brown, *Euler characteristics of groups: the `p`-fractional part*, Invent. Math. 29 (1975),
  1–5.
* D. Quillen, *Homotopy properties of the poset of nontrivial `p`-subgroups of a group*, Adv. Math.
  28 (1978), 101–128.
* P. J. Webb, *A local method in group cohomology*, Comment. Math. Helv. 62 (1987), 135–167.
-/

@[expose] public section

open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TauCeti.SetLike
open scoped ContinuousMap Pointwise

namespace TopComb

/-! ### A congruence for sums of invariant weights -/

section Weights

variable {G S : Type*} [Group G] [Finite G] [MulAction G S]

/-- For an invariant weight on a finite `G`-set the order of `G` divides the sum of the weights of
the points with trivial stabilizer. -/
theorem natCard_dvd_sum_of_stabilizer_eq_bot [Fintype S] (w : S → ℤ)
    (hw : ∀ (g : G) (s : S), w (g • s) = w s)
    [DecidablePred fun s : S => MulAction.stabilizer G s = ⊥] :
    (Nat.card G : ℤ) ∣ ∑ s : S with MulAction.stabilizer G s = ⊥, w s := by
  classical
  have := Fintype.ofFinite G
  rw [← Finset.sum_fiberwise _ (fun s => (Quotient.mk (MulAction.orbitRel G S) s))]
  refine Finset.dvd_sum fun o _ => ?_
  obtain ⟨s, rfl⟩ := Quotient.exists_rep o
  by_cases hs : MulAction.stabilizer G s = ⊥
  · have h : (Finset.univ.filter fun t : S => MulAction.stabilizer G t = ⊥).filter
        (fun t => Quotient.mk (MulAction.orbitRel G S) t = Quotient.mk _ s) =
          Finset.univ.image fun g : G => g • s := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · exact fun h => Quotient.exact h.2
      · rintro ⟨g, rfl⟩
        refine ⟨?_, Quotient.sound ⟨g, rfl⟩⟩
        rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, hs, Subgroup.map_bot]
    rw [h, Finset.sum_image fun g _ g' _ hg => ?_]
    · simp only [hw, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
      exact dvd_mul_right _ _
    · have : g'⁻¹ * g ∈ MulAction.stabilizer G s := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, hg, inv_smul_smul]
      rw [hs, Subgroup.mem_bot] at this
      exact (inv_mul_eq_one.1 this).symm
  · rw [Finset.sum_eq_zero]
    · exact dvd_zero _
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      obtain ⟨g, rfl⟩ := Quotient.exact ht.2
      refine absurd ?_ hs
      have h := ht.1
      change MulAction.stabilizer G (g • s) = ⊥ at h
      rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj] at h
      exact (Subgroup.map_eq_bot_iff_of_injective _ (MulAut.conj g).injective).1 h

/-- **A congruence for finite `G`-sets with weights.** Let a finite group `G` act on a finite set `S`
with an invariant weight `w`. If the weights of the points fixed by `H` add up to `c` for every
subgroup `H ≠ 1`, then the sum of the weights of all points is congruent to `c` modulo `|G|`. The
proof is Möbius inversion over the lattice of subgroups of `G`. -/
theorem natCard_dvd_finsum_sub [Finite S] (w : S → ℤ) (hw : ∀ (g : G) (s : S), w (g • s) = w s) (c : ℤ)
    (h : ∀ H : Subgroup G, H ≠ ⊥ → ∑ᶠ s : MulAction.fixedPoints H S, w s = c) :
    (Nat.card G : ℤ) ∣ ∑ᶠ s : S, w s - c := by
  classical
  have := Fintype.ofFinite S
  have := Fintype.ofFinite (Subgroup G)
  let _ : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
  rcases subsingleton_or_nontrivial G with hG | hG
  · rw [Nat.card_unique, Nat.cast_one]
    exact one_dvd _
  let m : Subgroup G → ℤ := IncidenceAlgebra.mu ℤ ⊥
  have hm (K : Subgroup G) : ∑ H with H ≤ K, m H = if K = ⊥ then 1 else 0 := by
    have := IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ) (⊥ : Subgroup G) K
    rw [show Finset.univ.filter (· ≤ K) = Finset.Icc ⊥ K by ext; simp, this]
    exact if_congr eq_comm rfl rfl
  have hfix (H : Subgroup G) : ∑ᶠ s : MulAction.fixedPoints H S, w s =
      ∑ s, if H ≤ MulAction.stabilizer G s then w s else 0 := by
    rw [← Finset.sum_filter, finsum_set_coe_eq_finsum_mem (f := w),
      finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
    refine Finset.sum_congr (Finset.ext fun s => ?_) fun _ _ => rfl
    simp only [Set.Finite.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g.2⟩
  have h₁ : ∑ H, m H * ∑ᶠ s : MulAction.fixedPoints H S, w s =
      ∑ s with MulAction.stabilizer G s = ⊥, w s := by
    simp only [hfix, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h := hm (MulAction.stabilizer G s)
    simp only [mul_ite, mul_zero]
    rw [← Finset.sum_filter, ← Finset.sum_mul, h]
    simp only [ite_mul, one_mul, zero_mul]
  have h₂ : ∑ H, m H * ∑ᶠ s : MulAction.fixedPoints H S, w s = ∑ᶠ s : S, w s - c := by
    have htot : ∑ H, m H = 0 := by
      have := hm ⊤
      rwa [ite_eq_right top_ne_bot, Finset.filter_true_of_mem fun _ _ => le_top] at this
    have hbot : m ⊥ = 1 := IncidenceAlgebra.mu_self _
    have hw₀ : ∑ᶠ s : MulAction.fixedPoints (⊥ : Subgroup G) S, w s = ∑ᶠ s : S, w s := by
      rw [hfix, finsum_eq_sum_of_fintype]
      simp
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⊥), hbot, one_mul, hw₀,
      Finset.sum_congr rfl fun H hH => by rw [h H (Finset.ne_of_mem_erase hH)], ← Finset.sum_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⊥), hbot] at htot
    rw [show ∑ H ∈ Finset.univ.erase ⊥, m H = -1 by linarith]
    ring
  rw [← h₂, h₁]
  exact natCard_dvd_sum_of_stabilizer_eq_bot w hw

end Weights

/-! ### Euler characteristics of order complexes -/

section Posets

attribute [local instance] faceMulActionPre isSimplicialAction_orderComplex_of_covariant

/-- The combinatorial Euler characteristic of a finite complex is the Euler characteristic of its
realization. -/
theorem eulerChar_eq_eulerChar_realization {ι : Type*} (K : AbstractSimplicialComplex ι)
    [Finite (Face K)] : K.eulerChar = TauCeti.eulerChar K.Realization := by
  rw [eulerChar_realization, AbstractSimplicialComplex.eulerChar_def,
    PreAbstractSimplicialComplex.eulerChar_def]
  rfl

/-- Finite complexes with homotopy equivalent realizations have the same combinatorial Euler
characteristic. -/
theorem eulerChar_eq_of_homotopyEquiv_realization {ι κ : Type*} {K : AbstractSimplicialComplex ι}
    {L : AbstractSimplicialComplex κ} [Finite (Face K)] [Finite (Face L)]
    (e : K.Realization ≃ₕ L.Realization) : K.eulerChar = L.eulerChar := by
  rw [eulerChar_eq_eulerChar_realization, eulerChar_eq_eulerChar_realization]
  exact eulerChar_eq_of_homotopyEquiv e

theorem eulerChar_eq_one_of_contractibleSpace {ι : Type*} (K : AbstractSimplicialComplex ι)
    [Finite (Face K)] [ContractibleSpace K.Realization] : K.eulerChar = 1 := by
  rw [eulerChar_eq_eulerChar_realization]
  exact TauCeti.eulerChar_of_contractibleSpace

instance finite_face_orderComplex {X : Type*} [PartialOrder X] [Finite X] :
    Finite (Face (orderComplex X)) :=
  Finite.of_injective (fun σ => σ.1) Subtype.val_injective

variable {G X : Type*} [Group G] [PartialOrder X] [Finite X] [MulAction G X]
  [CovariantClass G X (· • ·) (· ≤ ·)]

/-- The chains of a finite `G`-poset that are fixed by a subgroup `H` are the chains of fixed
elements. -/
noncomputable def fixedChainsOrderIso (H : Subgroup G) :
    MulAction.fixedPoints H (Face (orderComplex X).toPreAbstractSimplicialComplex) ≃o
      Face (orderComplex (MulAction.fixedPoints H X)).toPreAbstractSimplicialComplex := by
  classical
  have hreg := smul_eq_of_smul_le_of_finite_Iic (G := G) (P := X) fun _ => Set.toFinite _
  have hmem (σ : Face (orderComplex X).toPreAbstractSimplicialComplex)
      (hσ : σ ∈ MulAction.fixedPoints H (Face (orderComplex X).toPreAbstractSimplicialComplex)) :
      ∀ x ∈ σ.1, x ∈ MulAction.fixedPoints H X := fun x hx h =>
    smul_eq_of_map_eq_orderComplex hreg h.1 σ.2 (congrArg Subtype.val (hσ h)) x hx
  exact
    { toFun := fun σ => ⟨σ.1.1.subtype (· ∈ MulAction.fixedPoints H X), by
        have h := mem_orderComplex_iff.1 σ.1.2
        obtain ⟨x, hx⟩ := h.1
        exact mem_orderComplex_iff.2 ⟨⟨⟨x, hmem _ σ.2 x hx⟩, Finset.mem_subtype.2 hx⟩,
          fun a ha b hb hab => h.2 (Finset.mem_subtype.1 ha) (Finset.mem_subtype.1 hb)
            fun h => hab (Subtype.ext h)⟩⟩
      invFun := fun σ => ⟨⟨σ.1.map (Function.Embedding.subtype _), by
          have h := mem_orderComplex_iff.1 σ.2
          refine mem_orderComplex_iff.2 ⟨h.1.map, ?_⟩
          rw [Finset.coe_map]
          exact h.2.image_of_map_rel _ _ (Function.Embedding.subtype _) fun _ _ h => h⟩, fun h => Subtype.ext (by
            change (σ.1.map _).map ⟨(h.1 • ·), MulAction.injective h.1⟩ = _
            rw [Finset.map_map]
            exact congrArg (Finset.map · σ.1) (DFunLike.ext _ _ fun x => x.2 h))⟩
      left_inv := fun σ => Subtype.ext (Subtype.ext
        (Finset.subtype_map_of_mem fun x hx => hmem _ σ.2 x hx))
      right_inv := fun σ => Subtype.ext (Finset.ext fun x => by
        change x ∈ (σ.1.map (Function.Embedding.subtype _)).subtype _ ↔ x ∈ σ.1
        rw [Finset.mem_subtype]
        exact Finset.mem_map' (Function.Embedding.subtype _))
      map_rel_iff' := fun {σ τ} => by
        refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
        · exact Finset.mem_subtype.1 (h (Finset.mem_subtype.2 hx : ⟨x, hmem _ σ.2 x hx⟩ ∈ _))
        · exact Finset.mem_subtype.2 (h (Finset.mem_subtype.1 hx)) }

theorem card_fixedChainsOrderIso (H : Subgroup G)
    (σ : MulAction.fixedPoints H (Face (orderComplex X).toPreAbstractSimplicialComplex)) :
    (fixedChainsOrderIso H σ).1.card = σ.1.1.card := by
  obtain ⟨τ, rfl⟩ := (fixedChainsOrderIso H).symm.surjective σ
  rw [OrderIso.apply_symm_apply]
  exact (Finset.card_map (s := τ.1) (Function.Embedding.subtype _)).symm

variable (G X) in
/-- **A congruence for the Euler characteristic of a `G`-poset.** Let a finite group `G` act on a
finite poset `X`. If the order complex of the poset `X^H` has Euler characteristic one for every
subgroup `H ≠ 1`, then the Euler characteristic of the order complex of `X` is congruent to one
modulo `|G|`. -/
theorem natCard_dvd_eulerChar_orderComplex_sub_one [Finite G]
    (h : ∀ H : Subgroup G, H ≠ ⊥ → (orderComplex (MulAction.fixedPoints H X)).eulerChar = 1) :
    (Nat.card G : ℤ) ∣ (orderComplex X).eulerChar - 1 := by
  rw [AbstractSimplicialComplex.eulerChar_def, PreAbstractSimplicialComplex.eulerChar_def]
  refine natCard_dvd_finsum_sub (G := G)
    (S := Face (orderComplex X).toPreAbstractSimplicialComplex)
    (fun σ => (-1 : ℤ) ^ (σ.1.card + 1)) (fun g σ => ?_) 1 fun H hH => ?_
  · exact congrArg (fun n : ℕ => (-1 : ℤ) ^ (n + 1)) (Finset.card_map _)
  · have h' := h H hH
    rw [AbstractSimplicialComplex.eulerChar_def, PreAbstractSimplicialComplex.eulerChar_def] at h'
    refine Eq.trans ?_ h'
    rw [← finsum_comp_equiv (fixedChainsOrderIso (G := G) (X := X) H).toEquiv]
    exact finsum_congr fun σ => by
      rw [OrderIso.coe_toEquiv, card_fixedChainsOrderIso (G := G) (X := X)]

/-- The order complex of a poset without comparable elements is the discrete complex. -/
theorem orderComplex_eq_bot {Y : Type*} [PartialOrder Y] (hY : ∀ x y : Y, x ≤ y → x = y) :
    orderComplex Y = ⊥ := by
  refine SetLike.ext fun σ => ?_
  rw [mem_orderComplex_iff, TauCeti.AbstractSimplicialComplex.mem_bot]
  constructor
  · rintro ⟨⟨x, hx⟩, h⟩
    refine ⟨x, Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => ?_⟩⟩
    rcases h.total hx hy with h | h
    · exact (hY _ _ h).symm
    · exact hY _ _ h
  · rintro ⟨x, rfl⟩
    refine ⟨Finset.singleton_nonempty x, ?_⟩
    rw [Finset.coe_singleton]
    exact IsChain.singleton

/-- The realization of the order complex of a poset without comparable elements is the discrete
space of its elements. -/
noncomputable def orderComplexHomeomorphOfDiscrete {Y : Type*} [PartialOrder Y]
    [TopologicalSpace Y] [DiscreteTopology Y] (hY : ∀ x y : Y, x ≤ y → x = y) :
    Y ≃ₜ (orderComplex Y).Realization :=
  have hbij : Function.Bijective (vertex (orderComplex Y)) := by
    rw [orderComplex_eq_bot hY]
    exact ⟨vertex_injective _, vertex_bot_surjective⟩
  have : DiscreteTopology (orderComplex Y).Realization := by
    rw [orderComplex_eq_bot hY]
    infer_instance
  (Equiv.ofBijective _ hbij).toHomeomorphOfDiscrete

theorem eulerChar_orderComplex_of_discrete {Y : Type*} [PartialOrder Y] [Fintype Y]
    (hY : ∀ x y : Y, x ≤ y → x = y) : (orderComplex Y).eulerChar = Nat.card Y := by
  rw [orderComplex_eq_bot hY, AbstractSimplicialComplex.eulerChar_def,
    PreAbstractSimplicialComplex.eulerChar_def]
  let e : Y ≃ Face (⊥ : AbstractSimplicialComplex Y).toPreAbstractSimplicialComplex :=
    Equiv.ofBijective (fun y => ⟨{y}, TauCeti.AbstractSimplicialComplex.mem_bot.2 ⟨y, rfl⟩⟩)
      ⟨fun _ _ h => Finset.singleton_injective (congrArg Subtype.val h), fun σ => by
        obtain ⟨y, hy⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.1 σ.2
        exact ⟨y, Subtype.ext hy.symm⟩⟩
  rw [← finsum_comp_equiv e, Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype]
  have (y : Y) : (e y).1.card = 1 := Finset.card_singleton y
  simp [this]

end Posets

namespace SubgroupComplexes

variable {p : ℕ} {G : Type*} [Group G] [Fact p.Prime]

/-! ### Fixed points in `S_p(G)` -/

/-- **Fixed points in `S_p(G)`** (D. Quillen, 1978). If a subgroup `K` of `G` has a normal
`p`-subgroup `Q ≠ 1`, then the poset of the nontrivial `p`-subgroups of `G` that are normalized by
`K` is contractible, through `P ≤ P Q ≥ Q`. -/
theorem contractibleSpace_fixedPoints_pSubgroupPoset {K : Subgroup G} (Q : PSubgroupPoset p G)
    (hQK : Q.1 ≤ K) (hKQ : K ≤ Subgroup.normalizer (Q.1 : Set G)) :
    ContractibleSpace
      (orderComplex (MulAction.fixedPoints K (PSubgroupPoset p G))).Realization := by
  classical
  let f : MulAction.fixedPoints K (PSubgroupPoset p G) →o
      MulAction.fixedPoints K (PSubgroupPoset p G) :=
    { toFun := fun P => ⟨⟨P.1.1 ⊔ Q.1, fun h => Q.2.1 (le_bot_iff.1 (le_sup_right.trans h.le)),
          (sup_comm P.1.1 Q.1) ▸ exists_natCard_sup_eq_pow Q.2.2 P.1.2.2
            (hQK.trans (mem_fixedPoints_iff_le_normalizer.1 P.2))⟩, fun k => Subtype.ext (by
          change MulAut.conj k.1 • (P.1.1 ⊔ Q.1) = P.1.1 ⊔ Q.1
          rw [Subgroup.smul_sup, conj_smul_eq_self_iff.2 (hKQ k.2),
            show MulAut.conj k.1 • P.1.1 = P.1.1 from congrArg Subtype.val (P.2 k)])⟩
      monotone' := fun P P' h => sup_le_sup_right (show P.1.1 ≤ P'.1.1 from h) _ }
  let Q₀ : MulAction.fixedPoints K (PSubgroupPoset p G) :=
    ⟨Q, mem_fixedPoints_iff_le_normalizer.2 hKQ⟩
  let c : MulAction.fixedPoints K (PSubgroupPoset p G) →o
    MulAction.fixedPoints K (PSubgroupPoset p G) := OrderHom.const _ Q₀
  exact Nerve.contractibleSpace_realization_orderComplex_of_zigzag' f c Q₀
    (fun P => show P.1.1 ≤ P.1.1 ⊔ Q.1 from le_sup_left)
    (fun P => show Q.1 ≤ P.1.1 ⊔ Q.1 from le_sup_right) fun _ => le_rfl

/-! ### Brown's theorem -/

variable (p G)

/-- The congruence for a `p`-subgroup `P` of `G` in place of a Sylow `p`-subgroup. -/
theorem natCard_dvd_eulerChar_pSubgroupPoset_sub_one [Finite G] (P : Subgroup G) (hP : IsPGroup p P) :
    (Nat.card P : ℤ) ∣ (orderComplex (PSubgroupPoset p G)).eulerChar - 1 := by
  have : CovariantClass P (PSubgroupPoset p G) (· • ·) (· ≤ ·) :=
    ⟨fun g _ _ h => smul_le_smul_of_covariant g.1 h⟩
  refine natCard_dvd_eulerChar_orderComplex_sub_one P _ fun H hH => ?_
  let K := H.map P.subtype
  have hKne : K ≠ ⊥ := fun h => hH ((Subgroup.map_eq_bot_iff_of_injective _
    P.subtype_injective).1 h)
  have hKP : IsPGroup p K := (hP.to_subgroup H).map P.subtype
  let Q : PSubgroupPoset p G := ⟨K, hKne, (natCard_eq_pow_iff_isPGroup p).2 hKP⟩
  have := contractibleSpace_fixedPoints_pSubgroupPoset (K := K) Q le_rfl Subgroup.le_normalizer
  have h : MulAction.fixedPoints H (PSubgroupPoset p G) =
      MulAction.fixedPoints K (PSubgroupPoset p G) := by
    ext R
    constructor
    · rintro h ⟨_, k, hk, rfl⟩
      exact h ⟨k, hk⟩
    · exact fun h k => h ⟨k.1.1, Subgroup.mem_map_of_mem P.subtype k.2⟩
  rw [h]
  exact eulerChar_eq_one_of_contractibleSpace _

/-- **Brown's theorem** (K. S. Brown, *Euler characteristics of groups: the `p`-fractional part*,
1975; the proof by fixed points follows D. Quillen, *Homotopy properties of the poset of nontrivial
`p`-subgroups of a group*, 1978, and P. J. Webb, *A local method in group cohomology*, 1987). For a
finite group `G` and a prime `p` the Euler characteristic of the poset `S_p(G)` of the nontrivial
`p`-subgroups is congruent to one modulo the greatest power of `p` that divides `|G|`. -/
theorem dvd_eulerChar_pSubgroupPoset_sub_one [Finite G] :
    ((p ^ (Nat.card G).factorization p : ℕ) : ℤ) ∣
      (orderComplex (PSubgroupPoset p G)).eulerChar - 1 := by
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  rw [← P.card_eq_multiplicity]
  exact natCard_dvd_eulerChar_pSubgroupPoset_sub_one p G P P.isPGroup

/-- Brown's theorem for the poset `A_p(G)` of the nontrivial elementary abelian `p`-subgroups. -/
theorem dvd_eulerChar_elementaryPSubgroupPoset_sub_one [Finite G] :
    ((p ^ (Nat.card G).factorization p : ℕ) : ℤ) ∣
      (orderComplex (ElementaryPSubgroupPoset p G)).eulerChar - 1 := by
  classical
  obtain ⟨e, -⟩ := exists_homotopyEquiv_elementaryPSubgroupPoset p G
  rw [eulerChar_eq_of_homotopyEquiv_realization e]
  exact dvd_eulerChar_pSubgroupPoset_sub_one p G

/-! ### Rank one -/

section RankOne

variable {p G}

theorem isElementaryAbelianSubgroup_of_natCard_eq {P : Subgroup G} (hP : Nat.card P = p) :
    IsElementaryAbelianSubgroup p P := by
  have := isCyclic_of_prime_card hP
  refine ⟨fun x hx y hy => ?_, fun x hx => ?_⟩
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := P)
    obtain ⟨m, hm⟩ := hg ⟨x, hx⟩
    obtain ⟨n, hn⟩ := hg ⟨y, hy⟩
    refine congrArg Subtype.val (?_ : (⟨x, hx⟩ : P) * ⟨y, hy⟩ = ⟨y, hy⟩ * ⟨x, hx⟩)
    rw [← hm, ← hn]
    exact (zpow_mul_comm g m n)
  · have := pow_card_eq_one' (x := (⟨x, hx⟩ : P))
    rw [hP] at this
    exact congrArg Subtype.val this

/-- If every elementary abelian `p`-subgroup has order at most `p`, then the poset `A_p(G)` consists
of the subgroups of order `p`. -/
def primeOrderSubgroupsOrderIso
    (hG : ∀ E : ElementaryPSubgroupPoset p G, Nat.card E.1 ≤ p) :
    {P : Subgroup G // Nat.card P = p} ≃o ElementaryPSubgroupPoset p G where
  toFun P := ⟨P.1, fun h => (Fact.out : p.Prime).one_lt.ne (by
    rw [← P.2, h, Subgroup.card_bot]), ⟨1, by rw [P.2, pow_one]⟩,
    isElementaryAbelianSubgroup_of_natCard_eq P.2⟩
  invFun E := ⟨E.1, by
    obtain ⟨n, hn⟩ := E.2.2.1
    have hp : p.Prime := Fact.out
    refine le_antisymm (hG E) ?_
    rw [hn]
    refine Nat.le_self_pow (fun h => E.2.1 (Subgroup.card_eq_one.1 (by rw [hn, h, pow_zero]))) p⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem eq_of_le_primeOrderSubgroups (P Q : {P : Subgroup G // Nat.card P = p}) (h : P ≤ Q) :
    P = Q := by
  have : Finite Q.1 := Nat.finite_of_card_ne_zero (Q.2.trans_ne (Fact.out : p.Prime).ne_zero)
  exact Subtype.ext (Subgroup.eq_of_le_of_card_ge h (Q.2.trans P.2.symm).le)

/-- **Rank one.** If every elementary abelian `p`-subgroup of `G` has order at most `p`, then the
poset `S_p(G)` is homotopy equivalent to the discrete space of the subgroups of order `p`. The group
may be infinite. -/
theorem nonempty_homotopyEquiv_primeOrderSubgroups
    [TopologicalSpace {P : Subgroup G // Nat.card P = p}]
    [DiscreteTopology {P : Subgroup G // Nat.card P = p}]
    (hG : ∀ E : ElementaryPSubgroupPoset p G, Nat.card E.1 ≤ p) :
    Nonempty ({P : Subgroup G // Nat.card P = p} ≃ₕ
      (orderComplex (PSubgroupPoset p G)).Realization) := by
  classical
  obtain ⟨e, -⟩ := exists_homotopyEquiv_elementaryPSubgroupPoset p G
  exact ⟨((orderComplexHomeomorphOfDiscrete eq_of_le_primeOrderSubgroups).trans
    (Nerve.orderComplexHomeomorphOfOrderIso (primeOrderSubgroupsOrderIso hG))).toHomotopyEquiv.trans
      e⟩

/-- If every elementary abelian `p`-subgroup of the finite group `G` has order at most `p`, then the
number of the subgroups of order `p` is congruent to one modulo the greatest power of `p` that
divides `|G|`. -/
theorem natCard_primeOrderSubgroups_modEq_one [Finite G]
    (hG : ∀ E : ElementaryPSubgroupPoset p G, Nat.card E.1 ≤ p) :
    Nat.card {P : Subgroup G // Nat.card P = p} ≡ 1 [MOD p ^ (Nat.card G).factorization p] := by
  classical
  have := Fintype.ofFinite {P : Subgroup G // Nat.card P = p}
  have h := dvd_eulerChar_elementaryPSubgroupPoset_sub_one p G
  rw [← eulerChar_eq_of_homotopyEquiv_realization (Nerve.orderComplexHomeomorphOfOrderIso
    (primeOrderSubgroupsOrderIso hG)).toHomotopyEquiv,
    eulerChar_orderComplex_of_discrete eq_of_le_primeOrderSubgroups] at h
  exact ((Nat.modEq_iff_dvd).2 (by exact_mod_cast h)).symm

end RankOne

end SubgroupComplexes

end TopComb
