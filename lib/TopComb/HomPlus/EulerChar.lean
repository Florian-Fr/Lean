module

public import TopComb.Hom.EulerCharacteristic
public import TopComb.HomPlus.Filtration
public import TopComb.HomPlus.Independence

/-!
# Euler characteristics of `Hom₊(T, G)` and `Hom(T, G)`

Let `T` and `G` be finite graphs, or relations `r` and `s` on finite sets `V` and `W`. The cells of
`Hom₊(T, G)` with support `S` are the cells of `Hom(T[S], G)`. The alternating sums of the numbers
of cells and Möbius inversion on the subsets of `V` give the relations below, in which `χ̃` is the
reduced Euler characteristic, the sums are over the nonempty subsets `S` of `V`, and the space
without points has `χ̃ = -1`.

* `ProductComplex.reducedEuler K`: the number `∑_{η ∈ K} (-1)^{dim η} - 1`. For `Hom(r, s)` it is
  the reduced Euler characteristic of the space `HomSp r s` (`reducedEuler_homCells`).
* `reducedEulerChar_homPlus`: `χ̃(Hom₊(T, G)) = ∑_S (-1)^{|S| + 1} χ̃(Hom(T[S], G))` if `V` is not
  empty.
* `reducedEuler_hom`: `χ̃(Hom(T, G)) = ∑_S (-1)^{|S| + 1} χ̃(Hom₊(T[S], G))`.
* `neg_reducedEulerChar_iJoinPre`: `-χ̃` is multiplicative on joins;
  `reducedEulerChar_homPlus_ne`: `χ̃(Hom₊(T, K_n)) = (-1)^{n + 1} χ̃(Ind(T))^n`.
* `reducedEuler_hom_ne`: `χ̃(Hom(T, K_n)) = ∑_S (-1)^{n + |S|} χ̃(Ind(T[S]))^n`.
* `reducedEuler_hom_complete`:
  `χ̃(Hom(K_m, K_n)) = ∑_{k = 1}^{m - 1} (-1)^{n + k + 1} (m choose k + 1) k^n` for `n ≥ 1`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 20.5, pp. 367–368.
-/

@[expose] public section

noncomputable section

open Finset

/-! ### Reduced Euler characteristics of simplicial complexes -/

namespace TopComb

variable {V V' W ι : Type*}

/-- `-χ̃(K)` is the alternating sum of the numbers of faces, the empty set included. -/
theorem neg_reducedEulerChar_eq_sum [Fintype V] (K : PreAbstractSimplicialComplex V)
    [DecidablePred fun σ : Finset V => σ = ∅ ∨ σ ∈ K] :
    -K.reducedEulerChar = ∑ σ : Finset V, if σ = ∅ ∨ σ ∈ K then (-1 : ℤ) ^ #σ else 0 := by
  classical
  have hK : K.faces.Finite := Set.toFinite _
  have h₀ : (∅ : Finset V) ∉ K := fun h => Finset.not_nonempty_empty (K.isRelLowerSet_faces h).1
  rw [PreAbstractSimplicialComplex.reducedEulerChar_def,
    PreAbstractSimplicialComplex.eulerChar_eq_sum_toFinset hK, neg_sub,
    ← add_sum_erase _ _ (mem_univ ∅), ite_eq_left (Or.inl rfl), card_empty, pow_zero,
    sub_eq_add_neg]
  congr 1
  rw [← sum_neg_distrib, ← sum_filter]
  refine sum_congr ?_ fun σ _ => by rw [pow_succ, mul_neg_one, neg_neg]
  ext σ
  rw [Set.Finite.mem_toFinset, mem_filter, mem_erase]
  constructor
  · intro h
    exact ⟨⟨fun h' => h₀ (h' ▸ h), mem_univ _⟩, Or.inr h⟩
  · exact fun h => h.2.resolve_left h.1.1

/-- The reduced Euler characteristic does not depend on the names of the vertices. -/
theorem reducedEulerChar_map_equiv [Fintype V] [DecidableEq V'] (K : PreAbstractSimplicialComplex V)
    (e : V ≃ V') : (K.map e).reducedEulerChar = K.reducedEulerChar := by
  classical
  have := Fintype.ofEquiv V e
  rw [← neg_inj, neg_reducedEulerChar_eq_sum, neg_reducedEulerChar_eq_sum]
  refine (Fintype.sum_equiv (Equiv.finsetCongr e) _ _ fun σ => ?_).symm
  rw [Equiv.finsetCongr_apply, card_map]
  refine if_congr (or_congr map_eq_empty.symm ?_) rfl rfl
  rw [PreAbstractSimplicialComplex.mem_map_iff, map_eq_image]
  constructor
  · exact fun h => ⟨σ, h, rfl⟩
  · rintro ⟨τ, hτ, h⟩
    rwa [← image_injective e.injective h]

/-- **`-χ̃` is multiplicative on joins.** -/
theorem neg_reducedEulerChar_iJoinPre [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (K : ∀ i, PreAbstractSimplicialComplex (A i)) :
    -(iJoinPre K).reducedEulerChar = ∏ i, -(K i).reducedEulerChar := by
  classical
  simp only [neg_reducedEulerChar_eq_sum]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine sum_bij' (fun σ _ i => fiber σ i) (fun p _ => univ.sigma p) (fun _ _ => mem_univ _)
    (fun _ _ => mem_univ _) (fun σ _ => ?_) (fun p _ => ?_) fun σ _ => ?_
  · ext ⟨i, a⟩
    simp
  · funext i
    ext a
    simp
  · have hσ : #σ = ∑ i, #(fiber σ i) := by
      rw [← card_sigma]
      congr 1
      ext ⟨i, a⟩
      simp
    by_cases h : σ = ∅ ∨ σ ∈ iJoinPre K
    · rw [ite_eq_left h, hσ, ← prod_pow_eq_pow_sum]
      refine prod_congr rfl fun i _ => (ite_eq_left ?_).symm
      rcases h with rfl | h
      · exact Or.inl (by ext; simp)
      · exact h.2 i
    · rw [ite_eq_right h]
      push Not at h
      have h' : ¬ ∀ i, fiber σ i = ∅ ∨ fiber σ i ∈ K i := fun h' => h.2 ⟨h.1, h'⟩
      push Not at h'
      obtain ⟨i, hi⟩ := h'
      refine (prod_eq_zero (mem_univ i) (ite_eq_right ?_)).symm
      push Not
      exact hi

/-! ### Alternating sums over cells -/

namespace JoinComplex

variable [Fintype V] [Fintype W]

open scoped Classical in
/-- The alternating sum `∑_{η ∈ L} (-1)^{size η}` over all cells with support in `S`, the empty cell
included. -/
def altSum (L : JoinComplex V W) (S : Finset V) : ℤ :=
  ∑ η : V → Finset W, if η ∈ L ∧ supp η ⊆ S then (-1) ^ size η else 0

open scoped Classical in
/-- The alternating sum over the cells with support `S`. -/
def exactSum (L : JoinComplex V W) (S : Finset V) : ℤ :=
  ∑ η : V → Finset W, if η ∈ L ∧ supp η = S then (-1) ^ size η else 0

theorem altSum_eq_sum_exactSum (L : JoinComplex V W) (S : Finset V) :
    L.altSum S = ∑ U ∈ S.powerset, L.exactSum U := by
  classical
  unfold altSum exactSum
  rw [sum_comm]
  refine sum_congr rfl fun η _ => ?_
  by_cases h : η ∈ L ∧ supp η ⊆ S
  · rw [ite_eq_left h, sum_eq_single_of_mem (supp η) (mem_powerset.2 h.2)]
    · rw [ite_eq_left ⟨h.1, rfl⟩]
    · exact fun U _ hU => ite_eq_right fun h' => hU h'.2.symm
  · rw [ite_eq_right h, sum_eq_zero]
    refine fun U hU => ite_eq_right fun h' => h ⟨h'.1, ?_⟩
    rw [h'.2]
    exact mem_powerset.1 hU

/-- The alternating sum of the signs `(-1)^{|U|}` over the sets `U ⊇ A`. -/
theorem sum_neg_one_pow_card_of_subset [DecidableEq V] (A : Finset V) :
    ∑ U : Finset V, (if A ⊆ U then (-1 : ℤ) ^ #U else 0) =
      if A = univ then (-1) ^ Fintype.card V else 0 := by
  have h : ∑ U : Finset V, (if A ⊆ U then (-1 : ℤ) ^ #U else 0) =
      (-1) ^ #A * ∑ C ∈ Aᶜ.powerset, (-1 : ℤ) ^ #C := by
    rw [← sum_filter, mul_sum]
    refine sum_bij' (fun U _ => U \ A) (fun C _ => A ∪ C) ?_ ?_ ?_ ?_ ?_
    · intro U _
      rw [mem_powerset, compl_eq_univ_sdiff]
      exact sdiff_subset_sdiff (subset_univ _) subset_rfl
    · intro C _
      exact mem_filter.2 ⟨mem_univ _, subset_union_left⟩
    · intro U hU
      exact union_sdiff_of_subset (mem_filter.1 hU).2
    · intro C hC
      rw [union_sdiff_cancel_left]
      exact (disjoint_compl_right (a := A)).mono_right (mem_powerset.1 hC)
    · intro U hU
      rw [← pow_add, add_comm, card_sdiff_add_card_eq_card (mem_filter.1 hU).2]
  rw [h, sum_powerset_neg_one_pow_card]
  by_cases hA : A = univ
  · rw [ite_eq_left hA, ite_eq_left (by rw [hA, compl_univ]), mul_one, hA, card_univ]
  · rw [ite_eq_right hA, ite_eq_right (by rwa [compl_eq_empty_iff]), mul_zero]

/-- **Möbius inversion.** -/
theorem exactSum_univ (L : JoinComplex V W) :
    L.exactSum univ = (-1) ^ Fintype.card V * ∑ U : Finset V, (-1) ^ #U * L.altSum U := by
  classical
  have h : ∑ U : Finset V, (-1) ^ #U * L.altSum U = (-1) ^ Fintype.card V * L.exactSum univ := by
    unfold altSum exactSum
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun η _ => ?_
    have h' : ∀ U : Finset V, (-1 : ℤ) ^ #U * (if η ∈ L ∧ supp η ⊆ U then (-1) ^ size η else 0) =
        (if supp η ⊆ U then (-1) ^ #U else 0) * if η ∈ L then (-1) ^ size η else 0 := by
      intro U
      by_cases h₁ : η ∈ L <;> by_cases h₂ : supp η ⊆ U <;> simp [h₁, h₂]
    rw [sum_congr rfl fun U _ => h' U, ← sum_mul, sum_neg_one_pow_card_of_subset]
    by_cases h₁ : η ∈ L <;> by_cases h₂ : supp η = univ <;> simp [h₁, h₂]
  rw [h, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- The alternating sum over the cells with support in `S` in terms of the complex
`L.onSupport S`. -/
theorem altSum_eq_neg_reducedEulerChar {L : JoinComplex V W} (hL : (fun _ => ∅) ∈ L)
    (S : Finset V) : L.altSum S = -(L.onSupport S).toSimplicial.reducedEulerChar := by
  classical
  rw [neg_reducedEulerChar_eq_sum]
  unfold altSum
  symm
  refine sum_of_injOn (fun σ => zeroExt S (fibres σ))
    (zeroExt_injective.comp (fibresEquiv S W).injective).injOn (fun _ _ => mem_coe.2 (mem_univ _))
    (fun η _ hη => ite_eq_right fun h => hη ?_) fun σ _ => ?_
  · refine ⟨graph fun v : S => η v, mem_coe.2 (mem_univ _), ?_⟩
    dsimp only
    rw [fibres_graph, zeroExt_restrict h.2]
  · have hsub : supp (zeroExt S (fibres σ)) ⊆ S := by
      rw [supp_zeroExt]
      intro v hv
      obtain ⟨u, -, rfl⟩ := mem_map.1 hv
      exact u.2
    rw [size_zeroExt, size_fibres]
    refine if_congr ?_ rfl rfl
    rw [mem_toSimplicial, mem_onSupport, and_iff_left hsub]
    constructor
    · rintro (rfl | h)
      · convert hL using 1
        funext v
        rw [← not_nonempty_iff_eq_empty]
        rintro ⟨w, hw⟩
        obtain ⟨_, hw⟩ := mem_zeroExt.1 hw
        exact notMem_empty _ (mem_fibres.1 hw)
      · exact h.2
    · exact fun h => σ.eq_empty_or_nonempty.imp_right fun hne => ⟨hne, h⟩

end JoinComplex

namespace ProductComplex

/-- **The reduced Euler characteristic** `∑_{η ∈ K} (-1)^{dim η} - 1` of a finite complex of
products of simplices. It is `-1` for the complex without cells. -/
def reducedEuler [Fintype V] (K : ProductComplex V W) : ℤ :=
  ∑ᶠ η : K, (-1 : ℤ) ^ dim η.1 - 1

theorem reducedEuler_eq_sum [Fintype V] (K : ProductComplex V W) [Fintype K] :
    K.reducedEuler = ∑ η : K, (-1 : ℤ) ^ dim η.1 - 1 := by
  rw [reducedEuler, finsum_eq_sum_of_fintype]

/-- For the complex `Hom(r, s)` this is the reduced Euler characteristic of the space `HomSp r s`.
-/
theorem reducedEuler_homCells {V W : Type} [Fintype V] [Fintype W] (r : V → V → Prop)
    (s : W → W → Prop) :
    (homCells r s).reducedEuler = TauCeti.eulerChar (HomComplex.HomSp r s) - 1 := by
  classical
  have : Fintype (HomCell r s) := Fintype.ofFinite _
  rw [HomComplex.HomSp.eulerChar_eq_sum]
  exact reducedEuler_eq_sum (homCells r s)

end ProductComplex

namespace JoinComplex

variable [Fintype V] [Fintype W]

/-- The alternating sum over the cells with support `S` in terms of the complex of products of
these cells. -/
theorem exactSum_eq (L : JoinComplex V W) (S : Finset V) :
    L.exactSum S = (-1) ^ #S * ((L.onSupport S).fullCells.reducedEuler + 1) := by
  classical
  have : Fintype (L.onSupport S).fullCells := Fintype.ofFinite _
  rw [ProductComplex.reducedEuler_eq_sum, sub_add_cancel, mul_sum]
  unfold exactSum
  rw [← sum_filter]
  symm
  refine sum_bij (fun η _ => zeroExt S fun v => (η.1 v).1) (fun η _ => ?_) (fun η _ θ _ h => ?_)
    (fun η hη => ?_) fun η _ => ?_
  · exact mem_filter.2 ⟨mem_univ _, η.2, supp_zeroExt_of_full fun v => (η.1 v).2⟩
  · exact Subtype.ext (funext fun v => Subtype.ext (congrFun (zeroExt_injective h) v))
  · obtain ⟨-, hL, rfl⟩ := mem_filter.1 hη
    refine ⟨⟨fun v => ⟨η v, mem_supp.1 v.2⟩, ?_⟩, mem_univ _, zeroExt_restrict subset_rfl⟩
    rw [mem_fullCells, mem_onSupport, zeroExt_restrict subset_rfl]
    exact hL
  · rw [size_zeroExt, size_coe, Fintype.card_coe, ← pow_add, add_comm]

end JoinComplex

/-! ### Relations between `Hom₊` and `Hom` -/

section Hom

open JoinComplex

variable [Fintype V] [Fintype W] {r : V → V → Prop} {s : W → W → Prop}

theorem altSum_homPlusCells (S : Finset V) : (homPlusCells r s).altSum S =
    -(homPlus (fun a b : S => r a b) s).reducedEulerChar := by
  rw [altSum_eq_neg_reducedEulerChar empty_mem_homPlusCells, onSupport_homPlusCells, homPlus]

theorem exactSum_homPlusCells (S : Finset V) : (homPlusCells r s).exactSum S =
    (-1) ^ #S * ((homCells (fun a b : S => r a b) s).reducedEuler + 1) := by
  rw [exactSum_eq, fullCells_onSupport_homPlusCells]

theorem altSum_homPlusCells_univ :
    (homPlusCells r s).altSum univ = -(homPlus r s).reducedEulerChar := by
  classical
  rw [neg_reducedEulerChar_eq_sum]
  unfold altSum
  refine (Fintype.sum_equiv (fibresEquiv V W).toEquiv _ _ fun σ => ?_).symm
  change _ = if fibres σ ∈ _ ∧ _ then (-1 : ℤ) ^ size (fibres σ) else 0
  rw [size_fibres]
  refine if_congr ?_ rfl rfl
  rw [and_iff_left (subset_univ _)]
  constructor
  · rintro (rfl | h)
    · exact fun a _ _ u hu => absurd (mem_fibres.1 hu) (notMem_empty _)
    · exact h.2
  · exact fun h => σ.eq_empty_or_nonempty.imp_right fun hne => ⟨hne, h⟩

theorem exactSum_homPlusCells_univ : (homPlusCells r s).exactSum univ =
    (-1) ^ Fintype.card V * ((homCells r s).reducedEuler + 1) := by
  classical
  have : Fintype (homCells r s) := Fintype.ofFinite _
  rw [ProductComplex.reducedEuler_eq_sum, sub_add_cancel, mul_sum]
  unfold exactSum
  rw [← sum_filter]
  symm
  refine sum_bij (fun η _ v => (η.1 v).1) (fun η _ => ?_) (fun η _ θ _ h => ?_)
    (fun η hη => ?_) fun η _ => ?_
  · exact mem_filter.2 ⟨mem_univ _, η.2, supp_eq_univ_iff.2 fun v => (η.1 v).2⟩
  · exact Subtype.ext (funext fun v => Subtype.ext (congrFun h v))
  · obtain ⟨-, hη, h⟩ := mem_filter.1 hη
    exact ⟨⟨fun v => ⟨η v, supp_eq_univ_iff.1 h v⟩, hη⟩, mem_univ _, rfl⟩
  · rw [size_coe, ← pow_add, add_comm]

theorem exactSum_homPlusCells_empty : (homPlusCells r s).exactSum ∅ = 1 := by
  classical
  unfold exactSum
  rw [sum_eq_single_of_mem (fun _ => ∅) (mem_univ _)]
  · rw [ite_eq_left ⟨empty_mem_homPlusCells, supp_eq_empty_iff.2 rfl⟩, size_eq_zero_iff.2 rfl,
      pow_zero]
  · exact fun η _ hη => ite_eq_right fun h => hη (supp_eq_empty_iff.1 h.2)

theorem altSum_homPlusCells_empty : (homPlusCells r s).altSum ∅ = 1 := by
  rw [altSum_eq_sum_exactSum, powerset_empty, sum_singleton, exactSum_homPlusCells_empty]

/-- The signs `(-1)^{|S| + 1}` of the nonempty subsets of a nonempty set have the sum `1`. -/
theorem sum_neg_one_pow_card_nonempty [Nonempty V] :
    ∑ S : Finset V with S.Nonempty, (-1 : ℤ) ^ (#S + 1) = 1 := by
  classical
  have h := sum_powerset_neg_one_pow_card_of_nonempty (univ_nonempty (α := V))
  rw [powerset_univ, ← add_sum_erase _ _ (mem_univ ∅), card_empty, pow_zero] at h
  have h' : (univ.erase ∅ : Finset (Finset V)) = ({S | S.Nonempty} : Finset (Finset V)) := by
    ext S
    simp [nonempty_iff_ne_empty]
  rw [h'] at h
  simp only [pow_succ, mul_neg_one, sum_neg_distrib]
  omega

/-- **The reduced Euler characteristic of `Hom₊(T, G)`** is the sum of the numbers
`(-1)^{|S| + 1} χ̃(Hom(T[S], G))` over the nonempty sets `S` of vertices of `T`, if `T` has a
vertex. -/
theorem reducedEulerChar_homPlus [Nonempty V] (r : V → V → Prop) (s : W → W → Prop) :
    (homPlus r s).reducedEulerChar = ∑ S : Finset V with S.Nonempty,
      (-1) ^ (#S + 1) * (homCells (fun a b : S => r a b) s).reducedEuler := by
  classical
  have h₁ : ∑ S : Finset V with S.Nonempty,
      (-1 : ℤ) ^ (#S + 1) * (homCells (fun a b : S => r a b) s).reducedEuler =
        -(∑ S : Finset V with S.Nonempty, (homPlusCells r s).exactSum S) -
          ∑ S : Finset V with S.Nonempty, (-1 : ℤ) ^ (#S + 1) := by
    rw [← sum_neg_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun S _ => ?_
    rw [exactSum_homPlusCells]
    ring
  have h₂ : ∑ S : Finset V, (homPlusCells r s).exactSum S =
      1 + ∑ S : Finset V with S.Nonempty, (homPlusCells r s).exactSum S := by
    rw [← add_sum_erase _ _ (mem_univ ∅), exactSum_homPlusCells_empty]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext S
    simp [nonempty_iff_ne_empty]
  have h₃ := altSum_eq_sum_exactSum (homPlusCells r s) univ
  rw [altSum_homPlusCells_univ, powerset_univ, h₂] at h₃
  rw [h₁, sum_neg_one_pow_card_nonempty]
  omega

/-- **The reduced Euler characteristic of `Hom(T, G)`** is the sum of the numbers
`(-1)^{|S| + 1} χ̃(Hom₊(T[S], G))` over the nonempty sets `S` of vertices of `T`. -/
theorem reducedEuler_hom (r : V → V → Prop) (s : W → W → Prop) :
    (homCells r s).reducedEuler = ∑ S : Finset V with S.Nonempty,
      (-1) ^ (#S + 1) * (homPlus (fun a b : S => r a b) s).reducedEulerChar := by
  classical
  have h₁ : ∑ S : Finset V with S.Nonempty,
      (-1 : ℤ) ^ (#S + 1) * (homPlus (fun a b : S => r a b) s).reducedEulerChar =
        ∑ S : Finset V with S.Nonempty, (-1 : ℤ) ^ #S * (homPlusCells r s).altSum S := by
    refine sum_congr rfl fun S _ => ?_
    rw [altSum_homPlusCells]
    ring
  have h₂ : ∑ S : Finset V, (-1 : ℤ) ^ #S * (homPlusCells r s).altSum S =
      1 + ∑ S : Finset V with S.Nonempty, (-1 : ℤ) ^ #S * (homPlusCells r s).altSum S := by
    rw [← add_sum_erase _ _ (mem_univ ∅), altSum_homPlusCells_empty, card_empty, pow_zero, one_mul]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext S
    simp [nonempty_iff_ne_empty]
  have h₃ := exactSum_univ (homPlusCells r s)
  rw [exactSum_homPlusCells_univ, h₂] at h₃
  have h₄ := mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℤ) ≠ 0)) h₃
  rw [h₁]
  omega

/-! ### Complete graphs -/

/-- The reduced Euler characteristic of `Hom₊(T, K_ι)`. -/
theorem reducedEulerChar_homPlus_ne (r : V → V → Prop) :
    (homPlus r fun i j : W => i ≠ j).reducedEulerChar =
      (-1) ^ (Fintype.card W + 1) * (indepComplex r).reducedEulerChar ^ Fintype.card W := by
  classical
  rw [← reducedEulerChar_map_equiv _ (swapSigma V W), map_homPlus_ne, ← neg_inj,
    neg_reducedEulerChar_iJoinPre, prod_const, card_univ, neg_pow]
  ring

/-- **The reduced Euler characteristic of `Hom(T, K_n)`** in terms of the independence complexes of
the induced subgraphs of `T`. -/
theorem reducedEuler_hom_ne (r : V → V → Prop) :
    (homCells r fun i j : W => i ≠ j).reducedEuler = ∑ S : Finset V with S.Nonempty,
      (-1) ^ (Fintype.card W + #S) *
        (indepComplex fun a b : S => r a b).reducedEulerChar ^ Fintype.card W := by
  rw [reducedEuler_hom]
  refine sum_congr rfl fun S _ => ?_
  rw [reducedEulerChar_homPlus_ne, ← mul_assoc, ← pow_add]
  congr 1
  rw [neg_one_pow_congr]
  simp only [Nat.even_add, Nat.even_add_one]
  tauto

/-- The independence complex of a complete graph consists of points. -/
theorem reducedEulerChar_indepComplex_ne :
    (indepComplex fun a b : V => a ≠ b).reducedEulerChar = Fintype.card V - 1 := by
  classical
  have hfin : (indepComplex fun a b : V => a ≠ b).faces.Finite := Set.toFinite _
  have h : hfin.toFinset = univ.image fun v : V => {v} := by
    ext σ
    rw [Set.Finite.mem_toFinset, mem_image]
    constructor
    · rintro ⟨⟨v, hv⟩, h⟩
      refine ⟨v, mem_univ _, (eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw => ?_⟩).symm⟩
      exact not_not.1 (h w hw v hv)
    · rintro ⟨v, -, rfl⟩
      refine ⟨singleton_nonempty v, fun a ha b hb => ?_⟩
      rw [mem_singleton.1 ha, mem_singleton.1 hb]
      exact fun h => h rfl
  rw [PreAbstractSimplicialComplex.reducedEulerChar_def,
    PreAbstractSimplicialComplex.eulerChar_eq_sum_toFinset hfin, h,
    sum_image fun _ _ _ _ h => singleton_injective h]
  simp

/-- **The reduced Euler characteristic of `Hom(K_m, K_n)`**, `n ≥ 1`. -/
theorem reducedEuler_hom_complete [Nonempty W] :
    (homCells (fun a b : V => a ≠ b) fun i j : W => i ≠ j).reducedEuler =
      ∑ k ∈ Ico 1 (Fintype.card V), (-1) ^ (Fintype.card W + k + 1) *
        ((Fintype.card V).choose (k + 1) : ℤ) * (k : ℤ) ^ Fintype.card W := by
  classical
  have hn : Fintype.card W ≠ 0 := Fintype.card_ne_zero
  have h : ∀ S : Finset V, (-1 : ℤ) ^ (Fintype.card W + #S) *
      (indepComplex fun a b : S => (a : V) ≠ b).reducedEulerChar ^ Fintype.card W =
        (-1) ^ (Fintype.card W + #S) * ((#S : ℤ) - 1) ^ Fintype.card W := by
    intro S
    have h' : (fun a b : S => (a : V) ≠ b) = fun a b => a ≠ b := by
      funext a b
      rw [Ne, Ne, Subtype.ext_iff]
    rw [h', reducedEulerChar_indepComplex_ne, Fintype.card_coe]
  rw [reducedEuler_hom_ne, sum_congr rfl fun S _ => h S]
  have h₂ := add_sum_erase univ (fun S : Finset V => (-1 : ℤ) ^ (Fintype.card W + #S) *
    ((#S : ℤ) - 1) ^ Fintype.card W) (mem_univ ∅)
  have h₃ : (univ.erase ∅ : Finset (Finset V)) = ({S | S.Nonempty} : Finset (Finset V)) := by
    ext S
    simp [nonempty_iff_ne_empty]
  rw [h₃, ← powerset_univ, sum_powerset_apply_card fun j => (-1 : ℤ) ^ (Fintype.card W + j) *
    ((j : ℤ) - 1) ^ Fintype.card W, sum_range_succ', card_empty, card_univ, Nat.choose_zero_right,
    one_smul, add_comm (_ * _), powerset_univ] at h₂
  rw [add_right_cancel h₂, sum_subset (s₁ := Ico 1 (Fintype.card V))
    (s₂ := range (Fintype.card V)) (fun k hk => mem_range.2 (mem_Ico.1 hk).2)]
  · refine sum_congr rfl fun k _ => ?_
    push_cast
    rw [nsmul_eq_mul, add_sub_cancel_right]
    ring
  · intro k hk hk'
    have : k = 0 := by
      rw [mem_range] at hk
      rw [mem_Ico] at hk'
      omega
    rw [this, Nat.cast_zero, zero_pow hn, mul_zero]

end Hom

end TopComb
