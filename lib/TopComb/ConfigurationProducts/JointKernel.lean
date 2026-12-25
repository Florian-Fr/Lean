module

public import TopComb.ConfigurationRestriction.TreeSplitting

/-!
# The joint kernel of the restrictions to pairs of configurations

Let `d = k + 1`, let `W_n = F(ℝ^d, n)/𝔖_n`, and let `n = N + 1`. For `a + b = n` with `a, b ≥ 1` the
map `W_a × W_b → W_n` places two configurations in disjoint balls. The classes `x ∈ Hⁱ(W_n; 𝔽₂)`
whose restrictions to `W_a × W_b` vanish for all these pairs `(a, b)` form the *joint kernel*
(`jointKernel`).

* `finrank_jointKernel_le`: for `n ≥ 2` the dimension of the joint kernel is at most the number of
  the sequences `1 ≤ i₁ ≤ ⋯ ≤ i_s ≤ k` with `2 ^ s = n` and `i₁ + 2 i₂ + ⋯ + 2^{s-1} i_s = i`.

A class of positive degree is represented by a cocycle of the complex of cells. The value of the
cocycle at a critical cell depends only on the class. If the word of the critical cell has at least
two letters, then it is a concatenation, and the value is zero for the classes in the joint kernel.
The critical cells whose words have one letter correspond to the sequences above.

See Sections 4.3 and 4.4 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open Module
open TopComb.Height (F R H)
open TopComb.Geometry (UnorderedEuclidean)
open TopComb.Postnikov (pull)
open TopComb.ConfigurationCells TopComb.ConfigurationCells.CellTree
open TopComb.ConfigurationRestriction

namespace TopComb.ConfigurationProducts

/-- The sequences `1 ≤ i₁ ≤ ⋯ ≤ i_s ≤ k` with `2 ^ s = n` and `i₁ + 2 i₂ + ⋯ + 2^{s-1} i_s = i`. -/
abbrev SequenceOf (k n i : ℕ) : Type :=
  {I : IndexSequence k // 2 ^ I.1.length = n ∧ lowerDegree I.1 = i}

instance (k n i : ℕ) : Finite (SequenceOf k n i) := by
  let f (I : SequenceOf k n i) : IndexMonomial k n i := ⟨{I.1}, by simpa using I.2.1,
    by simpa using I.2.2⟩
  exact .of_injective f fun I J h ↦
    Subtype.ext (Multiset.singleton_inj.1 (congrArg Subtype.val h))

variable {k N i : ℕ}

theorem cut_add (c : Fin N) : c.1 + 1 + (N - c.1) = N + 1 := by omega

variable (k N i) in
/-- **The joint kernel**: the classes in `Hⁱ(W_{N+1}; 𝔽₂)` whose restrictions to `W_a × W_b` vanish
for all `a, b ≥ 1` with `a + b = N + 1`. -/
def jointKernel : Submodule F (H (UnorderedEuclidean (k + 1) (N + 1)) i) :=
  ⨅ c : Fin N, LinearMap.ker (pull (splitMap k (cut_add c)) R i).hom

theorem mem_jointKernel {x : H (UnorderedEuclidean (k + 1) (N + 1)) i} :
    x ∈ jointKernel k N i ↔ ∀ c : Fin N, pull (splitMap k (cut_add c)) R i x = 0 := by
  rw [jointKernel, Submodule.mem_iInf]
  rfl

/-- The word of the cell `l` is critical and has one letter. -/
def IsSingle (l : Fin N → Fin (k + 1)) : Prop :=
  ∃ s : Critical (k + 1), (treePairing (k + 1)).ι s = shape l ∧ s.1.card = 1

/-- The critical cells of codimension `i` with one letter are at most as many as the sequences. -/
theorem card_single_le (T : Finset (Fin N → Fin (k + 1)))
    (hT : ∀ l ∈ T, IsSingle l ∧ codim l = i) : T.card ≤ Nat.card (SequenceOf k (N + 1) i) := by
  have h (l : T) : ∃ I : SequenceOf k (N + 1) i, ∃ s : Critical (k + 1),
      (treePairing (k + 1)).ι s = shape l.1 ∧ s.1 = {(Gen.equiv k).symm I.1} := by
    obtain ⟨⟨s, hs, hc⟩, hi⟩ := hT l.1 l.2
    obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 hc
    have h1 := (exists_shape_eq_critical_iff s i).1 ⟨l.1, hi, hs⟩
    rw [hz, Multiset.map_singleton, Multiset.sum_singleton, Multiset.map_singleton,
      Multiset.sum_singleton] at h1
    exact ⟨⟨Gen.equiv k z, h1⟩, s, hs, hz.trans (by rw [Equiv.symm_apply_apply])⟩
  choose f s hs hf using h
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective f fun l l' hl ↦ Subtype.ext (shape_injective ?_)
  rw [← hs, ← hs, Subtype.ext ((hf l).trans ((congrArg _ (by rw [hl])).trans (hf l').symm))]

/-- If the word of a critical cell `l` has at least two letters, then `l c = 0` for some `c`. -/
theorem exists_apply_eq_zero {l : Fin N → Fin (k + 1)}
    (hl : l ∈ (shapePairing (k + 1) N).unmatched) (h : ¬ IsSingle l) :
    ∃ c, (l c).1 = 0 := by
  obtain ⟨s, hs⟩ := mem_unmatched_shapePairing.1 hl
  have hc : s.1.card ≠ 1 := fun h1 ↦ h ⟨s, hs, h1⟩
  have hlen := length_labels_shape l
  rw [← hs, treePairing_ι] at hlen
  rw [treePairing_ι] at hs
  have hw : (decreasingWord s.1).length ≠ 1 := by
    rwa [← Multiset.coe_card, coe_decreasingWord]
  match hw' : decreasingWord s.1 with
  | [] =>
    rw [hw'] at hlen
    simp [labels_word] at hlen
  | [z] => exact absurd (congrArg List.length hw') hw
  | z :: y :: w =>
    rw [hw'] at hlen hs
    have hsum (v : List (Gen k)) : (labels (d := k + 1) (v.map genTree)).length =
        (v.map fun z ↦ 2 ^ (Gen.indices z).length).sum := by
      rw [labels_word, List.length_flatMap, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun z _ ↦ (genTree_properties z).1)
    rw [hsum, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons] at hlen
    have h1 := Nat.two_pow_pos (Gen.indices z).length
    have h2 := Nat.two_pow_pos (Gen.indices y).length
    refine ⟨⟨2 ^ (Gen.indices z).length - 1, by omega⟩,
      apply_eq_zero_of_shape_eq_append (u := [z].map genTree) (v := (y :: w).map genTree)
        hs.symm ?_⟩
    rw [hsum, List.map_singleton, List.sum_singleton]
    exact (Nat.sub_add_cancel h1).symm

/-- A cocycle that represents a class in the joint kernel vanishes at the critical cells whose words
have at least two letters. -/
theorem apply_eq_zero_of_mem_jointKernel
    {x : H (UnorderedEuclidean (k + 1) (N + 1)) (i + 1)} (hx : x ∈ jointKernel k N (i + 1))
    {z : CellIndex (k + 1) N (i + 1) → F} (hzx : cellClassMap (k + 1) N i z =
      pull (.subtypeVal (chartUnion (upTo (k + 1) N (i + 1)))) R (i + 1) x)
    (l : CellIndex (k + 1) N (i + 1)) (hl : l.1 ∈ (shapePairing (k + 1) N).unmatched)
    (h : ¬ IsSingle l.1) : z l = 0 := by
  obtain ⟨c, hc⟩ := exists_apply_eq_zero hl h
  obtain ⟨y, hy, -, hyx⟩ := exists_cocycle_of_pull_eq_zero (cut_add c) rfl (mem_jointKernel.1 hx c)
  have h1 : z - y ∈ LinearMap.ker (cellClassMap (k + 1) N i) := by
    rw [LinearMap.mem_ker, map_sub, hzx, hyx, sub_self]
  rw [ker_cellClassMap] at h1
  obtain ⟨w, hw⟩ := h1
  have h2 : coboundary (k + 1) N i w l = 0 := by
    rw [coboundary_apply]
    refine Finset.sum_eq_zero fun l' _ ↦ ?_
    rw [ZMod.natCast_eq_zero_iff_even.2 (even_card_of_mem_unmatched hl l'.1 (by rw [l.2, l'.2])),
      zero_mul]
  rw [hw, Pi.sub_apply, hy l hc, sub_zero] at h2
  exact h2

variable (k N i) in
/-- The cocycles that vanish at the critical cells whose words have at least two letters. -/
def singleCocycles : Submodule F (CellIndex (k + 1) N (i + 1) → F) where
  carrier := {z | coboundary (k + 1) N (i + 1) z = 0 ∧
    ∀ l, l.1 ∈ (shapePairing (k + 1) N).unmatched → ¬ IsSingle l.1 → z l = 0}
  add_mem' := fun ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ ⟨by rw [map_add, h1, h3, add_zero],
    fun l hl h ↦ by rw [Pi.add_apply, h2 l hl h, h4 l hl h, add_zero]⟩
  zero_mem' := ⟨map_zero _, fun _ _ _ ↦ rfl⟩
  smul_mem' := fun r _ ⟨h1, h2⟩ ↦ ⟨by rw [map_smul, h1, smul_zero],
    fun l hl h ↦ by rw [Pi.smul_apply, h2 l hl h, smul_zero]⟩

/-- The classes of these cocycles form a space whose dimension is at most the number of the
sequences. -/
theorem finrank_map_singleCocycles_le :
    finrank F ((singleCocycles k N i).map (cellClassMap (k + 1) N i)) ≤
      Nat.card (SequenceOf k (N + 1) (i + 1)) := by
  classical
  let T := ((shapePairing (k + 1) N).unmatched.filter IsSingle).filter fun l ↦ codim l = i + 1
  let r : (CellIndex (k + 1) N (i + 1) → F) →ₗ[F] ({l // l ∈ T} → F) :=
    LinearMap.funLeft F F fun l ↦ ⟨l.1, (Finset.mem_filter.1 l.2).2⟩
  let Z := singleCocycles k N i
  have hker : LinearMap.ker (r.domRestrict Z) ≤
      LinearMap.ker ((cellClassMap (k + 1) N i).domRestrict Z) := by
    rintro ⟨z, hz⟩ hr
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, ← LinearMap.mem_ker, ker_cellClassMap]
    refine (shapePairing (k + 1) N).mem_range_coboundary
      (fun a ha l hl ↦ even_card_of_mem_unmatched ha l hl) z hz.1 fun a ha ↦ ?_
    by_cases h : IsSingle a.1
    · exact congrFun hr ⟨a.1, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨ha, h⟩, a.2⟩⟩
    · exact hz.2 a ha h
  have h1 := Submodule.finrank_mono hker
  have h2 := LinearMap.finrank_range_add_finrank_ker (r.domRestrict Z)
  have h3 := LinearMap.finrank_range_add_finrank_ker ((cellClassMap (k + 1) N i).domRestrict Z)
  have h4 := Submodule.finrank_le (LinearMap.range (r.domRestrict Z))
  rw [LinearMap.range_domRestrict] at h3
  rw [finrank_fintype_fun_eq_card, Fintype.card_coe] at h4
  have h5 := card_single_le (i := i + 1) T fun l hl ↦
    ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hl).1).2, (Finset.mem_filter.1 hl).2⟩
  change finrank F (Z.map _) ≤ _
  omega

/-- **The dimension of the joint kernel.** For `n = N + 1 ≥ 2` the classes in `Hⁱ(W_n; 𝔽₂)` whose
restrictions to `W_a × W_b` vanish for all `a, b ≥ 1` with `a + b = n` form a space whose dimension
is at most the number of the sequences `1 ≤ i₁ ≤ ⋯ ≤ i_s ≤ k` with `2 ^ s = n` and
`i₁ + 2 i₂ + ⋯ + 2^{s-1} i_s = i`. -/
theorem finrank_jointKernel_le (hN : 1 ≤ N) (i : ℕ) :
    finrank F (jointKernel k N i) ≤ Nat.card (SequenceOf k (N + 1) i) := by
  cases i with
  | zero =>
    have h : jointKernel k N 0 = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx ↦
      eq_zero_of_pull_splitMap_zero (cut_add ⟨0, hN⟩) (mem_jointKernel.1 hx ⟨0, hN⟩)
    rw [h, finrank_bot]
    exact Nat.zero_le _
  | succ i =>
    let r := (pull (.subtypeVal (chartUnion (upTo (k + 1) N (i + 1)))) R (i + 1)).hom
    have h1 : (jointKernel k N (i + 1)).map r ≤
        (singleCocycles k N i).map (cellClassMap (k + 1) N i) := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, -, hz, hzx⟩ := exists_cocycle_of_pull_eq_zero (cut_add ⟨0, hN⟩) rfl
        (mem_jointKernel.1 hx ⟨0, hN⟩)
      exact ⟨z, ⟨hz, apply_eq_zero_of_mem_jointKernel hx hzx⟩, hzx⟩
    exact (Submodule.equivMapOfInjective r (pull_upTo_injective (k + 1) N i) _).finrank_eq.trans_le
      ((Submodule.finrank_mono h1).trans finrank_map_singleCocycles_le)

end TopComb.ConfigurationProducts
