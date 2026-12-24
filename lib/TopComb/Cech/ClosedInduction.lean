module

public import TopComb.Cech.FinitisticCover

/-!
# Properties of closed sets that hold locally

Let `C` be a closed subset of a paracompact Hausdorff space `B` and `P` a property of closed subsets
of `C` such that

* if `P` holds for `D`, `D'` and `D ∩ D'`, it holds for `D ∪ D'`;
* if `P` holds for the members of a locally finite family of pairwise disjoint closed sets, it holds
  for their union;
* every point of `C` has a neighbourhood `W` such that `P` holds for all closed sets contained in
  `W ∩ C`.

Then `P` holds for `C` (`Cech.closed_induction`). There is no assumption on the dimension of the
coverings of `C`, in contrast to `Cech.Finitistic.exists_closed_cover`.

**Proof.** We may take `C = B` and a property that passes to closed subsets. Ostrand's sets
(`Cech.ostrandSet`) for the finite sets with `n + 1` elements, `n = 0, 1, …`, give an open covering
`O₀, O₁, …` of `B` whose members are unions of disjoint families of small open sets. Let `(sₙ)` be a
partition of unity subordinate to it. The property holds for the support `Aₙ` of `sₙ`. The function
`φ = ∑ n sₙ` is continuous, and `{φ ≤ k} ⊆ A₀ ∪ ⋯ ∪ A_k`. The sets `φ⁻¹[2k, 2k + 1]`, `k = 0, 1, …`,
form a locally finite disjoint family of closed sets, and so do the sets `φ⁻¹[2k + 1, 2k + 2]`.
Hence `B` is the union of two closed sets with the property. The covering `O₀, O₁, …` is that of
J. Milnor's construction of countable trivializing coverings of numerable bundles.
-/

@[expose] public section

noncomputable section

open Set Topology Filter

universe u

namespace TopComb.Cech

section Height

variable {B : Type*} [TopologicalSpace B] (s : PartitionOfUnity ℕ B)

/-- The function `∑ n sₙ` of a partition of unity `(sₙ)` indexed by the natural numbers. -/
def heightFunction (x : B) : ℝ := ∑ᶠ n, s n x • (n : ℝ)

theorem continuous_heightFunction : Continuous (heightFunction s) :=
  s.continuous_finsum_smul fun _ _ _ => continuousAt_const

theorem heightFunction_nonneg (x : B) : 0 ≤ heightFunction s x :=
  finsum_nonneg fun n => mul_nonneg (s.nonneg n x) n.cast_nonneg

/-- If `∑ n sₙ(x) ≤ k`, then `x` lies in the support of `sₙ` for some `n ≤ k`. -/
theorem exists_mem_tsupport_of_heightFunction_le {x : B} {k : ℕ} (hx : heightFunction s x ≤ k) :
    ∃ n ≤ k, x ∈ tsupport (s n) := by
  by_contra! h
  have h0 : ∀ n ≤ k, s n x = 0 := fun n hn => image_eq_zero_of_notMem_tsupport (h n hn)
  have hfin := s.locallyFinite.point_finite x
  have h₁ : heightFunction s x = ∑ n ∈ hfin.toFinset, s n x * n :=
    finsum_eq_sum_of_support_subset _ fun n hn => hfin.mem_toFinset.2 fun h0 => hn (by simp [h0])
  have h₂ : ∑ n ∈ hfin.toFinset, s n x = 1 :=
    (finsum_eq_sum_of_support_subset _ fun n hn => hfin.mem_toFinset.2 hn).symm.trans
      (s.sum_eq_one (mem_univ x))
  have h₃ : ((k : ℝ) + 1) * ∑ n ∈ hfin.toFinset, s n x ≤ heightFunction s x := by
    rw [h₁, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    by_cases hn : n ≤ k
    · simp [h0 n hn]
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast not_le.1 hn) (s.nonneg n x)
  rw [h₂] at h₃
  linarith

end Height

variable {B : Type u} [TopologicalSpace B]

/-- A family of pairwise disjoint sets that are open in the closed union of the family is a locally
finite family of closed sets. -/
theorem isClosed_and_locallyFinite_of_disjoint_open {S : Type*} {D : Set B} (hD : IsClosed D)
    {U : S → Set B} (hU : ∀ s, IsOpen (U s)) (hd : Pairwise fun s t => Disjoint (U s) (U t))
    (hDU : D ⊆ ⋃ s, U s) :
    (∀ s, IsClosed (D ∩ U s)) ∧ LocallyFinite fun s => D ∩ U s := by
  refine ⟨fun s => ?_, fun x => ?_⟩
  · have : D ∩ U s = D \ ⋃ t : {t // t ≠ s}, U t.1 := by
      ext x
      refine and_congr_right fun hx => ⟨fun hs ht => ?_, fun h => ?_⟩
      · obtain ⟨t, ht⟩ := mem_iUnion.1 ht
        exact disjoint_left.1 (hd t.2) ht hs
      · obtain ⟨t, ht⟩ := mem_iUnion.1 (hDU hx)
        by_cases hts : t = s
        · exact hts ▸ ht
        · exact absurd (mem_iUnion.2 ⟨⟨t, hts⟩, ht⟩) h
    rw [this]
    exact hD.sdiff (isOpen_iUnion fun t => hU t.1)
  · by_cases hx : x ∈ D
    · obtain ⟨s, hs⟩ := mem_iUnion.1 (hDU hx)
      refine ⟨U s, (hU s).mem_nhds hs, (finite_singleton s).subset ?_⟩
      rintro t ⟨y, ⟨-, hyt⟩, hys⟩
      by_contra hts
      exact disjoint_left.1 (hd hts) hyt hys
    · refine ⟨Dᶜ, hD.isOpen_compl.mem_nhds hx, finite_empty.subset ?_⟩
      rintro t ⟨y, ⟨hy, -⟩, hy'⟩
      exact hy' hy

variable [T2Space B] [ParacompactSpace B] {P : Set B → Prop}

/-- The case of `Cech.closed_induction` of the whole space and a property that passes to closed
subsets. -/
theorem closed_induction_univ
    (hmono : ∀ D D', IsClosed D → IsClosed D' → D' ⊆ D → P D → P D')
    (hunion : ∀ D D', IsClosed D → IsClosed D' → P D → P D' → P (D ∪ D'))
    (hdisj : ∀ {S : Type u} (D : S → Set B), (∀ s, IsClosed (D s)) → LocallyFinite D →
      (Pairwise fun s t => Disjoint (D s) (D t)) → (∀ s, P (D s)) → P (⋃ s, D s))
    (hloc : ∀ x, ∃ W, IsOpen W ∧ x ∈ W ∧ ∀ D, IsClosed D → D ⊆ W → P D) : P univ := by
  classical
  choose W hWo hxW hW using hloc
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ W hWo
    fun x _ => mem_iUnion.2 ⟨x, hxW x⟩
  -- the countable covering
  let I : ℕ → Type _ := fun n => {T : Finset B // T.card = n + 1}
  let O : ℕ → Set B := fun n => ⋃ T : I n, ostrandSet f T.1
  obtain ⟨s, hs⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ O
    (fun n => isOpen_iUnion fun T => isOpen_ostrandSet f T.1) fun x _ => by
      have h := Finset.card_pos.2 (posFinset_nonempty f x)
      exact mem_iUnion.2 ⟨(posFinset f x).card - 1, mem_iUnion.2
        ⟨⟨posFinset f x, by omega⟩, mem_ostrandSet_posFinset f x⟩⟩
  have hA : ∀ n, P (tsupport (s n)) := fun n => by
    have hcl : IsClosed (tsupport (s n)) := isClosed_tsupport _
    have hd : Pairwise fun T T' : I n => Disjoint (ostrandSet f T.1) (ostrandSet f T'.1) :=
      fun T T' h => disjoint_ostrandSet f (Subtype.coe_injective.ne h) (T.2.trans T'.2.symm)
    obtain ⟨h₁, h₂⟩ := isClosed_and_locallyFinite_of_disjoint_open hcl
      (fun T : I n => isOpen_ostrandSet f T.1) hd (hs n)
    have key := hdisj (fun T : I n => tsupport (s n) ∩ ostrandSet f T.1) h₁ h₂
      (fun T T' h => (hd h).mono inter_subset_right inter_subset_right) fun T => by
        obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < T.1.card)
        exact hW x _ (h₁ T) (inter_subset_right.trans (ostrandSet_subset f hf hx))
    rwa [← inter_iUnion, inter_eq_left.2 (hs n)] at key
  -- finite unions
  have hfinite : ∀ k : ℕ, IsClosed (⋃ n ∈ Finset.range k, tsupport (s n)) ∧
      P (⋃ n ∈ Finset.range k, tsupport (s n)) := fun k => by
    induction k with
    | zero =>
      have h0 := hdisj (fun x : PEmpty => x.elim) (fun x => x.elim) (fun x => ⟨univ, univ_mem,
        toFinite _⟩) (fun x => x.elim) fun x => x.elim
      simpa using h0
    | succ k ih =>
      rw [Finset.range_add_one, Finset.set_biUnion_insert]
      exact ⟨(isClosed_tsupport _).union ih.1, hunion _ _ (isClosed_tsupport _) ih.1 (hA k) ih.2⟩
  have hφ := continuous_heightFunction s
  have hP : ∀ a b : ℕ, P (heightFunction s ⁻¹' Icc (a : ℝ) b) := fun a b =>
    hmono _ _ (hfinite (b + 1)).1 (isClosed_Icc.preimage hφ) (fun x hx => by
      obtain ⟨n, hn, hx⟩ := exists_mem_tsupport_of_heightFunction_le s hx.2
      exact mem_iUnion₂.2 ⟨n, Finset.mem_range.2 (by omega), hx⟩) (hfinite (b + 1)).2
  -- the annuli
  have hann : ∀ e : ℕ, IsClosed (⋃ k : ℕ, heightFunction s ⁻¹'
      Icc ((2 * k + e : ℕ) : ℝ) ((2 * k + e + 1 : ℕ) : ℝ)) ∧ P (⋃ k : ℕ, heightFunction s ⁻¹'
      Icc ((2 * k + e : ℕ) : ℝ) ((2 * k + e + 1 : ℕ) : ℝ)) := fun e => by
    have hlf : LocallyFinite fun k : ℕ =>
        heightFunction s ⁻¹' Icc ((2 * k + e : ℕ) : ℝ) ((2 * k + e + 1 : ℕ) : ℝ) := by
      refine LocallyFinite.preimage_continuous (fun y => ?_) hφ
      obtain ⟨N, hN⟩ := exists_nat_gt y
      refine ⟨Iio (N : ℝ), Iio_mem_nhds hN, (finite_lt_nat N).subset ?_⟩
      rintro k ⟨z, ⟨hz, -⟩, hz'⟩
      have : 2 * k + e < N := by exact_mod_cast hz.trans_lt hz'
      exact (by omega : k < N)
    refine ⟨hlf.isClosed_iUnion fun k => isClosed_Icc.preimage hφ, ?_⟩
    have hdis : Pairwise fun k l : ℕ => Disjoint
        (heightFunction s ⁻¹' Icc ((2 * k + e : ℕ) : ℝ) ((2 * k + e + 1 : ℕ) : ℝ))
        (heightFunction s ⁻¹' Icc ((2 * l + e : ℕ) : ℝ) ((2 * l + e + 1 : ℕ) : ℝ)) :=
      fun k l h => disjoint_left.2 fun x hx hx' => h <| by
        have h₁ : 2 * k + e ≤ 2 * l + e + 1 := by exact_mod_cast hx.1.trans hx'.2
        have h₂ : 2 * l + e ≤ 2 * k + e + 1 := by exact_mod_cast hx'.1.trans hx.2
        omega
    have key := hdisj (S := ULift.{_} ℕ) (fun k => heightFunction s ⁻¹'
      Icc ((2 * k.down + e : ℕ) : ℝ) ((2 * k.down + e + 1 : ℕ) : ℝ))
      (fun k => isClosed_Icc.preimage hφ) (hlf.comp_injective ULift.down_injective)
      (fun k l h => hdis (ULift.down_injective.ne h)) fun k => hP _ _
    refine Eq.subst ?_ key
    exact ULift.down_surjective.iUnion_comp fun k : ℕ =>
      heightFunction s ⁻¹' Icc ((2 * k + e : ℕ) : ℝ) ((2 * k + e + 1 : ℕ) : ℝ)
  refine Eq.subst ?_ (hunion _ _ (hann 0).1 (hann 1).1 (hann 0).2 (hann 1).2)
  refine eq_univ_of_forall fun x => ?_
  have h₁ := Nat.floor_le (heightFunction_nonneg s x)
  have h₂ := (Nat.lt_floor_add_one (heightFunction s x)).le
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' ⌊heightFunction s x⌋₊
  · refine Or.inl (mem_iUnion.2 ⟨k, ?_, ?_⟩)
    · rwa [add_zero, ← hk]
    · rw [add_zero, ← hk]
      exact_mod_cast h₂
  · refine Or.inr (mem_iUnion.2 ⟨k, ?_, ?_⟩)
    · rwa [← hk]
    · rw [← hk]
      exact_mod_cast h₂

/-- **Properties of closed sets that hold locally.** Let `C` be a closed subset of a paracompact
Hausdorff space and `P` a property of closed subsets of `C`. Suppose that `P` holds for `D ∪ D'` if
it holds for `D`, `D'` and `D ∩ D'`, that it holds for the union of a locally finite family of
pairwise disjoint closed sets if it holds for the members, and that every point of `C` has a
neighbourhood `W` such that `P` holds for all closed sets contained in `W ∩ C`. Then `P` holds for
`C`. -/
theorem closed_induction {B : Type u} [TopologicalSpace B] [T2Space B] [ParacompactSpace B]
    {P : Set B → Prop} {C : Set B} (hC : IsClosed C)
    (hunion : ∀ D D', IsClosed D → IsClosed D' → D ⊆ C → D' ⊆ C → P D → P D' → P (D ∩ D') →
      P (D ∪ D'))
    (hdisj : ∀ {S : Type u} (D : S → Set B), (∀ s, IsClosed (D s)) → LocallyFinite D →
      (Pairwise fun s t => Disjoint (D s) (D t)) → (∀ s, D s ⊆ C) → (∀ s, P (D s)) →
        P (⋃ s, D s))
    (hloc : ∀ x ∈ C, ∃ W, IsOpen W ∧ x ∈ W ∧ ∀ D, IsClosed D → D ⊆ C → D ⊆ W → P D) : P C := by
  have key : ∀ D, IsClosed D → D ⊆ univ → P (D ∩ C) := by
    refine closed_induction_univ (P := fun D => ∀ D', IsClosed D' → D' ⊆ D → P (D' ∩ C))
      (fun D D' _ _ h hD E hE hED => hD E hE (hED.trans h)) (fun D D' hD hD' h h' E hE hED => ?_)
      (fun {S} D hD hlf hd h E hE hED => ?_) fun x => ?_
    · have : E ∩ C = E ∩ D ∩ C ∪ E ∩ D' ∩ C := by
        rw [← union_inter_distrib_right, ← inter_union_distrib_left, inter_eq_left.2 hED]
      rw [this]
      refine hunion _ _ ((hE.inter hD).inter hC) ((hE.inter hD').inter hC) inter_subset_right
        inter_subset_right (h _ (hE.inter hD) inter_subset_right)
        (h' _ (hE.inter hD') inter_subset_right) ?_
      rw [← inter_inter_distrib_right]
      exact h _ ((hE.inter hD).inter (hE.inter hD')) (inter_subset_left.trans inter_subset_right)
    · have : E ∩ C = ⋃ s, E ∩ D s ∩ C := by
        rw [← iUnion_inter, ← inter_iUnion, inter_eq_left.2 hED]
      rw [this]
      exact hdisj _ (fun s => (hE.inter (hD s)).inter hC)
        (hlf.subset fun s => inter_subset_left.trans inter_subset_right)
        (fun s t hst => (hd hst).mono (inter_subset_left.trans inter_subset_right)
          (inter_subset_left.trans inter_subset_right)) (fun s => inter_subset_right)
        fun s => h s _ (hE.inter (hD s)) inter_subset_right
    · by_cases hx : x ∈ C
      · obtain ⟨W, hW, hxW, h⟩ := hloc x hx
        exact ⟨W, hW, hxW, fun D _ hDW E hE hED => h _ (hE.inter hC) inter_subset_right
          (inter_subset_left.trans (hED.trans hDW))⟩
      · refine ⟨Cᶜ, hC.isOpen_compl, hx, fun D _ hDW E _ hED => ?_⟩
        rw [(disjoint_compl_left.mono_left (hED.trans hDW)).inter_eq]
        have h0 := hdisj (fun x : PEmpty => x.elim) (fun x => x.elim) (fun x => ⟨univ, univ_mem,
          toFinite _⟩) (fun x => x.elim) (fun x => x.elim) fun x => x.elim
        simpa using h0
  have := key C hC (subset_univ C)
  rwa [inter_self] at this

end TopComb.Cech
