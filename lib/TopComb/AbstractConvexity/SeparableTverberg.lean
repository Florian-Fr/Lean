module

public import TopComb.AbstractConvexity.Halfspace
public import TopComb.AbstractConvexity.Helly
public import TopComb.Piercing.ManyNets

/-!
# Partition numbers of separable convexity spaces

Let a convexity space be separable, that is, every point outside a convex set can be separated from
the set by a halfspace. If the Helly number is at most `h` and the halfspaces have VC dimension at
most `d`, then the partition numbers satisfy `r_t = O(d h log (2 h)) t`. In particular they are
linear in `t`, with a factor `O(r² log r)` for spaces of Radon number `r`.

* `TopComb.AbstractConvexity.HellyBound.exists_centerpoint`: **a centerpoint**: for `n` points there
  is a point `z` such that all halfspaces that contain `z` contain at least `n / h` of the points.
* `TopComb.AbstractConvexity.IsSeparatingFamily.mem_hull_of_forall`: a point `z` lies in the hull of
  finitely many points that meet all halfspaces containing `z`.
* `TopComb.AbstractConvexity.IsSeparable.partitionBound`: **the bound for the partition numbers**
  `r_t ≤ 2 ⌈32 d h log₂ (2 h)⌉ t`.
* `TopComb.AbstractConvexity.IsSeparable.partitionBound_of_radonNumber_le`: the bound
  `r_t ≤ 2 ⌈32 (r - 1)² log₂ (2 (r - 1))⌉ t` for spaces of Radon number at most `r`.
* `TopComb.AbstractConvexity.IsSeparable.partitionBound_of_hellyBound_two`: the bound
  `r_t ≤ 256 (r - 1) t` for spaces of Radon number at most `r` and Helly number at most `2`.

## The proof

Let `z` be a centerpoint of the given points. By `TopComb.Piercing.exists_pairwise_disjoint_epsNets`
the points contain `t` pairwise disjoint `1 / h`-nets for the halfspaces. Each of the nets meets all
halfspaces that contain `z`. So `z` lies in the hull of each net.

## References

* M. Cho, A. F. Holmsen, A. Jung, H. Liu, *Strong invariants and Tverberg numbers in convexity
  spaces*, arXiv:2607.29403.
-/

@[expose] public section

open Finset
open TopComb.Piercing
open scoped Function

namespace TopComb.AbstractConvexity

variable {X α ι : Type*} {C : Convex.ClosureSpace X} {𝓗 𝓡 : Set (Set X)} {d h r t : ℕ}

/-! ### Centerpoints -/

/-- **A centerpoint for large subfamilies.** Let the Helly number be at most `h`. For every nonempty
finite family of `n` points there is a point `z` that lies in the hull of each subfamily with more
than `(1 - 1 / h) n` points. -/
theorem HellyBound.exists_mem_hull_of_card_compl_lt [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hh : HellyBound C h) (x : ι → X) :
    ∃ z, ∀ A : Finset ι, h * #Aᶜ < Fintype.card ι → z ∈ C.hull (x '' (A : Set ι)) := by
  obtain ⟨z, hz⟩ := hh.biInter_nonempty
    (s := univ.filter fun A : Finset ι => h * #Aᶜ < Fintype.card ι)
    (U := fun A : Finset ι => C.hull (x '' (A : Set ι))) (fun A _ => C.hull_mem _)
    fun G hG hGh => by
      -- the members of at most `h` large subfamilies have a common index
      obtain ⟨i, hi⟩ : ∃ i, ∀ A ∈ G, i ∈ A := by
        by_contra! hcon
        have h1 : Fintype.card ι ≤ ∑ A ∈ G, #Aᶜ := by
          rw [← card_univ]
          refine (card_le_card fun i _ => ?_).trans card_biUnion_le
          obtain ⟨A, hA, hiA⟩ := hcon i
          exact mem_biUnion.2 ⟨A, hA, mem_compl.2 hiA⟩
        obtain ⟨A₀, hA₀, -⟩ := hcon (Classical.arbitrary ι)
        have h2 : ∑ A ∈ G, h * #Aᶜ < ∑ _A ∈ G, Fintype.card ι :=
          sum_lt_sum_of_nonempty ⟨A₀, hA₀⟩ fun A hA => (mem_filter.1 (hG hA)).2
        rw [← mul_sum, sum_const, smul_eq_mul] at h2
        exact absurd (h2.trans_le (Nat.mul_le_mul_right _ hGh))
          (not_lt.2 (Nat.mul_le_mul_left h h1))
      exact ⟨x i, Set.mem_iInter₂.2 fun A hA => C.subset_hull _ ⟨i, hi A hA, rfl⟩⟩
  exact ⟨z, fun A hA => Set.mem_iInter₂.1 hz A (mem_filter.2 ⟨mem_univ _, hA⟩)⟩

open scoped Classical in
/-- **A centerpoint of Helly type** (Lemma 5.1(1) of arXiv:2607.29403). Let the Helly number be at
most `h`. For every nonempty finite family of `n` points, which may coincide, there is a point `z`
such that every halfspace that contains `z` contains at least `n / h` of the points. Otherwise the
points in the complementary halfspace are more than `(1 - 1 / h) n`, and `z` lies in their hull. -/
theorem HellyBound.exists_centerpoint [Fintype ι] [Nonempty ι] (hh : HellyBound C h) (x : ι → X) :
    ∃ z, ∀ γ ∈ halfspaces C, z ∈ γ → Fintype.card ι ≤ h * #{i | x i ∈ γ} := by
  obtain ⟨z, hz⟩ := hh.exists_mem_hull_of_card_compl_lt x
  refine ⟨z, fun γ hγ hzγ => ?_⟩
  by_contra! hlt
  refine C.hull_min ?_ hγ.2 (hz (univ.filter fun i => x i ∉ γ) ?_) hzγ
  · rintro _ ⟨i, hi, rfl⟩
    simpa using hi
  · rwa [compl_filter, filter_congr fun i _ => not_not]

/-- **From nets to hulls** (Lemma 5.1(2) of arXiv:2607.29403). Let `𝓗` be a separating family of
convex sets, for example the family of all halfspaces of a separable convexity space. If a finite
set `A` of points meets the complement of every member of `𝓗` that does not contain `z`, then `z`
lies in the hull of `A`. For a separable space this means that `A` meets all halfspaces that contain
`z`. -/
theorem IsSeparatingFamily.mem_hull_of_forall (h𝓗 : IsSeparatingFamily C 𝓗) {A : Set X}
    (hA : A.Finite) {z : X} (h : ∀ γ ∈ 𝓗, z ∉ γ → ∃ y ∈ A, y ∉ γ) : z ∈ C.hull A := by
  by_contra hz
  obtain ⟨γ, hγ, hAγ, hzγ⟩ := h𝓗.exists_separating A hA z hz
  obtain ⟨y, hy, hyγ⟩ := h γ hγ hzγ
  exact hyγ (hAγ hy)

/-! ### Partition numbers -/

/-- The traces of the members of a family `𝓡` on a finite family of points, which may coincide, have
at most the VC dimension of `𝓡`. -/
theorem VCDimLE.vcDim_le [DecidableEq α] (h : VCDimLE 𝓡 d) (x : α → X)
    {𝒜 : Finset (Finset α)} (h𝒜 : ∀ S ∈ 𝒜, ∃ γ ∈ 𝓡, ∀ a, a ∈ S ↔ x a ∈ γ) : 𝒜.vcDim ≤ d := by
  classical
  refine Finset.sup_le fun T hT => ?_
  by_contra! hlt
  obtain ⟨T₁, hT₁, hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hlt)
  have key (T' : Finset α) (hT' : T' ⊆ T₁) : ∃ γ ∈ 𝓡, ∀ a ∈ T₁, x a ∈ γ ↔ a ∈ T' := by
    obtain ⟨u, hu, hTu⟩ := (mem_shatterer.1 hT).mono_right hT₁ hT'
    obtain ⟨γ, hγ, hx⟩ := h𝒜 u hu
    refine ⟨γ, hγ, fun a ha => ?_⟩
    rw [← hx, ← hTu]
    simp [ha]
  have hinj : Set.InjOn x T₁ := fun a ha b hb hab => by
    obtain ⟨γ, -, hγ⟩ := key {a} (singleton_subset_iff.2 ha)
    have h1 := (hγ a ha).2 (mem_singleton_self a)
    rw [hab] at h1
    exact (mem_singleton.1 ((hγ b hb).1 h1)).symm
  obtain ⟨S, -, hS⟩ := h (T₁.image x) (by rw [card_image_of_injOn hinj, hc])
  obtain ⟨γ, hγ, hx⟩ := key {a ∈ T₁ | x a ∈ S} (filter_subset _ _)
  refine hS γ hγ fun y hy => ?_
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hy
  rw [hx a ha, mem_filter]
  exact and_iff_right ha

/-- For `ε = 1 / h` the number of elements of the nets is `⌈32 d h log₂ (2 h)⌉`. -/
theorem netSize_one_div (d h : ℕ) :
    netSize d (1 / h) = ⌈32 * (d : ℝ) * h * Real.logb 2 (2 * h)⌉₊ := by
  rw [netSize, div_div_eq_mul_div, div_one, div_div_eq_mul_div, div_one, mul_assoc 32 (d : ℝ)]

/-- **The bound for the partition numbers, for a separating family of halfspaces.** Let `𝓗` be a
family of halfspaces with VC dimension at most `d` that separates finite sets from the points
outside their hulls, and let the Helly number be at most `h`. Then any `2 ⌈32 d h log₂ (2 h)⌉ t`
points, which may coincide, can be divided into `t` parts whose hulls have a common point. -/
theorem IsSeparatingFamily.partitionBound (h𝓗 : IsSeparatingFamily C 𝓗)
    (hhalf : 𝓗 ⊆ halfspaces C) (hvc : VCDimLE 𝓗 d) (hh : HellyBound C h) (hd : 1 ≤ d) (h1 : 1 ≤ h)
    (ht : 1 ≤ t) :
    PartitionBound C t (2 * ⌈32 * (d : ℝ) * h * Real.logb 2 (2 * h)⌉₊ * t) := by
  classical
  have h1' : (1 : ℝ) ≤ h := by exact_mod_cast h1
  have hε : (0 : ℝ) < 1 / h := by positivity
  have hε1 : (1 : ℝ) / h ≤ 1 := (div_le_one (by linarith)).2 h1'
  rw [← netSize_one_div]
  set s := netSize d (1 / h) with hs
  have hs0 : 0 < s := by
    have h2 := (netSize_spec hd hε hε1).1
    rw [← hs] at h2
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero] at h2
      linarith
    · exact h0
  have hn : 0 < 2 * s * t := by positivity
  intro x
  have : Nonempty (Fin (2 * s * t)) := ⟨⟨0, hn⟩⟩
  obtain ⟨z, hz⟩ := hh.exists_centerpoint x
  -- the traces of the complements of the members of `𝓗`
  let 𝒜 : Finset (Finset (Fin (2 * s * t))) := univ.filter fun S => ∃ γ ∈ 𝓗,
    S = univ.filter fun i => x i ∉ γ
  have hvc' : 𝒜.vcDim ≤ d := hvc.compl.vcDim_le x fun S hS => by
    obtain ⟨γ, hγ, rfl⟩ := (mem_filter.1 hS).2
    exact ⟨γᶜ, ⟨γ, hγ, rfl⟩, fun a => by simp⟩
  obtain ⟨N, hdis, -, hN⟩ := exists_pairwise_disjoint_epsNets (q := t) hd hvc' hε hε1
    (by rw [Fintype.card_fin])
  have key (j : Fin t) : z ∈ C.hull (x '' (N j : Set _)) := by
    refine h𝓗.mem_hull_of_forall ((N j).finite_toSet.image x) fun γ hγ hzγ => ?_
    obtain ⟨i, hi, hiγ⟩ := hN j (univ.filter fun i => x i ∉ γ)
        (mem_filter.2 ⟨mem_univ _, γ, hγ, rfl⟩) (by
      have h2 := hz γᶜ (compl_mem_halfspaces (hhalf hγ)) hzγ
      simp only [Set.mem_compl_iff] at h2
      rw [one_div, inv_mul_le_iff₀ (by linarith)]
      exact_mod_cast h2)
    exact ⟨x i, ⟨i, hi, rfl⟩, by simpa using hiγ⟩
  refine ⟨fun i => if hi : ∃ j, i ∈ N j then hi.choose else ⟨0, ht⟩, z, Set.mem_iInter.2 fun j =>
    C.hull_mono (Set.image_mono fun i hi => ?_) (key j)⟩
  have hi' : ∃ j, i ∈ N j := ⟨j, hi⟩
  simp only [Set.mem_preimage, dite_eq_left hi', Set.mem_singleton_iff]
  by_contra hne
  exact disjoint_left.1 (hdis hne) hi'.choose_spec hi

/-- **The partition numbers of separable convexity spaces** (Theorem 5.3 of arXiv:2607.29403). Let a
separable convexity space have Helly number at most `h`, and let its halfspaces have VC dimension at
most `d`, where `d, h ≥ 1`. For `t ≥ 1` any `2 ⌈32 d h log₂ (2 h)⌉ t` points, which may coincide,
can be divided into `t` parts whose hulls have a common point. The logarithm of `2 h` in place of
`h` covers the case `h = 1`. -/
theorem IsSeparable.partitionBound (hC : IsSeparable C) (hvc : VCDimLE (halfspaces C) d)
    (hh : HellyBound C h) (hd : 1 ≤ d) (h1 : 1 ≤ h) (ht : 1 ≤ t) :
    PartitionBound C t (2 * ⌈32 * (d : ℝ) * h * Real.logb 2 (2 * h)⌉₊ * t) :=
  hC.isSeparatingFamily.partitionBound subset_rfl hvc hh hd h1 ht

/-- **The partition numbers of separable convexity spaces** (Theorem 1.3 of arXiv:2607.29403):
`r_t ≤ 2 ⌈32 d h log₂ (2 h)⌉ t` for Helly number at most `h` and VC dimension at most `d` of the
halfspaces, `d, h, t ≥ 1`. -/
theorem IsSeparable.partitionNumber_le (hC : IsSeparable C) (hvc : VCDimLE (halfspaces C) d)
    (hh : HellyBound C h) (hd : 1 ≤ d) (h1 : 1 ≤ h) (ht : 1 ≤ t) :
    partitionNumber C t ≤ (2 * ⌈32 * (d : ℝ) * h * Real.logb 2 (2 * h)⌉₊ * t : ℕ) :=
  (partitionNumber_le_iff ht).2 (hC.partitionBound hvc hh hd h1 ht)

/-- **The partition numbers of separable convexity spaces in terms of the Radon number**
(Corollary 5.4 of arXiv:2607.29403). If a separable convexity space has Radon number at most
`r`, `r ≥ 2`, then any `2 ⌈32 (r - 1)² log₂ (2 (r - 1))⌉ t` points, which may coincide, can be
divided into `t` parts whose hulls have a common point. By Levi's inequality the Helly number is at
most `r - 1`, and by the lemma of Moran and Yehudayoff the halfspaces have VC dimension at most
`r - 1`. -/
theorem IsSeparable.partitionBound_of_radonNumber_le (hC : IsSeparable C)
    (hr : C.radonNumber 2 ≤ r) (hr2 : 2 ≤ r) (ht : 1 ≤ t) :
    PartitionBound C t (2 * ⌈32 * ((r : ℝ) - 1) ^ 2 * Real.logb 2 (2 * ((r : ℝ) - 1))⌉₊ * t) := by
  have h1 := hC.partitionBound (vcDimLE_halfspaces hr) (hellyBound_of_radonNumber_le hr)
    (by omega) (by omega) ht
  rw [Nat.cast_sub (by omega), Nat.cast_one] at h1
  rwa [sq, ← mul_assoc]

/-- **Separable convexity spaces with Helly number at most two.** If the Radon number is at most
`r`, `r ≥ 2`, then `256 (r - 1) t` points, which may coincide, can be divided into `t` parts whose
hulls have a common point. So the partition numbers are `O(r) t`. This is a remark after Theorem 1.3
of arXiv:2607.29403. -/
theorem IsSeparable.partitionBound_of_hellyBound_two (hC : IsSeparable C)
    (hr : C.radonNumber 2 ≤ r) (hr2 : 2 ≤ r) (hh : HellyBound C 2) (ht : 1 ≤ t) :
    PartitionBound C t (256 * (r - 1) * t) := by
  have h1 := hC.partitionBound (vcDimLE_halfspaces hr) hh (by omega) one_le_two ht
  have h2 : Real.logb 2 (2 * (2 : ℕ)) = 2 := by
    rw [show (2 : ℝ) * (2 : ℕ) = 2 ^ (2 : ℝ) by norm_num]
    exact Real.logb_rpow two_pos (by norm_num)
  have h3 : 32 * ((r - 1 : ℕ) : ℝ) * (2 : ℕ) * 2 = (128 * (r - 1) : ℕ) := by
    push_cast
    ring
  rw [h2, h3, Nat.ceil_natCast] at h1
  exact (by ring : 2 * (128 * (r - 1)) * t = 256 * (r - 1) * t) ▸ h1

end TopComb.AbstractConvexity
