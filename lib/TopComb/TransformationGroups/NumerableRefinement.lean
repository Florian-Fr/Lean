module

public import Mathlib.Topology.UnitInterval
public import TauCeti.Topology.PartitionOfUnity.Shrink
public import TauCeti.Topology.Order.Lattice
public import TauCeti.Topology.Semicontinuity.CompactInfimum

/-!
# Dold's subdivision lemma for numerable covers of a cylinder

T. tom Dieck, *Transformation Groups*, I(8.14). For a numerable cover of `B × I` there is
a numerable cover of `B` such that over each member a uniform subdivision of `I` refines
the given cover. Each closed segment may even be extended by any prescribed number of mesh
lengths on either side, intersecting with `I`. No separation or paracompactness of `B` is needed.

For each subdivision and choice of one index per segment, take the minimum of the chosen
partition functions over their segments. This family is locally finite at each fixed mesh
by evaluation at the left endpoints. To make it locally finite over all meshes, subtract
a multiple of the total weight of earlier levels and take the positive part. This adapts
the tube argument for fibrations in TauCeti's `Topology/Homotopy/HurewiczFibration/Numerable`.
All weights depend only on the original functions along a fibre. In particular the
construction preserves invariance under an action on the base.
-/

@[expose] public section
noncomputable section

open Function Set Filter Topology unitInterval

universe v u

namespace TopComb

namespace DoldRefinement

variable (L m : ℕ)

/-- The left endpoint of the `k`-th part of a subdivision into `m+1` equal parts. -/
def anchor (k : Fin (m + 1)) : I :=
  ⟨(k : ℝ) / (m + 1 : ℝ), by positivity,
    div_le_one_of_le₀ (by exact_mod_cast k.isLt.le) (by positivity)⟩

/-- A closed segment enlarged by `L` mesh lengths on each side, inside the unit interval. -/
def segment (k : Fin (m + 1)) : Set I :=
  {t | ((k : ℝ) - L) / (m + 1 : ℝ) ≤ t ∧
    (t : ℝ) ≤ ((k : ℝ) + 1 + L) / (m + 1 : ℝ)}

theorem anchor_mem (k : Fin (m + 1)) : anchor m k ∈ segment L m k :=
  ⟨div_le_div_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) (by positivity),
    div_le_div_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg _))) (by positivity)⟩

instance (k : Fin (m + 1)) : Nonempty (segment L m k) := ⟨⟨_, anchor_mem L m k⟩⟩

instance (k : Fin (m + 1)) : CompactSpace (segment L m k) :=
  isCompact_iff_compactSpace.mp (IsClosed.isCompact
    ((isClosed_le continuous_const continuous_subtype_val).inter
      (isClosed_le continuous_subtype_val continuous_const)))

/-- The subdivision covers the entire interval, including its two endpoints. -/
theorem iUnion_segment : (⋃ k, segment L m k) = univ := by
  refine eq_univ_of_forall fun t ↦ mem_iUnion.mpr ?_
  let y := (t : ℝ) * (m + 1 : ℝ)
  let k : Fin (m + 1) := ⟨min ⌊y⌋₊ m, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hk : (k : ℝ) ≤ y :=
    (show (k : ℝ) ≤ ⌊y⌋₊ by exact_mod_cast (min_le_left ⌊y⌋₊ m)).trans
      (Nat.floor_le (mul_nonneg t.2.1 (by positivity)))
  have hk' : y ≤ (k : ℝ) + 1 := by
    rcases le_total ⌊y⌋₊ m with h | h
    · simpa only [k, min_eq_left h] using (Nat.lt_floor_add_one y).le
    · simp only [k, min_eq_right h]
      exact mul_le_of_le_one_left (by positivity) t.2.2
  exact ⟨k, (div_le_iff₀ (by positivity : 0 < (m + 1 : ℝ))).mpr
    ((sub_le_self _ (Nat.cast_nonneg _)).trans hk),
    (le_div_iff₀ (by positivity : 0 < (m + 1 : ℝ))).mpr
      (hk'.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))⟩

theorem dist_anchor_le {k : Fin (m + 1)} {t : I} (ht : t ∈ segment L m k) :
    dist t (anchor m k) ≤ (1 / (m + 1 : ℝ)) * ((L : ℝ) + 1) := by
  rw [Subtype.dist_eq, Real.dist_eq]
  change |(t : ℝ) - (k : ℝ) / (m + 1 : ℝ)| ≤ _
  rcases ht with ⟨h₁, h₂⟩
  rw [sub_div] at h₁
  rw [add_div, add_div] at h₂
  rw [div_mul_eq_mul_div, one_mul, add_div]
  exact abs_le.mpr ⟨by linarith [show 0 ≤ 1 / (m + 1 : ℝ) by positivity], by linarith⟩

variable {ι : Type v} {B : Type u} [TopologicalSpace B] (ρ : PartitionOfUnity ι (B × I))

/-- The minimum of all the designated functions on their respective segments. -/
def weight (a : Fin (m + 1) → ι) : C(B, ℝ) :=
  ⟨fun x ↦ ⨅ k : Fin (m + 1), ⨅ t : segment L m k, ρ (a k) (x, t.1),
    TauCeti.continuous_ciInf_of_finite fun k ↦
      (by fun_prop : Continuous fun p : segment L m k × B ↦
        ρ (a k) (p.2, p.1.1)).iInf_of_compactSpace⟩

theorem weight_nonneg (a : Fin (m + 1) → ι) (x : B) : 0 ≤ weight L m ρ a x :=
  le_ciInf fun k ↦ le_ciInf fun t ↦ ρ.nonneg (a k) (x, t.1)

theorem weight_le (a : Fin (m + 1) → ι) (x : B) (k : Fin (m + 1)) {t : I}
    (ht : t ∈ segment L m k) : weight L m ρ a x ≤ ρ (a k) (x, t) := by
  have h₁ := (finite_range fun j : Fin (m + 1) ↦
    ⨅ s : segment L m j, ρ (a j) (x, s.1)).bddBelow
  have h₂ : BddBelow (range fun s : segment L m k ↦ ρ (a k) (x, s.1)) :=
    ⟨0, forall_mem_range.2 fun s ↦ ρ.nonneg _ _⟩
  exact (ciInf_le h₁ k).trans (ciInf_le h₂ ⟨t, ht⟩)

theorem weight_le_one (a : Fin (m + 1) → ι) (x : B) : weight L m ρ a x ≤ 1 :=
  (weight_le L m ρ a x 0 (anchor_mem L m 0)).trans (ρ.le_one _ _)

/-- Apply the Lebesgue number lemma on the fibre, then minimize over compact segments. -/
theorem exists_weight_pos (x : B) :
    ∃ (n : ℕ) (a : Fin (n + 1) → ι), 0 < weight L n ρ a x := by
  let W : ι → Set I := fun i ↦ {t | 0 < ρ i (x, t)}
  have ho : ∀ i, IsOpen (W i) := fun i ↦ isOpen_lt continuous_const (by fun_prop)
  have hc : (univ : Set I) ⊆ ⋃ i, W i :=
    fun t _ ↦ mem_iUnion.mpr (ρ.exists_pos (mem_univ (x, t)))
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho hc
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < δ / ((L : ℝ) + 1) by positivity)
  have hseg (k : Fin (n + 1)) : ∃ i, segment L n k ⊆ W i := by
    obtain ⟨i, hi⟩ := hball (anchor n k) (mem_univ _)
    exact ⟨i, fun _ ht ↦ hi ((dist_anchor_le L n ht).trans_lt
      ((lt_div_iff₀ (by positivity : 0 < (L : ℝ) + 1)).mp hn))⟩
  choose a ha using hseg
  obtain ⟨k, hk⟩ := exists_eq_ciInf_of_finite (f := fun k : Fin (n + 1) ↦
    ⨅ t : segment L n k, ρ (a k) (x, t.1))
  refine ⟨n, a, ?_⟩
  change 0 < ⨅ j : Fin (n + 1), ⨅ t : segment L n j, ρ (a j) (x, t.1)
  rw [← hk]
  exact (Continuous.lowerSemicontinuous (by fun_prop)).lt_ciInf_iff.mpr fun t ↦ ha k t.2

/-- Only finitely many choices of indices at a given subdivision can contribute near `x`. -/
theorem locallyFinite_weight : LocallyFinite fun a ↦ support (weight L m ρ a) := by
  intro x
  let F : Fin (m + 1) → Finset ι := fun k ↦ ρ.fintsupport (x, anchor m k)
  have hF : ∀ᶠ y in 𝓝 x, ∀ k, ρ.finsupport (y, anchor m k) ⊆ F k := by
    refine eventually_all.mpr fun k ↦ ?_
    exact (show Continuous fun y : B ↦ (y, anchor m k) by fun_prop).continuousAt.eventually
      (ρ.eventually_finsupport_subset (x, anchor m k))
  refine ⟨_, hF, (Fintype.piFinset F).finite_toSet.subset ?_⟩
  rintro a ⟨y, hy, h⟩
  have hp : 0 < weight L m ρ a y := lt_of_le_of_ne (weight_nonneg L m ρ a y) (Ne.symm hy)
  exact Fintype.mem_piFinset.mpr fun k ↦ h k ((ρ.mem_finsupport _).mpr
    (hp.trans_le (weight_le L m ρ a y k (anchor_mem L m k))).ne')

/-- Total weight at one subdivision. -/
def mass : C(B, ℝ) :=
  ⟨fun x ↦ ∑ᶠ a, weight L m ρ a x,
    continuous_finsum (fun a ↦ (weight L m ρ a).continuous) (locallyFinite_weight L m ρ)⟩

theorem mass_nonneg (x : B) : 0 ≤ mass L m ρ x :=
  finsum_nonneg fun a ↦ weight_nonneg L m ρ a x

theorem mass_pos (x : B) (h : ∃ a, 0 < weight L m ρ a x) : 0 < mass L m ρ x :=
  finsum_pos (fun a ↦ weight_nonneg L m ρ a x) h ((locallyFinite_weight L m ρ).point_finite x)

/-- A choice of a mesh and one original cover member for each segment. -/
abbrev Index (ι : Type v) := Σ m : ℕ, Fin (m + 1) → ι

/-- Suppress sufficiently fine subdivisions after a positive weight appears. -/
def cut (j : Index ι) : C(B, ℝ) :=
  ⟨fun x ↦ max 0 (weight L j.1 ρ j.2 x - (j.1 : ℝ) *
    ∑ n ∈ Finset.range j.1, mass L n ρ x), by fun_prop⟩

theorem cut_nonneg (j : Index ι) (x : B) : 0 ≤ cut L ρ j x := le_max_left _ _

theorem weight_pos_of_cut (j : Index ι) (x : B) (h : 0 < cut L ρ j x) :
    0 < weight L j.1 ρ j.2 x := by
  have hle : 0 ≤ (j.1 : ℝ) * ∑ n ∈ Finset.range j.1, mass L n ρ x :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ mass_nonneg L _ ρ x)
  exact hle.trans_lt (sub_pos.mp ((lt_max_iff.mp h).resolve_left (lt_irrefl _)))

/-- The first positive subdivision survives the cut. -/
theorem exists_cut_pos (x : B) : ∃ j, 0 < cut L ρ j x := by
  classical
  have h := exists_weight_pos L ρ x
  obtain ⟨a, ha⟩ := Nat.find_spec h
  have hzero : ∑ n ∈ Finset.range (Nat.find h), mass L n ρ x = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    exact finsum_eq_zero_of_forall_eq_zero fun b ↦
      le_antisymm (le_of_not_gt fun hb ↦ Nat.find_min h (Finset.mem_range.mp hi) ⟨b, hb⟩)
        (weight_nonneg L i ρ b x)
  refine ⟨⟨Nat.find h, a⟩, lt_max_of_lt_right ?_⟩
  simpa only [hzero, mul_zero, sub_zero] using ha

/-- Near any point only finitely many subdivisions survive the cut. -/
theorem eventually_cut_bounded (x : B) :
    ∃ N : ℕ, ∀ᶠ y in 𝓝 x, ∀ j : Index ι, 0 < cut L ρ j y → j.1 < N := by
  obtain ⟨n, hn⟩ := exists_weight_pos L ρ x
  have hp := mass_pos L n ρ x hn
  let c := mass L n ρ x / 2
  have hc : 0 < c := half_pos hp
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / c)
  have hnear : ∀ᶠ y in 𝓝 x, c < mass L n ρ y :=
    (mass L n ρ).continuous.continuousAt.eventually (Ioi_mem_nhds (half_lt_self hp))
  refine ⟨max (n + 1) M, hnear.mono fun y hy j hj ↦ ?_⟩
  by_contra! h
  have hn' : n < j.1 := (le_max_left _ _).trans h
  have hM' : (M : ℝ) ≤ j.1 := by exact_mod_cast (le_max_right _ _).trans h
  have hc' : c ≤ ∑ i ∈ Finset.range j.1, mass L i ρ y :=
    hy.le.trans (Finset.single_le_sum (fun i _ ↦ mass_nonneg L i ρ y) (Finset.mem_range.mpr hn'))
  have hle := (div_lt_iff₀ hc).mp (hM.trans_le hM')
  have hlt := sub_pos.mp ((lt_max_iff.mp hj).resolve_left (lt_irrefl _))
  exact (lt_irrefl (1 : ℝ)) (((hle.trans_le (mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg _))).trans
    hlt).trans_le (weight_le_one L _ ρ _ y))

theorem locallyFinite_cut : LocallyFinite fun j ↦ support (cut L ρ j) := by
  intro x
  obtain ⟨N, hN⟩ := eventually_cut_bounded L ρ x
  choose F hF using fun i : ℕ ↦ (locallyFinite_weight L i ρ).exists_finset_support x
  have hf : ∀ᶠ y in 𝓝 x, ∀ i : Fin N, support (fun a ↦ weight L i.1 ρ a y) ⊆ F i.1 :=
    eventually_all.mpr fun i ↦ hF i.1
  refine ⟨_, hN.and hf, ((Finset.range N).sigma F).finite_toSet.subset ?_⟩
  rintro j ⟨y, hy, hyN, hyF⟩
  have h : 0 < cut L ρ j y := lt_of_le_of_ne (cut_nonneg L ρ j y) (Ne.symm hy)
  have hlt := hyN j h
  exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hlt,
    hyF ⟨j.1, hlt⟩ (weight_pos_of_cut L ρ j y h).ne'⟩

/-- The partition on the base, indexed by the subdivision data. -/
def partition : PartitionOfUnity (Index ι) B :=
  PartitionOfUnity.ofExistsPos (cut L ρ) (locallyFinite_cut L ρ)
    (cut_nonneg L ρ) (exists_cut_pos L ρ)

/-- For a given subdivision, all tubes above the open support land in the designated sets. -/
theorem tube_subset (U : ι → Set (B × I)) (hU : ∀ i, support (ρ i) ⊆ U i) (j : Index ι)
    (k : Fin (j.1 + 1)) :
    support (partition L ρ j) ×ˢ segment L j.1 k ⊆ U (j.2 k) := by
  rintro ⟨x,t⟩ ⟨hx,ht⟩
  rw [partition, PartitionOfUnity.support_ofExistsPos] at hx
  have h : 0 < cut L ρ j x := lt_of_le_of_ne (cut_nonneg L ρ j x) (Ne.symm hx)
  exact hU _ ((weight_pos_of_cut L ρ j x h).trans_le (weight_le L _ ρ _ x k ht)).ne'

theorem partition_congr {x y : B} (h : ∀ i t, ρ i (x, t) = ρ i (y, t)) (j : Index ι) :
    partition L ρ j x = partition L ρ j y := by
  have hw (n : ℕ) (a : Fin (n + 1) → ι) : weight L n ρ a x = weight L n ρ a y := by
    simp only [weight, ContinuousMap.coe_mk, h]
  have hm (n : ℕ) : mass L n ρ x = mass L n ρ y := by
    simp only [mass, ContinuousMap.coe_mk, hw]
  have hc (i : Index ι) : cut L ρ i x = cut L ρ i y := by
    simp only [cut, ContinuousMap.coe_mk, hw, hm]
  simp only [partition, PartitionOfUnity.ofExistsPos_apply, hc]

end DoldRefinement

open DoldRefinement

variable {ι : Type v} {B : Type u} [TopologicalSpace B]

/-- **Dold's subdivision lemma, tom Dieck I(8.14).** Over each member of a numerable
cover of the base, every slab of a uniform subdivision is contained in one member of the
original cover. The parameter `L` permits arbitrary fixed padding in units of the mesh. -/
theorem exists_numerable_tube_refinement (ρ : PartitionOfUnity ι (B × I))
    (U : ι → Set (B × I)) (hU : ∀ i, support (ρ i) ⊆ U i) (L : ℕ) :
    ∃ (J : Type v) (V : J → Set B) (ν : PartitionOfUnity J B) (m : J → ℕ)
      (a : ∀ j, Fin (m j + 1) → ι),
      (∀ j, IsOpen (V j)) ∧ (∀ j, support (ν j) ⊆ V j) ∧
      ∀ j (k : Fin (m j + 1)) x, x ∈ V j → ∀ t : I,
        ((k : ℝ) - L) / (m j + 1 : ℝ) ≤ t →
        (t : ℝ) ≤ ((k : ℝ) + 1 + L) / (m j + 1 : ℝ) → (x, t) ∈ U (a j k) :=
  ⟨Index ι, fun j ↦ support (partition L ρ j), partition L ρ, Sigma.fst, Sigma.snd,
    fun _ ↦ Continuous.isOpen_support (ContinuousMap.continuous _), fun _ ↦ Subset.rfl,
    fun j k _ hx _ h₁ h₂ ↦ tube_subset L ρ U hU j k ⟨hx, h₁, h₂⟩⟩

/-- Equivariant form with closed-support subordination. The open sets form a locally
finite cover, and both the sets and their partition functions are invariant. -/
theorem exists_invariant_numerable_tube_refinement {Γ : Type*} [SMul Γ B]
    (ρ : PartitionOfUnity ι (B × I)) (U : ι → Set (B × I))
    (hU : ∀ i, support (ρ i) ⊆ U i) (hinv : ∀ i (g : Γ) b t, ρ i (g • b, t) = ρ i (b, t))
    (L : ℕ) :
    ∃ (J : Type v) (V : J → Set B) (ν : PartitionOfUnity J B) (m : J → ℕ)
      (a : ∀ j, Fin (m j + 1) → ι),
      (∀ j, IsOpen (V j)) ∧ LocallyFinite V ∧ (⋃ j, V j) = univ ∧ ν.IsSubordinate V ∧
      (∀ j (g : Γ) x, g • x ∈ V j ↔ x ∈ V j) ∧ (∀ j (g : Γ) x, ν j (g • x) = ν j x) ∧
      ∀ j (k : Fin (m j + 1)), V j ×ˢ segment L (m j) k ⊆ U (a j k) := by
  let π := partition L ρ
  have hπ (g : Γ) (x : B) (j : Index ι) : π j (g • x) = π j x :=
    partition_congr L ρ (fun i t ↦ hinv i g x t) j
  refine ⟨Index ι, fun j ↦ support (π j), π.shrink, Sigma.fst, Sigma.snd,
    fun _ ↦ Continuous.isOpen_support (ContinuousMap.continuous _), π.locallyFinite,
    eq_univ_of_forall ?_, π.tsupport_shrink_subset_support, ?_, ?_, tube_subset L ρ U hU⟩
  · intro x
    obtain ⟨j, hj⟩ := π.exists_pos (mem_univ x)
    exact mem_iUnion.mpr ⟨j, hj.ne'⟩
  · intro j g x
    simp only [mem_support, hπ g x]
  · intro j g x
    simp only [PartitionOfUnity.shrink_apply, hπ g x]

/-- For countably indexed covers the new partition can again be indexed by `ℕ`. Each
chosen function of the original partition is strictly positive throughout its slab above
the closed support of the new function. -/
theorem exists_countable_tube_refinement {Γ : Type*} [SMul Γ B]
    (ρ : PartitionOfUnity ℕ (B × I)) (hinv : ∀ i (g : Γ) b t, ρ i (g • b, t) = ρ i (b, t))
    (L : ℕ) :
    ∃ (ν : PartitionOfUnity ℕ B) (m : ℕ → ℕ) (a : ∀ j, Fin (m j + 1) → ℕ),
      (∀ j (g : Γ) x, ν j (g • x) = ν j x) ∧
      ∀ j (k : Fin (m j + 1)) x, x ∈ tsupport (ν j) → ∀ t ∈ segment L (m j) k,
        0 < ρ (a j k) (x, t) := by
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := Index ℕ)
  let π := partition L ρ
  let ν : PartitionOfUnity ℕ B :=
    { toFun := fun j ↦ π.shrink (e j)
      locallyFinite' := π.shrink.locallyFinite.comp_injective e.injective
      nonneg' := fun j x ↦ π.shrink.nonneg _ x
      sum_eq_one' := fun x hx ↦ (finsum_comp_equiv e (f := fun i ↦ π.shrink i x)).trans
        (π.shrink.sum_eq_one hx)
      sum_le_one' := fun x ↦ (finsum_comp_equiv e (f := fun i ↦ π.shrink i x)).trans_le
        (π.shrink.sum_le_one x) }
  refine ⟨ν, fun j ↦ (e j).1, fun j ↦ (e j).2, ?_, ?_⟩
  · intro j g x
    have hπ (i : Index ℕ) : π i (g • x) = π i x :=
      partition_congr L ρ (fun i t ↦ hinv i g x t) i
    change π.shrink (e j) (g • x) = π.shrink (e j) x
    simp only [PartitionOfUnity.shrink_apply, hπ]
  · intro j k x hx t ht
    have hx' := π.tsupport_shrink_subset_support (e j) hx
    exact tube_subset L ρ (fun i ↦ {p | 0 < ρ i p})
      (fun i p hp ↦ lt_of_le_of_ne (ρ.nonneg i p) (Ne.symm hp)) (e j) k ⟨hx', ht⟩

end TopComb
