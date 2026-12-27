module

public import Mathlib.Data.Fintype.BigOperators
public import TopComb.AbstractConvexity.PartitionNumber

/-!
# Halfspaces and separable convexity spaces

A *halfspace* of a convexity space is a convex set whose complement is convex. The space is
*separable* (axiom `S₃` of van de Vel) if every convex set `S` and every point `x ∉ S` can be
separated by a halfspace. For statements about finite configurations a weaker property of a family
`𝓗` of convex sets is enough: every finite set and every point outside its hull are separated by a
member of `𝓗`. In a separable space the family of all halfspaces has this property.

The size of a family `𝓡` of subsets of `X` is measured by its *VC dimension* and by its *dual VC
dimension*. Both are used as predicates "at most `d`", so that no convention for unbounded families
is needed.

* `TopComb.AbstractConvexity.halfspaces`, `TopComb.AbstractConvexity.IsSeparable`.
* `TopComb.AbstractConvexity.IsSeparatingFamily`: a family of convex sets that separates finite sets
  from the points outside their hulls. `TopComb.AbstractConvexity.IsSeparable.isSeparatingFamily`
  and `TopComb.AbstractConvexity.isSeparatingFamily_of_sInter`: the halfspaces of a separable space
  and all generating families are examples.
* `TopComb.AbstractConvexity.VCDimLE`: no `d + 1` points are shattered.
* `TopComb.AbstractConvexity.DualVCDimLE`: no `d + 1` members have a complete Venn diagram.
* `TopComb.AbstractConvexity.VCDimLE.dualVCDimLE`: **Assouad's lemma**: if the VC dimension is at
  most `d`, then the dual VC dimension is smaller than `2 ^ (d + 1)`.
* `TopComb.AbstractConvexity.vcDimLE_halfspaces`: **the lemma of Moran and Yehudayoff**: if the
  Radon number is at most `r`, then the halfspaces have VC dimension at most `r - 1`.
* `TopComb.AbstractConvexity.dualVCDimLE_halfspaces`: in this case the dual VC dimension of the
  halfspaces is at most `2 ^ r - 1`.

## References

* P. Assouad, *Densité et dimension*, Ann. Inst. Fourier 33 (1983), 233–282.
* A. F. Holmsen, Z. Patáková, *The fractional Helly number for separable convexity spaces*,
  arXiv:2412.01445.
* S. Moran, A. Yehudayoff, *On weak ε-nets and the Radon number*, Discrete Comput. Geom. 64 (2020),
  1125–1140.
* M. L. J. van de Vel, *Theory of convex structures*, North-Holland, 1993.
-/

@[expose] public section

open Finset

namespace TopComb.AbstractConvexity

variable {X : Type*} {C : Convex.ClosureSpace X} {𝓗 𝓡 𝓢 : Set (Set X)} {d e : ℕ}

/-! ### Halfspaces and separation -/

variable (C) in
/-- The *halfspaces* of a convexity space: the convex sets whose complement is convex. The sets `∅`
and `X` are halfspaces. -/
def halfspaces : Set (Set X) := {γ | γ ∈ C.sets ∧ γᶜ ∈ C.sets}

/-- A set is a halfspace if it and its complement are convex. -/
theorem mem_halfspaces {γ : Set X} : γ ∈ halfspaces C ↔ γ ∈ C.sets ∧ γᶜ ∈ C.sets := Iff.rfl

/-- The complement of a halfspace is a halfspace. -/
theorem compl_mem_halfspaces {γ : Set X} (h : γ ∈ halfspaces C) : γᶜ ∈ halfspaces C :=
  ⟨h.2, by rw [compl_compl]; exact h.1⟩

variable (C) in
/-- The empty set is a halfspace. -/
theorem empty_mem_halfspaces : ∅ ∈ halfspaces C :=
  ⟨C.empty_mem, by rw [Set.compl_empty]; exact C.univ_mem⟩

variable (C) in
/-- The whole space is a halfspace. -/
theorem univ_mem_halfspaces : Set.univ ∈ halfspaces C :=
  ⟨C.univ_mem, by rw [Set.compl_univ]; exact C.empty_mem⟩

variable (C) in
/-- A convexity space is *separable* (axiom `S₃`) if for every convex set `S` and every point
`x ∉ S` there is a halfspace that contains `S` but not `x`. -/
def IsSeparable : Prop :=
  ∀ ⦃S : Set X⦄, S ∈ C.sets → ∀ ⦃x : X⦄, x ∉ S → ∃ γ ∈ halfspaces C, S ⊆ γ ∧ x ∉ γ

/-- A convexity space is separable if and only if every convex set is an intersection of
halfspaces. -/
theorem isSeparable_iff_sInter :
    IsSeparable C ↔ ∀ S ∈ C.sets, ∃ D ⊆ halfspaces C, ⋂₀ D = S := by
  constructor
  · refine fun h S hS => ⟨{γ ∈ halfspaces C | S ⊆ γ}, fun γ hγ => hγ.1, ?_⟩
    refine Set.Subset.antisymm (fun x hx => ?_) fun x hx γ hγ => hγ.2 hx
    by_contra hxS
    obtain ⟨γ, hγ, hSγ, hxγ⟩ := h hS hxS
    exact hxγ (hx γ ⟨hγ, hSγ⟩)
  · intro h S hS x hx
    obtain ⟨D, hD, rfl⟩ := h S hS
    simp only [Set.mem_sInter, not_forall] at hx
    obtain ⟨γ, hγ, hxγ⟩ := hx
    exact ⟨γ, hD hγ, Set.sInter_subset_of_mem hγ, hxγ⟩

variable (C) in
/-- A family `𝓗` of convex sets is a *separating family* if for every finite set `S` and every
point `x` outside the hull of `S` some member of `𝓗` contains `S` but not `x`. In other words, the
hulls of finite sets are intersections of members of `𝓗`. -/
structure IsSeparatingFamily (𝓗 : Set (Set X)) : Prop where
  /-- The members are convex. -/
  mem_sets : ∀ γ ∈ 𝓗, γ ∈ C.sets
  /-- The members separate finite sets from the points outside their hulls. -/
  exists_separating : ∀ S : Set X, S.Finite → ∀ x ∉ C.hull S, ∃ γ ∈ 𝓗, S ⊆ γ ∧ x ∉ γ

/-- The halfspaces of a separable convexity space are a separating family. -/
theorem IsSeparable.isSeparatingFamily (h : IsSeparable C) :
    IsSeparatingFamily C (halfspaces C) where
  mem_sets _ hγ := hγ.1
  exists_separating S _ x hx := by
    obtain ⟨γ, hγ, hSγ, hxγ⟩ := h (C.hull_mem S) hx
    exact ⟨γ, hγ, (C.subset_hull S).trans hSγ, hxγ⟩

/-- A generating family, that is, a family of convex sets such that every convex set is an
intersection of members, is a separating family. -/
theorem isSeparatingFamily_of_sInter (h𝓗 : 𝓗 ⊆ C.sets) (h : ∀ S ∈ C.sets, ∃ D ⊆ 𝓗, ⋂₀ D = S) :
    IsSeparatingFamily C 𝓗 where
  mem_sets _ hγ := h𝓗 hγ
  exists_separating S _ x hx := by
    obtain ⟨D, hD, hDS⟩ := h _ (C.hull_mem S)
    rw [← hDS] at hx
    simp only [Set.mem_sInter, not_forall] at hx
    obtain ⟨γ, hγ, hxγ⟩ := hx
    exact ⟨γ, hD hγ, (C.subset_hull S).trans (hDS ▸ Set.sInter_subset_of_mem hγ), hxγ⟩

/-- A family of convex sets that contains a separating family is a separating family. -/
theorem IsSeparatingFamily.mono (h : IsSeparatingFamily C 𝓗) (h𝓡 : 𝓗 ⊆ 𝓡) (hC : 𝓡 ⊆ C.sets) :
    IsSeparatingFamily C 𝓡 where
  mem_sets _ hγ := hC hγ
  exists_separating S hS x hx :=
    (h.exists_separating S hS x hx).imp fun _ hγ => ⟨h𝓡 hγ.1, hγ.2⟩

/-! ### VC dimension and dual VC dimension -/

/-- The *VC dimension* of the family `𝓡` of sets is at most `d`: no set `T` of `d + 1` points is
shattered, that is, some subset of `T` is not the trace of a member of `𝓡`. -/
def VCDimLE (𝓡 : Set (Set X)) (d : ℕ) : Prop :=
  ∀ T : Finset X, #T = d + 1 → ∃ S ⊆ T, ∀ γ ∈ 𝓡, ¬ ∀ x ∈ T, x ∈ γ ↔ x ∈ S

/-- The *dual VC dimension* of the family `𝓡` of sets is at most `d`: no `d + 1` members of `𝓡` have
a complete Venn diagram, that is, some of the `2 ^ (d + 1)` regions is empty. -/
def DualVCDimLE (𝓡 : Set (Set X)) (d : ℕ) : Prop :=
  ¬ ∃ γ : Fin (d + 1) → Set X, (∀ i, γ i ∈ 𝓡) ∧
    ∀ T : Set (Fin (d + 1)), ∃ x, ∀ i, x ∈ γ i ↔ i ∈ T

/-- The VC dimension is monotone in the family. -/
theorem VCDimLE.anti (h : VCDimLE 𝓡 d) (h𝓢 : 𝓢 ⊆ 𝓡) : VCDimLE 𝓢 d := fun T hT =>
  (h T hT).imp fun _ hS => ⟨hS.1, fun γ hγ => hS.2 γ (h𝓢 hγ)⟩

/-- The predicate `VCDimLE 𝓡 d` is monotone in `d`. -/
theorem VCDimLE.mono (h : VCDimLE 𝓡 d) (hde : d ≤ e) : VCDimLE 𝓡 e := fun T hT => by
  obtain ⟨T', hT', hc⟩ := exists_subset_card_eq (s := T) (n := d + 1) (by omega)
  obtain ⟨S, hS, h'⟩ := h T' hc
  exact ⟨S, hS.trans hT', fun γ hγ hx => h' γ hγ fun x hxT => hx x (hT' hxT)⟩

/-- The complements of the members of a family have the same VC dimension. -/
theorem VCDimLE.compl (h : VCDimLE 𝓡 d) : VCDimLE (compl '' 𝓡) d := fun T hT => by
  classical
  obtain ⟨S, -, h'⟩ := h T hT
  refine ⟨T \ S, sdiff_subset, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩ hx
  refine h' γ hγ fun x hxT => ?_
  have h1 := hx x hxT
  simp only [Set.mem_compl_iff, mem_sdiff, hxT, true_and] at h1
  exact not_iff_not.1 h1

/-- The bound for the VC dimension in terms of an indexed family of sets and of the traces
`{x ∈ T | x ∈ U i}`. -/
theorem VCDimLE.exists_filter_ne {ι : Type*} {U : ι → Set X} (h : VCDimLE (Set.range U) d)
    (T : Finset X) (hT : #T = d + 1) [∀ i, DecidablePred (· ∈ U i)] :
    ∃ S ⊆ T, ∀ i, {x ∈ T | x ∈ U i} ≠ S := by
  obtain ⟨S, hS, h'⟩ := h T hT
  refine ⟨S, hS, fun i hi => h' (U i) ⟨i, rfl⟩ fun x hx => ?_⟩
  simp [← hi, hx]

/-- The dual VC dimension is monotone in the family. -/
theorem DualVCDimLE.anti (h : DualVCDimLE 𝓡 d) (h𝓢 : 𝓢 ⊆ 𝓡) : DualVCDimLE 𝓢 d :=
  fun ⟨γ, hγ, hT⟩ => h ⟨γ, fun i => h𝓢 (hγ i), hT⟩

/-- A complete Venn diagram of a family with an index type of cardinality at least `d + 1`
contradicts the bound `d` for the dual VC dimension. -/
theorem DualVCDimLE.false_of_card (h : DualVCDimLE 𝓡 d) {ι : Type*} [Fintype ι]
    (hι : d + 1 ≤ Fintype.card ι) {γ : ι → Set X} (hγ : ∀ i, γ i ∈ 𝓡)
    (hT : ∀ T : Set ι, ∃ x, ∀ i, x ∈ γ i ↔ i ∈ T) : False := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (d + 1)) (β := ι) (by simpa)
  refine h ⟨γ ∘ g, fun i => hγ _, fun T => ?_⟩
  obtain ⟨x, hx⟩ := hT (g '' T)
  exact ⟨x, fun i => (hx (g i)).trans g.injective.mem_set_image⟩

/-- The predicate `DualVCDimLE 𝓡 d` is monotone in `d`. -/
theorem DualVCDimLE.mono (h : DualVCDimLE 𝓡 d) (hde : d ≤ e) : DualVCDimLE 𝓡 e :=
  fun ⟨_, hγ, hT⟩ => h.false_of_card (by simpa using hde) hγ hT

/-- **Assouad's lemma** (P. Assouad 1983; quoted in Section 1.3 of arXiv:2412.01445): if the VC
dimension of a family of sets is at most `d`, then its dual VC dimension is smaller than
`2 ^ (d + 1)`. If `2 ^ (d + 1)` members, indexed by the subsets of `{0, …, d}`, have a complete Venn
diagram, choose for each `k` a point that lies in the members `γ b` with `k ∈ b`. These `d + 1`
points are shattered. -/
theorem VCDimLE.dualVCDimLE (h : VCDimLE 𝓡 d) : DualVCDimLE 𝓡 (2 ^ (d + 1) - 1) := by
  classical
  rintro ⟨γ', hγ', hT'⟩
  have hc : Fintype.card (Finset (Fin (d + 1))) = 2 ^ (d + 1) - 1 + 1 := by
    rw [Fintype.card_finset, Fintype.card_fin, Nat.sub_add_cancel Nat.one_le_two_pow]
  let g := Fintype.equivFinOfCardEq hc
  let γ : Finset (Fin (d + 1)) → Set X := γ' ∘ g
  have hx (k : Fin (d + 1)) : ∃ x, ∀ b, x ∈ γ b ↔ k ∈ b := by
    obtain ⟨x, hx⟩ := hT' (g '' {b | k ∈ b})
    exact ⟨x, fun b => (hx (g b)).trans g.injective.mem_set_image⟩
  choose x hx using hx
  have hinj : Function.Injective x := fun k l hkl => by
    have h1 := (hx k {k}).2 (mem_singleton_self k)
    rw [hkl, hx l] at h1
    exact (mem_singleton.1 h1).symm
  obtain ⟨S, -, hS⟩ := h (univ.map ⟨x, hinj⟩) (by simp)
  refine hS (γ {k | x k ∈ S}) (hγ' _) fun y hy => ?_
  obtain ⟨k, -, rfl⟩ := mem_map.1 hy
  simpa using hx k {k | x k ∈ S}

/-! ### The halfspaces of a space with bounded Radon number -/

/-- **The lemma of Moran and Yehudayoff** (Lemma 1.5 of S. Moran, A. Yehudayoff, *On weak ε-nets and
the Radon number*; quoted in Section 1.3 of arXiv:2412.01445): if the Radon number is at most `r`,
then the halfspaces have VC dimension at most `r - 1`. Divide `r` points into two parts whose hulls
meet; no halfspace contains one part and is disjoint from the other part. -/
theorem vcDimLE_halfspaces {r : ℕ} (hr : C.radonNumber 2 ≤ r) : VCDimLE (halfspaces C) (r - 1) := by
  classical
  intro T hT
  have hr1 : 1 ≤ r := by exact_mod_cast (C.one_le_radonNumber (k := 2) one_le_two).trans hr
  obtain ⟨π, z, hz⟩ := (partitionBound_two_iff.2 hr).exists_of_le_card two_pos (s := T)
    (by omega) id
  refine ⟨{x ∈ T | π x = 0}, filter_subset _ _, fun γ hγ hx => ?_⟩
  have h0 : z ∈ γ := by
    refine image_hull_subset C hγ.1 ?_ (hz 0)
    exact fun x hxT => (hx x hxT.1).2 (mem_filter.2 hxT)
  refine image_hull_subset C hγ.2 ?_ (hz 1) h0
  intro x hxT hxγ
  have h1 := (mem_filter.1 ((hx x hxT.1).1 hxγ)).2
  rw [hxT.2] at h1
  exact one_ne_zero h1

/-- If the Radon number is at most `r`, then the halfspaces have dual VC dimension at most
`2 ^ r - 1`. -/
theorem dualVCDimLE_halfspaces {r : ℕ} (hr : C.radonNumber 2 ≤ r) :
    DualVCDimLE (halfspaces C) (2 ^ r - 1) := by
  have hr1 : 1 ≤ r := by exact_mod_cast (C.one_le_radonNumber (k := 2) one_le_two).trans hr
  have h := (vcDimLE_halfspaces hr).dualVCDimLE
  rwa [Nat.sub_add_cancel hr1] at h

end TopComb.AbstractConvexity
