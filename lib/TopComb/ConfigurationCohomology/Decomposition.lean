module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TopComb.ConfigurationCohomology.ForestPartition

/-!
# The cohomology of configuration spaces and partitions

Let `V` be a real vector space of dimension `d ≥ 2`, `ι` a finite set with `n` elements and
`F(V, ι)` the space of injective families `ι → V`. For a partition `π` of `ι` let `F_π` be the space
of the families that are injective on every block of `π`. It contains `F(V, ι)`, and it is the
product of the configuration spaces of the blocks. For every commutative ring `R` and `1 ≤ j ≤ n`
the restrictions form an isomorphism

`⨁_{π with j blocks} H^{(d-1)(n-j)}(F_π; R) ≅ H^{(d-1)(n-j)}(F(V, ι); R)`,

and the cohomology of `F(V, ι)` vanishes in all other degrees. In the paper of P. V. M. Blagojević,
W. Lück and G. M. Ziegler the summand of `π` is described by the homology of the partition lattices
of the blocks, tensored with orientation characters.

## Main definitions and results

* `bijective_toModule_blockInclusion`: the isomorphism.
* `partitionSummand R V π i`: the image of the cohomology of `F_π` in degree `i`.
* `isInternal_partitionSummand`: the cohomology is the internal direct sum of the images.
* `injective_degPull_blockInclusion`: the restriction from `F_π` is injective in all degrees.
* `free_cohomology_blockConfiguration`, `free_cohomology_injTuple` and the statements with `finite`:
  the cohomology is free of finite rank.
* `subsingleton_cohomology_blockConfiguration`: the cohomology of `F_π` vanishes above the degree
  `(d - 1) (n - |π|)`, and in the degrees that are not divisible by `d - 1`.
* `nontrivial_cohomology_injTuple_iff`: the degrees with nonzero cohomology.

## Method

The monomials for the forests (`TopComb.ConfigurationCohomology.exists_basis_forestClass`) are bases
of the cohomology of all spaces `F_π`. A forest with `n - j` edges has `j` components. If all its
edges lie in the blocks of a partition `π` with `j` blocks, then `π` is the partition into the
components. So the basis of the cohomology of `F(V, ι)` in degree `(d - 1) (n - j)` is the disjoint
union of the bases for the partitions with `j` blocks.

## References

* P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*,
  J. Topology 8 (2015), 414–456, arXiv:1207.2852, Section 3.
* F. R. Cohen, L. R. Taylor, *On the representation theory associated to the cohomology of
  configuration spaces*, Contemp. Math. 146 (1993), 91–109.
-/

@[expose] public section

noncomputable section

open Set Function CategoryTheory TauCeti TopComb.PolyhedralProducts TopComb.MomentAngleRing

namespace TopComb.ConfigurationCohomology

variable (R : Type) [CommRing R]

/-! ### Bases for an arbitrary index set -/

section Bases

variable {e : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (φ : EuclideanSpace ℝ (Fin (e + 1 + 1)) ≃L[ℝ] V) {ι : Type} {n : ℕ} (f : Fin n ≃ ι)

/-- The change of the index set as a continuous map. -/
def blockReindexMap (π : Setoid ι) :
    C(blockConfiguration V π, blockConfiguration V (π.comap f)) :=
  ⟨blockReindex f π, (blockReindex f π).continuous⟩

/-- The class of a forest on the space of a partition of `ι`, for a numbering `f` of `ι`. -/
def blockForestClass (π : Setoid ι) (g : Fin n → Fin n) :
    CohomologyRing R (TopCat.of (blockConfiguration V π)) :=
  ringPull R (blockReindexMap f π) (forestClass R φ (π.comap f) g)

/-- The class of a forest on the configuration space. -/
def injForestClass (g : Fin n → Fin n) : CohomologyRing R (TopCat.of (InjTuple V ι)) :=
  ringPull R (blockInclusion ⊤) (blockForestClass R φ f ⊤ g)

theorem ringPull_blockInclusion_blockForestClass (π : Setoid ι) (g : Forest (π.comap f)) :
    ringPull R (blockInclusion π) (blockForestClass R φ f π g.1) = injForestClass R φ f g.1 := by
  have h : π.comap f ≤ (⊤ : Setoid ι).comap f := fun _ _ _ => trivial
  rw [injForestClass, blockForestClass, blockForestClass, ← ringPull_inclusion_forestClass R φ h g.1
    g.2.2, ← ringPull_comp, ← ringPull_comp, ← ringPull_comp]
  rfl

theorem exists_blockForestClass_eq (π : Setoid ι) (g : Fin n → Fin n) :
    ∃ c, blockForestClass R φ f π g = cohomologyOf ((e + 1) * edgeCount g) c := by
  obtain ⟨c, hc⟩ := exists_forestClass_eq R φ (π.comap f) g
  exact ⟨_, (congrArg _ hc).trans (ringPull_cohomologyOf R _ _ c)⟩

/-- The forests in the blocks of a partition with a given degree. -/
abbrev DegreeForest (e : ℕ) (π : Setoid ι) (i : ℕ) : Type :=
  {g : Forest (π.comap f) // (e + 1) * edgeCount g.1 = i}

/-- The classes of forests form a basis of the cohomology of the space of a partition. -/
theorem exists_basis_blockConfiguration (π : Setoid ι) (i : ℕ) :
    ∃ b : Module.Basis (DegreeForest f e π i) R
      (CohomologyGroup R (TopCat.of (blockConfiguration V π)) i),
      ∀ g, cohomologyOf i (b g) = blockForestClass R φ f π g.1.1 := by
  obtain ⟨b, hb⟩ := exists_basis_forestClass R φ (π.comap f)
  have h₀ : Bijective (ringPull R (blockReindexMap (V := V) f π)).toLinearMap :=
    bijective_ringPull R (blockReindex (V := V) f π).toHomotopyEquiv
  let E := LinearEquiv.ofBijective _ h₀
  have hE (g) : (b.map E) g = blockForestClass R φ f π g.1 := by
    rw [Module.Basis.map_apply, hb]
    rfl
  obtain ⟨b', hb'⟩ := exists_basis_degree (b.map E) (fun g => (e + 1) * edgeCount g.1)
    (fun g => (hE g) ▸ exists_blockForestClass_eq R φ f π g.1) i
  exact ⟨b', fun g => (hb' g).trans (hE _)⟩

/-- The classes of forests form a basis of the cohomology of the configuration space. -/
theorem exists_basis_injTuple (i : ℕ) :
    ∃ b : Module.Basis (DegreeForest f e (⊤ : Setoid ι) i) R
      (CohomologyGroup R (TopCat.of (InjTuple V ι)) i),
      ∀ g, cohomologyOf i (b g) = injForestClass R φ f g.1.1 := by
  obtain ⟨b, hb⟩ := exists_basis_blockConfiguration R φ f ⊤ i
  let E := degPullEquiv R (injTupleHomeomorph (V := V) (ι := ι)).toHomotopyEquiv i
  refine ⟨b.map E, fun g => ?_⟩
  rw [Module.Basis.map_apply, injForestClass, ← hb]
  exact (ringPull_cohomologyOf R _ i _).symm

/-- A forest with edges in the blocks of a partition, as a forest without this condition. -/
def DegreeForest.toTop {π : Setoid ι} {i : ℕ} (g : DegreeForest f e π i) :
    DegreeForest f e (⊤ : Setoid ι) i := ⟨⟨g.1.1, g.1.2.1, fun _ => trivial⟩, g.2⟩

theorem injective_toTop {π : Setoid ι} {i : ℕ} :
    Injective (DegreeForest.toTop f : DegreeForest f e π i → _) := fun _ _ h =>
  Subtype.ext (Subtype.ext (congrArg (fun g => g.1.1) h))

theorem card_quotient_comap (π : Setoid ι) :
    Nat.card (Quotient (π.comap f)) = Nat.card (Quotient π) :=
  Nat.card_congr (Quotient.congr f fun _ _ => Iff.rfl)

/-- **The forests with `n - j` edges and the partitions with `j` blocks**: every forest with `n - j`
edges lies in the blocks of exactly one partition with `j` blocks. -/
theorem bijective_sigma_toTop {j : ℕ} (hj : j ≤ n) :
    Bijective fun p : Σ π : Blocks ι j, DegreeForest f e π.1 ((e + 1) * (n - j)) =>
      p.2.toTop := by
  have key (π : Blocks ι j) (g : DegreeForest f e π.1 ((e + 1) * (n - j))) :
      forestPartition g.1.1 = π.1.comap f := by
    refine setoid_eq_of_le_of_card_eq ((forestPartition_le_iff g.1.2.1).2 g.1.2.2) ?_
    have h₁ := card_quotient_forestPartition_add_edgeCount g.1.2.1
    have h₂ := Nat.eq_of_mul_eq_mul_left e.succ_pos g.2
    rw [card_quotient_comap, π.2]
    omega
  constructor
  · rintro ⟨π, g⟩ ⟨π', g'⟩ h
    have h₀ : g.1.1 = g'.1.1 := congrArg (fun g => g.1.1) h
    have h₁ : π = π' := by
      have h₂ := (key π g).symm.trans (h₀ ▸ key π' g')
      refine Subtype.ext (Setoid.ext fun i i' => ?_)
      have h₃ := Setoid.ext_iff.1 h₂ (f.symm i) (f.symm i')
      simpa [Setoid.comap_rel] using h₃
    subst h₁
    exact congrArg (Sigma.mk π) (injective_toTop f h)
  · intro g
    have h₁ := card_quotient_forestPartition_add_edgeCount g.1.2.1
    have h₂ := Nat.eq_of_mul_eq_mul_left e.succ_pos g.2
    have hπ : ((forestPartition g.1.1).comap f.symm).comap f = forestPartition g.1.1 := by
      ext i i'
      simp [Setoid.comap_rel]
    refine ⟨⟨⟨(forestPartition g.1.1).comap f.symm, ?_⟩, ⟨g.1.1, g.1.2.1, ?_⟩, g.2⟩, rfl⟩
    · rw [← card_quotient_comap f, hπ]
      omega
    · rw [← forestPartition_le_iff g.1.2.1, hπ]

end Bases

/-! ### The decomposition -/

section Decomposition

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type}

variable (V) in
/-- The summand of the partition `π` in the cohomology of the configuration space in degree `i`: the
image of the cohomology of the space of the families that are injective on the blocks of `π`. -/
def partitionSummand (π : Setoid ι) (i : ℕ) :
    Submodule R (CohomologyGroup R (TopCat.of (InjTuple V ι)) i) :=
  LinearMap.range (degPull R (blockInclusion (V := V) π) i)

variable {d : ℕ}

theorem exists_continuousLinearEquiv (hd : 2 ≤ d) (hV : Module.finrank ℝ V = d) :
    ∃ e, d = e + 1 + 1 ∧ Nonempty (EuclideanSpace ℝ (Fin (e + 1 + 1)) ≃L[ℝ] V) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  exact ⟨e, rfl, ⟨ContinuousLinearEquiv.ofFinrankEq (by simp [hV])⟩⟩

variable [Finite ι]

/-- **The decomposition of the cohomology of the configuration space by partitions.** Let `V` be a
real vector space of dimension `d ≥ 2`, `ι` a set with `n` elements and `j ≤ n`. The restrictions
form an isomorphism `⨁_π H^{(d-1)(n-j)}(F_π; R) → H^{(d-1)(n-j)}(F(V, ι); R)`, where `π` runs
through the partitions of `ι` with `j` blocks, for every commutative ring `R`. Compare Section 3 of
P. V. M. Blagojević, W. Lück and G. M. Ziegler, *Equivariant topology of configuration spaces*,
arXiv:1207.2852. -/
theorem bijective_toModule_blockInclusion [DecidableEq (Setoid ι)] (hd : 2 ≤ d)
    (hV : Module.finrank ℝ V = d) {j : ℕ} (hj : j ≤ Nat.card ι) :
    Bijective (DirectSum.toModule R (Blocks ι j) _ fun π =>
      degPull R (blockInclusion (V := V) π.1) ((d - 1) * (Nat.card ι - j))) := by
  obtain ⟨e, rfl, ⟨φ⟩⟩ := exists_continuousLinearEquiv hd hV
  let f := (Finite.equivFin ι).symm
  choose b hb using fun π : Blocks ι j =>
    exists_basis_blockConfiguration R φ f π.1 ((e + 1) * (Nat.card ι - j))
  obtain ⟨b', hb'⟩ := exists_basis_injTuple R φ f ((e + 1) * (Nat.card ι - j))
  refine bijective_toModule_of_basis b b' _ (bijective_sigma_toTop f hj) fun π g => ?_
  refine DirectSum.of_injective (β := CohomologyGroup R _) _ ?_
  refine (ringPull_cohomologyOf R _ _ _).symm.trans ?_
  refine Eq.trans ?_ (hb' _).symm
  rw [hb]
  exact ringPull_blockInclusion_blockForestClass R φ f π.1 g.1

/-- **The restriction from the space of a partition to the configuration space is injective in
cohomology**, in every degree and for every commutative ring. -/
theorem injective_degPull_blockInclusion (hd : 2 ≤ d) (hV : Module.finrank ℝ V = d)
    (π : Setoid ι) (i : ℕ) : Injective (degPull R (blockInclusion (V := V) π) i) := by
  obtain ⟨e, rfl, ⟨φ⟩⟩ := exists_continuousLinearEquiv hd hV
  let f := (Finite.equivFin ι).symm
  obtain ⟨b, hb⟩ := exists_basis_blockConfiguration R φ f π i
  obtain ⟨b', hb'⟩ := exists_basis_injTuple R φ f i
  refine injective_of_basis _ b b' (injective_toTop f) fun g => ?_
  refine DirectSum.of_injective (β := CohomologyGroup R _) _ ?_
  refine (ringPull_cohomologyOf R _ _ _).symm.trans ?_
  refine Eq.trans ?_ (hb' _).symm
  rw [hb]
  exact ringPull_blockInclusion_blockForestClass R φ f π g.1

/-- **The cohomology of the configuration space is the internal direct sum of the summands of the
partitions**: in degree `(d - 1) (n - j)` the sum is over the partitions of `ι` with `j` blocks. -/
theorem isInternal_partitionSummand [DecidableEq (Setoid ι)] (hd : 2 ≤ d)
    (hV : Module.finrank ℝ V = d) {j : ℕ} (hj : j ≤ Nat.card ι) :
    DirectSum.IsInternal fun π : Blocks ι j =>
      partitionSummand R V π.1 ((d - 1) * (Nat.card ι - j)) :=
  isInternal_range_of_bijective_toModule _ (bijective_toModule_blockInclusion R hd hV hj)

/-- The cohomology of the space of a partition is a free module in every degree. -/
theorem free_cohomology_blockConfiguration (hd : 2 ≤ d) (hV : Module.finrank ℝ V = d)
    (π : Setoid ι) (i : ℕ) :
    Module.Free R (CohomologyGroup R (TopCat.of (blockConfiguration V π)) i) := by
  obtain ⟨e, rfl, ⟨φ⟩⟩ := exists_continuousLinearEquiv hd hV
  obtain ⟨b, -⟩ := exists_basis_blockConfiguration R φ (Finite.equivFin ι).symm π i
  exact Module.Free.of_basis b

/-- The cohomology of the space of a partition is finitely generated in every degree. -/
theorem finite_cohomology_blockConfiguration (hd : 2 ≤ d) (hV : Module.finrank ℝ V = d)
    (π : Setoid ι) (i : ℕ) :
    Module.Finite R (CohomologyGroup R (TopCat.of (blockConfiguration V π)) i) := by
  obtain ⟨e, rfl, ⟨φ⟩⟩ := exists_continuousLinearEquiv hd hV
  obtain ⟨b, -⟩ := exists_basis_blockConfiguration R φ (Finite.equivFin ι).symm π i
  exact Module.Finite.of_basis b

/-- The cohomology of the configuration space is a free module in every degree. -/
theorem free_cohomology_injTuple (hd : 2 ≤ d) (hV : Module.finrank ℝ V = d) (i : ℕ) :
    Module.Free R (CohomologyGroup R (TopCat.of (InjTuple V ι)) i) := by
  obtain ⟨e, rfl, ⟨φ⟩⟩ := exists_continuousLinearEquiv hd hV
  obtain ⟨b, -⟩ := exists_basis_injTuple R φ (Finite.equivFin ι).symm i
  exact Module.Free.of_basis b

/-- The cohomology of the configuration space is finitely generated in every degree. -/
theorem finite_cohomology_injTuple (hd : 2 ≤ d) (hV : Module.finrank ℝ V = d) (i : ℕ) :
    Module.Finite R (CohomologyGroup R (TopCat.of (InjTuple V ι)) i) := by
  obtain ⟨e, rfl, ⟨φ⟩⟩ := exists_continuousLinearEquiv hd hV
  obtain ⟨b, -⟩ := exists_basis_injTuple R φ (Finite.equivFin ι).symm i
  exact Module.Finite.of_basis b

/-- **The cohomology of the space of a partition `π` vanishes** in every degree that is not of the
form `(d - 1) k` with `k ≤ n - |π|`, where `n` is the number of points and `|π|` the number of
blocks. -/
theorem subsingleton_cohomology_blockConfiguration (hd : 2 ≤ d) (hV : Module.finrank ℝ V = d)
    (π : Setoid ι) {i : ℕ}
    (hi : ∀ k, k + Nat.card (Quotient π) ≤ Nat.card ι → i ≠ (d - 1) * k) :
    Subsingleton (CohomologyGroup R (TopCat.of (blockConfiguration V π)) i) := by
  obtain ⟨e, rfl, ⟨φ⟩⟩ := exists_continuousLinearEquiv hd hV
  let f := (Finite.equivFin ι).symm
  obtain ⟨b, -⟩ := exists_basis_blockConfiguration R φ f π i
  have : IsEmpty (DegreeForest f e π i) := ⟨fun g => by
    refine hi (edgeCount g.1.1) ?_ g.2.symm
    have h₁ := card_quotient_forestPartition_add_edgeCount g.1.2.1
    have h₂ : Nat.card (Quotient (π.comap f)) ≤ Nat.card (Quotient (forestPartition g.1.1)) :=
      Nat.card_le_card_of_surjective (Quotient.map' id fun _ _ h =>
        (forestPartition_le_iff g.1.2.1).2 g.1.2.2 h)
        fun q => q.inductionOn fun a => ⟨Quotient.mk _ a, rfl⟩
    rw [card_quotient_comap] at h₂
    omega⟩
  exact b.repr.toEquiv.subsingleton

/-- A forest with `k` edges on more than `k` points. -/
theorem exists_forest_edgeCount {n k : ℕ} (hk : k < n) :
    ∃ g : Fin n → Fin n, (∀ i, i ≤ g i) ∧ edgeCount g = k := by
  refine ⟨fun i => if h : i.1 < k then ⟨i + 1, by omega⟩ else i, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact Fin.le_def.2 (Nat.le_succ _)
    · exact le_rfl
  · have : (Finset.univ.filter fun i : Fin n =>
        (if h : i.1 < k then (⟨i + 1, by omega⟩ : Fin n) else i) ≠ i) =
        Finset.univ.filter fun i : Fin n => i.1 < k := by
      ext i
      by_cases h : i.1 < k <;> simp [h, Fin.ext_iff]
    rw [edgeCount, this, Fin.card_filter_val_lt, min_eq_right hk.le]

/-- **The degrees with nonzero cohomology of the configuration space**: for a real vector space `V`
of dimension `d ≥ 2`, a set `ι` with `n ≥ 1` elements and a nonzero commutative ring `R`, the group
`Hⁱ(F(V, ι); R)` is not zero if and only if `i = (d - 1) (n - j)` for some `1 ≤ j ≤ n`. This is the
first statement of the theorem in Section 3.4 of P. V. M. Blagojević, W. Lück and G. M. Ziegler,
*Equivariant topology of configuration spaces*, arXiv:1207.2852, which assumes that `R` is a
principal ideal domain. -/
theorem nontrivial_cohomology_injTuple_iff [Nontrivial R] [Nonempty ι] (hd : 2 ≤ d)
    (hV : Module.finrank ℝ V = d) (i : ℕ) :
    Nontrivial (CohomologyGroup R (TopCat.of (InjTuple V ι)) i) ↔
      ∃ j, 1 ≤ j ∧ j ≤ Nat.card ι ∧ i = (d - 1) * (Nat.card ι - j) := by
  have hn : 0 < Nat.card ι := Nat.card_pos
  constructor
  · intro h
    by_contra! h'
    have := subsingleton_cohomology_blockConfiguration R hd hV (⊤ : Setoid ι) (i := i)
      fun k hk hi => by
        have : Nat.card (Quotient (⊤ : Setoid ι)) = 1 := Nat.card_eq_one_iff_unique.2
          ⟨⟨fun a b => Quotient.inductionOn₂ a b fun _ _ => Quotient.sound trivial⟩,
            ⟨Quotient.mk _ (Classical.arbitrary ι)⟩⟩
        refine h' (Nat.card ι - k) (by omega) (by omega) ?_
        rwa [Nat.sub_sub_self (by omega)]
    exact not_subsingleton _ (degPullEquiv R (injTupleHomeomorph (V := V)
      (ι := ι)).toHomotopyEquiv i).symm.toEquiv.subsingleton
  · rintro ⟨j, hj, hj', rfl⟩
    obtain ⟨e, rfl, ⟨φ⟩⟩ := exists_continuousLinearEquiv hd hV
    obtain ⟨b, -⟩ := exists_basis_injTuple R φ (Finite.equivFin ι).symm
      ((e + 1) * (Nat.card ι - j))
    obtain ⟨g, hg, hc⟩ := exists_forest_edgeCount (n := Nat.card ι) (k := Nat.card ι - j)
      (by omega)
    exact ⟨_, 0, b.ne_zero ⟨⟨g, hg, fun _ => trivial⟩, by rw [hc]⟩⟩

end Decomposition

end TopComb.ConfigurationCohomology
