module

public import KushkuleyBalanov.Chapter1.FundamentalDomain
public import KushkuleyBalanov.Chapter1.Filtration

/-!
# Chapter 1, §§1.2–1.3. Iterating the fundamental domain construction

Over a closed invariant set `Z` containing the prescribed domain `A`, apply
Theorem 1.1 to the free part `Z ∖ A`. The exceptional set, together with `A`,
is closed in the original space and has smaller relative quotient dimension.
This permits iteration until only `A` is left. Reading these steps backwards
gives the filtration for Proposition 1.1.
-/

@[expose] public section

open Set Topology TopologicalSpace Pointwise MulAction TopComb

namespace KushkuleyBalanov

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]

/-- A single step over `A`. The translates of the closed domain `D` cover
`Z ∖ A`, and any overlap there lies in the preceding stage `F`. -/
structure IsDomainStep (G : Type*) [Group G] [MulAction G X]
    (A F Z D : Set X) (n : ℕ) : Prop where
  closed : IsClosed F
  invariant : ∀ g : G, ∀ x ∈ F, g • x ∈ F
  base : A ⊆ F
  subset : F ⊆ Z
  domain : IsClosed D
  cover : Z = A ∪ (univ : Set G) • D
  separated : ∀ x ∈ D, x ∉ F → ∀ g : G, g • x ∈ D → g = 1
  dim : HasCoveringDimLE (D \ A : Set X) n
  boundary : HasCoveringDimLT ((D ∩ F) \ A : Set X) n
  drop : HasCoveringDimLT (Quotient.mk (orbitRel G X) '' (F \ A)) n

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X]
  [MetrizableSpace X] [SeparableSpace X] {A Z : Set X}
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (ha : IsClosed A) (hi : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
  (hf : ∀ x ∉ A, ∀ g : G, g • x = x → g = 1)

local notation "π" => Quotient.mk (orbitRel G X)

include hG ha hi hf

/-- **Theorem 1.1, relative form.** Cutting out a section on the free part
decreases the dimension bound on its orbit space by one. -/
theorem exists_domain_step (hz : IsClosed Z) (hj : ∀ g : G, ∀ x ∈ Z, g • x ∈ Z)
    (haz : A ⊆ Z) {n : ℕ} (hd : HasCoveringDimLE (π '' (Z \ A)) n) :
    ∃ F D : Set X, IsDomainStep G A F Z D n := by
  let T : SubMulAction G X := ⟨Z \ A, fun g x hx =>
    ⟨hj g x hx.1, fun he => hx.2 (by simpa using hi g⁻¹ _ he)⟩⟩
  have : SecondCountableTopology X := by
    let _ := metrizableSpaceMetric X
    exact UniformSpace.secondCountable_of_separable X
  have : MetrizableSpace T := IsEmbedding.subtypeVal.metrizableSpace
  have : SecondCountableTopology T := IsEmbedding.subtypeVal.secondCountableTopology
  have : MetrizableSpace (orbitRel.Quotient G X) :=
    metrizableSpace_orbitRel_quotient_of_metrizableSpace
  let q := Quotient.mk (orbitRel G T)
  let j := orbitSpaceMap ((↑) : T → X) (fun g x => SubMulAction.val_smul g x)
  have hj' : IsEmbedding j := isEmbedding_orbitSpaceMap_subtype T
  have hr : range j = π '' (Z \ A) := by
    ext b
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
      exact ⟨x, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨q ⟨x, hx⟩, rfl⟩
  have ht : IsFreeAction G T := fun x =>
    bot_unique fun g hg => hf x x.2.2 g (congrArg Subtype.val (mem_stabilizer_iff.mp hg))
  have hdim : HasCoveringDimLE (orbitRel.Quotient G T) n :=
    hj'.toHomeomorph.isEmbedding.hasCoveringDimLE (by rw [hr]; exact hd)
  obtain ⟨L, hL⟩ := theorem_1_1 hG ht hdim
  obtain ⟨C, hc, hC⟩ := hj'.isInducing.isClosed_iff.mp hL.sectionImage.isOpen.isClosed_compl
  let F := A ∪ (Z ∩ π ⁻¹' C)
  let D := closure ((Subtype.val : T → X) '' L)
  have hDZ : D ⊆ Z := closure_minimal (by rintro _ ⟨x, -, rfl⟩; exact x.2.1) hz
  have hdL (x : T) : x.val ∈ D ↔ x ∈ closure L := closure_subtype.symm
  have hFL (x : T) : x.val ∈ F ↔ q x ∉ q '' L := by
    have he : q x ∈ j ⁻¹' C ↔ q x ∈ (q '' L)ᶜ := by rw [hC]
    exact ⟨fun h => he.mp (h.resolve_left x.2.2).2, fun h => Or.inr ⟨x.2.1, he.mpr h⟩⟩
  have hsep (x : T) (hx : x.val ∈ D) (h : x.val ∉ F) : x ∈ L := by
    rw [← hL.sectionImage.closure_inter_preimage continuous_quotient_mk']
    exact ⟨(hdL x).mp hx, Classical.byContradiction fun he => h ((hFL x).mpr he)⟩
  refine ⟨F, D, ha.union (hz.inter (hc.preimage continuous_quotient_mk')), ?_, subset_union_left,
    union_subset haz inter_subset_left, isClosed_closure, ?_, ?_, ?_, ?_, ?_⟩
  · rintro g x (hx | ⟨hx, hx'⟩)
    · exact Or.inl (hi g x hx)
    exact Or.inr ⟨hj g x hx, by
      change π (g • x) ∈ C
      rw [quotient_mk_orbitRel_smul]
      exact hx'⟩
  · apply Subset.antisymm
    · intro x hx
      by_cases h : x ∈ A
      · exact Or.inl h
      have hm := hL.cover.ge (mem_univ (⟨x, hx, h⟩ : T))
      obtain ⟨g, -, y, hy, he⟩ := hm
      exact Or.inr ⟨g, mem_univ _, y, (hdL y).mpr hy, congrArg Subtype.val he⟩
    · refine union_subset haz ?_
      rintro _ ⟨g, -, x, hx, rfl⟩
      exact hj g x (hDZ hx)
  · intro x hx h g hg
    let y : T := ⟨x, hDZ hx, fun ha => h (Or.inl ha)⟩
    have he : q (g • y) = q y := quotient_mk_orbitRel_smul g y
    have hy := hsep y hx h
    have hy' := hsep (g • y) hg (fun hh => (hFL _).mp hh ⟨y, hy, he.symm⟩)
    exact hf x y.2.2 g (congrArg Subtype.val (hL.sectionImage.1 hy' hy he))
  · have he : IsEmbedding (fun x : ↥(D \ A) => (⟨x.val, hDZ x.2.1, x.2.2⟩ : T)) :=
      (IsEmbedding.of_comp_iff (IsEmbedding.subtypeVal : IsEmbedding ((↑) : T → X))).mp
        IsEmbedding.subtypeVal
    exact (he.codRestrict _ (fun x => (hdL _).mp x.2.1)).hasCoveringDimLE hL.dim
  · have he : IsEmbedding (fun x : ↥((D ∩ F) \ A) =>
        (⟨x.val, hDZ x.2.1.1, x.2.2⟩ : T)) :=
      (IsEmbedding.of_comp_iff (IsEmbedding.subtypeVal : IsEmbedding ((↑) : T → X))).mp
        IsEmbedding.subtypeVal
    refine (he.codRestrict _ ?_).hasCoveringDimLT hL.remainder
    intro x
    exact ⟨(hdL _).mp x.2.1.1, fun h => (hFL _).mp x.2.1.2 ⟨_, h, rfl⟩⟩
  · let B := (q '' L)ᶜ
    have hs : π '' (F \ A) ⊆ j '' B := by
      rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
      let y : T := ⟨x, (hx.resolve_left hx').1, hx'⟩
      exact ⟨q y, (hFL y).mp hx, rfl⟩
    refine (IsEmbedding.inclusion hs).hasCoveringDimLT ?_
    rw [← (hj'.homeomorphImage B).hasCoveringDimLT]
    exact hL.exceptional

/-- Descend from a closed invariant set of relative quotient dimension less
than `m`. The last domain is chosen first, and the next step works over
its exceptional orbits. Index zero in the ascending sequence denotes `A`. -/
theorem exists_iterated_domains (hz : IsClosed Z) (hj : ∀ g : G, ∀ x ∈ Z, g • x ∈ Z)
    (haz : A ⊆ Z) {m : ℕ} (hd : HasCoveringDimLT (π '' (Z \ A)) m) :
    ∃ E D : ℕ → Set X, E 0 = A ∧ E m = Z ∧
      ∀ i < m, IsDomainStep G A (E i) (E (i + 1)) (D i) i := by
  induction m generalizing Z with
  | zero =>
    have h : Z ⊆ A := by
      intro x hx
      exact Classical.byContradiction fun h =>
        (hasCoveringDimLT_zero_iff.mp hd).false ⟨π x, x, ⟨hx, h⟩, rfl⟩
    exact ⟨fun _ => A, fun _ => ∅, rfl, Subset.antisymm haz h, fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨F, K, hK⟩ := exists_domain_step hG ha hi hf hz hj haz hd
    obtain ⟨E, D, h0, hlast, he⟩ := ih hK.closed hK.invariant hK.base hK.drop
    refine ⟨fun i => if i ≤ n then E i else Z, fun i => if i < n then D i else K,
      by simpa using h0, by simp, ?_⟩
    intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hl
    · simpa [hlast] using hK
    · simpa only [ite_eq_left hl.le, ite_eq_left hl,
        ite_eq_left (show i + 1 ≤ n from hl)] using he i hl

/-- **Proposition 1.1, dimension filtration** (p. 24). When the free part
of a separable metrizable space has orbit space of dimension at most `n`,
there is a filtration by `n + 1` closed domains. Off the prescribed set,
domain `i` has dimension at most `i`, and its overlap with earlier stages
has dimension strictly less than `i`. -/
theorem exists_domainFiltration_of_dimension {n : ℕ} (hd : HasCoveringDimLE (π '' Aᶜ) n) :
    ∃ (E : Fin (n + 1 + 1) → Set X) (D : Fin (n + 1) → Set X),
      IsDomainFiltration G E D ∧ E 0 = A ∧
      ∀ i : Fin (n + 1), IsDomainStep G A (E i.castSucc) (E i.succ) (D i) i.val := by
  obtain ⟨E, D, h0, hlast, he⟩ :=
    exists_iterated_domains hG ha hi hf isClosed_univ (fun _ _ _ => mem_univ _) (subset_univ A)
      (m := n + 1) (by rw [show univ \ A = Aᶜ by ext; simp]; exact hd)
  refine ⟨fun i => E i.val, fun i => D i.val, ?_, h0, fun i => he i i.isLt⟩
  refine ⟨?_, ?_, fun i => (he i i.isLt).domain, fun i => (he i i.isLt).separated, ?_, hlast⟩
  · intro i
    rcases (Nat.le_of_lt_succ i.isLt).eq_or_lt with h | h
    · rw [h, hlast]
      exact isClosed_univ
    exact (he i h).closed
  · intro i
    rcases (Nat.le_of_lt_succ i.isLt).eq_or_lt with h | h
    · rw [h, hlast]
      exact fun _ _ _ => mem_univ _
    exact (he i h).invariant
  · intro i
    have h := he i i.isLt
    exact Subset.antisymm (h.cover.le.trans (union_subset_union_left _ h.base))
      (union_subset h.subset (subset_union_right.trans h.cover.ge))

end KushkuleyBalanov
