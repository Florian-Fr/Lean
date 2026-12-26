module

public import PaperLib.AlgebraicTopology.SimplicialComplex.NerveTheorem
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TopComb.Leray.Relabel
public import TopComb.Leray.Wegner
public import TopComb.Manifold.OpenSubset
public import TopComb.Simplicial.Homology.Bridge

/-!
# Nerves of acyclic families of open sets are Leray complexes

Let `U i` be open subsets of a space `X` such that every nonempty intersection of finitely many of
them has vanishing reduced homology with coefficients in a commutative ring `R`. By the nerve
theorem the homology of the union of the sets with indices in `W` is the homology of the subcomplex
of the nerve induced on `W`. If the homology of these unions vanishes in all degrees `k ≥ d`, then
the nerve is a `d`-Leray complex.

* `TopComb.Leray.IsAcyclicFamily R U`: the nonempty intersections of finitely many sets have no
  reduced homology with coefficients in `R`; it holds if they are contractible
  (`TopComb.Leray.isAcyclicFamily_of_contractibleSpace`);
* `TopComb.Leray.isLeray_nerveFaces`: **nerves are Leray complexes**: `H_k(⋃ i ∈ W, U i; R) = 0` for
  all finite `W` and all `k ≥ d` implies that the nerve is `d`-Leray over `R`;
* `TopComb.Leray.isLeray_nerveFaces_of_finrank_eq`: **the nerve of an acyclic family of open sets in
  a real normed space of dimension `d` is `d`-Leray**, over every commutative ring.

## References

* G. Wegner, *d-collapsing and nerves of families of convex sets*, Arch. Math. 26 (1975), 317–321.
* G. Kalai, R. Meshulam, *A topological colorful Helly theorem*, Adv. Math. 191 (2005), 305–311.
-/

@[expose] public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Module TopologicalSpace TopComb.SetChain

namespace TopComb.Leray

variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] {ι : Type}

/-- The nonempty intersections of finitely many sets of the family have no reduced singular homology
with coefficients in `R`. -/
def IsAcyclicFamily (U : ι → Set X) : Prop :=
  ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty → ∀ q,
    IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) q).obj
      (TopCat.of ↥(⋂ i ∈ s, U i)))

/-- A family of sets whose nonempty finite intersections are contractible is acyclic over every
ring. -/
theorem isAcyclicFamily_of_contractibleSpace {U : ι → Set X}
    (h : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty → ContractibleSpace ↥(⋂ i ∈ s, U i)) :
    IsAcyclicFamily R U := fun s hs hne q => by
  have : ContractibleSpace (TopCat.of ↥(⋂ i ∈ s, U i)) := h s hs hne
  exact TauCeti.isZero_reducedSingularHomologyFunctor_of_contractibleSpace _ _ q

variable {R}

theorem IsAcyclicFamily.comp {κ : Type} {U : ι → Set X} (h : IsAcyclicFamily R U) (f : κ → ι) :
    IsAcyclicFamily R fun k => U (f k) := by
  classical
  intro s hs hne q
  have h1 : ⋂ i ∈ s.image f, U i = ⋂ k ∈ s, U (f k) := by
    simp only [Finset.mem_image, Set.iInter_exists, Set.biInter_and', Set.iInter_iInter_eq_right]
  have h2 := h (s.image f) (hs.image f) (h1 ▸ hne) q
  rwa [h1] at h2

/-- The nerve theorem for an acyclic family of nonempty open sets, for the vanishing of the homology
in one positive degree. -/
theorem hZero_nerve_of_isZero_iUnion [LinearOrder ι] {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    (hne : ∀ i, (U i).Nonempty) (hac : IsAcyclicFamily R U) {m : ℕ}
    (h : IsZero (((singularHomologyFunctor (ModuleCat.{0} R) (m + 1)).obj (ModuleCat.of R R)).obj
      (TopCat.of ↥(⋃ i, U i)))) :
    HZero R (cxFaces (AbstractSimplicialComplex.nerve U hne)) (m + 1) := by
  let Y : TopCat.{0} := TopCat.of ↥(⋃ i, U i)
  let V : ι → Opens Y := fun i => ⟨Subtype.val ⁻¹' U i, (hU i).preimage continuous_subtype_val⟩
  have hVmem : ∀ (s : Finset ι) (y : Y),
      y ∈ ((s.inf V : Opens Y) : Set Y) ↔ y.1 ∈ ⋂ i ∈ s, U i := by
    intro s y
    rw [Opens.coe_finset_inf]
    simp only [Finset.inf_eq_iInf, Set.iInf_eq_iInter, Set.mem_iInter, Function.comp_apply, V,
      Opens.coe_mk, Set.mem_preimage]
  have hVne : ∀ i, ((V i : Opens Y) : Set Y).Nonempty := fun i =>
    let ⟨x, hx⟩ := hne i; ⟨⟨x, Set.mem_iUnion.2 ⟨i, hx⟩⟩, hx⟩
  have hcov : ⋃ i, ((V i : Opens Y) : Set Y) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 x.2
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  have hnerve : AbstractSimplicialComplex.nerve U hne =
      AbstractSimplicialComplex.openCoverNerve V hVne := by
    ext s
    change s ∈ AbstractSimplicialComplex.nerve U hne ↔
      s ∈ AbstractSimplicialComplex.openCoverNerve V hVne
    rw [AbstractSimplicialComplex.mem_nerve_iff, AbstractSimplicialComplex.mem_openCoverNerve]
    refine and_congr_right fun ⟨i, hi⟩ =>
      ⟨fun ⟨x, hx⟩ => ?_, fun ⟨y, hy⟩ => ⟨y.1, (hVmem s y).1 hy⟩⟩
    exact ⟨⟨x, Set.mem_iUnion.2 ⟨i, Set.mem_iInter₂.1 hx i hi⟩⟩, (hVmem s _).2 hx⟩
  rw [hnerve]
  refine (isZero_singularHomology_iff_hZero R m).1
    (h.of_iso (AbstractSimplicialComplex.nerveHomologyIsoOfAcyclic R V hVne hcov ?_ (m + 1)))
  intro s hs hs' q
  obtain ⟨i₀, hi₀⟩ := hs
  obtain ⟨y, hy⟩ := hs'
  let e : ↥(⋂ i ∈ s, U i) ≃ₜ ↥((s.inf V : Opens Y) : Set Y) :=
    { toFun := fun x =>
        ⟨⟨x.1, Set.mem_iUnion.2 ⟨i₀, Set.mem_iInter₂.1 x.2 i₀ hi₀⟩⟩, (hVmem s _).2 x.2⟩
      invFun := fun y => ⟨y.1.1, (hVmem s y.1).1 y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact (hac s ⟨i₀, hi₀⟩ ⟨y.1, (hVmem s y).1 hy⟩ q).of_iso
    ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) q).mapIso
      (TopCat.isoOfHomeo e.symm))

/-- **Nerves are Leray complexes.** Let `U i` be open sets of a space whose nonempty finite
intersections have no reduced homology with coefficients in `R`, and let `d ≥ 1`. If the homology of
the union of finitely many of the sets vanishes in all degrees `k ≥ d`, then the nerve of the family
is `d`-Leray over `R`. -/
theorem isLeray_nerveFaces [LinearOrder ι] {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    (hac : IsAcyclicFamily R U) {d : ℕ} (hd : 0 < d)
    (h : ∀ (W : Finset ι) (k : ℕ), d ≤ k →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} R) k).obj (ModuleCat.of R R)).obj
        (TopCat.of ↥(⋃ i ∈ W, U i)))) :
    IsLeray R d (nerveFaces U) := by
  classical
  intro W k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · refine acyc_of_card_ne ?_
    rintro s ⟨⟨x, -⟩, -⟩
    exact hX.elim x
  let J := {i // i ∈ W ∧ (U i).Nonempty}
  let U' : J → Set X := fun j => U j
  have hun : ⋃ j, U' j = ⋃ i ∈ W, U i := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, j.2.1, hj⟩
    · rintro ⟨i, hi, hx⟩
      exact ⟨⟨i, hi, x, hx⟩, hx⟩
  have h1 := h W (m + 1) hk
  rw [← hun] at h1
  have h2 := hZero_nerve_of_isZero_iUnion (R := R) (U := U') (fun j => hU j) (fun j => j.2.2)
    (hac.comp _) h1
  rw [hZero_iff_acyc] at h2 ⊢
  have hinj : Function.Injective (Subtype.val : J → ι) := Subtype.val_injective
  rw [← acyc_image_iff hinj] at h2
  convert h2 using 1
  ext s
  constructor
  · rintro ⟨⟨x, hx⟩, hsW⟩
    have hs : ∀ i ∈ s, i ∈ W ∧ (U i).Nonempty := fun i hi => ⟨hsW hi, x, Set.mem_iInter₂.1 hx i hi⟩
    refine ⟨s.subtype _, ?_, ?_⟩
    · rcases (s.subtype fun i => i ∈ W ∧ (U i).Nonempty).eq_empty_or_nonempty with h3 | h3
      · exact .inl h3
      · refine .inr ⟨h3, x, Set.mem_iInter₂.2 fun j hj => ?_⟩
        exact Set.mem_iInter₂.1 hx j (Finset.mem_subtype.1 hj)
    · ext i
      simp only [Finset.mem_image, Finset.mem_subtype]
      exact ⟨fun ⟨j, hj, hji⟩ => hji ▸ hj, fun hi => ⟨⟨i, hs i hi⟩, hi, rfl⟩⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨?_, fun i hi => ?_⟩
    · rcases ht with rfl | ⟨-, x, hx⟩
      · exact ⟨hX.some, by simp⟩
      · refine ⟨x, Set.mem_iInter₂.2 fun i hi => ?_⟩
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
        exact Set.mem_iInter₂.1 hx j hj
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
      exact j.2.1

omit [TopologicalSpace X] in
/-- The nerve of a family of subsets of a space with at most one point is `0`-Leray. -/
theorem isLeray_nerveFaces_of_subsingleton [Fintype ι] [LinearOrder ι] [Subsingleton X]
    (U : ι → Set X) : IsLeray R 0 (nerveFaces U) := by
  classical
  rw [isLeray_iff_acyc]
  intro W n hn
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · refine acyc_of_card_ne ?_
    rintro s ⟨⟨x, -⟩, -⟩
    exact hX.elim x
  have hmem : ∀ s, s ∈ nerveFaces U ↔ ∀ i ∈ s, x ∈ U i := fun s =>
    ⟨fun ⟨y, hy⟩ i hi => Subsingleton.elim y x ▸ Set.mem_iInter₂.1 hy i hi,
      fun h => ⟨x, Set.mem_iInter₂.2 h⟩⟩
  by_cases h : ∃ i ∈ W, x ∈ U i
  · obtain ⟨i, hi, hx⟩ := h
    refine acyc_of_cone R (S := induced (nerveFaces U) W) (v := i) (fun s hs => ⟨?_, ?_⟩) n
    · rw [hmem]
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact hx
      · exact (hmem s).1 hs.1 j hj
    · exact Finset.insert_subset hi hs.2
  · refine acyc_of_card_ne fun s hs hsn => h ?_
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (hsn ▸ hn)
    exact ⟨i, hs.2 hi, (hmem s).1 hs.1 i hi⟩

/-- **Nerves of acyclic families of open sets in a real normed space of dimension `d` are `d`-Leray
complexes**, over every commutative ring `R`: here `U i` are finitely many open sets whose nonempty
intersections have no reduced homology with coefficients in `R`. -/
theorem isLeray_nerveFaces_of_finrank_eq [Finite ι] [LinearOrder ι] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : ι → Set E}
    (hU : ∀ i, IsOpen (U i)) (hac : IsAcyclicFamily R U) {d : ℕ} (hd : finrank ℝ E = d) :
    IsLeray R d (nerveFaces U) := by
  have := Fintype.ofFinite ι
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · have : Subsingleton E := finrank_zero_iff.1 hd
    exact isLeray_nerveFaces_of_subsingleton U
  refine isLeray_nerveFaces hU hac hpos fun W k hk => ?_
  by_cases h : ⋃ i ∈ W, U i = Set.univ
  · rw [h]
    have : ContractibleSpace (TopCat.of ↥(Set.univ : Set E)) :=
      (Homeomorph.Set.univ E).contractibleSpace
    exact TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace _ _ (by omega)
  · exact isZero_singularHomology_opens_of_ne_univ (E := E) (M := E) (ModuleCat.of R R) hd
      ⟨⋃ i ∈ W, U i, isOpen_biUnion fun i _ => hU i⟩ h hk

end TopComb.Leray
