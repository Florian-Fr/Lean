module

public import TopComb.Mackey.OrdinaryTheory.CellPairs
public import TopComb.Mackey.OrdinaryTheory.CohomologyMaps
public import Mathlib.Algebra.DirectSum.Basic

/-!
# Uniqueness of ordinary equivariant homology and cohomology theories

Let `φ : h_* → h'_*` be a natural transformation of equivariant homology theories (T. tom Dieck,
*Transformation Groups*, de Gruyter 1987, II (9.1), p. 161) for a discrete group `G`, and let
`(C, D)` be a relative `G`-complex.

* `EquivariantHomologyTheory.Transformation.bijective_of_finite`: if `φ` is an isomorphism on the
  homogeneous spaces `G/H`, then it is an isomorphism on `(C, D)` if there are finitely many cells;
* `EquivariantHomologyTheory.Transformation.bijective_of_finiteDimensional`: for additive theories
  (`EquivariantHomologyTheory.IsAdditive`) finite dimension is sufficient;
* the versions `…_ordinary`: for ordinary theories an isomorphism of the coefficient systems
  `G/H ↦ h_0(G/H)` is sufficient;
* the same statements for cohomology theories.

The arguments are carried out for the class of pairs on which `φ` is an isomorphism
(`ExcisiveClass.finite`, `ExcisiveClass.finiteDimensional`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Opposite

namespace TopComb

universe u w w'

variable {G : Type u} [Group G]

namespace GSpacePair

/-- **The disjoint union of a family of pairs of `G`-spaces.** -/
def sigma {ι : Type u} (P : ι → GSpacePair G) : GSpacePair G :=
  letI : MulAction G (Σ i, (P i).carrier) :=
    { smul := fun g x => ⟨x.1, g • x.2⟩
      one_smul := fun x => Sigma.ext rfl (heq_of_eq (one_smul G x.2))
      mul_smul := fun g h x => Sigma.ext rfl (heq_of_eq (mul_smul g h x.2)) }
  { carrier := Σ i, (P i).carrier
    continuousAction :=
      ⟨fun g => continuous_sigma fun _ => continuous_sigmaMk.comp (continuous_const_smul g)⟩
    sub := {x | x.2 ∈ (P x.1).sub}
    smul_mem := fun g x hx => (P x.1).smul_mem g hx }

/-- The inclusion of a member of the family into the disjoint union. -/
def sigmaι {ι : Type u} (P : ι → GSpacePair G) (i : ι) : P i ⟶ sigma P :=
  ⟨⟨fun x => ⟨i, x⟩, continuous_sigmaMk (σ := fun i => (P i).carrier)⟩, fun _ _ => rfl,
    fun hx => hx⟩

instance (Y : Type u) [MulAction G Y] : DiscreteTopology (discrete (G := G) Y).carrier :=
  ⟨rfl⟩

instance {ι : Type u} (P : ι → GSpacePair G) [∀ i, DiscreteTopology (P i).carrier] :
    DiscreteTopology (sigma P).carrier :=
  inferInstanceAs (DiscreteTopology (Σ i, (P i).carrier))

/-- An equivariant bijection of discrete pairs is an isomorphism. -/
def isoOfDiscrete {P Q : GSpacePair G} [DiscreteTopology P.carrier] [DiscreteTopology Q.carrier]
    (e : P.carrier ≃ Q.carrier) (he : ∀ (g : G) x, e (g • x) = g • e x)
    (hs : ∀ x, x ∈ P.sub ↔ e x ∈ Q.sub) : P ≅ Q where
  hom := ⟨⟨e, continuous_of_discreteTopology⟩, he, fun {x} hx => (hs x).1 hx⟩
  inv := ⟨⟨e.symm, continuous_of_discreteTopology⟩, fun g x => e.symm_apply_eq.2 (by
    rw [ContinuousMap.coe_mk, he, e.apply_symm_apply]), fun {x} hx => (hs _).2 (by
      rwa [ContinuousMap.coe_mk, e.apply_symm_apply])⟩
  hom_inv_id := hom_ext e.symm_apply_apply
  inv_hom_id := hom_ext e.apply_symm_apply

end GSpacePair

open GSpacePair

namespace RelGCWComplex

variable [TopologicalSpace G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {C D : Set X}

/-- The pair of `G`-spaces `(C, D)` of a relative `G`-complex. -/
def spacePair (K : RelGCWComplex G C D) : GSpacePair G :=
  ofSets C D (fun g _ hx => K.smul_mem g hx) fun g _ hx => K.smul_mem_base g hx

omit [ContinuousConstSMul G X] in
theorem exists_skeletonLT_eq_of_finite (K : RelGCWComplex G C D) [Finite (Σ n, K.cell n)] :
    ∃ N, K.skeletonLT N = C := by
  obtain ⟨N, hN⟩ := (Set.finite_range fun p : Σ n, K.cell n => p.1).bddAbove
  refine ⟨N + 1, (K.skeletonLT_subset _).antisymm fun x hx => ?_⟩
  rcases K.mem_iff.1 hx with h | ⟨n, j, hj⟩
  · exact K.base_subset_skeletonLT _ h
  · exact (K.mem_skeletonLT_of_mem_openCell hj).2 (Nat.lt_succ_of_le (hN ⟨⟨n, j⟩, rfl⟩))

end RelGCWComplex

namespace ExcisiveClass

open CellPairs

variable {𝒬 : GSpacePair G → Prop} (h𝒬 : ExcisiveClass 𝒬)

section Discrete

variable [TopologicalSpace G] [DiscreteTopology G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] {A B : Set X} {n : ℕ} (c : GCellAttachment.{u, u, u} G A B n)

/-- The space of labels of the cells over a discrete group is the disjoint union of the orbits. -/
def labelsIso : labelsPair c (MonoidHom.id G) ≅
    sigma fun j : c.ι => discrete (G ⧸ c.isotropy j) :=
  haveI (j : c.ι) : DiscreteTopology (G ⧸ c.isotropy j) :=
    QuotientGroup.discreteTopology (isOpen_discrete _)
  haveI : DiscreteTopology (labelsPair c (MonoidHom.id G)).carrier :=
    inferInstanceAs (DiscreteTopology ↥(univ : Set (Labels c)))
  isoOfDiscrete (Equiv.Set.univ _) (fun _ _ => rfl) fun _ => Iff.rfl

end Discrete

include h𝒬

/-- A class closed under homotopy equivalence, excision and exact sequences contains with
finitely many `G`-spaces their disjoint union. -/
theorem sigma_of_finite {ι : Type u} [Finite ι] (P : ι → GSpacePair G)
    (h : ∀ i, 𝒬 ((absSpace G).obj (P i))) : 𝒬 ((absSpace G).obj (sigma P)) := by
  classical
  have key : ∀ s : Finset ι, 𝒬 (ofSets (X := (sigma P).carrier)
      {x : Σ i, (P i).carrier | x.1 ∈ s} ∅ (fun _ _ hx => hx) fun _ _ hx => hx.elim) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact h𝒬.of_subset fun x hx => absurd hx (Finset.notMem_empty x.1)
    | insert j s hj ih =>
      have h1 : 𝒬 (ofSets (X := (sigma P).carrier) {x : Σ i, (P i).carrier | x.1 = j} ∅
          (fun _ _ hx => hx) fun _ _ hx => hx.elim) := by
        refine (h𝒬.iff_of_iso ?_).1 (h j)
        refine
          { hom := ⟨⟨fun x => ⟨⟨j, x⟩, rfl⟩, (continuous_sigmaMk (σ := fun i =>
              (P i).carrier)).subtype_mk _⟩, fun _ _ => rfl, fun hx => hx.elim⟩
            inv := ⟨⟨fun x => cast (congrArg (fun i => (P i).carrier) x.2) x.1.2, ?_⟩, ?_,
              fun hx => hx.elim⟩
            hom_inv_id := rfl
            inv_hom_id := hom_ext ?_ }
        · refine (((Topology.IsEmbedding.sigmaMk (σ := fun i => (P i).carrier)
            (i := j)).toHomeomorph.symm.continuous).comp (continuous_id.subtype_map
              (q := (· ∈ range (Sigma.mk j))) ?_)).congr ?_
          · rintro ⟨i, x⟩ rfl
            exact ⟨x, rfl⟩
          · rintro ⟨⟨i, x⟩, rfl⟩
            exact (Homeomorph.symm_apply_eq _).2 rfl
        · rintro g ⟨⟨i, x⟩, rfl⟩
          rfl
        · rintro ⟨⟨i, x⟩, rfl⟩
          rfl
      have ho (s : Set ι) : IsOpen (X := (sigma P).carrier) {x : Σ i, (P i).carrier | x.1 ∈ s} :=
        isOpen_sigma_iff.2 fun i =>
          show IsOpen {_x : (P i).carrier | i ∈ s} from isOpen_const
      have h2 := h𝒬.union (hU := fun _ _ hx => hx) (hV := fun _ _ hx => hx)
        (hUV := fun _ _ hx => hx) (hI := fun _ _ hx => hx) (ho {j}) (ho s) h1 ih
        (h𝒬.of_subset fun x hx => hj ((show x.1 = j from hx.1) ▸ hx.2))
      have hs : ({x : Σ i, (P i).carrier | x.1 ∈ ({j} : Set ι)} ∪ {x | x.1 ∈ (s : Set ι)} :
          Set (sigma P).carrier) = {x : Σ i, (P i).carrier | x.1 ∈ insert j s} :=
        Set.ext fun x => (Finset.mem_insert (a := x.1)).symm
      exact (h𝒬.iff_of_homeomorph (X := (sigma P).carrier) (Y := (sigma P).carrier)
        (Homeomorph.setCongr hs) (fun _ _ => rfl) fun _ => Iff.rfl).1 h2
  cases nonempty_fintype ι
  refine (h𝒬.iff_of_iso ?_).1 (key Finset.univ)
  exact
    { hom := ⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ => rfl, fun hx => hx⟩
      inv := ⟨⟨fun x => ⟨x, Finset.mem_univ x.1⟩, continuous_id.subtype_mk _⟩, fun _ _ => rfl,
        fun hx => hx⟩ }

section Complexes

variable [TopologicalSpace G] [DiscreteTopology G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {C D : Set X} (K : RelGCWComplex G C D)

/-- **Finite-dimensional relative `G`-complexes** belong to a class closed under homotopy
equivalence, excision and exact sequences, if the disjoint unions of orbits `∐_j G/H_j` over the
cells of each dimension do. -/
theorem finiteDimensional {N : ℕ} (hN : K.skeletonLT N = C)
    (h : ∀ n < N, 𝒬 (sigma fun j : K.cell n => discrete (G ⧸ K.isotropy n j))) :
    𝒬 K.spacePair := by
  have h1 := h𝒬.skeletonLT (MonoidHom.id G) (fun _ _ => rfl) K N
    (fun g x hx => K.smul_mem_skeletonLT g hx) (fun g x hx => K.smul_mem_base g hx)
    fun n hn => (h𝒬.iff_of_iso (labelsIso (K.cells n))).2 (h n hn)
  exact (h𝒬.iff_of_homeomorph (Homeomorph.setCongr hN) (fun _ _ => rfl) fun _ => Iff.rfl).1 h1

/-- **Finite relative `G`-complexes** belong to a class closed under homotopy equivalence, excision
and exact sequences, if the homogeneous spaces `G/H` do. -/
theorem finite [Finite (Σ n, K.cell n)]
    (h : ∀ n (j : K.cell n), 𝒬 (discrete (G ⧸ K.isotropy n j))) : 𝒬 K.spacePair := by
  obtain ⟨N, hN⟩ := K.exists_skeletonLT_eq_of_finite
  refine h𝒬.finiteDimensional K hN fun n _ => ?_
  have : Finite (K.cell n) := Finite.of_injective (fun j => (⟨n, j⟩ : Σ n, K.cell n))
    fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  exact h𝒬.sigma_of_finite _ (h n)

end Complexes

end ExcisiveClass

namespace EquivariantHomologyTheory

open scoped DirectSum

/-- **Additivity**: for every family of pairs, the inclusions induce an isomorphism from the direct
sum of the groups `h_q(X_i, A_i)` to `h_q` of the disjoint union. -/
def IsAdditive (E : EquivariantHomologyTheory.{u, w} G) : Prop :=
  ∀ (q : ℤ) {ι : Type u} [DecidableEq ι] (P : ι → GSpacePair G),
    Function.Bijective (DirectSum.toAddMonoid (β := fun i => (E.h q).obj (P i))
      fun i => E.push q (sigmaι P i))

namespace Transformation

variable {E : EquivariantHomologyTheory.{u, w} G} {E' : EquivariantHomologyTheory.{u, w'} G}
  (φ : Transformation E E')

theorem bijective_sigma (hE : E.IsAdditive) (hE' : E'.IsAdditive) (q : ℤ) {ι : Type u}
    (P : ι → GSpacePair G) (h : ∀ i, Function.Bijective (φ.app q (P i))) :
    Function.Bijective (φ.app q (sigma P)) := by
  classical
  have e : (φ.app q (sigma P)).comp (DirectSum.toAddMonoid fun i => E.push q (sigmaι P i)) =
      (DirectSum.toAddMonoid fun i => E'.push q (sigmaι P i)).comp
        (DirectSum.map fun i => φ.app q (P i)) := by
    refine DirectSum.addHom_ext fun i x => ?_
    simp only [AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of, DirectSum.map_of]
    exact φ.naturality q (sigmaι P i) x
  have h1 : Function.Bijective (DirectSum.map fun i => φ.app q (P i)) :=
    ⟨(DirectSum.map_injective _).2 fun i => (h i).1,
      (DirectSum.map_surjective _).2 fun i => (h i).2⟩
  have h2 := (hE' q P).comp h1
  rw [← AddMonoidHom.coe_comp, ← e, AddMonoidHom.coe_comp] at h2
  exact (Function.Bijective.of_comp_iff _ (hE q P)).1 h2

/-- For ordinary theories an isomorphism of the coefficient systems is an isomorphism on all
homogeneous spaces, in all degrees. -/
theorem bijective_orbit_of_ordinary (hE : E.IsOrdinary) (hE' : E'.IsOrdinary)
    (h : ∀ H : Subgroup G, Function.Bijective (φ.app 0 (discrete (G ⧸ H)))) (q : ℤ)
    (H : Subgroup G) : Function.Bijective (φ.app q (discrete (G ⧸ H))) := by
  by_cases hq : q = 0
  · rw [hq]
    exact h H
  · have := hE q H hq
    have := hE' q H hq
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

variable [TopologicalSpace G] [DiscreteTopology G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {C D : Set X} (K : RelGCWComplex G C D)

/-- **Uniqueness on finite relative `G`-complexes** (tom Dieck, p. 161). A natural transformation of
equivariant homology theories which is an isomorphism on the homogeneous spaces `G/H` is an
isomorphism on every relative `G`-complex with finitely many cells. -/
theorem bijective_of_finite [Finite (Σ n, K.cell n)]
    (h : ∀ (q : ℤ) (H : Subgroup G), Function.Bijective (φ.app q (discrete (G ⧸ H)))) (q : ℤ) :
    Function.Bijective (φ.app q K.spacePair) :=
  φ.excisiveClass.finite K (fun n j q => h q (K.isotropy n j)) q

/-- **Uniqueness on finite-dimensional relative `G`-complexes** for additive theories. -/
theorem bijective_of_finiteDimensional (hE : E.IsAdditive) (hE' : E'.IsAdditive) {N : ℕ}
    (hN : K.skeletonLT N = C)
    (h : ∀ (q : ℤ) (H : Subgroup G), Function.Bijective (φ.app q (discrete (G ⧸ H)))) (q : ℤ) :
    Function.Bijective (φ.app q K.spacePair) :=
  φ.excisiveClass.finiteDimensional K hN
    (fun n _ q => φ.bijective_sigma hE hE' q _ fun j => h q (K.isotropy n j)) q

/-- **Uniqueness of ordinary theories on finite relative `G`-complexes**: an isomorphism of the
coefficient systems `G/H ↦ h_0(G/H)` is sufficient. -/
theorem bijective_of_finite_ordinary (hE : E.IsOrdinary) (hE' : E'.IsOrdinary)
    [Finite (Σ n, K.cell n)]
    (h : ∀ H : Subgroup G, Function.Bijective (φ.app 0 (discrete (G ⧸ H)))) (q : ℤ) :
    Function.Bijective (φ.app q K.spacePair) :=
  φ.bijective_of_finite K (φ.bijective_orbit_of_ordinary hE hE' h) q

/-- **Uniqueness of additive ordinary theories on finite-dimensional relative `G`-complexes.** -/
theorem bijective_of_finiteDimensional_ordinary (hE : E.IsOrdinary) (hE' : E'.IsOrdinary)
    (hA : E.IsAdditive) (hA' : E'.IsAdditive) {N : ℕ} (hN : K.skeletonLT N = C)
    (h : ∀ H : Subgroup G, Function.Bijective (φ.app 0 (discrete (G ⧸ H)))) (q : ℤ) :
    Function.Bijective (φ.app q K.spacePair) :=
  φ.bijective_of_finiteDimensional K hA hA' hN (φ.bijective_orbit_of_ordinary hE hE' h) q

end Transformation

end EquivariantHomologyTheory

namespace EquivariantCohomologyTheory

/-- **Additivity**: for every family of pairs, the inclusions induce an isomorphism from `h^q` of
the disjoint union to the product of the groups `h^q(X_i, A_i)`. -/
def IsAdditive (E : EquivariantCohomologyTheory.{u, w} G) : Prop :=
  ∀ (q : ℤ) {ι : Type u} (P : ι → GSpacePair G),
    Function.Bijective fun (x : (E.h q).obj (op (sigma P))) i => E.pull q (sigmaι P i) x

namespace Transformation

variable {E : EquivariantCohomologyTheory.{u, w} G} {E' : EquivariantCohomologyTheory.{u, w'} G}
  (φ : Transformation E E')

theorem bijective_sigma (hE : E.IsAdditive) (hE' : E'.IsAdditive) (q : ℤ) {ι : Type u}
    (P : ι → GSpacePair G) (h : ∀ i, Function.Bijective (φ.app q (P i))) :
    Function.Bijective (φ.app q (sigma P)) := by
  have e : (fun x i => E'.pull q (sigmaι P i) x) ∘ φ.app q (sigma P) =
      Pi.map (fun i => φ.app q (P i)) ∘ fun x i => E.pull q (sigmaι P i) x :=
    funext fun x => funext fun i => (φ.naturality q (sigmaι P i) x).symm
  have h2 := (Function.Bijective.piMap h).comp (hE q P)
  rw [← e] at h2
  exact (Function.Bijective.of_comp_iff' (hE' q P) _).1 h2

/-- For ordinary theories an isomorphism of the coefficient systems is an isomorphism on all
homogeneous spaces, in all degrees. -/
theorem bijective_orbit_of_ordinary (hE : E.IsOrdinary) (hE' : E'.IsOrdinary)
    (h : ∀ H : Subgroup G, Function.Bijective (φ.app 0 (discrete (G ⧸ H)))) (q : ℤ)
    (H : Subgroup G) : Function.Bijective (φ.app q (discrete (G ⧸ H))) := by
  by_cases hq : q = 0
  · rw [hq]
    exact h H
  · have := hE q H hq
    have := hE' q H hq
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

variable [TopologicalSpace G] [DiscreteTopology G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {C D : Set X} (K : RelGCWComplex G C D)

/-- **Uniqueness on finite relative `G`-complexes** for cohomology theories. -/
theorem bijective_of_finite [Finite (Σ n, K.cell n)]
    (h : ∀ (q : ℤ) (H : Subgroup G), Function.Bijective (φ.app q (discrete (G ⧸ H)))) (q : ℤ) :
    Function.Bijective (φ.app q K.spacePair) :=
  φ.excisiveClass.finite K (fun n j q => h q (K.isotropy n j)) q

/-- **Uniqueness on finite-dimensional relative `G`-complexes** for additive cohomology
theories. -/
theorem bijective_of_finiteDimensional (hE : E.IsAdditive) (hE' : E'.IsAdditive) {N : ℕ}
    (hN : K.skeletonLT N = C)
    (h : ∀ (q : ℤ) (H : Subgroup G), Function.Bijective (φ.app q (discrete (G ⧸ H)))) (q : ℤ) :
    Function.Bijective (φ.app q K.spacePair) :=
  φ.excisiveClass.finiteDimensional K hN
    (fun n _ q => φ.bijective_sigma hE hE' q _ fun j => h q (K.isotropy n j)) q

/-- **Uniqueness of ordinary cohomology theories on finite relative `G`-complexes.** -/
theorem bijective_of_finite_ordinary (hE : E.IsOrdinary) (hE' : E'.IsOrdinary)
    [Finite (Σ n, K.cell n)]
    (h : ∀ H : Subgroup G, Function.Bijective (φ.app 0 (discrete (G ⧸ H)))) (q : ℤ) :
    Function.Bijective (φ.app q K.spacePair) :=
  φ.bijective_of_finite K (φ.bijective_orbit_of_ordinary hE hE' h) q

/-- **Uniqueness of additive ordinary cohomology theories on finite-dimensional relative
`G`-complexes.** -/
theorem bijective_of_finiteDimensional_ordinary (hE : E.IsOrdinary) (hE' : E'.IsOrdinary)
    (hA : E.IsAdditive) (hA' : E'.IsAdditive) {N : ℕ} (hN : K.skeletonLT N = C)
    (h : ∀ H : Subgroup G, Function.Bijective (φ.app 0 (discrete (G ⧸ H)))) (q : ℤ) :
    Function.Bijective (φ.app q K.spacePair) :=
  φ.bijective_of_finiteDimensional K hA hA' hN (φ.bijective_orbit_of_ordinary hE hE' h) q

end Transformation

end EquivariantCohomologyTheory

end TopComb
