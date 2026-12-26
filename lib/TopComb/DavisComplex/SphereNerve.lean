module

public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.ZeroDimensional
public import TopComb.CellShelling.Pseudomanifolds
public import TopComb.Combinatorics.Pseudomanifold.Subdivision
public import TopComb.DavisComplex.GroupRingNonvanishing

/-!
# Coxeter groups whose nerve is a sphere

* `TopComb.DavisComplex.contractibleSpace_poly_fullSub_compl`: **if the vertices of a face are
  removed from a combinatorial sphere, then the remaining full subcomplex is contractible.**
* `TopComb.DavisComplex.nonempty_groupCohomologyIso_of_isCombinatorialSphere`: if the nerve is a
  combinatorial sphere, then in degree `n + 2` only the unit element contributes to the cohomology
  with coefficients in the group ring over a field.
* `TopComb.DavisComplex.isZero_groupCohomology_of_isCombinatorialSphere`,
  `TopComb.DavisComplex.finrank_groupCohomology_of_isCombinatorialSphere`: **so for a sphere of
  dimension `d` the group `H^(n+2)(Γ; k Γ)` vanishes for `n + 1 ≠ d` and is one-dimensional for
  `n + 1 = d`, as for a Poincaré duality group of dimension `d + 1`.**

## References

* M. W. Davis, *The cohomology of a Coxeter group with group ring coefficients*, 1998.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti PreAbstractSimplicialComplex
open TauCeti.PreAbstractSimplicialComplex TopComb.Nerve

namespace TopComb.DavisComplex

section Complement

variable {ι : Type*} [Finite ι] [DecidableEq ι] {P : PreAbstractSimplicialComplex ι}

omit [Finite ι] in
theorem deletion_fullSub_erase {σ : Finset ι} {v : ι} (hv : v ∈ σ) :
    deletion (fullSub P ((σ.erase v : Finset ι) : Set ι)ᶜ) {v} = fullSub P (σ : Set ι)ᶜ := by
  refine SetLike.ext fun τ => ?_
  rw [mem_deletion, mem_fullSub, mem_fullSub, and_assoc]
  refine and_congr_right fun _ => ?_
  simp only [Finset.singleton_subset_iff, Set.subset_def, Set.mem_compl_iff, Finset.mem_coe,
    Finset.mem_erase]
  constructor
  · rintro ⟨h, h'⟩ x hx hxσ
    exact h x hx ⟨fun e => h' (e ▸ hx), hxσ⟩
  · exact fun h => ⟨fun x hx hx' => h x hx hx'.2, fun hvτ => h v hvτ hv⟩

omit [Finite ι] in
theorem link_fullSub_erase (σ : Finset ι) (v : ι) :
    link (fullSub P ((σ.erase v : Finset ι) : Set ι)ᶜ) {v} =
      fullSub (link P {v}) ((σ.erase v : Finset ι) : Set ι)ᶜ := by
  refine SetLike.ext fun τ => ?_
  rw [mem_fullSub, mem_link_nonempty, mem_link_nonempty, mem_fullSub]
  simp only [and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [Finset.coe_union, Set.union_subset_iff, and_iff_left]
  simp

omit [Finite ι] in
/-- A sphere of dimension zero consists of two points. -/
theorem exists_eq_simplexBoundary_pair (hP : P.IsCombinatorialSphere 0) {v : ι}
    (hv : ({v} : Finset ι) ∈ P) :
    ∃ w, w ≠ v ∧ P = PreAbstractSimplicialComplex.simplexBoundary {v, w} := by
  obtain ⟨a, b, hab, rfl⟩ := isCombinatorialSphere_zero_iff.mp hP
  have hv' := (PreAbstractSimplicialComplex.mem_simplexBoundary.mp hv).2.1
    (Finset.mem_singleton_self v)
  rcases Finset.mem_insert.mp hv' with rfl | hv'
  · exact ⟨b, hab.symm, rfl⟩
  · obtain rfl := Finset.mem_singleton.mp hv'
    exact ⟨a, hab, by rw [Finset.pair_comm]⟩

/-- **Complements of faces in combinatorial spheres.** If the vertices of a face are removed from a
combinatorial sphere, then the remaining full subcomplex is contractible. -/
theorem contractibleSpace_poly_fullSub_compl {d : ℕ} (hP : P.IsCombinatorialSphere d)
    {σ : Finset ι} (hσ : σ ∈ P) : ContractibleSpace (Poly (fullSub P (σ : Set ι)ᶜ)) := by
  induction h : σ.card generalizing P d σ with
  | zero => exact absurd (P.isRelLowerSet_faces hσ).1.card_pos (by omega)
  | succ m ih =>
    obtain ⟨v, hv⟩ := (P.isRelLowerSet_faces hσ).1
    have hvP : ({v} : Finset ι) ∈ P := (P.isRelLowerSet_faces hσ).2
      (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    rcases (σ.erase v).eq_empty_or_nonempty with he | he
    · obtain rfl : σ = {v} := by
        rw [← Finset.insert_erase hv, he, insert_empty_eq]
      rcases d with - | d
      · obtain ⟨w, hwv, hw⟩ := exists_eq_simplexBoundary_pair hP hvP
        refine contractibleSpace_poly_top_of_isCone (v := w) ⟨?_, fun τ hτ => ?_⟩
        · rw [mem_fullSub, hw, PreAbstractSimplicialComplex.mem_simplexBoundary]
          refine ⟨⟨Finset.singleton_nonempty w, Finset.ssubset_iff_subset_ne.mpr
            ⟨by simp, fun h => ?_⟩⟩, by simpa using hwv.symm⟩
          have : v ∈ ({w} : Finset ι) := h ▸ Finset.mem_insert_self v {w}
          exact hwv (Finset.mem_singleton.mp this).symm
        · obtain rfl : τ = {w} := by
            obtain ⟨hτ, hτv⟩ := mem_fullSub.mp hτ
            rw [hw, PreAbstractSimplicialComplex.mem_simplexBoundary] at hτ
            refine Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hτ.1, fun x hx => ?_⟩
            rcases Finset.mem_insert.mp (hτ.2.1 hx) with rfl | hx'
            · exact absurd (hτv hx) (by simp)
            · exact Finset.mem_singleton.mp hx'
          simpa using hτ
      · have hdel := deletion_fullSub_erase (P := P) hv
        have hP' : fullSub P (((({v} : Finset ι).erase v : Finset ι) : Set ι))ᶜ = P := by
          rw [he, Finset.coe_empty, Set.compl_empty]
          exact SetLike.ext fun τ => mem_fullSub.trans (and_iff_left (Set.subset_univ _))
        rw [hP'] at hdel
        rw [← hdel]
        obtain ⟨e⟩ := CellShelling.nonempty_homeomorph_closedBall_of_isCombinatorialBall
          (Pseudomanifold.IsCombinatorialSphere.isCombinatorialBall_deletion hP hvP)
        have : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
          (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
        exact e.contractibleSpace
    · have hl : σ.erase v ∈ link P {v} := erase_mem_link_singleton hσ hv he
      have hc : (σ.erase v).card = m := by rw [Finset.card_erase_of_mem hv, h, Nat.add_sub_cancel]
      have h₁ : ContractibleSpace (Poly (fullSub P ((σ.erase v : Finset ι) : Set ι)ᶜ)) :=
        ih hP ((P.isRelLowerSet_faces hσ).2 (Finset.erase_subset _ _) he) hc
      rcases d with - | d
      · obtain ⟨w, hwv, hw⟩ := exists_eq_simplexBoundary_pair hP hvP
        rw [hw, PreAbstractSimplicialComplex.mem_simplexBoundary] at hσ
        have h₂ := Finset.card_lt_card hσ.2
        rw [Finset.card_pair hwv.symm] at h₂
        have h₃ := he.card_pos
        omega
      · have h₂ := ih (hP.isCombinatorialSphere_link_singleton hvP) hl hc
        rw [← link_fullSub_erase σ v] at h₂
        obtain ⟨e, -⟩ := exists_homotopyEquiv_deletion_of_contractible_link
          (fullSub P ((σ.erase v : Finset ι) : Set ι)ᶜ) (v := v)
            (mem_fullSub.mpr ⟨hvP, by simp⟩)
        rw [← deletion_fullSub_erase hv]
        exact e.contractibleSpace

end Complement

section Restriction

variable {V : Type*} (K : AbstractSimplicialComplex V)

/-- The realization of a restriction as the polyhedron of a full subcomplex. -/
def restrictHomeomorphPoly (S : Set V) :
    (K.restrict S).Realization ≃ₜ Poly (fullSub K.toPreAbstractSimplicialComplex S) :=
  have h : {x : K.Realization | (x.1.support : Set V) ⊆ S} =
      poly K (fullSub K.toPreAbstractSimplicialComplex S) := Set.ext fun x =>
    ⟨fun h => ⟨AbstractSimplicialComplex.support_mem K x, h⟩, fun h => h.2⟩
  ((K.restrictRealizationHomeomorph S).trans (Homeomorph.setCongr h)).trans
    (Nerve.polyHomeomorph _ (fullSub_le _ _)).symm

/-- The restriction to all vertices does not change the realization. -/
def restrictHomeomorphOfEqUniv {S : Set V} (hS : S = Set.univ) :
    (K.restrict S).Realization ≃ₜ K.Realization :=
  have h : {x : K.Realization | (x.1.support : Set V) ⊆ S} = Set.univ :=
    Set.eq_univ_of_forall fun _ => hS ▸ Set.subset_univ _
  (K.restrictRealizationHomeomorph S).trans ((Homeomorph.setCongr h).trans (Homeomorph.Set.univ _))

end Restriction

variable {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {d n : ℕ}

open MulAction DirectSum TopComb.Coxeter

/-- A direct sum with only one nonzero summand. -/
def componentEquiv {ι : Type*} [DecidableEq ι] (k : Type*) [Ring k] (N : ι → Type*)
    [∀ i, AddCommGroup (N i)] [∀ i, Module k (N i)] (i₀ : ι)
    (h : ∀ i, i ≠ i₀ → Subsingleton (N i)) : (⨁ i, N i) ≃ₗ[k] N i₀ :=
  LinearEquiv.ofBijective (DirectSum.component k ι N i₀)
    ⟨fun x y hxy => DFinsupp.ext fun i => by
      by_cases hi : i = i₀
      · subst hi
        exact hxy
      · have := h i hi
        exact Subsingleton.elim _ _,
    fun y => ⟨DirectSum.lof k ι N i₀ y, DirectSum.component.lof_self ..⟩⟩

/-- If the nerve is a combinatorial sphere, then the full subcomplex of the nerve on the complement
of a nonempty spherical set is contractible. -/
theorem contractibleSpace_restrict_nerve [Finite B] [DecidableEq B]
    (h : IsCombinatorialSphere (nerve cs).toPreAbstractSimplicialComplex d) {T : Set B}
    (hT : IsSpherical cs T) (hne : T.Nonempty) :
    ContractibleSpace ((nerve cs).restrict Tᶜ).Realization := by
  have hσ : (Set.toFinite T).toFinset ∈ (nerve cs).toPreAbstractSimplicialComplex := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_nerve_iff,
      Set.Finite.toFinset_nonempty, Set.Finite.coe_toFinset]
    exact ⟨hne, hT⟩
  have := contractibleSpace_poly_fullSub_compl h hσ
  rw [Set.Finite.coe_toFinset] at this
  exact (restrictHomeomorphPoly (nerve cs) Tᶜ).contractibleSpace

/-- **The cohomology with coefficients in the group ring for a nerve that is a sphere.** Only the
unit element of `W` contributes to Davis's formula: the group `H^(n+2)(Γ; k Γ)` is the dual of
the homology of the nerve in degree `n + 1`. -/
theorem nonempty_groupCohomologyIso_of_isCombinatorialSphere [Finite B] [DecidableEq B]
    (h : IsCombinatorialSphere (nerve cs).toPreAbstractSimplicialComplex d)
    (Γ : Subgroup W) [Γ.FiniteIndex] (k : Type) [Field k]
    (hst : ∀ C : SphericalCoset cs, Finite (stabilizer Γ C) ∧
      (Nat.card (stabilizer Γ C) : k) ≠ 0) (n : ℕ) :
    Nonempty (groupCohomology (Rep.leftRegular k Γ) (n + 2) ≃ₗ[k]
      Module.Dual k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) (n + 1)).obj
        (ModuleCat.of k k)).obj (TopCat.of (nerve cs).Realization))) := by
  classical
  obtain ⟨e⟩ := nonempty_groupCohomologyIso_nerve (cs := cs) Γ k hst n
  let N : W → Type := fun w => Module.Dual k
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) (n + 1)).obj
      (ModuleCat.of k k)).obj (TopCat.of ((nerve cs).restrict (descentSet cs w)ᶜ).Realization))
  have hN : ∀ w, w ≠ 1 → Subsingleton (N w) := fun w hw => by
    have := contractibleSpace_restrict_nerve h (isSpherical_descentSet cs w)
      (Set.nonempty_iff_ne_empty.mpr fun h => hw ((descentSet_eq_empty_iff cs).mp h))
    have := ModuleCat.subsingleton_of_isZero (isZero_singularHomologyFunctor_of_contractibleSpace
      (R := ModuleCat.of k k) (TopCat.of ((nerve cs).restrict (descentSet cs w)ᶜ).Realization)
        n.succ_ne_zero)
    exact (Module.subsingleton_dual_iff k).mpr this
  have e₁ : (⨁ w, N w) ≃ₗ[k] N 1 := componentEquiv k N 1 hN
  have e₂ := (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) (n + 1)).obj
    (ModuleCat.of k k)).mapIso (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
      (restrictHomeomorphOfEqUniv (nerve cs)
      (S := (descentSet cs 1)ᶜ) (by rw [descentSet_one, Set.compl_empty])))).toLinearEquiv
  exact ⟨(e.toLinearEquiv.trans e₁).trans e₂.symm.dualMap⟩

/-- **Coxeter groups whose nerve is a sphere** (M. W. Davis): let the nerve of `W` be a
combinatorial sphere of dimension `d`. Then the dimension of `H^(n+2)(Γ; k Γ)` over the field `k`
is one for `n + 1 = d`, and it is zero otherwise. The group itself vanishes for `n + 1 ≠ d`, see
`TopComb.DavisComplex.subsingleton_groupCohomology_of_ne`. -/
theorem finrank_groupCohomology_of_isCombinatorialSphere [Finite B] [DecidableEq B]
    (h : IsCombinatorialSphere (nerve cs).toPreAbstractSimplicialComplex d)
    (Γ : Subgroup W) [Γ.FiniteIndex] (k : Type) [Field k]
    (hst : ∀ C : SphericalCoset cs, Finite (stabilizer Γ C) ∧
      (Nat.card (stabilizer Γ C) : k) ≠ 0) (n : ℕ) :
    Module.finrank k (groupCohomology (Rep.leftRegular k Γ) (n + 2)) =
      if n + 1 = d then 1 else 0 := by
  obtain ⟨e⟩ := nonempty_groupCohomologyIso_of_isCombinatorialSphere h Γ k hst n
  obtain ⟨f⟩ :=
    AbstractSimplicialComplex.IsCombinatorialSphere.nonempty_homeomorph_sphere_realization h
  rw [e.finrank_eq, Subspace.dual_finrank_eq, ((((AlgebraicTopology.singularHomologyFunctor
    (ModuleCat.{0} k) (n + 1)).obj (ModuleCat.of k k)).mapIso
      (TopCat.isoOfHomeo
        (X := TopCat.of (nerve cs).Realization) (Y := TopCat.of _) f)).toLinearEquiv).finrank_eq,
    ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ (ModuleCat.of k k)
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d + 1))]
  simp

/-- If the nerve is a combinatorial sphere of dimension `d`, then the group `H^(n+2)(Γ; k Γ)`
vanishes for `n + 1 ≠ d`. -/
theorem isZero_groupCohomology_of_isCombinatorialSphere [Finite B] [DecidableEq B]
    (h : IsCombinatorialSphere (nerve cs).toPreAbstractSimplicialComplex d)
    (Γ : Subgroup W) [Γ.FiniteIndex] (k : Type) [Field k]
    (hst : ∀ C : SphericalCoset cs, Finite (stabilizer Γ C) ∧
      (Nat.card (stabilizer Γ C) : k) ≠ 0) {n : ℕ} (hn : n + 1 ≠ d) :
    IsZero (groupCohomology (Rep.leftRegular k Γ) (n + 2)) := by
  obtain ⟨e⟩ := nonempty_groupCohomologyIso_of_isCombinatorialSphere h Γ k hst n
  obtain ⟨f⟩ :=
    AbstractSimplicialComplex.IsCombinatorialSphere.nonempty_homeomorph_sphere_realization h
  let g : (nerve cs).Realization ≃ₜ TopCat.sphere.{0} d :=
    (f.trans (sphereHomeomorphOfFinrankEq ((finrank_euclideanSpace_fin (𝕜 := ℝ)
      (n := d + 1)).trans (finrank_euclideanSpace_ulift_fin.{0} (d + 1)).symm))).trans
        (diskBoundaryHomeomorph (d + 1)).symm
  have h₁ := (isZero_singularHomologyFunctor_topCatSphere_of_ne.{0} (ModuleCat.of k k) hn).of_iso
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) (n + 1)).obj
      (ModuleCat.of k k)).mapIso (TopCat.isoOfHomeo
        (X := TopCat.of (nerve cs).Realization) g))
  have := ModuleCat.subsingleton_of_isZero h₁
  have := (Module.subsingleton_dual_iff k).mpr this
  have := e.toEquiv.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

end TopComb.DavisComplex
