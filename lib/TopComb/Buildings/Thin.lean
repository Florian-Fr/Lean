module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ShellableSphere
public import TopComb.Buildings.Shelling

/-!
# Ridges of buildings, and thin buildings

Let `b` be a building of type `(W, S)` with `|S| = n + 1`.

* `TopComb.Building.isRidge_iff`: the ridges of the complex of `b` are obtained from a facet by the
  removal of one vertex.
* `TopComb.Building.incidentFacets_eq`: the facets that contain the ridge without the vertex of type
  `i` are the facets of the chambers in the residue of type `{i}`.
* `TopComb.Building.IsThin`: a building is **thin** if for every chamber `c` and every `i` there is
  only one chamber with the Weyl distance `s i` from `c`.
* `TopComb.Building.IsThin.dist_mul_dist` and `TopComb.Building.IsThin.distEquiv`: in a thin
  building `δ(c, d) δ(d, e) = δ(c, e)`, and the chambers correspond to the elements of `W`.
* `TopComb.Building.IsThin.isInteriorRidge`: **every ridge of a thin building is contained in
  exactly two facets.**
* `TopComb.Building.IsThin.nonempty_homeomorph_sphere`: **a thin building with finite Coxeter group
  is a sphere of dimension `n`** (A. Björner), by the theorem of Danaraj and Klee.

## References

* A. Björner, *Some combinatorial and algebraic properties of Coxeter complexes and Tits buildings*,
  Adv. Math. 52 (1984), 173–212.
* P. Abramenko and K. S. Brown, *Buildings: Theory and Applications*, Springer, 2008.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace TopComb

open Coxeter

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

namespace Building

variable {cs : CoxeterSystem M W} {C : Type*} (b : Building cs C)

section Ridge

variable [Fintype B] [DecidableEq B]

/-- A chamber `d` contains the ridge of `c` without the vertex of type `i` if and only if `c` and
`d` are in the same residue of type `{i}`. -/
theorem face_erase_subset_facet_iff {c d : C} {i : B} :
    b.face c (univ.erase i) ⊆ b.facet d ↔ b.residue {i} c d := by
  have e : ((univ.erase i : Finset B) : Set B)ᶜ = {i} := by
    ext j
    simp
  rw [face_subset_face_iff, and_iff_right (subset_univ _), e]

/-- **The ridges** of the complex of a building of dimension `n ≥ 1` are obtained from the facets by
the removal of one vertex. -/
theorem isRidge_iff {n : ℕ} (hn : 1 ≤ n) (hB : Fintype.card B = n + 1)
    {ρ : Finset (ChamberSystem.Vertex fun i => b.residue {i}ᶜ)} :
    b.complex.toPreAbstractSimplicialComplex.IsRidge n ρ ↔
      ∃ c i, ρ = b.face c (univ.erase i) := by
  have hcard (i : B) : (univ.erase i).card = n := by
    rw [card_erase_of_mem (mem_univ i), card_univ, hB, Nat.add_sub_cancel]
  rw [isRidge_def]
  constructor
  · rintro ⟨hρ, hc⟩
    obtain ⟨c, I, -, rfl⟩ := ChamberSystem.mem_complex_iff_exists_eq_face.mp hρ
    rw [ChamberSystem.card_face] at hc
    obtain ⟨i, hi⟩ : ∃ i, i ∉ I := by
      by_contra! h
      rw [eq_univ_of_forall h, card_univ] at hc
      omega
    exact ⟨c, i, by rw [eq_of_subset_of_card_le (subset_erase.mpr ⟨subset_univ I, hi⟩)
      (by rw [hcard, hc])]⟩
  · rintro ⟨c, i, rfl⟩
    exact ⟨ChamberSystem.face_mem_complex (card_pos.mp (by rw [hcard]; omega)), by
      rw [ChamberSystem.card_face, hcard]⟩

/-- **The facets that contain a ridge** are the facets of the chambers in a residue of rank one. -/
theorem incidentFacets_eq {n : ℕ} (hB : Fintype.card B = n + 1) (c : C) (i : B) :
    b.complex.toPreAbstractSimplicialComplex.incidentFacets n (b.face c (univ.erase i)) =
      b.facet '' {d | b.residue {i} c d} := by
  ext σ
  rw [mem_incidentFacets_iff]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    obtain ⟨d, rfl⟩ := (ChamberSystem.mem_complex_and_card_iff hB).mp ⟨h₁, h₃⟩
    exact ⟨d, b.face_erase_subset_facet_iff.mp h₂, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    have h := (ChamberSystem.mem_complex_and_card_iff hB (r := fun i => b.residue {i}ᶜ)).mpr
      ⟨d, rfl⟩
    exact ⟨h.1, b.face_erase_subset_facet_iff.mpr hd, h.2⟩

end Ridge

/-- **The Weyl distances from a chamber** take all values in `W`. -/
theorem dist_surjective (c : C) : Function.Surjective (b.dist c) := fun w => by
  induction w using cs.simple_induction_right with
  | one => exact ⟨c, b.dist_self c⟩
  | mul_simple_right w i ih =>
    obtain ⟨d, rfl⟩ := ih
    obtain ⟨d', -, h⟩ := b.exists_dist_right c d i
    exact ⟨d', h⟩

/-- A building is **thin** if for every chamber `c` and every type `i` there is only one chamber
with the Weyl distance `s i` from `c`. -/
def IsThin : Prop :=
  ∀ ⦃c d e : C⦄ ⦃i : B⦄, b.dist c d = cs.simple i → b.dist c e = cs.simple i → d = e

namespace IsThin

variable {b}

/-- In a thin building the Weyl distances multiply. -/
theorem dist_mul_dist (hb : b.IsThin) (c d e : C) : b.dist c d * b.dist d e = b.dist c e := by
  induction c using b.induction_left d with
  | h₁ => simp
  | h₂ c c' i e₁ e₂ e₃ hl ih =>
    obtain ⟨c'', -, h₁, h₂⟩ := b.exists_dist_symm c e i
    obtain rfl := hb e₁ h₁
    rw [e₃, mul_assoc, ih, h₂, cs.simple_mul_simple_cancel_left]

/-- **The chambers of a thin building** correspond to the elements of the Coxeter group. -/
noncomputable def distEquiv (hb : b.IsThin) (c₀ : C) : C ≃ W :=
  Equiv.ofBijective (b.dist c₀) ⟨fun c d h => by
    have := hb.dist_mul_dist c₀ c d
    rw [← h, mul_eq_left] at this
    exact b.dist_eq_one_iff.mp this, b.dist_surjective c₀⟩

@[simp]
theorem distEquiv_apply (hb : b.IsThin) (c₀ c : C) : hb.distEquiv c₀ c = b.dist c₀ c := rfl

variable [Fintype B] [DecidableEq B]

/-- **Every ridge of a thin building is contained in exactly two facets.** -/
theorem isInteriorRidge (hb : b.IsThin) {n : ℕ} (hn : 1 ≤ n) (hB : Fintype.card B = n + 1)
    {ρ : Finset (ChamberSystem.Vertex fun i => b.residue {i}ᶜ)}
    (hρ : b.complex.toPreAbstractSimplicialComplex.IsRidge n ρ) :
    b.complex.toPreAbstractSimplicialComplex.IsInteriorRidge n ρ := by
  refine isInteriorRidge_iff.mpr ⟨hρ, ?_⟩
  obtain ⟨c, i, rfl⟩ := (b.isRidge_iff hn hB).mp hρ
  obtain ⟨d, hd, -⟩ := b.exists_dist_right c c i
  have e : {d | b.residue {i} c d} = {c, d} := by
    ext x
    rw [Set.mem_ofPred_eq, residue_singleton_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      eq_comm (a := c)]
    exact or_congr_right ⟨fun hx => hb hx hd, fun hx => hx ▸ hd⟩
  rw [b.incidentFacets_eq hB, b.facet_injective.encard_image, e, Set.encard_pair]
  rintro rfl
  rw [b.dist_self] at hd
  exact cs.simple_ne_one i hd.symm

/-- A thin building is a closed weak pseudomanifold. -/
theorem isClosedWeakPseudomanifold (hb : b.IsThin) {n : ℕ} (hn : 1 ≤ n)
    (hB : Fintype.card B = n + 1) :
    b.complex.toPreAbstractSimplicialComplex.IsClosedWeakPseudomanifold n :=
  isClosedWeakPseudomanifold_iff.mpr
    ⟨isWeakPseudomanifold_iff.mpr ⟨b.isPure_complex hB, fun _ hρ =>
      (isInteriorRidge_iff.mp (hb.isInteriorRidge hn hB hρ)).2.le⟩,
    pseudomanifoldBoundary_eq_bot_iff.mpr fun _ hρ =>
      hρ.not_isInteriorRidge (hb.isInteriorRidge hn hB (isBoundaryRidge_iff.mp hρ).1)⟩

omit [DecidableEq B] in
/-- **A thin building with finite Coxeter group is a combinatorial sphere** of dimension `n`, where
`n + 1` is the number of simple reflections. -/
theorem isCombinatorialSphere [Finite W] [Nonempty C]
    [DecidableEq (ChamberSystem.Vertex fun i => b.residue {i}ᶜ)] (hb : b.IsThin) {n : ℕ}
    (hB : Fintype.card B = n + 1) :
    b.complex.toPreAbstractSimplicialComplex.IsCombinatorialSphere n := by
  classical
  obtain ⟨c₀⟩ := ‹Nonempty C›
  have : Finite C := .of_equiv W (hb.distEquiv c₀).symm
  have : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.mp hB
    obtain ⟨d, hd, -⟩ := b.exists_dist_right c₀ c₀ i
    have hcd : c₀ ≠ d := by
      rintro rfl
      rw [b.dist_self] at hd
      exact cs.simple_ne_one i hd.symm
    have hC (c : C) : c = c₀ ∨ c = d := by
      have : b.residue {i} c₀ c := by
        rw [residue_iff, show ({i} : Set B) = Set.univ from Set.eq_univ_of_forall hi,
          cs.parabolic_univ]
        exact Subgroup.mem_top _
      exact (b.residue_singleton_iff.mp this).imp Eq.symm fun h => hb h hd
    have hface (c : C) : b.facet c = {ChamberSystem.vertexAt (fun i => b.residue {i}ᶜ) c i} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr (b.vertexAt_mem_facet c i))
        (by rw [ChamberSystem.card_face, card_univ, hB, card_singleton])).symm
    refine IsCombinatorialSphere.zero_iff.mpr ⟨b.facet c₀ ∪ b.facet d, ?_, ?_⟩
    · rw [hface, hface, singleton_union, card_pair fun h => hcd (b.facet_injective
        (by rw [hface, hface, h]))]
    · refine SetLike.ext fun σ => b.mem_complex_iff.trans (Iff.trans ?_ mem_simplexBoundary.symm)
      refine and_congr_right fun hne => ⟨fun ⟨c, hc⟩ => ?_, fun h => ?_⟩
      · refine _root_.ssubset_iff_subset_ne.mpr ⟨?_, fun e => ?_⟩
        · rcases hC c with rfl | rfl
          · exact hc.trans subset_union_left
          · exact hc.trans subset_union_right
        · have h₁ := b.facet_injective (eq_of_subset_of_card_le
            ((subset_union_left.trans e.superset).trans hc) (by simp))
          have h₂ := b.facet_injective (eq_of_subset_of_card_le
            ((subset_union_right.trans e.superset).trans hc) (by simp))
          exact hcd (h₁.trans h₂.symm)
      · obtain ⟨v, hv, hvσ⟩ := exists_of_ssubset h
        rw [hface, hface] at h hv
        rcases mem_union.mp hv with hv | hv
        · refine ⟨d, fun w hw => ?_⟩
          rw [hface]
          refine (mem_union.mp (h.1 hw)).resolve_left fun h' => hvσ ?_
          rwa [mem_singleton.mp hv, ← mem_singleton.mp h']
        · refine ⟨c₀, fun w hw => ?_⟩
          rw [hface]
          refine (mem_union.mp (h.1 hw)).resolve_right fun h' => hvσ ?_
          rwa [mem_singleton.mp hv, ← mem_singleton.mp h']
  · exact (IsShellable.isCombinatorialSphere_of_isClosedWeakPseudomanifold hn (fun h => by
      have := ChamberSystem.face_mem_complex (r := fun i => b.residue {i}ᶜ) (c := c₀) (I := univ)
        univ_nonempty
      exact (h ▸ this : b.facet c₀ ∈ (⊥ : PreAbstractSimplicialComplex _)))
      ((AbstractSimplicialComplex.isShellable_def _ _).mp (b.isShellable_complex hB))
      (hb.isClosedWeakPseudomanifold hn hB))

omit [DecidableEq B] in
/-- **A thin building with finite Coxeter group is a sphere.** Let `(W, S)` be a finite Coxeter
system with `|S| = n + 1`. The polyhedron of a thin building of type `(W, S)` is homeomorphic to the
`n`-dimensional sphere. This is due to A. Björner, *Some combinatorial and algebraic properties of
Coxeter complexes and Tits buildings* (1984); a shellable closed pseudomanifold is a sphere by the
theorem of Danaraj and Klee. -/
theorem nonempty_homeomorph_sphere [Finite W] [Nonempty C] (hb : b.IsThin) {n : ℕ}
    (hB : Fintype.card B = n + 1) :
    Nonempty (b.complex.Realization ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  classical
  exact AbstractSimplicialComplex.IsCombinatorialSphere.nonempty_homeomorph_sphere_realization
    (hb.isCombinatorialSphere hB)

end IsThin

end Building

end TopComb
