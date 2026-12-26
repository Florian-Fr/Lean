module

public import TopComb.Carriers.SimplicialCarrier
public import TopComb.Nerve.Gluing
public import TopComb.Nerve.HomotopyNerveMap
public import TopComb.OpenCovers.FineTriangulation

/-!
# Lifting maps of cubes from the nerve of a cover to the space

Let `A` be a family of subsets of a space `X`, and let `p : X → |N|` be a map to the realization of
the nerve such that `x ∈ A i` whenever the `i`-th coordinate of `p x` does not vanish. Suppose that
every nonempty intersection of `t` of the sets `A i` is `(d - t)`-connected, for `t = 1, …, d + 1`.
Let `v` be a map from a cube of dimension at most `d` to `|N|` and let `u` be a map from the
boundary of the cube to `X` with `p ∘ u = v` on the boundary. Then `u` extends to a map `U` from the
cube to `X` such that `p ∘ U` is homotopic to `v` relative to the boundary
(`TopComb.OpenCovers.exists_lift_cube`).

For the proof let the cube be triangulated so finely that every open star of a vertex is mapped into
an open star of `|N|`. The dual blocks of the triangulation give a carrier from its barycentric
subdivision to `X` whose values are intersections of the sets `A i`, and `U` is a map with this
carrier. The maps `p ∘ U` and `v` have the closed stars of faces of the nerve as a common carrier.
-/

@[expose] public section

noncomputable section

open Set Topology AbstractSimplicialComplex TauCeti.SetLike
open TopologicalSpace TopComb.Carriers TopComb.Nerve
open scoped ContinuousMap

namespace TopComb.OpenCovers

variable {X ι : Type*} [TopologicalSpace X] {A : ι → Set X} {hA : ∀ i, (A i).Nonempty}

/-- The closed star of a face, as a subcomplex. -/
def starComplex {ι : Type*} [DecidableEq ι] (N : AbstractSimplicialComplex ι) (J : Finset ι) :
    PreAbstractSimplicialComplex ι :=
  PreAbstractSimplicialComplex.closedStar N.toPreAbstractSimplicialComplex J

theorem mem_star_iff {ι : Type*} [DecidableEq ι] {N : AbstractSimplicialComplex ι}
    {J σ : Finset ι} : σ ∈ starComplex N J ↔ σ ∈ N ∧ σ ∪ J ∈ N :=
  PreAbstractSimplicialComplex.mem_closedStar

/-- The closed star of a face is a cone, so it is contractible. -/
theorem contractibleSpace_poly_closedStar {ι : Type*} [DecidableEq ι]
    (N : AbstractSimplicialComplex ι) {J : Finset ι} (hJ : J ∈ N) :
    ContractibleSpace (poly N (starComplex N J)) := by
  obtain ⟨v, hv⟩ := N.isRelLowerSet_faces.prop_of_mem hJ
  refine contractibleSpace_poly_of_isCone N (fun σ hσ => (mem_star_iff.1 hσ).1) (v := v)
    ⟨mem_star_iff.2 ⟨N.singleton_mem v, ?_⟩, fun σ hσ => ?_⟩
  · rwa [Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 hv)]
  · obtain ⟨h1, h2⟩ := mem_star_iff.1 hσ
    have h3 : insert v σ ∪ J = σ ∪ J := by
      rw [Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union_right σ hv)]
    refine mem_star_iff.2 ⟨N.isRelLowerSet_faces.mem_of_le h2 ?_ (Finset.insert_nonempty v σ), ?_⟩
    · exact Finset.insert_subset (Finset.mem_union_right σ hv) Finset.subset_union_left
    · rwa [h3]

/-- **Lifting maps from the nerve to the space, for a simplex.** The boundary of the simplex
consists of the points with a coordinate `0`. -/
theorem exists_lift_simplex {p : C(X, (nerve A hA).Realization)}
    (hp : ∀ x i, (p x).1 i ≠ 0 → x ∈ A i) {n d : ℕ} (hnd : n ≤ d)
    (hconn : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, A i).Nonempty →
      IsConnBelow (d + 1 - J.card) ↥(⋂ i ∈ J, A i))
    (v : C((⊤ : AbstractSimplicialComplex (Fin (n + 1))).Realization, (nerve A hA).Realization))
    (u : C({x : (⊤ : AbstractSimplicialComplex (Fin (n + 1))).Realization | ∃ j, x.1 j = 0}, X))
    (hu : ∀ x, p (u x) = v x.1) :
    ∃ U : C((⊤ : AbstractSimplicialComplex (Fin (n + 1))).Realization, X), (∀ x, U x.1 = u x) ∧
      (p.comp U).HomotopicRel v {x | ∃ j, x.1 j = 0} := by
  classical
  let N := nerve A hA
  obtain ⟨M, L, h, I, hanti, hIne, hcard, hIW, hbd⟩ := exists_fine_triangulation
    (⊤ : AbstractSimplicialComplex (Fin (n + 1))) (n := n)
    (fun σ _ => (Finset.card_le_univ σ).trans (Fintype.card_fin _).le)
    (fun i => v ⁻¹' N.openStarRealization i)
    (fun i => (N.isOpen_openStarRealization i).preimage v.continuous)
    (by rw [← preimage_iUnion, N.iUnion_openStarRealization, preimage_univ])
  -- the index sets lie in the supports of the values of `v`
  have hsub : ∀ x, I (carrier L x) ⊆ (v (h x)).1.support := fun x i hi =>
    N.mem_openStarRealization_iff_mem_support.1 (hIW x i hi)
  have hx : ∀ c : Face L, ∃ x, carrier L x = c := fun c =>
    ⟨⟨L.faceBarycenter c, mem_realization_iff.2 ⟨c.1, c.2, L.faceBarycenter_mem c⟩⟩,
      Subtype.ext (by
        rw [carrier_val]
        ext w
        have hc : (c.1.card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.2 (Finset.card_pos.2 (L.isRelLowerSet_faces.prop_of_mem c.2)).ne'
        simp [Finsupp.mem_support_iff, faceBarycenter_apply, hc])⟩
  have hIN : ∀ c, I c ∈ N := fun c => by
    obtain ⟨x, rfl⟩ := hx c
    exact N.isRelLowerSet_faces.mem_of_le (support_mem N (v (h x))) (hsub x) (hIne _)
  -- the carrier of dual blocks
  let Φ : Face L →o Set X :=
    ⟨fun c => ⋂ i ∈ I c, A i, fun c c' hcc' => biInter_subset_biInter_left (hanti hcc')⟩
  let P : PreAbstractSimplicialComplex M :=
    { faces := {c | c ∈ L ∧ ∃ j, ∀ x : L.Realization, x.1.support ⊆ c → (h x).1 j = 0}
      isRelLowerSet_faces := fun c hc => ⟨L.isRelLowerSet_faces.prop_of_mem hc.1,
        fun c' hc' hne => ⟨L.isRelLowerSet_faces.mem_of_le hc.1 hc' hne,
          hc.2.imp fun j hj x hx => hj x (hx.trans hc')⟩⟩ }
  have hP : ∀ x : L.Realization, x ∈ poly L P ↔ ∃ j, (h x).1 j = 0 := fun x =>
    ⟨fun hx => hx.2.imp fun j hj => hj x subset_rfl,
      fun ⟨j, hj⟩ => ⟨support_mem L x, j, fun y hy => hbd y x hy j hj⟩⟩
  obtain ⟨F, hF, hFΦ⟩ := exists_extension_carries P Φ (fun c _ => by
      have h1 := hcard c
      exact (hconn (I c) (hIne c) (hIN c).2).mono (by omega))
    (u.comp ⟨fun x => ⟨h x.1, (hP x.1).1 x.2⟩, by fun_prop⟩) fun x => mem_iInter₂.2 fun i hi => by
      refine hp _ i ?_
      rw [ContinuousMap.comp_apply, hu]
      exact Finsupp.mem_support_iff.1 (hsub x.1 hi)
  -- the carrier of closed stars
  let Ψ : Face L →o Set N.Realization :=
    ⟨fun c => poly N (starComplex N (I c)), fun c c' hcc' y hy => by
      obtain ⟨h1, h2⟩ := mem_star_iff.1 hy
      exact mem_star_iff.2 ⟨h1, N.isRelLowerSet_faces.mem_of_le h2
        (Finset.union_subset_union_right (hanti hcc'))
        ((N.isRelLowerSet_faces.prop_of_mem h1).mono Finset.subset_union_left)⟩⟩
  have h1 : Carries Ψ (p.comp F) := fun x => by
    have hne := N.isRelLowerSet_faces.prop_of_mem (support_mem N (p (F x)))
    refine mem_star_iff.2 ⟨support_mem N _, hne.mono Finset.subset_union_left, F x,
      mem_iInter₂.2 fun i hi => ?_⟩
    rcases Finset.mem_union.1 hi with hi | hi
    · exact hp _ i (Finsupp.mem_support_iff.1 hi)
    · exact mem_iInter₂.1 (hFΦ x) i hi
  have h2 : Carries Ψ (v.comp (h : C(L.Realization, _))) := fun x =>
    mem_star_iff.2 ⟨support_mem N _,
      (Finset.union_eq_left.2 (hsub x)).symm ▸ support_mem N (v (h x))⟩
  obtain ⟨H, -⟩ := exists_homotopyRel_carries P Ψ (fun c _ =>
    have := contractibleSpace_poly_closedStar N (hIN c)
    IsConnBelow.of_contractibleSpace _) h1 h2 fun x hx => by
      change p (F x) = v (h x)
      rw [hF ⟨x, hx⟩]
      exact hu _
  refine ⟨F.comp (h.symm : C(_, _)), fun x => ?_, ⟨⟨⟨⟨fun q => H (q.1, h.symm q.2), by fun_prop⟩,
    fun x => ?_, fun x => ?_⟩, fun t x hx => ?_⟩⟩⟩
  · have hx : h.symm x.1 ∈ poly L P := (hP _).2 (by
      rw [h.apply_symm_apply]
      exact x.2)
    refine (hF ⟨_, hx⟩).trans (congrArg u (Subtype.ext ?_))
    exact h.apply_symm_apply x.1
  · exact H.apply_zero _
  · exact (H.apply_one _).trans (congrArg v (h.apply_symm_apply x))
  · exact H.eq_fst t ((hP _).2 (by rwa [h.apply_symm_apply]))

/-- **Lifting maps from the nerve to the space, for a cube.** Suppose that every nonempty
intersection of `t` of the sets `A i` is `(d - t)`-connected. Let `v` be a map from a cube of
dimension `n ≤ d` to the realization of the nerve, and let `u` be a map from the boundary of the
cube to `X` with `p ∘ u = v`. Then `u` extends to the cube, by a map whose composition with `p` is
homotopic to `v` relative to the boundary. -/
theorem exists_lift_cube {p : C(X, (nerve A hA).Realization)}
    (hp : ∀ x i, (p x).1 i ≠ 0 → x ∈ A i) {n d : ℕ} (hnd : n ≤ d)
    (hconn : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, A i).Nonempty →
      IsConnBelow (d + 1 - J.card) ↥(⋂ i ∈ J, A i))
    (v : C(Fin n → unitInterval, (nerve A hA).Realization)) (u : C(Cube.boundary (Fin n), X))
    (hu : ∀ y, p (u y) = v y.1) :
    ∃ U : C(Fin n → unitInterval, X), (∀ y, U y.1 = u y) ∧
      (p.comp U).HomotopicRel v (Cube.boundary (Fin n)) := by
  let e : (⊤ : AbstractSimplicialComplex (Fin (n + 1))).Realization ≃ₜ (Fin n → unitInterval) :=
    (realizationTopHomeomorphPiClosedBall n).trans (TauCeti.cubeHomeomorphClosedBall (Fin n)).symm
  have he : ∀ x, e x ∈ Cube.boundary (Fin n) ↔ ∃ j, x.1 j = 0 := fun x => by
    rw [← TauCeti.norm_cubeHomeomorphClosedBall_eq_one_iff]
    simp only [e, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
    rw [realizationTopHomeomorphPiClosedBall_norm_eq_one_iff, Ne, Finset.eq_univ_iff_forall]
    simp
  obtain ⟨U, hU, ⟨H⟩⟩ := exists_lift_simplex hp hnd hconn (v.comp (e : C(_, _)))
    (u.comp ⟨fun x => ⟨e x.1, (he x.1).2 x.2⟩, by fun_prop⟩) fun x => hu _
  have he' : ∀ y ∈ Cube.boundary (Fin n), ∃ j, (e.symm y).1 j = 0 := fun y hy =>
    (he _).1 (by rwa [e.apply_symm_apply])
  refine ⟨U.comp (e.symm : C(_, _)), fun y => ?_, ⟨⟨⟨⟨fun q => H (q.1, e.symm q.2), by fun_prop⟩,
    fun y => ?_, fun y => ?_⟩, fun t y hy => ?_⟩⟩⟩
  · refine (hU ⟨_, he' y.1 y.2⟩).trans (congrArg u (Subtype.ext ?_))
    exact e.apply_symm_apply y.1
  · exact H.apply_zero _
  · exact (H.apply_one _).trans (congrArg v (e.apply_symm_apply y))
  · exact H.eq_fst t (he' y hy)

end TopComb.OpenCovers
