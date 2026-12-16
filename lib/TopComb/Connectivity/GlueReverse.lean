module

public import TopComb.Connectivity.GlueComplex
public import TopComb.Nerve.Polyhedron
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar

/-!
# Removing a piece without losing connectivity

The converse direction of the gluing lemma `TopComb.isConnBelow_of_isOpen_cover`: if
`X = U ∪ V` with `U`, `V` open, and both `X` and `U ∩ V` are `(m - 1)`-connected
(`IsConnBelow m`), then so is `U` (`TopComb.isConnBelow_of_isOpen_cover_left`). No hypothesis on
`V` is needed. In the language of A. Björner (*Nerves, fibers and homotopy groups*, J. Combin.
Theory Ser. A 102 (2003)), `conn (X ∖ (V ∖ U)) ≥ min (conn X, conn (U ∩ V))`.

The proof distinguishes the same ranges of `m` as the gluing lemma.
* `π₀`: a path in `X` from a point of `U ∩ V` to a point of `U` is cut into finitely many pieces,
  each inside `U` or inside `V` (`exists_monotone_Icc_subset_open_cover_unitInterval`); a piece
  inside `V` that ends in `U` ends in `U ∩ V`, which is path-connected
  (`TopComb.isPathConnected_of_isOpen_cover_left`).
* `π₁`: by van Kampen (`TauCeti.vanKampenDesc`), the identity of `π₁(U)` and the trivial map of
  `π₁(V)` agree on the trivial group `π₁(U ∩ V)` and descend to `π₁(X)`, which is trivial; hence
  `π₁(U)` is trivial.
* homology: exactness of the Mayer–Vietoris sequence at `H_j(U) ⊞ H_j(V)`
  (`TopCat.mayerVietoris_exact₂`) between `H_j(U ∩ V) = 0` and `H_j(X) = 0`, and the Hurewicz
  theorem (`TopComb.isConnBelow_add_two_of_homology`).

For polyhedra: `TopComb.isConnBelow_poly_of_sup_left` (if `|A ⊔ B|` and `|A ⊓ B|` are
`IsConnBelow m`, so is `|A|`) and `TopComb.isConnBelow_poly_deletion` (deleting a vertex whose
link is `IsConnBelow m` from an `IsConnBelow m` precomplex).
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace Set AbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TopComb

/-- **`π₀` of a piece.** If `X = U ∪ V` is path-connected, `U`, `V` are open and `U ∩ V` is
path-connected and nonempty, then `U` is path-connected. -/
theorem isPathConnected_of_isOpen_cover_left {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : U ∪ V = univ) (hUV : IsPathConnected (U ∩ V)) : IsPathConnected U := by
  obtain ⟨x₀, hx₀⟩ := hUV.nonempty
  refine ⟨x₀, hx₀.1, fun {u} hu => ?_⟩
  let γ := PathConnectedSpace.somePath x₀ u
  obtain ⟨t, ht0, htm, ⟨N, hN⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun b : Bool => if b then γ ⁻¹' U else γ ⁻¹' V)
    (fun b => by
      cases b
      · exact hV.preimage γ.continuous
      · exact hU.preimage γ.continuous)
    (fun s _ => by
      have : γ s ∈ U ∪ V := hcov ▸ mem_univ _
      rcases this with h | h
      · exact mem_iUnion.2 ⟨true, h⟩
      · exact mem_iUnion.2 ⟨false, h⟩)
  have key : ∀ n, γ (t n) ∈ U → JoinedIn U x₀ (γ (t n)) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [ht0, γ.source]
      exact JoinedIn.refl hx₀.1
    | succ n ih =>
      intro hn
      have hle : t n ≤ t (n + 1) := htm (Nat.le_succ n)
      obtain ⟨b, hb⟩ := hsub n
      cases b with
      | true =>
        have hb' : Icc (t n) (t (n + 1)) ⊆ γ ⁻¹' U := hb
        refine (ih (hb' ⟨le_rfl, hle⟩)).trans ⟨γ.subpath (t n) (t (n + 1)), fun s => ?_⟩
        have hs : γ.subpath (t n) (t (n + 1)) s ∈ γ '' Icc (t n) (t (n + 1)) := by
          rw [← γ.range_subpath_of_le _ _ hle]
          exact mem_range_self s
        obtain ⟨r, hr, hrs⟩ := hs
        rw [← hrs]
        exact hb' hr
      | false =>
        have hb' : Icc (t n) (t (n + 1)) ⊆ γ ⁻¹' V := hb
        exact (hUV.joinedIn _ hx₀ _ ⟨hn, hb' ⟨hle, le_rfl⟩⟩).mono inter_subset_left
  have h := key N (by rw [hN N le_rfl, γ.target]; exact hu)
  rwa [hN N le_rfl, γ.target] at h

/-- **`π₁` of a piece.** If `X = U ∪ V` is simply connected, `U`, `V` are open, `U` and `V` are
path-connected and `U ∩ V` is path-connected and simply connected, then `U` is simply
connected. -/
theorem simplyConnectedSpace_of_isOpen_cover_left {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : U ∪ V = univ) (hUpc : IsPathConnected U) (hVpc : IsPathConnected V)
    (hUV : IsPathConnected (U ∩ V)) [SimplyConnectedSpace (U ∩ V : Set X)] :
    SimplyConnectedSpace U := by
  obtain ⟨x₀, hx₀⟩ := hUV.nonempty
  have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.1 hUpc
  have hcov' : interior U ∪ interior V = univ := by rw [hU.interior_eq, hV.interior_eq, hcov]
  let fA : FundamentalGroup U ⟨x₀, hx₀.1⟩ →* FundamentalGroup U ⟨x₀, hx₀.1⟩ := MonoidHom.id _
  let fB : FundamentalGroup V ⟨x₀, hx₀.2⟩ →* FundamentalGroup U ⟨x₀, hx₀.1⟩ := 1
  have hcompat : fA.comp (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left)
      ⟨x₀, hx₀.1, hx₀.2⟩) =
      fB.comp (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right)
        ⟨x₀, hx₀.1, hx₀.2⟩) :=
    MonoidHom.ext fun g => by
      rw [Subsingleton.elim g 1, map_one, map_one]
  have : Subsingleton (FundamentalGroup U ⟨x₀, hx₀.1⟩) := ⟨fun a b => by
    have ha := TauCeti.vanKampenDesc_map_left hcov' hUpc hVpc hUV hx₀.1 hx₀.2 fA fB hcompat a
    have hb := TauCeti.vanKampenDesc_map_left hcov' hUpc hVpc hUV hx₀.1 hx₀.2 fA fB hcompat b
    rw [Subsingleton.elim (FundamentalGroup.map (ContinuousMap.subtypeVal U) ⟨x₀, hx₀.1⟩ a)
      (FundamentalGroup.map (ContinuousMap.subtypeVal U) ⟨x₀, hx₀.1⟩ b)] at ha
    exact ha.symm.trans hb⟩
  exact TauCeti.simplyConnectedSpace_of_subsingleton_fundamentalGroup ⟨x₀, hx₀.1⟩

/-- **Removing a piece of an open cover.** If `X = U ∪ V` with `U`, `V` open, and `X` and
`U ∩ V` are `IsConnBelow m`, then so is `U`. -/
theorem isConnBelow_of_isOpen_cover_left {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = univ) {m : ℕ} (hX : IsConnBelow m X)
    (hUV : IsConnBelow m (U ∩ V : Set X)) : IsConnBelow m U := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨⟨x, hx⟩⟩ := (isConnBelow_zero _).1 hUV
    exact (isConnBelow_zero _).2 ⟨⟨x, hx.1⟩⟩
  have : PathConnectedSpace X := ((isConnBelow_one_iff X).1 (hX.mono hm)).2
  have hpcUV : IsPathConnected (U ∩ V) := isPathConnected_of_isConnBelow_one (hUV.mono hm)
  have hUpc : IsPathConnected U := isPathConnected_of_isOpen_cover_left hU hV hcov hpcUV
  have hVpc : IsPathConnected V := isPathConnected_of_isOpen_cover_left hV hU
    (by rw [union_comm, hcov]) (by rw [inter_comm]; exact hpcUV)
  have hU1 : IsConnBelow 1 U := (isConnBelow_one_iff U).2
    ⟨hUpc.nonempty.to_subtype, isPathConnected_iff_pathConnectedSpace.1 hUpc⟩
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · exact hU1.mono (by omega)
  have : SimplyConnectedSpace X := (hX.mono hm2).simplyConnectedSpace
  have : SimplyConnectedSpace (U ∩ V : Set X) := (hUV.mono hm2).simplyConnectedSpace
  have : SimplyConnectedSpace U :=
    simplyConnectedSpace_of_isOpen_cover_left hU hV hcov hUpc hVpc hpcUV
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  refine isConnBelow_add_two_of_homology fun j hj₂ hj => ?_
  have hMV := TopCat.mayerVietoris_exact₂ (X := TopCat.of X) (ModuleCat.of ℤ ℤ) hU hV hcov j
  have h₁ : Limits.IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (U ∩ V : Set X))) :=
    IsConnBelow.isZero_homology (hUV.mono (by omega : j + 1 ≤ n + 2)) (by omega) le_rfl
  have h₃ : Limits.IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) :=
    IsConnBelow.isZero_homology (hX.mono (by omega : j + 1 ≤ n + 2)) (by omega) le_rfl
  have h₂ := hMV.isZero_X₂ (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)
  exact Limits.IsZero.of_mono Limits.biprod.inl h₂

/-- **Removing a subcomplex.** For precomplexes `A`, `B` in the realization of `K`, if the
polyhedra of `A ⊔ B` and of `A ⊓ B` are `IsConnBelow m`, so is the polyhedron of `A`. -/
theorem isConnBelow_poly_of_sup_left {ι : Type} (K : AbstractSimplicialComplex ι)
    {A B : PreAbstractSimplicialComplex ι} {m : ℕ}
    (hAB : IsConnBelow m (poly K (A ⊔ B))) (hAiB : IsConnBelow m (poly K (A ⊓ B))) :
    IsConnBelow m (poly K A) := by
  set U : Set (poly K (A ⊔ B)) := {y | y.1 ∈ K.openSimplicialNeighborhood A}
  set V : Set (poly K (A ⊔ B)) := {y | y.1 ∈ K.openSimplicialNeighborhood B}
  have hUV : U ∩ V = {y | y.1 ∈ K.openSimplicialNeighborhood (A ⊓ B)} := by
    ext y
    exact Set.ext_iff.1 (openSimplicialNeighborhood_inter K A B) y.1
  have hcov : U ∪ V = univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    rcases y.2 with hy | hy
    · exact Or.inl (K.setOf_support_mem_subset_openSimplicialNeighborhood A hy)
    · exact Or.inr (K.setOf_support_mem_subset_openSimplicialNeighborhood B hy)
  have h := isConnBelow_of_isOpen_cover_left
    ((K.isOpen_openSimplicialNeighborhood A).preimage continuous_subtype_val)
    ((K.isOpen_openSimplicialNeighborhood B).preimage continuous_subtype_val) hcov hAB
    ((IsConnBelow.homotopyEquiv_iff ((Homeomorph.setCongr hUV).toHomotopyEquiv.trans
      (nbhdHomotopyEquiv K (inf_le_left.trans le_sup_left))) _).2 hAiB)
  exact (IsConnBelow.homotopyEquiv_iff (nbhdHomotopyEquiv K le_sup_left) _).1 h

/-- **Deleting a vertex.** If the polyhedra of `P` and of the link of a vertex `v` are
`IsConnBelow m`, so is the polyhedron of the deletion of `v`. -/
theorem isConnBelow_poly_deletion {ι : Type} [DecidableEq ι] (P : PreAbstractSimplicialComplex ι)
    (v : ι) {m : ℕ} (hP : IsConnBelow m (Nerve.Poly P))
    (hlk : IsConnBelow m (Nerve.Poly (link P {v}))) :
    IsConnBelow m (Nerve.Poly (deletion P {v})) := by
  have hsup : deletion P {v} ⊔ closedStar P {v} = P := by
    rw [sup_comm, closedStar_sup_deletion]
  have hinf : deletion P {v} ⊓ closedStar P {v} = link P {v} := by
    rw [inf_comm, closedStar_inf_deletion_singleton]
  refine isConnBelow_poly_of_sup_left (B := closedStar P {v}) ⊤ ?_ ?_
  · rw [hsup]
    exact hP
  · rw [hinf]
    exact hlk

end TopComb
