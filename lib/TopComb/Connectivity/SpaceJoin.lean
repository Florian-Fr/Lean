module

public import TopComb.Connectivity.SpaceJoinLow
public import TopComb.Connectivity.ProductHomology
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic

/-!
# Connectivity of the join of two spaces

`TopComb.isConnBelow_quotientJoin`: for arbitrary topological spaces `X` and `Y`, if `X` is
`IsConnBelow a` and `Y` is `IsConnBelow b`, then their join `X ∗ Y` (`TopComb.QuotientJoin X Y`,
Definition 4.2.3 of J. Matoušek, *Using the Borsuk–Ulam Theorem*) is `IsConnBelow (a + b + 1)`.
In the usual convention, `conn (X ∗ Y) ≥ conn X + conn Y + 2`; this is Proposition 4.4.3 of the
book, there stated for triangulable spaces and CW complexes, and J. Milnor, *Construction of
universal bundles. II*, Ann. of Math. 63 (1956), §2.

The proof:
* `π₀` and `π₁`: `TopComb.QuotientJoin.pathConnectedSpace`,
  `TopComb.QuotientJoin.simplyConnectedSpace_of_left` and `…_of_right`;
* homology: the Mayer–Vietoris sequence of the cover by `{t < 1}` and `{t > 0}`. Both inclusions
  are null-homotopic, so `Hⱼ(X ∗ Y)` embeds into `Hⱼ₋₁({0 < t < 1})`, and the intersection is
  homotopy equivalent to `X × Y`. In degrees `j - 1 ≤ a + b - 1` the homology of `X × Y` is that of
  the two factors (`TopComb.singularHomology_map_prod_add`), so the next map of the sequence is
  injective there and `Hⱼ(X ∗ Y) = 0` for `2 ≤ j ≤ a + b`
  (`TopComb.QuotientJoin.isZero_singH_quotientJoin`);
* the Hurewicz theorem (`TopComb.isConnBelow_add_two_of_homology`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TopologicalSpace Set unitInterval

namespace TopComb

theorem singH_map_eq_of_homotopy {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {f g : C(A, B)} (H : f.Homotopy g) (n : ℕ) :
    (singH n).map (TopCat.ofHom f) = (singH n).map (TopCat.ofHom g) :=
  TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor (f := TopCat.ofHom f)
    (g := TopCat.ofHom g) H _ n

namespace QuotientJoin

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The join with a path-connected space is simply connected (the second factor). -/
theorem simplyConnectedSpace_of_right [Nonempty X] [PathConnectedSpace Y] :
    SimplyConnectedSpace (QuotientJoin X Y) :=
  have : SimplyConnectedSpace (QuotientJoin Y X) := simplyConnectedSpace_of_left
  (swap : QuotientJoin X Y ≃ₜ QuotientJoin Y X).toHomotopyEquiv.simplyConnectedSpace

/-- **The homology of a join.** If `X` is `IsConnBelow a` and `Y` is `IsConnBelow b`, the integral
homology of `X ∗ Y` vanishes in degrees `2, …, a + b`. -/
theorem isZero_singH_quotientJoin {a b k : ℕ} (hX : IsConnBelow a X) (hY : IsConnBelow b Y)
    (hk : k + 2 ≤ a + b) : IsZero ((singH (k + 2)).obj (TopCat.of (QuotientJoin X Y))) := by
  obtain ⟨x₀⟩ := (isConnBelow_zero X).1 (hX.mono (Nat.zero_le a))
  obtain ⟨y₀⟩ := (isConnBelow_zero Y).1 (hY.mono (Nat.zero_le b))
  let Z := TopCat.of (QuotientJoin X Y)
  let U : Set Z := nearY
  let V : Set Z := nearX
  have hU : IsOpen U := isOpen_nearY
  have hV : IsOpen V := isOpen_nearX
  have hUV : U ∪ V = univ := nearY_union_nearX
  let R := 𝟙_ (ModuleCat.{0} ℤ)
  have e3 := TopCat.mayerVietoris_exact₃ R hU hV hUV (k + 2) (k + 1)
  have e1 := TopCat.mayerVietoris_exact₁ R hU hV hUV (k + 2) (k + 1)
  -- both inclusions induce zero in positive degrees
  have hfrom : SSet.mayerVietorisFromBiprod R
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) (k + 2) = 0 := by
    apply biprod.hom_ext'
    · rw [SSet.inl_mayerVietorisFromBiprod, comp_zero]
      change (singH (k + 2)).map (TopCat.ofHom (ContinuousMap.subtypeVal nearY)) = 0
      rw [singH_map_eq_of_homotopy (homY x₀), TopCat.ofHom_comp, CategoryTheory.Functor.map_comp,
        singH_map_eq_of_homotopy (inYNull x₀ y₀), singH_map_const_eq_zero _ _ (by omega),
        comp_zero]
    · rw [SSet.inr_mayerVietorisFromBiprod, comp_zero]
      change (singH (k + 2)).map (TopCat.ofHom (ContinuousMap.subtypeVal nearX)) = 0
      rw [singH_map_eq_of_homotopy (homX y₀), TopCat.ofHom_comp, CategoryTheory.Functor.map_comp,
        singH_map_eq_of_homotopy (inXNull x₀ y₀), singH_map_const_eq_zero _ _ (by omega),
        comp_zero]
  have hδmono := e3.mono_g hfrom
  -- the first map of the sequence is a split monomorphism in degree `k + 1`
  let jX : C(X, X × Y) := ⟨fun x => (x, y₀), by fun_prop⟩
  let jY : C(Y, X × Y) := ⟨fun y => (x₀, y), by fun_prop⟩
  let iU : C((U ∩ V : Set Z), U) := ContinuousMap.inclusion inter_subset_left
  let iV : C((U ∩ V : Set Z), V) := ContinuousMap.inclusion inter_subset_right
  have hP := singularHomology_map_prod_add hX hY x₀ y₀ (k := k) (by omega)
  let midT : TopCat.of X ⊗ TopCat.of Y ⟶ TopCat.of ↥(U ∩ V) := TopCat.ofHom mid
  let toProdT : TopCat.of ↥(U ∩ V) ⟶ TopCat.of X ⊗ TopCat.of Y := TopCat.ofHom toProd
  have hmidU : TopCat.ofHom iU ≫ TopCat.ofHom (toY (X := X) (Y := Y)) ≫ TopCat.ofHom jY ≫
      midT = toProdT ≫ (TopCat.ofHom (ContinuousMap.const X x₀) ⊗ₘ 𝟙 (TopCat.of Y)) ≫ midT := by
    refine TopCat.hom_ext (ContinuousMap.ext fun z => ?_)
    induction z using subtypeInd with | h p hp => ?_
    change mid (jY (toY ⟨mk p, hp.1⟩)) = mid (x₀, (toProd ⟨mk p, hp⟩).2)
    rw [toY_mk, toProd_mk]
    rfl
  have hmidV : TopCat.ofHom iV ≫ TopCat.ofHom (toX (X := X) (Y := Y)) ≫ TopCat.ofHom jX ≫
      midT = toProdT ≫ (𝟙 (TopCat.of X) ⊗ₘ TopCat.ofHom (ContinuousMap.const Y y₀)) ≫ midT := by
    refine TopCat.hom_ext (ContinuousMap.ext fun z => ?_)
    induction z using subtypeInd with | h p hp => ?_
    change mid (jX (toX ⟨mk p, hp.2⟩)) = mid ((toProd ⟨mk p, hp⟩).1, y₀)
    rw [toX_mk, toProd_mk]
    rfl
  have hid : (singH (k + 1)).map toProdT ≫ (singH (k + 1)).map midT = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp]
    change (singH (k + 1)).map (TopCat.ofHom (mid.comp toProd)) = _
    rw [← singH_map_eq_of_homotopy homProd]
    exact CategoryTheory.Functor.map_id _ _
  let α : (TopCat.toSSet.obj (TopCat.of U)).homology R (k + 1) ⟶
      (TopCat.toSSet.obj (TopCat.of ↥(U ∩ V))).homology R (k + 1) :=
    (singH (k + 1)).map (TopCat.ofHom toY ≫ TopCat.ofHom jY ≫ midT)
  let β : (TopCat.toSSet.obj (TopCat.of V)).homology R (k + 1) ⟶
      (TopCat.toSSet.obj (TopCat.of ↥(U ∩ V))).homology R (k + 1) :=
    (singH (k + 1)).map (TopCat.ofHom toX ≫ TopCat.ofHom jX ≫ midT)
  have hsplit : SSet.mayerVietorisToBiprod R
      (TopCat.toSSet.map (TopCat.ofHom iU)) (TopCat.toSSet.map (TopCat.ofHom iV)) (k + 1) ≫
      biprod.desc α (-β) = 𝟙 _ := by
    simp only [biprod.desc_eq, Preadditive.comp_add, SSet.mayerVietorisToBiprod_fst_assoc,
      SSet.mayerVietorisToBiprod_snd_assoc, Preadditive.neg_comp, Preadditive.comp_neg, neg_neg]
    change (singH (k + 1)).map (TopCat.ofHom iU) ≫ (singH (k + 1)).map
        (TopCat.ofHom toY ≫ TopCat.ofHom jY ≫ midT) +
      (singH (k + 1)).map (TopCat.ofHom iV) ≫ (singH (k + 1)).map
        (TopCat.ofHom toX ≫ TopCat.ofHom jX ≫ midT) = 𝟙 _
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hmidU, hmidV,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      ← Preadditive.comp_add, ← Preadditive.add_comp, (add_comm _ _).trans hP, Category.id_comp,
      hid]
  have hmono : Mono (SSet.mayerVietorisToBiprod R
      (TopCat.toSSet.map (TopCat.ofHom iU)) (TopCat.toSSet.map (TopCat.ofHom iV)) (k + 1)) :=
    (IsSplitMono.mk' ⟨_, hsplit⟩).mono
  have hδ : TopCat.mayerVietorisδ R hU hV hUV (k + 2) (k + 1) = 0 := by
    rw [← cancel_mono (SSet.mayerVietorisToBiprod R
      (TopCat.toSSet.map (TopCat.ofHom iU)) (TopCat.toSSet.map (TopCat.ofHom iV)) (k + 1)),
      zero_comp]
    exact TopCat.mayerVietorisδ_toBiprod R hU hV hUV (k + 2) (k + 1)
  change Mono (TopCat.mayerVietorisδ R hU hV hUV (k + 2) (k + 1)) at hδmono
  rw [hδ] at hδmono
  exact IsZero.of_mono_zero ((TopCat.toSSet.obj Z).homology R (k + 2))
    ((TopCat.toSSet.obj (TopCat.of ↥(U ∩ V))).homology R (k + 1))

end QuotientJoin

/-- **Connectivity of the join of two spaces.** For arbitrary topological spaces, if `X` is
`IsConnBelow a` and `Y` is `IsConnBelow b`, then `X ∗ Y` is `IsConnBelow (a + b + 1)`:
`conn (X ∗ Y) ≥ conn X + conn Y + 2`. This is Proposition 4.4.3 of J. Matoušek, *Using the
Borsuk–Ulam Theorem*, for all spaces (the book states it for triangulable spaces and CW
complexes); see also J. Milnor, *Construction of universal bundles. II*, §2. -/
theorem isConnBelow_quotientJoin {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a b : ℕ} (hX : IsConnBelow a X) (hY : IsConnBelow b Y) :
    IsConnBelow (a + b + 1) (QuotientJoin X Y) := by
  have : Nonempty X := (isConnBelow_zero X).1 (hX.mono (Nat.zero_le a))
  have : Nonempty Y := (isConnBelow_zero Y).1 (hY.mono (Nat.zero_le b))
  rcases Nat.eq_zero_or_pos (a + b) with hab | hab
  · rw [hab]
    have : PathConnectedSpace (QuotientJoin X Y) := QuotientJoin.pathConnectedSpace
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨y⟩ := ‹Nonempty Y›
    exact (isConnBelow_one_iff _).2 ⟨⟨QuotientJoin.mk (x, y, 0)⟩, inferInstance⟩
  have : SimplyConnectedSpace (QuotientJoin X Y) := by
    rcases Nat.eq_zero_or_pos a with ha | ha
    · have : PathConnectedSpace Y := ((isConnBelow_one_iff Y).1 (hY.mono (by omega))).2
      exact QuotientJoin.simplyConnectedSpace_of_right
    · have : PathConnectedSpace X := ((isConnBelow_one_iff X).1 (hX.mono ha)).2
      exact QuotientJoin.simplyConnectedSpace_of_left
  obtain ⟨n, hn⟩ : ∃ n, a + b + 1 = n + 2 := ⟨a + b - 1, by omega⟩
  rw [hn]
  refine isConnBelow_add_two_of_homology fun j hj₂ hj => ?_
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  exact QuotientJoin.isZero_singH_quotientJoin hX hY (by omega)

/-- The `IsNConnected` form of `TopComb.isConnBelow_quotientJoin`: the join of a `k`-connected
and an `l`-connected space is `(k + l + 2)`-connected. -/
theorem isNConnected_quotientJoin {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {k l : ℕ} (hX : IsNConnected k X) (hY : IsNConnected l Y) :
    IsNConnected (k + l + 2) (QuotientJoin X Y) := by
  have h := isConnBelow_quotientJoin (isConnBelow_succ_iff_isNConnected'.2 hX)
    (isConnBelow_succ_iff_isNConnected'.2 hY)
  rw [show k + 1 + (l + 1) + 1 = k + l + 2 + 1 by omega] at h
  exact isConnBelow_succ_iff_isNConnected'.1 h

end TopComb
