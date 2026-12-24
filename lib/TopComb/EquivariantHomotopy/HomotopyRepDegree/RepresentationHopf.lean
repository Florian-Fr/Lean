module

public import TopComb.EquivariantHomotopy.HomotopyRepDegree.CohomologyDegree
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.OrientationComparison
public import TopComb.GCW.HopfTheorem.Classification

/-!
# The equivariant Hopf theorem for homotopy representations

Two homotopy representations `X` and `Y` of a finite group with the same dimension function satisfy
the assumptions of the equivariant Hopf theorem, by the comparison of the orientation behaviour
(T. tom Dieck, *Transformation Groups*, II(4.10), (4.11) and II(10.16)).

* `TopComb.HomotopyRep.hopfAssumptions`: the assumptions II(4.10);
* `TopComb.HomotopyRep.exists_hopfOrientation`: the degrees in II(4.11) are the values of the
  degree function;
* `TopComb.HomotopyRep.exists_degreeFunction_eq_of_family`: II(4.11)(ii) for homotopy
  representations, `n(H) ≥ 2`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open ContinuousMap (HomotopyEquiv)
open TopComb.RelGCWComplex (isotropyIn)

namespace TopComb.HomotopyRep

open HomotopySphere ConeCohomology

variable {G X Y : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y] {d : Subgroup G → ℕ}

/-- Orientations in the cohomology of the fixed sets which define the same degrees as the given
orientations of homotopy representations, for `n(H) = m + 1`. -/
theorem exists_fixed_orientations_succ [ContinuousSMul G X] [ContinuousSMul G Y]
    (hX : Geometric X d) (hY : Geometric Y d) (oX : RepOrientation X d) (oY : RepOrientation Y d)
    {H : Subgroup G} {m : ℕ} (hm : d H = m + 2) :
    ∃ (a : CohomologyOrientation (fixedPoints H X) (m + 1))
      (b : CohomologyOrientation (fixedPoints H Y) (m + 1)),
      (∀ f : GMap G X Y, mapDegree a b (f.fixed H) = degreeFunction oX oY f H) ∧
      ∀ w : NormalizerQuotient H, mapDegree a a (translation (fixedPoints H X) w) =
        mapDegree b b (translation (fixedPoints H Y) w) := by
  have hiX : HasIndex (fixedPoints H X) (m + 2) := hm ▸ hX.spheres H (isClosed_discrete _)
  have hiY : HasIndex (fixedPoints H Y) (m + 2) := hm ▸ hY.spheres H (isClosed_discrete _)
  obtain ⟨s⟩ := HomotopySphere.nonempty_sphere_cohomologyOrientation m
  have hs : HasIndex (TopCat.sphere.{0} (m + 1)) (m + 2) := ⟨Homeomorph.ulift.toHomotopyEquiv⟩
  obtain ⟨t⟩ := nonempty_equiv_int hs
  obtain ⟨a, ha⟩ := exists_orientationsAgree s t hiX (oX.gen H (m + 1) hm)
  obtain ⟨b, hb⟩ := exists_orientationsAgree s t hiY (oY.gen H (m + 1) hm)
  refine ⟨a, b, fun f => ?_, fun w => ?_⟩
  · have h1 := mapDegree_eq_coneDegree ha hb (f.fixed H)
    rw [degreeFunction_eq _ _ _ hm, h1]
  · have h1 := mapDegree_eq_coneDegree ha ha (translation (fixedPoints H X) w)
    have h2 := mapDegree_eq_coneDegree hb hb (translation (fixedPoints H Y) w)
    rw [coneDegree_self hiX] at h1
    rw [coneDegree_self hiY] at h2
    have h3 := congrArg Units.val (DFunLike.congr_fun (orientationBehaviour_eq hX hY hm) w)
    exact h1.trans (Eq.trans h3 h2.symm)

/-- Orientations in the cohomology of the fixed sets which define the same degrees as the given
orientations of homotopy representations. -/
theorem exists_fixed_orientations [ContinuousSMul G X] [ContinuousSMul G Y]
    (hX : Geometric X d) (hY : Geometric Y d)
    (oX : RepOrientation X d) (oY : RepOrientation Y d) (H : Subgroup G) (h : 0 < d H - 1) :
    ∃ (a : CohomologyOrientation (fixedPoints H X) (d H - 1))
      (b : CohomologyOrientation (fixedPoints H Y) (d H - 1)),
      (∀ f : GMap G X Y, mapDegree a b (f.fixed H) = degreeFunction oX oY f H) ∧
      ∀ w : NormalizerQuotient H, mapDegree a a (translation (fixedPoints H X) w) =
        mapDegree b b (translation (fixedPoints H Y) w) := by
  obtain ⟨m, hm⟩ : ∃ m, d H = m + 2 := ⟨d H - 2, by omega⟩
  rw [show d H - 1 = m + 1 by omega]
  exact exists_fixed_orientations_succ hX hY oX oY hm

variable [ContinuousSMul G X] [ContinuousSMul G Y]

omit [TopologicalSpace X] [ContinuousSMul G X] [Finite G] [DiscreteTopology G]
  [TopologicalSpace G] in
/-- The fixed set of an isotropy group is not empty. -/
theorem nonempty_of_mem_isotropyTypes {H : Subgroup G} (h : H ∈ isotropyTypes G X) :
    Nonempty (fixedPoints H X) := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨x, fun g => g.2⟩

/-- **The assumptions II(4.10)** hold for homotopy representations with the same dimension
function. -/
theorem hopfAssumptions (hX : Geometric X d) (hY : Geometric Y d)
    (K : GCWComplex.{0, 0} G (univ : Set X)) : HopfAssumptions K Y (fun H => d H - 1) := by
  have hd {H : Subgroup G} (h : H ∈ isotropyTypes G X) : d H ≠ 0 := fun h0 =>
    ((hX.spheres H (isClosed_discrete _)).zero_iff.mp h0).false
      (nonempty_of_mem_isotropyTypes h).some
  obtain ⟨oX⟩ := exists_repOrientation' hX
  obtain ⟨oY⟩ := exists_repOrientation' hY
  refine
    { dim_le := fun H h => ?_
      nonempty := fun H h => hY.nonempty_fixedPoints (hd h)
      connected := fun H h k hk y => ?_
      cohomology := fun H _ h0 => ?_
      homotopy_equiv := fun H _ m hm y => ?_
      behaviour := fun H _ h0 => ?_ }
  · have h1 := hd h
    rw [show d H - 1 + 1 = d H by omega]
    exact hX.fixedPoints_subset K H
  · have h1 := hd h
    exact hY.connected_fixedPoints (n := d H - 1) (by omega) hk y
  · obtain ⟨a, -⟩ := exists_fixed_orientations hX hY oX oY H h0
    exact ⟨a⟩
  · have h1 : d H = m + 2 := by omega
    exact HasIndex.nonempty_homotopyGroup_mulEquiv (h1 ▸ hY.spheres H (isClosed_discrete _)) y
  · obtain ⟨a, b, -, hab⟩ := exists_fixed_orientations hX hY oX oY H h0
    refine ⟨b.trans a.symm, fun w v => ?_⟩
    have key {Z : Type} [TopologicalSpace Z] {q : ℕ} (c : CohomologyOrientation Z q)
        (f : C(Z, Z)) (u : integralCohomology Z q) :
        integralPullback f q u = mapDegree c c f • u := by
      conv_lhs => rw [c.eq_smul_generator u]
      rw [map_zsmul, mapDegree_spec c c, smul_comm, ← c.eq_smul_generator u]
    rw [key b, key a, hab, map_zsmul]

/-- The degrees in the equivariant Hopf theorem are the values of the degree function, for suitable
orientations. -/
theorem exists_hopfOrientation (hX : Geometric X d) (hY : Geometric Y d)
    (oX : RepOrientation X d) (oY : RepOrientation Y d) :
    ∃ O : HopfOrientation G X Y (fun H => d H - 1), ∀ (H : Subgroup G)
      (hH : H ∈ hopfSupport X Y fun H => d H - 1) (h0 : 0 < d H - 1) (f : GMap G X Y),
      O.degree hH h0 f = degreeFunction oX oY f H := by
  choose a b h using fun H h0 => exists_fixed_orientations hX hY oX oY H h0
  exact ⟨⟨fun H _ h0 => a H h0, fun H _ h0 => b H h0⟩, fun H _ h0 f => (h H h0).1 f⟩

omit [Finite G] [TopologicalSpace X] [ContinuousSMul G X] [ContinuousSMul G Y] in
/-- All isotropy groups `H` with `n(H) > 0` occur in the equivariant Hopf theorem. -/
theorem mem_hopfSupport (hY : Geometric Y d) {H : Subgroup G} (hH : H ∈ isotropyTypes G X)
    (h0 : 0 < d H - 1) : H ∈ hopfSupport X Y fun H => d H - 1 := by
  obtain ⟨y⟩ := hY.nonempty_fixedPoints (H := H) (by omega)
  refine ⟨hH, y, ?_⟩
  change Nontrivial (HomotopyGroup (Fin (d H - 1)) (fixedPoints H Y) y)
  obtain ⟨m, hm⟩ : ∃ m, d H = m + 2 := ⟨d H - 2, by omega⟩
  rw [show d H - 1 = m + 1 by omega]
  obtain ⟨e⟩ := HasIndex.nonempty_homotopyGroup_mulEquiv
    (hm ▸ hY.spheres H (isClosed_discrete _)) y
  exact e.toEquiv.nontrivial

/-- **Theorem II(4.11)(ii)** for homotopy representations with the same dimension function and an
isotropy group `H = Ĥ` with `n(H) ≥ 2`: every integer congruent to `d(f^H)` modulo `|WH|` is the
degree at `H` of a `G`-map which agrees with `f` on `X(𝔉)`. -/
theorem exists_degreeFunction_eq_of_family (hX : Geometric X d) (hY : Geometric Y d)
    (oX : RepOrientation X d) (oY : RepOrientation Y d) {H : Subgroup G}
    (hH : H ∈ isotropyTypes G X) (h3 : 3 ≤ d H) (hlt : ∀ L, H < L → d L < d H)
    {𝔉 : Set (Subgroup G)} (h𝔉 : IsClosedFamily 𝔉) (hH𝔉 : H ∉ 𝔉) (hH' : ∀ L, H < L → L ∈ 𝔉)
    (f : GMap G X Y) {k : ℤ}
    (hk : k ≡ degreeFunction oX oY f H [ZMOD Nat.card (NormalizerQuotient H)]) :
    ∃ h : GMap G X Y, degreeFunction oX oY h H = k ∧
      ∀ x ∈ isotropyIn (X := X) 𝔉, h.1 x = f.1 x := by
  have := hX.toGeneralized.t2Space
  obtain ⟨K, -⟩ := hX.bounded
  obtain ⟨O, hO⟩ := exists_hopfOrientation hX hY oX oY
  have hs := mem_hopfSupport hY hH (show 0 < d H - 1 by omega)
  have hdim : fixedAbove H X ⊆ K.skeletonLT (d H - 1) := by
    rintro x ⟨hx, hne⟩
    have h1 : H < stabilizer G x := lt_of_le_of_ne (fun g hg => hx ⟨g, hg⟩) (Ne.symm hne)
    have h2 := hlt _ h1
    exact K.skeletonLT_mono (by omega) (hX.fixedPoints_subset K (stabilizer G x) fun g => g.2)
  obtain ⟨h, h1, h2⟩ := (hopfAssumptions hX hY K).exists_degree_eq_of_family O hs
    (show 2 ≤ d H - 1 by omega) hdim h𝔉 hH𝔉 hH' f (d := k) (by rw [hO]; exact hk)
  exact ⟨h, (hO H hs _ h).symm.trans h1, h2⟩

end TopComb.HomotopyRep
