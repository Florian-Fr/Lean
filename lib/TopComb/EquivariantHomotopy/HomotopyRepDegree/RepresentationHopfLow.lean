module

public import TopComb.EquivariantHomotopy.HomotopyRepDegree.CircleRepresentation
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.RepresentationHopf

/-!
# The equivariant Hopf theorem for homotopy representations in dimensions zero and one

* `TopComb.HomotopyRep.exists_extension_of_weylMap`: a `WH`-map `X^H → Y^H` extends to a `G`-map;
* `TopComb.HomotopyRep.exists_degreeFunction_eq_of_family_two`: T. tom Dieck, *Transformation
  Groups*, II(4.11)(ii), for homotopy representations with `n(H) = 1`;
* `TopComb.HomotopyRep.exists_degreeFunction_isUnit_of_family_one`: for `n(H) = 0` there are
  `G`-maps with degree `±1` at `H`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open ContinuousMap (HomotopyEquiv)
open TopComb.RelGCWComplex (isotropyIn)

namespace TopComb.HomotopyRep

open HomotopySphere ConeCohomology CircleMaps

variable {G X Y : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y] {d : Subgroup G → ℕ}

/-- Let `f` be a `G`-map and `g : X^H → Y^H` a `WH`-map which agrees with `f` on `X(𝔉) ∩ X^H`,
where `𝔉` is a closed family which contains all groups larger than `H` but not `H`. There is a
`G`-map which agrees with `f` on `X(𝔉)` and with `g` on `X^H`. -/
theorem exists_extension_of_weylMap (hX : Geometric X d) (hY : Geometric Y d) {H : Subgroup G}
    {𝔉 : Set (Subgroup G)} (h𝔉 : IsClosedFamily 𝔉) (hH' : ∀ L, H < L → L ∈ 𝔉)
    (f : GMap G X Y) (g : C(fixedPoints H X, fixedPoints H Y))
    (hg : ∀ (w : NormalizerQuotient H) x, g (w • x) = w • g x)
    (hgf : ∀ x : fixedPoints H X, (x : X) ∈ isotropyIn (X := X) 𝔉 → g x = f.fixed H x) :
    ∃ h : GMap G X Y, h.fixed H = g ∧ ∀ x ∈ isotropyIn (X := X) 𝔉, h.1 x = f.1 x := by
  have := hX.continuous
  have := hY.continuous
  have := hX.toGeneralized.t2Space
  obtain ⟨K, -⟩ := hX.bounded
  obtain ⟨F, hFc, hFG, hFf, hFg⟩ := exists_glue_fixedPoints (T := Unit) h𝔉 hH'
    (K.isSubcomplex_of_isClosedFamily h𝔉).isClosed (isClosed_fixedPoints_of_subgroup H)
    (fun p ↦ f.1 p.2) (by fun_prop) (fun g _ x _ ↦ f.2 g x) (g.comp ContinuousMap.snd)
    (fun w _ x ↦ hg w x) fun _ x hx ↦ (congrArg Subtype.val (hgf x hx)).symm
  obtain ⟨h, hh⟩ := exists_gmap_extension hX hY (h𝔉.addClass hH') (fun x ↦ F ((), x))
    (hFc.comp (by fun_prop) fun x hx ↦ ⟨mem_univ _, hx⟩) fun g x hx ↦ hFG g () x hx
  refine ⟨h, ?_, fun x hx ↦ (hh x (.inl hx)).trans (hFf () x hx)⟩
  refine ContinuousMap.ext fun x ↦ Subtype.ext ?_
  refine (hh x ((mem_isotropyIn_addClass_iff h𝔉 hH' _).2 (.inr ⟨1, ?_⟩))).trans (hFg () x)
  rw [inv_one, one_smul]
  exact x.2

omit [Finite G] in
/-- Fixed sets of dimension at most zero are finite. -/
theorem Geometric.finite_fixedPoints (hX : Geometric X d) {H : Subgroup G} (h : d H ≤ 1) :
    (fixedPoints H X).Finite := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h
  · have := (hX.spheres H (isClosed_discrete _)).zero_iff.mp h
    exact Set.toFinite _
  · obtain ⟨⟨a⟩, -⟩ := hX.exists_equiv_bool h
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ a.symm)

/-- If all proper fixed sets of the one-dimensional homotopy sphere `X^H` have dimension at most
zero, there is a map `X^H → S¹` of degree one with the value one on `X^{>H}`. -/
theorem exists_circleMap_fixedAbove (hX : Geometric X d) {H : Subgroup G} (hd : d H = 2)
    (hlt : ∀ L, H < L → d L < d H) (c : ConeOrientation (fixedPoints H X) 2)
    (a : ConeOrientation Circle 2) :
    ∃ l : C(fixedPoints H X, Circle), coneDegree c a l = 1 ∧
      ∀ x : fixedPoints H X, (x : X) ∈ fixedAbove H X → l x = 1 := by
  have := hX.continuous
  have := hX.toGeneralized.t2Space
  obtain ⟨K, -⟩ := hX.bounded
  have hU : HasIndex (fixedPoints H X) 2 := hd ▸ hX.spheres H (isClosed_discrete _)
  obtain ⟨l, hl⟩ : ∃ l : C(fixedPoints H X, Circle), coneDegree c a l = 1 := by
    let e : HomotopyEquiv (fixedPoints H X) Circle := hU.some.trans hasIndex_circle.some.symm
    rcases Int.isUnit_iff.mp (isUnit_coneDegree c a e) with h | h
    · exact ⟨_, h⟩
    · exact ⟨e.toFun ^ (-1 : ℤ), by rw [coneDegree_zpow c a hU, h]; rfl⟩
  have hIoi : isotropyIn (X := X) (Ioi H) = fixedAbove H X := by
    ext x
    constructor
    · intro hx
      have h1 : H < stabilizer G x := hx
      exact ⟨fun g => h1.le g.2, h1.ne'⟩
    · rintro ⟨hx, hne⟩
      exact lt_of_le_of_ne (fun g hg => hx ⟨g, hg⟩) (Ne.symm hne)
  have hfin : (isotropyIn (X := X) (Ioi H)).Finite := by
    rw [isotropyIn_eq_biUnion (IsUpperSet.Ioi H)]
    refine (toFinite (Ioi H)).biUnion fun L hL => hX.finite_fixedPoints ?_
    have := hlt L hL
    omega
  choose t ht using fun z : Circle => (⟨_, Circle.exp_arg z⟩ : ∃ t, Circle.exp t = z)
  classical
  let τ : X → ℝ := fun x => if h : x ∈ fixedPoints H X then t (l ⟨x, h⟩) else 0
  obtain ⟨r, hr, hrτ⟩ := exists_extend_isotropyIn K (IsUpperSet.Ioi H) (IsUpperSet.Ici H)
    Ioi_subset_Ici_self (m := 1) (by
      rw [isotropyIn_Ici]
      exact (hX.fixedPoints_subset K H).trans (K.skeletonLT_mono hd.le))
    (S := ℝ) (fun k _ y => inferInstance) τ (hfin.continuousOn _)
  rw [isotropyIn_Ici] at hr
  let φ : C(fixedPoints H X, ℝ) := ⟨fun x => r x, continuousOn_iff_continuous_domRestrict.mp hr⟩
  refine ⟨l * (⟨fun v => Circle.exp (φ v), by fun_prop⟩ : C(_, _)) ^ (-1 : ℤ), ?_, ?_⟩
  · rw [coneDegree_mul c a hU, coneDegree_zpow c a hU, coneDegree_exp, hl]
    rfl
  · intro x hx
    change l x * Circle.exp (r x) ^ (-1 : ℤ) = 1
    rw [hrτ x (hIoi ▸ hx)]
    change l x * Circle.exp (dite _ _ _) ^ (-1 : ℤ) = 1
    rw [dite_eq_left x.2, ht, zpow_neg_one, mul_inv_cancel]

/-- **Theorem II(4.11)(ii)** for homotopy representations with the same dimension function and an
isotropy group `H = Ĥ` with `n(H) = 1`: every integer congruent to `d(f^H)` modulo `|WH|` is the
degree at `H` of a `G`-map which agrees with `f` on `X(𝔉)`. -/
theorem exists_degreeFunction_eq_of_family_two (hX : Geometric X d) (hY : Geometric Y d)
    (oX : RepOrientation X d) (oY : RepOrientation Y d) {H : Subgroup G} (hd : d H = 2)
    (hlt : ∀ L, H < L → d L < d H) {𝔉 : Set (Subgroup G)} (h𝔉 : IsClosedFamily 𝔉)
    (hH𝔉 : H ∉ 𝔉) (hH' : ∀ L, H < L → L ∈ 𝔉) (f : GMap G X Y) {k : ℤ}
    (hk : k ≡ degreeFunction oX oY f H [ZMOD Nat.card (NormalizerQuotient H)]) :
    ∃ h : GMap G X Y, degreeFunction oX oY h H = k ∧
      ∀ x ∈ isotropyIn (X := X) 𝔉, h.1 x = f.1 x := by
  have := hX.continuous
  have := hY.continuous
  have := hX.toGeneralized.t2Space
  obtain ⟨K, -⟩ := hX.bounded
  have hiX : HasIndex (fixedPoints H X) 2 := hd ▸ hX.spheres H (isClosed_discrete _)
  have hiY : HasIndex (fixedPoints H Y) 2 := hd ▸ hY.spheres H (isClosed_discrete _)
  obtain ⟨a⟩ := nonempty_equiv_int hasIndex_circle
  obtain ⟨l, hl, hl1⟩ := exists_circleMap_fixedAbove hX hd hlt (oX.gen H 1 hd) a
  have hA := K.isSubcomplex_of_isClosedFamily h𝔉
  have he := isotropyIn_inter_fixedPoints (X := X) hH𝔉 hH'
  obtain ⟨j, hj⟩ := hk.symm.dvd
  obtain ⟨g, hg, hgf, hgd⟩ := exists_equivariant_degree (hA.weylRel H)
    (fun x hx => weyl_stabilizer_eq_bot hH' x hx)
    (fun w x hx => by
      induction w using QuotientGroup.induction_on with | H n =>
      exact (mem_isotropyIn_smul_iff h𝔉 (n : G) (x : X)).mpr hx)
    hiX hiY (oX.gen H 1 hd) (oY.gen H 1 hd) a (orientationBehaviour X H 2)
    (fun w => by rw [coneDegree_self hiX]; rfl)
    (fun w => by rw [coneDegree_self hiY, orientationBehaviour_eq hX hY hd]; rfl) l hl
    (fun x hx => hl1 x (he.le ⟨hx, x.2⟩)) (f.fixed H) (fixedPointsMap_smul f.1 f.2 H) j
  obtain ⟨h, h1, h2⟩ := exists_extension_of_weylMap hX hY h𝔉 hH' f g hg fun x hx => hgf x hx
  refine ⟨h, ?_, h2⟩
  rw [degreeFunction_eq _ _ _ hd] at hj ⊢
  change coneDegree _ _ (h.fixed H) = k
  rw [h1, hgd]
  change k - coneDegree _ _ (f.fixed H) = _ at hj
  linear_combination -hj

/-- **The case `n(H) = 0`.** If `X^H` and `Y^H` consist of two points and `X^L` is empty for all
groups `L` larger than `H`, there is a `G`-map which agrees with `f` on `X(𝔉)` and has degree `±1`
at `H`: the group `WH` acts freely on both sets. -/
theorem exists_degreeFunction_isUnit_of_family_one (hX : Geometric X d) (hY : Geometric Y d)
    (oX : RepOrientation X d) (oY : RepOrientation Y d) {H : Subgroup G} (hd : d H = 1)
    (hlt : ∀ L, H < L → d L < d H) {𝔉 : Set (Subgroup G)} (h𝔉 : IsClosedFamily 𝔉)
    (hH𝔉 : H ∉ 𝔉) (hH' : ∀ L, H < L → L ∈ 𝔉) (f : GMap G X Y) :
    ∃ h : GMap G X Y, IsUnit (degreeFunction oX oY h H) ∧
      ∀ x ∈ isotropyIn (X := X) 𝔉, h.1 x = f.1 x := by
  have hs {Z : Type} [TopologicalSpace Z] [MulAction G Z] (hZ : Geometric Z d)
      (z : fixedPoints H Z) : stabilizer G (z : Z) = H := by
    by_contra hne
    have h1 : H < stabilizer G (z : Z) := lt_of_le_of_ne (fun g hg => z.2 ⟨g, hg⟩) (Ne.symm hne)
    have h2 := hlt _ h1
    exact ((hZ.spheres _ (isClosed_discrete _)).zero_iff.mp (show d (stabilizer G (z : Z)) = 0 by
      omega)).false ⟨z, fun g => g.2⟩
  have hfree {Z : Type} [TopologicalSpace Z] [MulAction G Z] (hZ : Geometric Z d)
      (w : NormalizerQuotient H) (z : fixedPoints H Z) (h : w • z = z) : w = 1 := by
    induction w using QuotientGroup.induction_on with | H n =>
    have h1 : (n : G) • (z : Z) = z := congrArg Subtype.val h
    exact (QuotientGroup.eq_one_iff n).2 (Subgroup.mem_subgroupOf.2 ((hs hZ z).le h1))
  obtain ⟨⟨a⟩, h₁⟩ := hX.exists_equiv_bool hd
  obtain ⟨⟨b⟩, h₂⟩ := hY.exists_equiv_bool hd
  let e : fixedPoints H X ≃ₜ fixedPoints H Y :=
    { a.trans b.symm with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  have htwo (x y z : fixedPoints H Y) (hx : x ≠ z) (hy : y ≠ z) : x = y := by
    rw [← b.injective.ne_iff] at hx hy
    apply b.injective
    revert hx hy
    generalize b x = i, b y = j, b z = k
    revert i j k
    decide
  obtain ⟨h, h3, h4⟩ := exists_extension_of_weylMap hX hY h𝔉 hH' f (e : C(_, _)) (fun w x => by
      by_cases hw : w = 1
      · rw [hw, one_smul, one_smul]
      · refine htwo _ _ (e x) (fun h => hw (hfree hX w x (e.injective h))) fun h =>
          hw (hfree hY w (e x) h)) fun x hx => (hH𝔉 (hs hX x ▸ hx)).elim
  refine ⟨h, ?_, h4⟩
  rw [degreeFunction_eq _ _ _ (n := 0) hd]
  change IsUnit (coneDegree _ _ (h.fixed H))
  rw [h3]
  exact isUnit_coneDegree _ _ e.toHomotopyEquiv

end TopComb.HomotopyRep
