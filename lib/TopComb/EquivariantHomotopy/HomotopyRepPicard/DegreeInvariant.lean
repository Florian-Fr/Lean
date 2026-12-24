module

public import TopComb.EquivariantHomotopy.HomotopyRep.RepresentationGroup
public import TopComb.EquivariantHomotopy.HomotopyRepPicard.BurnsideDegrees
public import TopComb.EquivariantHomotopy.HomotopyRepPicard.PicardGroup

/-!
# The degree homomorphism of the homotopy representation group

Let `G` be a finite group and `v^∞(G)` the kernel of the dimension homomorphism on the homotopy
representation group. If `x = [X] - [Y]` lies in `v^∞(G)` and `f : X → Y` is a `G`-map with degrees
prime to `o(G)`, the class of the degree function of `f` in `Pic(G)` depends only on `x`. This gives
the homomorphism `D : v^∞(G) → Pic(G)` (T. tom Dieck, *Transformation Groups*, II(10.25) and
II(10.26), p. 175).

* `TopComb.HomotopyRep.HasDegrees`: a function on the conjugacy classes of subgroups which is, up to
  signs, the degree function of a map;
* `TopComb.HomotopyRep.picardClass_eq`: the lemma (10.25);
* `TopComb.HomotopyRep.degreeInvariant`: the homomorphism (10.26).
-/

@[expose] public section

noncomputable section

open Set MulAction

namespace TopComb.HomotopyRep

open HomotopySphere ConeCohomology

section Degrees

variable {G : Type} [Group G] {X Y Z W A B : Type} [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace Y] [MulAction G Y] [TopologicalSpace Z] [MulAction G Z] [TopologicalSpace W]
  [MulAction G W] [TopologicalSpace A] [MulAction G A] [TopologicalSpace B] [MulAction G B]
  {d d' : Subgroup G → ℕ}

/-- The function `c ∈ C(G)` agrees up to signs with the degrees of `f`. Since other orientations
change the degree function by signs, this does not depend on orientations. -/
def HasDegrees (d : Subgroup G → ℕ) (f : GMap G X Y) (c : OrbitType G → ℤ) : Prop :=
  ∀ (oX : RepOrientation X d) (oY : RepOrientation Y d) (H : Subgroup G),
    Associated (c (OrbitType.mk H)) (degreeFunction oX oY f H)

/-- It suffices to consider one choice of orientations. -/
theorem HasDegrees.of_orientation {f : GMap G X Y} {c : OrbitType G → ℤ}
    (oX : RepOrientation X d) (oY : RepOrientation Y d)
    (h : ∀ H, Associated (c (OrbitType.mk H)) (degreeFunction oX oY f H)) : HasDegrees d f c :=
  fun oX' oY' H => (h H).trans (associated_degreeFunction oX oX' oY oY' f H)

variable [Finite G] [TopologicalSpace G] [DiscreteTopology G]

omit [Finite G] in
/-- The degree function for coherent orientations is a function on conjugacy classes. -/
theorem HasDegrees.of_coherent (hX : Geometric X d) (hY : Geometric Y d) {oX : RepOrientation X d}
    {oY : RepOrientation Y d} (ho : letI := hX.continuous; letI := hY.continuous; Coherent oX oY)
    (f : GMap G X Y) : ∃ c : OrbitType G → ℤ, HasDegrees d f c ∧
      ∀ H, c (OrbitType.mk H) = degreeFunction oX oY f H := by
  have := hX.continuous
  have := hY.continuous
  let c (o : OrbitType G) : ℤ := degreeFunction oX oY f o.out
  have hc (H : Subgroup G) : c (OrbitType.mk H) = degreeFunction oX oY f H := by
    obtain ⟨g, hg⟩ := Subgroup.isConjugate_iff.mp
      (OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk H)))
    have h1 : mapConjSubgroup g (OrbitType.mk H).out = H := hg
    refine (degreeFunction_conj ho f g h1 ?_).symm
    conv_lhs => rw [← h1]
    exact hX.dim_mapConjSubgroup g _
  exact ⟨c, .of_orientation oX oY fun H => by rw [hc], hc⟩

/-- Every `G`-map between homotopy representations with the same dimension function has degrees. -/
theorem exists_hasDegrees (hX : Geometric X d) (hY : Geometric Y d) (f : GMap G X Y) :
    ∃ c : OrbitType G → ℤ, HasDegrees d f c := by
  obtain ⟨oX, oY, ho⟩ := exists_coherentOrientations hX hY
  obtain ⟨c, hc, -⟩ := HasDegrees.of_coherent hX hY ho f
  exact ⟨c, hc⟩

/-- There are maps with degrees prime to `o(G)`. -/
theorem exists_hasDegrees_isCoprime (hX : Geometric X d) (hY : Geometric Y d) :
    ∃ (f : GMap G X Y) (c : OrbitType G → ℤ), HasDegrees d f c ∧
      ∀ o, IsCoprime (c o) (weylLcm G : ℤ) := by
  obtain ⟨oX⟩ := exists_repOrientation' hX
  obtain ⟨oY⟩ := exists_repOrientation' hY
  obtain ⟨f, hf⟩ := exists_isCoprime_degreeFunction hX hY oX oY (weylLcm_ne_zero G)
  obtain ⟨c, hc⟩ := exists_hasDegrees hX hY f
  refine ⟨f, c, hc, fun o => ?_⟩
  rw [← OrbitType.mk_out o]
  exact (hf _).of_isCoprime_of_dvd_left (hc oX oY _).dvd

/-- Degrees are multiplicative. -/
theorem HasDegrees.comp (hY : Geometric Y d) {g : GMap G Y Z} {f : GMap G X Y}
    {c c' : OrbitType G → ℤ} (hg : HasDegrees d g c) (hf : HasDegrees d f c') :
    HasDegrees d (g.comp f) (c * c') := fun oX oZ H => by
  obtain ⟨oY⟩ := exists_repOrientation' hY
  rw [degreeFunction_comp oX oY oZ]
  exact (hg oY oZ H).mul_mul (hf oX oY H)

/-- Joining with an identity does not change the degrees. -/
theorem HasDegrees.join (hX : Geometric X d) (hY : Geometric Y d) (hW : HasDimensions W d')
    {e : Subgroup G → ℕ} (he : e = d + d') (hA' : Geometric A e) (hB' : Geometric B e)
    (hA : GHomotopyEquivalent G A (PairJoin X W)) (hB : GHomotopyEquivalent G B (PairJoin Y W))
    {f : GMap G X Y} {c : OrbitType G → ℤ} (hf : HasDegrees d f c) :
    ∃ F : GMap G A B, HasDegrees e F c := by
  subst he
  obtain ⟨oX⟩ := exists_repOrientation' hX
  obtain ⟨oY⟩ := exists_repOrientation' hY
  obtain ⟨oA⟩ := exists_repOrientation' hA'
  obtain ⟨oB⟩ := exists_repOrientation' hB'
  obtain ⟨F, hF⟩ := exists_join_map (fun H => hX.spheres H (isClosed_discrete _))
    (fun H => hY.spheres H (isClosed_discrete _)) (fun H => hW H (isClosed_discrete _)) hA hB oX oY
    oA oB f
  exact ⟨F, .of_orientation oA oB fun H => (hf oX oY H).trans (hF H).symm⟩

/-- **Two maps between the same homotopy representations** with degrees prime to `o(G)` have the
same class in `Pic(G)`. -/
theorem HasDegrees.picardClass_eq (hX : Geometric X d) (hY : Geometric Y d) {f f' : GMap G X Y}
    {c c' : OrbitType G → ℤ} (hf : HasDegrees d f c) (hf' : HasDegrees d f' c')
    (hc : ∀ o, IsCoprime (c o) (weylLcm G : ℤ)) (hc' : ∀ o, IsCoprime (c' o) (weylLcm G : ℤ)) :
    picardClass c hc = picardClass c' hc' := by
  obtain ⟨oX⟩ := exists_repOrientation' hX
  obtain ⟨oY⟩ := exists_repOrientation' hY
  have hs (H : Subgroup G) : HasIndex (fixedPoints H X) (d H) := hX.spheres H (isClosed_discrete _)
  obtain ⟨h, hh⟩ := exists_inverse_modEq hX hY oX oY (weylLcm_ne_zero G) f fun H =>
    (hc (OrbitType.mk H)).of_isCoprime_of_dvd_left (hf oX oY H).symm.dvd
  obtain ⟨a, ha⟩ := exists_mark_eq_selfDegree hX (h.comp f')
  choose u hu using fun o : OrbitType G => hf oX oY o.out
  choose u' hu' using fun o : OrbitType G => hf' oX oY o.out
  refine (picardClass_eq_iff hc hc').mpr
    ⟨MulEquiv.piUnits.symm fun o => (u' o)⁻¹ * u o, a, fun o => ?_⟩
  have h1 := hu o
  have h2 := hu' o
  rw [OrbitType.mk_out] at h1 h2
  have h3 : BurnsideRing.ghostHom a o =
      degreeFunction oY oX h o.out * degreeFunction oX oY f' o.out := by
    rw [BurnsideRing.ghostHom_apply, ha, ← degreeFunction_self hs oX, degreeFunction_comp oX oY oX]
  have h4 := ((hh o.out).mul_left (degreeFunction oX oY f' o.out)).symm
  have h5 : c' o = degreeFunction oX oY f' o.out * ((u' o)⁻¹ : ℤˣ) := by
    rw [← h2, Units.mul_inv_cancel_right]
  change c' o ≡ (((u' o)⁻¹ * u o : ℤˣ) : ℤ) * _ * _ [ZMOD _]
  rw [h3, h5]
  have h6 := h4.mul_right ((u' o)⁻¹ : ℤˣ)
  rw [mul_one] at h6
  refine h6.trans (congrArg (· % (weylLcm G : ℤ)) ?_)
  rw [← h1, Units.val_mul]
  ring

/-- The join of a homotopy representation with two others, as a homotopy representation. -/
theorem exists_geometric_join (hX : Geometric X d) (hW : Geometric W d') :
    ∃ (A : Type) (_ : TopologicalSpace A) (_ : MulAction G A),
      GHomotopyEquivalent G A (PairJoin X W) ∧ Geometric A (d + d') := by
  obtain ⟨A, h1, h2, h3, -, h4, -⟩ := hX.toGeneralized.exists_join hW.toGeneralized
  exact ⟨A, h1, h2, h3, h4 hX hW⟩

/-- **Lemma II(10.25)** in terms of joins: if `X * Y' * Z` and `X' * Y * Z` have the same
`G`-homotopy type, then maps `f : X → Y` and `f' : X' → Y'` with degrees prime to `o(G)` have the
same class in `Pic(G)`. -/
theorem picardClass_eq {X' Y' : Type} [TopologicalSpace X'] [MulAction G X'] [TopologicalSpace Y']
    [MulAction G Y'] {dZ : Subgroup G → ℕ} (hX : Geometric X d) (hY : Geometric Y d)
    (hX' : Geometric X' d') (hY' : Geometric Y' d') (hZ : Geometric Z dZ)
    (he : GHomotopyEquivalent G (PairJoin (PairJoin X Y') Z) (PairJoin (PairJoin X' Y) Z))
    {f : GMap G X Y} {f' : GMap G X' Y'} {c c' : OrbitType G → ℤ} (hf : HasDegrees d f c)
    (hf' : HasDegrees d' f' c') (hc : ∀ o, IsCoprime (c o) (weylLcm G : ℤ))
    (hc' : ∀ o, IsCoprime (c' o) (weylLcm G : ℤ)) : picardClass c hc = picardClass c' hc' := by
  obtain ⟨W, _, _, hW, hW'⟩ := exists_geometric_join hY' hZ
  obtain ⟨A, _, _, hA, hA'⟩ := exists_geometric_join hX hW'
  obtain ⟨B, _, _, hB, hB'⟩ := exists_geometric_join hY hW'
  have r {T : Type} [TopologicalSpace T] [MulAction G T] := GHomotopyEquivalent.refl G T
  have hA1 : GHomotopyEquivalent G A (PairJoin X' (PairJoin Y Z)) :=
    ((hA.trans (PairJoin.gHomotopyEquivalent r hW)).trans
      (PairJoin.assoc_gHomotopyEquivalent G X Y' Z).symm).trans
      (he.trans (PairJoin.assoc_gHomotopyEquivalent G X' Y Z))
  have hB1 : GHomotopyEquivalent G B (PairJoin Y' (PairJoin Y Z)) :=
    ((hB.trans (PairJoin.gHomotopyEquivalent r hW)).trans
      (PairJoin.assoc_gHomotopyEquivalent G Y Y' Z).symm).trans
      ((PairJoin.gHomotopyEquivalent (PairJoin.comm_gHomotopyEquivalent G Y Y') r).trans
        (PairJoin.assoc_gHomotopyEquivalent G Y' Y Z))
  obtain ⟨F, hF⟩ := hf.join hX hY hW'.spheres rfl hA' hB' hA hB
  obtain ⟨F', hF'⟩ := hf'.join hX' hY' (hY.spheres.join hZ.spheres)
    (add_left_comm d d' dZ) hA' hB' hA1 hB1
  exact hF.picardClass_eq hA' hB' hF' hc hc'

end Degrees

/-! ### The homomorphism -/

section Homomorphism

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

theorem mk_mem_homotopyTypes (X : GSpaceCat G) {d : Subgroup G → ℕ} (h : Ordinary X d) :
    GHType.mk X ∈ homotopyTypes G := ⟨X, d, rfl, h⟩

/-- The class of a homotopy representation in the homotopy representation group. -/
def repClass (X : GSpaceCat G) {d : Subgroup G → ℕ} (h : Ordinary X d) :
    RepGroup (homotopyTypes G) := RepGroup.of ⟨GHType.mk X, mk_mem_homotopyTypes X h⟩

theorem dim_repClass {X : GSpaceCat G} {d : Subgroup G → ℕ} (h : Ordinary X d)
    (H : SubgroupSpace G) : Dim ((homotopyTypes_le G).trans (generalizedTypes_le G)) (repClass X h)
      (.mk H) = d H.toSubgroup := Dim_of _ _ h.spheres H

/-- The element `x = [X] - [Y]` has the class `p`, computed with some `G`-map `f : X → Y`. -/
def IsDegreeClass (x : RepGroup (homotopyTypes G)) (p : PicardGroup G) : Prop :=
  ∃ (X Y : GSpaceCat G) (d : Subgroup G → ℕ) (hX : Ordinary X d) (hY : Ordinary Y d)
    (f : GMap G X Y) (c : OrbitType G → ℤ) (hc : ∀ o, IsCoprime (c o) (weylLcm G : ℤ)),
    x = repClass X hX - repClass Y hY ∧ HasDegrees d f c ∧ picardClass c hc = p

theorem mk_eq_of_sub_of {M : Type*} [AddCommMonoid M] (a : M) (b : (⊤ : AddSubmonoid M)) :
    (AddLocalization.mk a b : Algebra.GrothendieckAddGroup M) =
      Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b.1 := by
  rw [eq_sub_iff_add_eq]
  change _ + AddLocalization.addMonoidOf _ b.1 = AddLocalization.addMonoidOf _ a
  rw [← AddLocalization.mk_zero_eq_addMonoidOf_mk, ← AddLocalization.mk_zero_eq_addMonoidOf_mk,
    AddLocalization.mk_add, AddLocalization.mk_eq_mk_iff, AddLocalization.r_iff_exists]
  exact ⟨0, by simp [add_comm]⟩

/-- Every element of the homotopy representation group is a difference `[X] - [Y]`. -/
theorem exists_eq_repClass_sub (x : RepGroup (homotopyTypes G)) :
    ∃ (X Y : GSpaceCat G) (d d' : Subgroup G → ℕ) (hX : Ordinary X d) (hY : Ordinary Y d'),
      x = repClass X hX - repClass Y hY := by
  induction x using AddLocalization.ind with | H q =>
  obtain ⟨⟨_, X, d, rfl, hX⟩, ⟨⟨_, Y, d', rfl, hY⟩, h⟩⟩ := q
  refine ⟨X, Y, d, d', hX, hY, ?_⟩
  exact mk_eq_of_sub_of _ _

/-- Equal elements of the homotopy representation group become equal types after a join. -/
theorem exists_gHomotopyEquivalent_of_sub_eq {X Y X' Y' : GSpaceCat G}
    {d₁ d₂ d₃ d₄ : Subgroup G → ℕ}
    {hX : Ordinary X d₁} {hY : Ordinary Y d₂} {hX' : Ordinary X' d₃} {hY' : Ordinary Y' d₄}
    (h : repClass X hX - repClass Y hY = repClass X' hX' - repClass Y' hY') :
    ∃ (Z : GSpaceCat G) (d : Subgroup G → ℕ), Ordinary Z d ∧
      GHomotopyEquivalent G (PairJoin (PairJoin X Y') Z) (PairJoin (PairJoin X' Y) Z) := by
  rw [sub_eq_sub_iff_add_eq_add, repClass, repClass, repClass, repClass, ← map_add, ← map_add] at h
  obtain ⟨⟨⟨_, Z, d, rfl, hZ⟩, _⟩, hc⟩ :=
    (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (homotopyTypes G))).eq_iff_exists.mp h
  refine ⟨Z, d, hZ, GHType.mk_eq_mk.mp ?_⟩
  have h1 := congrArg Subtype.val hc
  exact (add_comm _ _).trans (h1.trans (add_comm _ _))

/-- **Lemma II(10.25)**: the class in `Pic(G)` depends only on the element `x = [X] - [Y]`. -/
theorem IsDegreeClass.unique {x : RepGroup (homotopyTypes G)} {p p' : PicardGroup G}
    (h : IsDegreeClass x p) (h' : IsDegreeClass x p') : p = p' := by
  obtain ⟨X, Y, d, hX, hY, f, c, hc, rfl, hf, rfl⟩ := h
  obtain ⟨X', Y', d', hX', hY', f', c', hc', hx, hf', rfl⟩ := h'
  obtain ⟨Z, dZ, hZ, he⟩ := exists_gHomotopyEquivalent_of_sub_eq hx
  exact picardClass_eq hX.toGeometric hY.toGeometric hX'.toGeometric hY'.toGeometric hZ.toGeometric
    he hf hf' hc hc'

/-- The values of the dimension homomorphism on differences. -/
theorem dim_eq_of_mem_ker {X Y : GSpaceCat G} {d d' : Subgroup G → ℕ} (hX : Ordinary X d)
    (hY : Ordinary Y d')
    (h : repClass X hX - repClass Y hY ∈
      (Dim ((homotopyTypes_le G).trans (generalizedTypes_le G))).ker) : d = d' := by
  funext H
  rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at h
  let K : SubgroupSpace G := ⟨H, isClosed_discrete _⟩
  have h1 := congrFun h (.mk K)
  rw [dim_repClass, dim_repClass] at h1
  exact_mod_cast h1

/-- The elements of `v^∞(G)` have classes in `Pic(G)`. -/
theorem exists_isDegreeClass {x : RepGroup (homotopyTypes G)}
    (h : x ∈ (Dim ((homotopyTypes_le G).trans (generalizedTypes_le G))).ker) :
    ∃ p, IsDegreeClass x p := by
  obtain ⟨X, Y, d, d', hX, hY, rfl⟩ := exists_eq_repClass_sub x
  obtain rfl := dim_eq_of_mem_ker hX hY h
  obtain ⟨f, c, hf, hc⟩ := exists_hasDegrees_isCoprime hX.toGeometric hY.toGeometric
  exact ⟨_, X, Y, d, hX, hY, f, c, hc, rfl, hf, rfl⟩

/-- A homotopy representation of the type of the join. -/
theorem exists_repClass_add {X Y : GSpaceCat G} {d d' : Subgroup G → ℕ} (hX : Ordinary X d)
    (hY : Ordinary Y d') : ∃ (A : GSpaceCat G) (hA : Ordinary A (d + d')),
      GHomotopyEquivalent G A (PairJoin X Y) ∧ repClass X hX + repClass Y hY = repClass A hA := by
  obtain ⟨A, _, _, hA, h1, -, h2, -⟩ := hX.toGeneralized.exists_join hY.toGeneralized
  have := h1.continuous
  refine ⟨⟨A⟩, h2 hX hY, hA, ?_⟩
  rw [repClass, repClass, repClass, ← map_add]
  exact congrArg _ (Subtype.ext (GHType.mk_eq_mk.mpr hA.symm))

/-- The classes in `Pic(G)` are additive in `x`. -/
theorem IsDegreeClass.add {x x' : RepGroup (homotopyTypes G)} {p p' : PicardGroup G}
    (h : IsDegreeClass x p) (h' : IsDegreeClass x' p') : IsDegreeClass (x + x') (p * p') := by
  obtain ⟨X, Y, d, hX, hY, f, c, hc, rfl, hf, rfl⟩ := h
  obtain ⟨X', Y', d', hX', hY', f', c', hc', rfl, hf', rfl⟩ := h'
  obtain ⟨A, hA, hA1, hA2⟩ := exists_repClass_add hX hX'
  obtain ⟨M, hM, hM1, -⟩ := exists_repClass_add hY hX'
  obtain ⟨B, hB, hB1, hB2⟩ := exists_repClass_add hY hY'
  obtain ⟨F, hF⟩ := hf.join hX.toGeometric hY.toGeometric hX'.spheres rfl hA.toGeometric
    hM.toGeometric hA1 hM1
  obtain ⟨F', hF'⟩ := hf'.join hX'.toGeometric hY'.toGeometric hY.spheres (add_comm d d')
    hM.toGeometric hB.toGeometric (hM1.trans (PairJoin.comm_gHomotopyEquivalent G Y X'))
    (hB1.trans (PairJoin.comm_gHomotopyEquivalent G Y Y'))
  refine ⟨A, B, d + d', hA, hB, F'.comp F, c' * c, fun o => (hc' o).mul_left (hc o), ?_,
    hF'.comp hM.toGeometric hF, ?_⟩
  · rw [← hA2, ← hB2]
    abel
  · rw [picardClass_mul hc' hc, mul_comm]

variable (G) in
/-- **The homomorphism II(10.26)**: `D : v^∞(G) → Pic(G)`, `[X] - [Y] ↦ [d(f)]`, where `f : X → Y`
is a `G`-map with degrees prime to `o(G)`. The group `Pic(G)` is written additively. -/
def degreeInvariant : (Dim ((homotopyTypes_le G).trans (generalizedTypes_le G))).ker →+
    Additive (PicardGroup G) :=
  AddMonoidHom.mk' (fun x => .ofMul (exists_isDegreeClass x.2).choose) fun x y =>
    (exists_isDegreeClass (x + y).2).choose_spec.unique
      ((exists_isDegreeClass x.2).choose_spec.add (exists_isDegreeClass y.2).choose_spec)

/-- The defining property of `D`: its value at `[X] - [Y]` is the class of the degrees of any
`G`-map `f : X → Y` with degrees prime to `o(G)`. -/
theorem degreeInvariant_eq {X Y : GSpaceCat G} {d : Subgroup G → ℕ} (hX : Ordinary X d)
    (hY : Ordinary Y d) (h : repClass X hX - repClass Y hY ∈
      (Dim ((homotopyTypes_le G).trans (generalizedTypes_le G))).ker) {f : GMap G X Y}
    {c : OrbitType G → ℤ} (hf : HasDegrees d f c) (hc : ∀ o, IsCoprime (c o) (weylLcm G : ℤ)) :
    (degreeInvariant G ⟨_, h⟩).toMul = picardClass c hc :=
  (exists_isDegreeClass h).choose_spec.unique ⟨X, Y, d, hX, hY, f, c, hc, rfl, hf, rfl⟩

/-- Differences of homotopy representations with the same dimension function lie in `v^∞(G)`. -/
theorem repClass_sub_mem_ker {X Y : GSpaceCat G} {d : Subgroup G → ℕ} (hX : Ordinary X d)
    (hY : Ordinary Y d) : repClass X hX - repClass Y hY ∈
      (Dim ((homotopyTypes_le G).trans (generalizedTypes_le G))).ker := by
  rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
  funext C
  induction C using SubgroupClassSpace.ind with | h H =>
  rw [dim_repClass, dim_repClass]

end Homomorphism

end TopComb.HomotopyRep
