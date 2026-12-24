module

public import TopComb.EquivariantHomotopy.LocalizationFamilies.WedgeAxiom
public import TopComb.EquivariantHomotopy.StableTheories.SplitSum

/-!
# Compact subsets of wedges

Let `Y` be a wedge of spaces `X_j`, or a smash product of a wedge with a compact Hausdorff space.
A map from a compact space to `Y` is homotopic to a map into a finite subwedge
(`IsWedgeTopology.exists_finite`, `PointedEquivariantHomotopic.of_specializes`). No separation
axiom is assumed for the spaces `X_j`: the points of `X_j` which belong to all neighbourhoods of the
base point are moved to the base point by a homotopy which is constant for the parameters `t < 1`.

* `IsWedgeTopology`: the topology of a wedge, with `isWedgeTopology_wedge` and
  `IsWedgeTopology.smash`;
* `PointedGSpace.finiteRetract F`: the retraction of `⋁ X_j` onto the subwedge of a finite set `F`;
* `StableHomologyTheory.isAdditive_of_finiteRetract`: a stable homology theory is additive if each
  element of the group of a wedge is fixed by the induced map of `finiteRetract F` for some `F`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval

universe u v w

namespace TopComb

/-! ### The topology of a wedge -/

/-- The pointed space `(Y, y₀)` is the union of the images of the maps `i_j : X_j → Y` and the base
point, and it has the final topology for these maps. -/
structure IsWedgeTopology {J : Type*} {X : J → Type*} [∀ j, TopologicalSpace (X j)] {Y : Type*}
    [TopologicalSpace Y] (i : ∀ j, X j → Y) (y₀ : Y) : Prop where
  continuous : ∀ j, Continuous (i j)
  exists_eq : ∀ y, y = y₀ ∨ ∃ j x, i j x = y
  isOpen : ∀ s : Set Y, (∀ j, IsOpen (i j ⁻¹' s)) → IsOpen s

namespace IsWedgeTopology

variable {J : Type*} {X : J → Type*} [∀ j, TopologicalSpace (X j)] {Y : Type*}
  [TopologicalSpace Y] {i : ∀ j, X j → Y} {y₀ : Y} (h : IsWedgeTopology i y₀)

include h

theorem isQuotientMap : IsQuotientMap
    (Sum.elim (fun _ ↦ y₀) (fun p : Σ j, X j ↦ i p.1 p.2) : PUnit.{1} ⊕ (Σ j, X j) → Y) := by
  refine ⟨.of_isOpen_preimage_iff_isOpen fun s ↦ ⟨fun hs ↦ h.isOpen s fun j ↦
    hs.preimage (continuous_inr.comp continuous_sigmaMk), fun hs ↦ hs.preimage
      (continuous_const.sumElim (continuous_sigma h.continuous))⟩, fun y ↦ ?_⟩
  rcases h.exists_eq y with rfl | ⟨j, x, rfl⟩
  exacts [⟨.inl ⟨⟩, rfl⟩, ⟨.inr ⟨j, x⟩, rfl⟩]

/-- **The smash product with a locally compact space.** -/
theorem smash {G : Type*} [Group G] [MulAction G Y] [∀ j, MulAction G (X j)] {x₀ : ∀ j, X j}
    {hy₀ : ∀ g : G, g • y₀ = y₀} {hx₀ : ∀ j, ∀ g : G, g • x₀ j = x₀ j} {L : Type*}
    [TopologicalSpace L] [LocallyCompactSpace L] [MulAction G L] {l₀ : L}
    {hl₀ : ∀ g : G, g • l₀ = l₀} (i' : ∀ j, Smash hl₀ (hx₀ j) → Smash hl₀ hy₀)
    (hi' : ∀ j, Continuous (i' j)) (hi : ∀ j l x, i' j (Smash.mk l x) = Smash.mk l (i j x)) :
    IsWedgeTopology i' (Smash.base : Smash hl₀ hy₀) where
  continuous := hi'
  exists_eq y := by
    induction y using Collapse.induction with
    | hpt => exact .inl rfl
    | hmk p =>
      rcases h.exists_eq p.2 with hp | ⟨j, x, hp⟩
      · exact .inl (Collapse.mk_of_mem (.inr hp))
      · exact .inr ⟨j, Smash.mk p.1 x, (hi j _ _).trans (congrArg (Smash.mk p.1) hp)⟩
  isOpen s hs := by
    rw [← isClosed_compl_iff, Collapse.isClosed_iff, preimage_compl, isClosed_compl_iff,
      isOpen_iff_continuous_mem]
    refine h.isQuotientMap.continuous_lift_prod_right (continuous_prod_sum_iff.2 ⟨?_, ?_⟩)
    · exact continuous_const.congr fun p : L × PUnit ↦
        congrArg (· ∈ s) (Smash.mk_right (hy₀ := hy₀) p.1).symm
    · have h1 : Continuous fun q : Σ j, X j × L ↦
          (Smash.mk q.2.2 (i q.1 q.2.1) : Smash hl₀ hy₀) ∈ s := by
        refine continuous_sigma fun j ↦ ?_
        have h2 := isOpen_iff_continuous_mem.1 ((hs j).preimage
          (Collapse.continuous_mk (E := wedgeSubMulAction hl₀ (hx₀ j))))
        refine (h2.comp continuous_swap).congr fun p ↦ ?_
        exact congrArg (· ∈ s) (hi j p.2 p.1)
      exact h1.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)

/-- **Compact subsets of wedges**: for a continuous map `f` from a compact space to a wedge, for all
but finitely many `j` the points of the image which belong to `X_j` lie in every neighbourhood of
the base point. -/
theorem exists_finite (r : J → Y → Y) (hr : ∀ j x, r j (i j x) = i j x)
    (hr' : ∀ j k x, k ≠ j → r j (i k x) = y₀) (hrc : ∀ j, Continuous (r j)) (hr₀ : ∀ j, r j y₀ = y₀)
    {K : Type*} [TopologicalSpace K] [CompactSpace K] {f : K → Y} (hf : Continuous f) :
    ∃ F : Finset J, ∀ j ∉ F, ∀ k x, i j x = f k → f k ⤳ y₀ := by
  classical
  let B : Set J := {j | ∃ k x, i j x = f k ∧ ¬ f k ⤳ y₀}
  have hB : ∀ j : B, ∃ (O : Set Y) (k : K) (x : X j), IsOpen O ∧ y₀ ∈ O ∧ i j x = f k ∧
      f k ∉ O := by
    rintro ⟨j, k, x, h1, h2⟩
    rw [specializes_iff_forall_open] at h2
    push Not at h2
    obtain ⟨O, hO, h3, h4⟩ := h2
    exact ⟨O, k, x, hO, h3, h1, h4⟩
  choose O κ ξ hO hO₀ hκ hκO using hB
  let W : Finset B → Set Y := fun F ↦ ⋂ (j : B) (_ : j ∉ F), r j ⁻¹' O j
  have hWopen : ∀ F, IsOpen (W F) := fun F ↦ by
    refine h.isOpen _ fun k ↦ ?_
    by_cases hk : ∃ hk : k ∈ B, (⟨k, hk⟩ : B) ∉ F
    · obtain ⟨hk, hkF⟩ := hk
      convert (hO ⟨k, hk⟩).preimage ((hrc k).comp (h.continuous k)) using 1
      ext x
      refine ⟨fun hx ↦ mem_iInter₂.1 hx ⟨k, hk⟩ hkF, fun hx ↦ mem_iInter₂.2 fun j hj ↦ ?_⟩
      by_cases hjk : k = j
      · subst hjk
        exact hx
      · exact (congrArg (· ∈ O j) (hr' j k x hjk)).mpr (hO₀ j)
    · convert isOpen_univ using 1
      refine eq_univ_of_forall fun x ↦ mem_iInter₂.2 fun j hj ↦ ?_
      have hjk : k ≠ j := fun hjk ↦ hk ⟨hjk ▸ j.2, by subst hjk; exact hj⟩
      exact (congrArg (· ∈ O j) (hr' j k x hjk)).mpr (hO₀ j)
  have hcov : range f ⊆ ⋃ F, W F := fun y _ ↦ by
    rcases h.exists_eq y with rfl | ⟨k, x, rfl⟩
    · exact mem_iUnion.2 ⟨∅, mem_iInter₂.2 fun j _ ↦
        (congrArg (· ∈ O j) (hr₀ j)).mpr (hO₀ j)⟩
    · refine mem_iUnion.2 ⟨if hk : k ∈ B then {⟨k, hk⟩} else ∅, mem_iInter₂.2 fun j hj ↦ ?_⟩
      have hjk : k ≠ j := by
        rintro rfl
        rw [dite_eq_left j.2] at hj
        exact hj (Finset.mem_singleton_self _)
      exact (congrArg (· ∈ O j) (hr' j k x hjk)).mpr (hO₀ j)
  have hdir : Directed (· ⊆ ·) W := fun F F' ↦ ⟨F ∪ F',
    fun _ hy ↦ mem_iInter₂.2 fun j hj ↦ mem_iInter₂.1 hy j fun h' ↦
      hj (Finset.mem_union_left _ h'),
    fun _ hy ↦ mem_iInter₂.2 fun j hj ↦ mem_iInter₂.1 hy j fun h' ↦
      hj (Finset.mem_union_right _ h')⟩
  obtain ⟨F, hF⟩ := (isCompact_range hf).elim_directed_cover W hWopen hcov hdir
  refine ⟨F.image Subtype.val, fun j hj k x hx ↦ by_contra fun hk ↦ ?_⟩
  have hjB : j ∈ B := ⟨k, x, hx, hk⟩
  have h1 := mem_iInter₂.1 (hF ⟨κ ⟨j, hjB⟩, rfl⟩) ⟨j, hjB⟩ fun h' ↦
    hj (Finset.mem_image_of_mem _ h')
  refine hκO ⟨j, hjB⟩ ((congrArg (· ∈ O ⟨j, hjB⟩) ?_).mp h1)
  rw [← hκ ⟨j, hjB⟩]
  exact hr j _

end IsWedgeTopology

/-- **Maps with specializing values are homotopic**: if each point `f(x)` belongs to all
neighbourhoods of `g(x)`, then the map with the values `f(x)` for `t < 1` and `g(x)` for `t = 1` is
a homotopy from `f` to `g`. -/
theorem PointedEquivariantHomotopic.of_specializes {G X Y : Type*} [Group G] [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] {x₀ : X} {y₀ : Y}
    {f g : PointedEquivariantMap G X Y x₀ y₀} (h : ∀ x, f.1 x ⤳ g.1 x) :
    PointedEquivariantHomotopic f g := by
  classical
  have hc : Continuous fun p : I × X ↦ if p.1 = 1 then g.1 p.2 else f.1 p.2 := by
    refine continuous_def.2 fun s hs ↦ ?_
    have h1 : (fun p : I × X ↦ if p.1 = 1 then g.1 p.2 else f.1 p.2) ⁻¹' s =
        (Prod.snd ⁻¹' (g.1 ⁻¹' s)) ∪ ({p | p.1 ≠ 1} ∩ Prod.snd ⁻¹' (f.1 ⁻¹' s)) := by
      ext ⟨t, x⟩
      by_cases ht : t = 1
      · simp [ht]
      · simp only [mem_preimage, ite_eq_right ht, mem_union, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun hx ↦ .inr ⟨ht, hx⟩, fun hx ↦ hx.elim (fun hx ↦ (h x).mem_open hs hx) (·.2)⟩
    rw [h1]
    exact ((hs.preimage g.1.continuous).preimage continuous_snd).union
      ((isOpen_ne.preimage continuous_fst).inter
        ((hs.preimage f.1.continuous).preimage continuous_snd))
  refine ⟨{
    toFun := fun p ↦ if p.1 = 1 then g.1 p.2 else f.1 p.2
    continuous_toFun := hc
    map_zero_left := fun x ↦ ite_eq_right zero_ne_one
    map_one_left := fun x ↦ ite_eq_left rfl
    prop' := fun t a x ↦ ?_ }, fun t ↦ ?_⟩
  · by_cases ht : t = 1
    · exact (ite_eq_left ht).trans
        ((g.1.map_smul a x).trans (congrArg (a • ·) (ite_eq_left ht).symm))
    · exact (ite_eq_right ht).trans
        ((f.1.map_smul a x).trans (congrArg (a • ·) (ite_eq_right ht).symm))
  · by_cases ht : t = 1
    · exact (ite_eq_left ht).trans g.2
    · exact (ite_eq_right ht).trans f.2

/-! ### Finite subwedges -/

open PointedGSpace

namespace PointedGSpace

variable {G : Type v} [Group G] {J : Type u} {X : J → PointedGSpace.{u} G}

theorem isWedgeTopology_wedge :
    IsWedgeTopology (fun j ↦ (map (wedgeIncl X j)).1) (wedge X).pt where
  continuous j := (map (wedgeIncl X j)).1.continuous
  exists_eq y := by
    rcases Collapse.mk_or_pt y with ⟨⟨j, x⟩, rfl⟩ | rfl
    exacts [.inr ⟨j, x, rfl⟩, .inl rfl]
  isOpen s hs := by
    refine isClosed_compl_iff.1 ((Collapse.isClosed_iff (E := wedgePoints X)).2 ?_)
    have h1 : IsOpen (Collapse.mk (wedgePoints X) ⁻¹' s) := isOpen_sigma_iff.2 hs
    exact isClosed_compl_iff.2 h1

/-- Suspensions of wedges have the topology of a wedge. -/
theorem isWedgeTopology_suspension {Y : PointedGSpace.{u} G} {i : ∀ j, X j ⟶ Y}
    (h : IsWedgeTopology (fun j ↦ (map (i j)).1) Y.pt) (V : Type) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction G V] :
    IsWedgeTopology (fun j ↦ (map ((suspension V).map (i j))).1) ((suspension V).obj Y).pt :=
  h.smash (hx₀ := fun j ↦ (X j).smul_pt) (hy₀ := Y.smul_pt) (hl₀ := onePoint_smul_infty)
    (fun j ↦ (map ((suspension V).map (i j))).1)
    (fun j ↦ (map ((suspension V).map (i j))).1.continuous) fun _ _ _ ↦ rfl

theorem wedge_hom_ext {B : PointedGSpace.{u} G} {f g : wedge X ⟶ B}
    (h : ∀ j, wedgeIncl X j ≫ f = wedgeIncl X j ≫ g) : f = g :=
  hom_ext_apply fun y ↦ by
    rcases Collapse.mk_or_pt y with ⟨⟨j, x⟩, rfl⟩ | rfl
    · exact congrArg (fun k ↦ (map k).1 x) (h j)
    · exact (map f).2.trans (map g).2.symm

/-- **Homotopies on a wedge** can be constructed on the summands. -/
theorem wedge_homotopic {B : PointedGSpace.{u} G} {f g : wedge X ⟶ B}
    (h : ∀ j, Homotopic (wedgeIncl X j ≫ f) (wedgeIncl X j ≫ g)) : Homotopic f g := by
  choose H hH using h
  refine ⟨Collapse.descendHomotopy (y₀ := B.pt)
    { toFun := fun p ↦ H p.2.1 (p.1, p.2.2)
      continuous_toFun := ?_
      map_zero_left := fun p ↦ (H p.1).apply_zero p.2
      map_one_left := fun p ↦ (H p.1).apply_one p.2
      prop' := fun t a p ↦ (H p.1).map_smul t a p.2 } B.smul_pt ?_ (map f).2 (map g).2,
    fun _ ↦ rfl⟩
  · have h1 : Continuous fun q : Σ j, X j × I ↦ H q.1 (q.2.2, q.2.1) :=
      continuous_sigma fun j ↦ (H j).continuous.comp continuous_swap
    exact h1.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)
  · rintro t ⟨j, x⟩ hx
    obtain rfl : x = (X j).pt := hx
    exact hH j t

open scoped Classical in
variable (X) in
/-- **The retraction** of `⋁ X_j` onto the subwedge of the `X_j` with `j ∈ F`. -/
def finiteRetract (F : Finset J) : wedge X ⟶ wedge X :=
  wedgeDesc fun j ↦ if j ∈ F then wedgeIncl X j else constHom _ _

theorem wedgeIncl_comp_finiteRetract_of_mem {F : Finset J} {j : J} (h : j ∈ F) :
    wedgeIncl X j ≫ finiteRetract X F = wedgeIncl X j :=
  (wedgeIncl_comp_wedgeDesc _ j).trans (ite_eq_left h)

theorem wedgeIncl_comp_finiteRetract_of_notMem {F : Finset J} {j : J} (h : j ∉ F) :
    wedgeIncl X j ≫ finiteRetract X F = constHom _ _ :=
  (wedgeIncl_comp_wedgeDesc _ j).trans (ite_eq_right h)

open scoped Classical in
variable (X) in
/-- The projection `⋁ X_j → X_k`. -/
def wedgeProj (k : J) : wedge X ⟶ X k :=
  wedgeDesc fun j ↦ if h : j = k then eqToHom (congrArg X h) else constHom _ _

theorem wedgeIncl_comp_wedgeProj_self (k : J) : wedgeIncl X k ≫ wedgeProj X k = 𝟙 _ :=
  (wedgeIncl_comp_wedgeDesc _ k).trans (dite_eq_left rfl)

theorem wedgeIncl_comp_wedgeProj_of_ne {j k : J} (h : j ≠ k) :
    wedgeIncl X j ≫ wedgeProj X k = constHom _ _ :=
  (wedgeIncl_comp_wedgeDesc _ j).trans (dite_eq_right h)

/-- The retractions for `F` and `F ∪ {j}` are homotopic as maps to the cone of `X_j → ⋁ X_j`. -/
theorem finiteRetract_insert_homotopic [DecidableEq J] (F : Finset J) (j : J) :
    Homotopic (finiteRetract X F ≫ coneIncl (wedgeIncl X j))
      (finiteRetract X (insert j F) ≫ coneIncl (wedgeIncl X j)) := by
  refine wedge_homotopic fun k ↦ ?_
  rw [← Category.assoc, ← Category.assoc]
  by_cases hk : k = j
  · subst hk
    rw [wedgeIncl_comp_finiteRetract_of_mem (Finset.mem_insert_self _ _)]
    have h1 : Homotopic (wedgeIncl X k ≫ coneIncl (wedgeIncl X k)) (constHom _ _) :=
      MappingCone.incl_comp_homotopic (X k).smul_pt (map (wedgeIncl X k))
    by_cases hF : k ∈ F
    · rw [wedgeIncl_comp_finiteRetract_of_mem hF]
      exact .refl _
    · rw [wedgeIncl_comp_finiteRetract_of_notMem hF]
      have h2 : constHom (X k) (wedge X) ≫ coneIncl (wedgeIncl X k) = constHom _ _ :=
        hom_ext_apply fun _ ↦ (map (coneIncl (wedgeIncl X k))).2
      rw [h2]
      exact h1.symm
  · by_cases hF : k ∈ F
    · rw [wedgeIncl_comp_finiteRetract_of_mem hF,
        wedgeIncl_comp_finiteRetract_of_mem (Finset.mem_insert_of_mem hF)]
      exact .refl _
    · rw [wedgeIncl_comp_finiteRetract_of_notMem hF,
        wedgeIncl_comp_finiteRetract_of_notMem fun h ↦ (Finset.mem_insert.1 h).elim hk hF]
      exact .refl _

theorem constHom_comp {X Y Z : PointedGSpace.{u} G} (f : Y ⟶ Z) :
    constHom X Y ≫ f = constHom X Z := hom_ext_apply fun _ ↦ (map f).2

theorem finiteRetract_empty : finiteRetract X ∅ = constHom _ _ :=
  wedge_hom_ext fun _ ↦ (wedgeIncl_comp_finiteRetract_of_notMem (Finset.notMem_empty _)).trans
    (hom_ext_apply fun _ ↦ rfl)

theorem finiteRetract_comp_wedgeProj {F : Finset J} {j : J} (h : j ∉ F) :
    finiteRetract X F ≫ wedgeProj X j = constHom _ _ := by
  refine wedge_hom_ext fun k ↦ ?_
  rw [← Category.assoc]
  refine Eq.trans ?_ (hom_ext_apply fun _ ↦ rfl : constHom (X k) (X j) = _)
  by_cases hF : k ∈ F
  · rw [wedgeIncl_comp_finiteRetract_of_mem hF]
    exact wedgeIncl_comp_wedgeProj_of_ne fun hk ↦ h (hk ▸ hF)
  · rw [wedgeIncl_comp_finiteRetract_of_notMem hF, constHom_comp]

theorem finiteRetract_comp_wedgeProj_of_mem {F : Finset J} {j : J} (h : j ∈ F) :
    finiteRetract X F ≫ wedgeProj X j = wedgeProj X j := by
  refine wedge_hom_ext fun k ↦ ?_
  rw [← Category.assoc]
  by_cases hF : k ∈ F
  · rw [wedgeIncl_comp_finiteRetract_of_mem hF]
  · rw [wedgeIncl_comp_finiteRetract_of_notMem hF, constHom_comp]
    exact (wedgeIncl_comp_wedgeProj_of_ne fun hk : k = j ↦ hF (hk.symm ▸ h)).symm

end PointedGSpace

/-! ### A criterion for additivity -/

/-- **A criterion for additivity**: a stable equivariant homology theory is additive if each element
of the group of a wedge is fixed by the map which is induced by the retraction onto a finite
subwedge. -/
theorem StableHomologyTheory.isAdditive_of_finiteRetract {G : Type u} [Group G] [Finite G]
    {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A]
    (T : StableHomologyTheory.{u, u, w} C A) (hP : ContainsPoints C)
    (hcone : ∀ {X Y : PointedGSpace.{u} G} (f : X ⟶ Y), C X → C Y → C (cone f))
    (h : ∀ (a : A) (J : Type u) (X : J → C.FullSubcategory) (hX : C (wedge fun j ↦ (X j).obj))
      (z : (T.h a).obj ⟨_, hX⟩), ∃ F : Finset J, (T.h a).map
        (ObjectProperty.homMk (finiteRetract (fun j ↦ (X j).obj) F) :
          (⟨_, hX⟩ : C.FullSubcategory) ⟶ ⟨_, hX⟩) z = z) : T.IsAdditive := by
  classical
  intro a J X hX
  let W : C.FullSubcategory := ⟨_, hX⟩
  let i : ∀ j, X j ⟶ W := fun j ↦ ObjectProperty.homMk (wedgeIncl (fun j ↦ (X j).obj) j)
  let p : ∀ j, W ⟶ X j := fun j ↦ ObjectProperty.homMk (wedgeProj (fun j ↦ (X j).obj) j)
  let r : Finset J → (W ⟶ W) := fun F ↦
    ObjectProperty.homMk (finiteRetract (fun j ↦ (X j).obj) F)
  have hz : ∀ {Y Z : C.FullSubcategory} (f : Y ⟶ Z) (y : (T.h a).obj Y),
      f.hom = constHom _ _ → (T.h a).map f y = 0 := fun f y hf ↦ by
    rw [T.map_eq_zero_of_homotopic_const hP a f (hf ▸ .refl _)]
    rfl
  have hip : ∀ j, i j ≫ p j = 𝟙 _ := fun j ↦
    ObjectProperty.hom_ext _ (wedgeIncl_comp_wedgeProj_self (X := fun j ↦ (X j).obj) j)
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ DFinsupp.ext fun j ↦ ?_
    have h1 : ∀ x, (T.h a).map (p j) (DirectSum.toAddMonoid
        (β := fun j ↦ (T.h a).obj (X j)) (fun j ↦ ((T.h a).map (i j)).hom) x) = x j := by
      intro x
      induction x using DirectSum.induction_on with
      | zero =>
        rw [map_zero]
        exact map_zero ((T.h a).map (p j)).hom
      | of k y =>
        rw [DirectSum.toAddMonoid_of]
        refine (map_comp_apply a (i k) (p j) y).symm.trans ?_
        by_cases hk : k = j
        · subst hk
          rw [hip, map_id_apply, DirectSum.of_eq_same]
        · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hk)]
          exact hz _ y (wedgeIncl_comp_wedgeProj_of_ne (X := fun j ↦ (X j).obj) hk)
      | add y y' h h' =>
        rw [map_add]
        exact (map_add ((T.h a).map (p j)).hom _ _).trans (congrArg₂ (· + ·) h h')
    exact (h1 x).symm.trans ((congrArg _ hx).trans (map_zero ((T.h a).map (p j)).hom))
  · intro z
    obtain ⟨F, hF⟩ := h a J X hX z
    have h1 : ∀ F : Finset J, (T.h a).map (r F) z ∈ (DirectSum.toAddMonoid
        (β := fun j ↦ (T.h a).obj (X j)) fun j ↦ ((T.h a).map (i j)).hom).range := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        rw [hz (r ∅) z finiteRetract_empty]
        exact zero_mem _
      | insert j F hj ih =>
        have h2 := (T.isHalfExact hP a).map_eq_add (i j) (p j)
          (hcone _ (X j).property hX) (hip j) (r F) (r (insert j F))
          (by
            change Homotopic (finiteRetract (fun j ↦ (X j).obj) F ≫ wedgeProj _ j) _
            rw [finiteRetract_comp_wedgeProj hj]
            exact .refl _)
          (ObjectProperty.hom_ext _ (finiteRetract_comp_wedgeProj_of_mem
            (Finset.mem_insert_self j F)))
          (finiteRetract_insert_homotopic F j)
        rw [h2]
        refine add_mem ih ⟨DirectSum.of (fun j ↦ (T.h a).obj (X j)) j ((T.h a).map (p j) z), ?_⟩
        rw [DirectSum.toAddMonoid_of]
        exact (map_comp_apply a (p j) (i j) z).symm
    exact hF ▸ h1 F

end TopComb
