module

public import TopComb.EquivariantHomotopy.IndexedSpectra.SpectrumTheories
public import TopComb.EquivariantHomotopy.PairTheories.UnstableAdditivity
public import TopComb.EquivariantHomotopy.StableTheories.StableHomotopyWedges

/-!
# The homology theory of a spectrum is additive

Let `E` be a homotopy spectrum and `K` a compact pointed `G`-space. The homology theory
`Y ↦ χ_nᴳ(K; Y)` of `E` takes arbitrary wedges to direct sums
(`TopComb.HomotopySpectrum.isAdditive_homology`; T. tom Dieck, *Transformation Groups*, de Gruyter,
1987, p. 146). No condition on the spaces `E(V)` is needed: a map of a compact space to `B ∧ ⋁ X_j`,
for an arbitrary pointed space `B`, is homotopic to a map into the subspace `B ∧ ⋁_F X_j` of a
finite subwedge (`TopComb.IsWedgeTopology.exists_finite_smash`).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory

universe v u u₁ u₂

namespace TopComb

/-! ### Compact subsets of `B ∧ ⋁ X_j` -/

/-- **Finite support**: let `Y` be the wedge of the spaces `X_j`, with retractions `r_j` onto the
summands, `B` a pointed space and `f` a map of a compact space to `B ∧ Y`. For all but finitely many
`j` the points `b ∧ x` of the image with `x ∈ X_j` lie in every neighbourhood of the base point. -/
theorem IsWedgeTopology.exists_finite_smash {J : Type*} {X : J → Type*}
    [∀ j, TopologicalSpace (X j)] {Y : Type*} [TopologicalSpace Y] {i : ∀ j, X j → Y} {y₀ : Y}
    (h : IsWedgeTopology i y₀) (r : J → Y → Y) (hr : ∀ j x, r j (i j x) = i j x)
    (hr' : ∀ j k x, k ≠ j → r j (i k x) = y₀) (hr₀ : ∀ j, r j y₀ = y₀)
    {G B : Type*} [Group G] [MulAction G Y] [MulAction G B] [TopologicalSpace B] {b₀ : B}
    {hb₀ : ∀ g : G, g • b₀ = b₀} {hy₀ : ∀ g : G, g • y₀ = y₀} {K : Type*} [TopologicalSpace K]
    [CompactSpace K] {f : K → Smash hb₀ hy₀} (hf : Continuous f) :
    ∃ F : Finset J, ∀ j ∉ F, ∀ k b x, Smash.mk b (i j x) = f k → f k ⤳ Smash.base := by
  classical
  let S : Set J := {j | ∃ k b x, Smash.mk b (i j x) = f k ∧ ¬ f k ⤳ Smash.base}
  have hS : ∀ j : S, ∃ (O : Set B) (U : Set Y) (k : K) (b : B) (x : X j), IsOpen O ∧ IsOpen U ∧
      b₀ ∈ O ∧ y₀ ∈ U ∧ b ∉ O ∧ i j x ∉ U ∧ Smash.mk b (i j x) = f k := by
    rintro ⟨j, k, b, x, h1, h2⟩
    have h3 : ¬ b ⤳ b₀ := fun h3 ↦ h2 (by
      have h4 : (b, i j x) ⤳ (b₀, i j x) := h3.prod specializes_rfl
      have h5 := h4.map (Collapse.continuous_mk (E := wedgeSubMulAction hb₀ hy₀))
      rw [← h1]
      exact h5.trans (specializes_of_eq (Smash.mk_left (hx₀ := hb₀) (hy₀ := hy₀) (i j x))))
    have h4 : ¬ i j x ⤳ y₀ := fun h3 ↦ h2 (by
      have h4 : (b, i j x) ⤳ (b, y₀) := specializes_rfl.prod h3
      have h5 := h4.map (Collapse.continuous_mk (E := wedgeSubMulAction hb₀ hy₀))
      rw [← h1]
      exact h5.trans (specializes_of_eq (Smash.mk_right (hx₀ := hb₀) (hy₀ := hy₀) b)))
    rw [specializes_iff_forall_open] at h3 h4
    push Not at h3 h4
    obtain ⟨O, hO, h5, h6⟩ := h3
    obtain ⟨U, hU, h7, h8⟩ := h4
    exact ⟨O, U, k, b, x, hO, hU, h5, h7, h6, h8, h1⟩
  choose O U κ β ξ hO hU hO₀ hU₀ hβ hξ hκ using hS
  -- the points of `Y` whose components with index outside of `F` lie in the sets `U_j`
  let W : Set J → Set Y := fun F ↦ {y | ∀ j : S, (j : J) ∉ F → r j y ∈ U j}
  have hWi : ∀ F k x, (∀ hk : k ∈ S, k ∉ F → i k x ∈ U ⟨k, hk⟩) → i k x ∈ W F := by
    intro F k x hx j hj
    by_cases hjk : k = j
    · subst hjk
      rw [hr]
      exact hx j.2 hj
    · rw [hr' _ _ _ hjk]
      exact hU₀ j
  have hW₀ : ∀ F, y₀ ∈ W F := fun F j _ ↦ by rw [hr₀]; exact hU₀ j
  have hWopen : ∀ F, IsOpen (W F) := fun F ↦ by
    refine h.isOpen _ fun k ↦ ?_
    by_cases hk : ∃ hk : k ∈ S, k ∉ F
    · obtain ⟨hk, hkF⟩ := hk
      convert (hU ⟨k, hk⟩).preimage (h.continuous k) using 1
      ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ hWi F k x fun _ _ ↦ hx⟩
      have h1 : r k (i k x) ∈ U ⟨k, hk⟩ := hx ⟨k, hk⟩ hkF
      rwa [hr] at h1
    · convert isOpen_univ using 1
      exact eq_univ_of_forall fun x ↦ hWi F k x fun h1 h2 ↦ absurd ⟨h1, h2⟩ hk
  let O' : J → Set B := fun j ↦ if hj : j ∈ S then O ⟨j, hj⟩ else univ
  have hO' : ∀ j, IsOpen (O' j) ∧ b₀ ∈ O' j := fun j ↦ by
    by_cases hj : j ∈ S
    · rw [show O' j = O ⟨j, hj⟩ from dite_eq_left hj]
      exact ⟨hO _, hO₀ _⟩
    · rw [show O' j = univ from dite_eq_right hj]
      exact ⟨isOpen_univ, mem_univ _⟩
  let V : Set J → Set (B × Y) := fun F ↦
    (univ ×ˢ W F) ∪ ⋃ j, O' j ×ˢ W (insert j F)
  have hVopen : ∀ F, IsOpen (V F) := fun F ↦ (isOpen_univ.prod (hWopen F)).union
    (isOpen_iUnion fun j ↦ (hO' j).1.prod (hWopen _))
  let V' : Finset J → Set (Smash hb₀ hy₀) := fun F ↦ (fun p : B × Y ↦ Smash.mk p.1 p.2) '' V F
  have hV'open : ∀ F, IsOpen (V' F) := fun F ↦ Smash.isOpen_image_mk (hVopen F) (.inl fun p hp ↦ by
    rcases hp with hp | hp
    · rcases h.exists_eq p.2 with h1 | ⟨j, x, h1⟩
      · exact .inl ⟨mem_univ _, h1 ▸ hW₀ _⟩
      · refine .inr (mem_iUnion.2 ⟨j, hp ▸ (hO' j).2, ?_⟩)
        rw [← h1]
        exact hWi _ j x fun _ h2 ↦ absurd (mem_insert j _) h2
    · exact .inl ⟨mem_univ _, hp ▸ hW₀ _⟩)
  have hmono : ∀ {F F' : Set J}, F ⊆ F' → W F ⊆ W F' := fun h1 y hy j hj ↦ hy j fun h2 ↦ hj (h1 h2)
  have hVmono : ∀ {F F' : Finset J}, F ⊆ F' → V' F ⊆ V' F' := fun h1 ↦ image_mono
    (union_subset_union (prod_mono subset_rfl (hmono h1)) (iUnion_mono fun j ↦
      prod_mono subset_rfl (hmono (insert_subset_insert h1))))
  have hcov : range f ⊆ ⋃ F, V' F := fun z _ ↦ by
    induction z using Smash.mk_induction with
    | h b y =>
      rcases h.exists_eq y with rfl | ⟨k, x, rfl⟩
      · exact mem_iUnion.2 ⟨∅, (b, y), .inl ⟨mem_univ _, hW₀ _⟩, rfl⟩
      · exact mem_iUnion.2 ⟨{k}, (b, i k x), .inl ⟨mem_univ _, hWi _ k x fun _ h2 ↦
          absurd (by simp) h2⟩, rfl⟩
  obtain ⟨F, hF⟩ := (isCompact_range hf).elim_directed_cover V' hV'open hcov fun F F' ↦
    ⟨F ∪ F', hVmono Finset.subset_union_left, hVmono Finset.subset_union_right⟩
  refine ⟨F, fun j hj k b x hx ↦ by_contra fun hk ↦ ?_⟩
  let s : S := ⟨j, k, b, x, hx, hk⟩
  have hsW : ∀ F' : Set J, (j : J) ∉ F' → i j (ξ s) ∉ W F' := fun F' h1 h2 ↦ by
    have h3 : r j (i j (ξ s)) ∈ U s := h2 s h1
    rw [hr] at h3
    exact hξ s h3
  obtain ⟨q, hq, hq'⟩ := hF ⟨κ s, rfl⟩
  -- the point `β ∧ ξ` is not in the wedge, so it determines its representative
  have hq2 : q = (β s, i j (ξ s)) := by
    rcases (Smash.isCollapse_mk hb₀ hy₀).eq_of_map_eq q (β s, i j (ξ s)) (hq'.trans (hκ s).symm)
      with h1 | ⟨-, h1 | h1⟩
    · exact h1
    · exact absurd ((congrArg (· ∈ O s) h1).mpr (hO₀ s)) (hβ s)
    · exact absurd ((congrArg (· ∈ U s) h1).mpr (hU₀ s)) (hξ s)
  subst hq2
  rcases hq with hq | hq
  · exact hsW _ (by simpa using hj) hq.2
  · obtain ⟨l, h1, h2⟩ := mem_iUnion.1 hq
    by_cases hl : j = l
    · subst hl
      have h3 : O' j = O s := dite_eq_left s.2
      exact hβ s (h3 ▸ h1)
    · exact hsW _ (by simpa using ⟨hl, hj⟩) h2

/-! ### Additivity -/

namespace HomotopySpectrum

open PointedGSpace ComplexRep

open scoped PointedGSpace.HoMap

open PointedGSpace.HoMap

variable {G : Type v} [Group G] {E : HomotopySpectrum.{v, u} G}

/-- An element of `χ₀ᴳ(K; Y)`, `K` compact and `Y` the wedge of the spaces `X_j`, is fixed by the
retraction onto a finite subwedge. -/
theorem exists_mapHom_eq (K : PointedGSpace.{u₁} G) [CompactSpace K] {J : Type*}
    {X : J → PointedGSpace.{u₂} G} {Y : PointedGSpace.{u₂} G} {i : ∀ j, X j ⟶ Y}
    (h : IsWedgeTopology (fun j ↦ (map (i j)).1) Y.pt) (R : Finset J → (Y ⟶ Y))
    (hR : ∀ F, ∀ j ∈ F, i j ≫ R F = i j) (hR' : ∀ F, ∀ j ∉ F, i j ≫ R F = constHom _ _)
    (z : E.Classes K Y) : ∃ F : Finset J, mapHom (HoMap.id K) (of (map (R F))) z = z := by
  obtain ⟨V, c, rfl⟩ := exists_rep_eq z
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  have hK : CompactSpace (susp V K) := compactSpace_repSuspension V K.smul_pt
  have happ : ∀ {F j}, j ∈ F → ∀ x, (map (R F)).1 ((map (i j)).1 x) = (map (i j)).1 x :=
    fun {F j} hj x ↦ congrArg (fun k ↦ (map k).1 x) (hR F j hj)
  have happ' : ∀ {F j}, j ∉ F → ∀ x, (map (R F)).1 ((map (i j)).1 x) = Y.pt :=
    fun {F j} hj x ↦ congrArg (fun k ↦ (map k).1 x) (hR' F j hj)
  obtain ⟨F, hF⟩ := h.exists_finite_smash (fun j ↦ (map (R {j})).1)
    (fun j x ↦ happ (Finset.mem_singleton_self j) x)
    (fun j k x hk ↦ happ' (fun h ↦ hk (Finset.mem_singleton.1 h)) x)
    (fun j ↦ (map (R {j})).2)
    (hb₀ := (E.space V).smul_pt) (hy₀ := Y.smul_pt) (f := f.1) f.1.continuous
  have hs : ∀ y, f.1 y ⤳ ((mapRight (E.space V) (map (R F))).comp f).1 y := fun y ↦ by
    change f.1 y ⤳ (mapRight (E.space V) (map (R F))).1 (f.1 y)
    obtain ⟨⟨b, x⟩, hbx⟩ : ∃ p : E.space V × Y, smk p.1 p.2 = f.1 y := by
      generalize f.1 y = z
      induction z using Smash.mk_induction with
      | h b x => exact ⟨(b, x), rfl⟩
    rw [← hbx, mapRight_smk]
    rcases h.exists_eq x with rfl | ⟨j, x, rfl⟩
    · rw [(map (R F)).2]
    · by_cases hj : j ∈ F
      · rw [happ hj]
      · rw [happ' hj]
        have h1 := hF j hj y b x hbx
        rw [← hbx] at h1
        exact h1.trans (specializes_of_eq (Smash.mk_right b).symm)
  refine ⟨F, (mapHom_rep _ _ _).trans (congrArg rep ?_)⟩
  refine (congrArg (fun c ↦ hoRight (E.space V) (of (map (R F))) ⊚ of f ⊚ c) hoRight_id).trans ?_
  refine (congrArg (hoRight (E.space V) (of (map (R F))) ⊚ ·) (comp_id (of f))).trans ?_
  exact (Quotient.sound (PointedEquivariantHomotopic.of_specializes hs)).symm

/-- The groups `χ_nᴳ(K; ⋁ X_j)`, `K` compact: each element is fixed by the retraction onto a finite
subwedge. -/
theorem exists_gradedMap_finiteRetract_eq (K : PointedGSpace.{u₁} G) [CompactSpace K] {J : Type u₂}
    (X : J → PointedGSpace.{u₂} G) (n : ℤ) (z : E.Graded K (wedge X) n) :
    ∃ F : Finset J, gradedMap (HoMap.id K) (of (map (finiteRetract X F))) n z = z :=
  match n with
  | .ofNat 0 => exists_mapHom_eq K isWedgeTopology_wedge (finiteRetract X)
      (fun _ _ ↦ wedgeIncl_comp_finiteRetract_of_mem)
      (fun _ _ ↦ wedgeIncl_comp_finiteRetract_of_notMem) z
  | .ofNat (n + 1) => by
    have : CompactSpace (susp (TrivialRep G (n + 1)) K) :=
      compactSpace_repSuspension (TrivialRep G (n + 1)) K.smul_pt
    obtain ⟨F, hF⟩ := exists_mapHom_eq (susp (TrivialRep G (n + 1)) K) isWedgeTopology_wedge
      (finiteRetract X) (fun _ _ ↦ wedgeIncl_comp_finiteRetract_of_mem)
      (fun _ _ ↦ wedgeIncl_comp_finiteRetract_of_notMem) z
    exact ⟨F, (congrArg (fun α ↦ mapHom (E := E) α _ z) hoRight_id).trans hF⟩
  | .negSucc n => by
    let S := suspension (G := G) (TrivialRep G (n + 1))
    refine exists_mapHom_eq (i := fun j ↦ S.map (wedgeIncl X j)) K
      (isWedgeTopology_suspension isWedgeTopology_wedge (TrivialRep G (n + 1)))
      (fun F ↦ S.map (finiteRetract X F)) (fun F j hj ↦ ?_) (fun F j hj ↦ ?_) z
    · rw [← S.map_comp, wedgeIncl_comp_finiteRetract_of_mem hj]
    · rw [← S.map_comp, wedgeIncl_comp_finiteRetract_of_notMem hj]
      refine hom_ext_apply fun y ↦ ?_
      induction y using Smash.mk_induction with
      | h s x => exact Smash.mk_right s

/-- **The homology theory of a spectrum is additive** (T. tom Dieck, *Transformation Groups*,
p. 146): for a compact pointed `G`-space `K` the theory `Y ↦ χ_nᴳ(K; Y)` takes arbitrary wedges of
pointed `G`-spaces to direct sums. -/
theorem isAdditive_homology (E : HomotopySpectrum.{v, u} G)
    (C : ObjectProperty (PointedGSpace.{u₂} G)) (K : PointedGSpace.{u₁} G) [CompactSpace K] :
    (E.homology C K).IsAdditive := by
  have h1 : (E.homology ⊤ K).IsAdditive :=
    UnstableHomologyTheory.isAdditive_of_finiteRetract _ (fun _ _ ↦ trivial)
      (fun _ _ _ ↦ trivial) fun n J X _ z ↦
        exists_gradedMap_finiteRetract_eq K (fun j ↦ (X j).obj) n z
  exact fun n J X _ ↦ h1 n J (fun j ↦ ⟨(X j).obj, trivial⟩) trivial

end HomotopySpectrum

end TopComb
