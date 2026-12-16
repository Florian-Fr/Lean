module

public import TopComb.Index.GroupGenus
public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy

@[expose] public section

/-!
# Genus one and maps to the discrete group

An action has genus at most one exactly when there is a continuous equivariant map to the
discrete group acting on itself by left multiplication. One open slice gives the map by
recording which translate contains the point; the fibers of that map are open translates
of the slice. Conversely, the inverse image of the identity is an open slice.

For a nonempty space, the upper bound is equivalent to genus exactly one. The predicate form
also includes the empty space. The pullback and numerical monotonicity statements are provided
for bundled `EquivariantMap`s.

Applied to the invariant subspaces `G • V` of the slices, the one-set case gives Definition 2.1
of Blagojević–Karasev, arXiv:1211.5003, as printed (`genusLE_iff_exists_invariant_cover`):
`X` is covered by `n` open invariant subsets, each with an equivariant map to `G`. The genus is
due to A. S. Schwarz, *The genus of a fiber space*, Amer. Math. Soc. Transl. (2) 55 (1966).
-/

noncomputable section

open Set Topology

namespace TopComb.GroupGenus

variable {G : Type*} [Group G]
variable {X : Type*} [TopologicalSpace X] [MulAction G X]
variable {Y : Type*} [TopologicalSpace Y] [MulAction G Y]

/-- A bundled continuous equivariant map pulls back an open-slice genus bound. -/
theorem GenusLE.of_map {n : ℕ} (h : GenusLE G Y n) (f : EquivariantMap G X Y) :
    GenusLE G X n :=
  h.pullback f.toContinuousMap f.map_smul'

/-- Schwarz's genus is monotone under bundled continuous equivariant maps (Schwarz; stated after
Lemma 2.3 of arXiv:1211.5003). -/
theorem genus_le_of_map (f : EquivariantMap G X Y) : genus G X ≤ genus G Y :=
  genus_mono f.toContinuousMap f.map_smul'

/-- Bundled equivariant homeomorphisms preserve genus. -/
theorem genus_eq_of_equivariantHomeomorph (e : EquivariantHomeomorph G X Y) :
    genus G X = genus G Y :=
  genus_eq_of_homeomorph_of_smul e.toHomeomorph e.map_smul'

variable [TopologicalSpace G] [DiscreteTopology G] [ContinuousConstSMul G X]

/-- The one-set case of Definition 2.1 of arXiv:1211.5003: genus at most one is equivalent
to a continuous map to the discrete group intertwining the action with left multiplication. -/
theorem genusLE_one_iff_exists_map :
    GenusLE G X 1 ↔ ∃ f : C(X, G), ∀ (g : G) (x : X), f (g • x) = g * f x := by
  classical
  constructor
  · rintro ⟨V, hs, hc⟩
    have ho := fun i => (hs i).1
    have hd := fun i => (hs i).2
    have hcover : ∀ x, ∃ g : G, g • x ∈ V 0 := by
      intro x
      obtain ⟨i, g, hx⟩ := hc x
      exact ⟨g, Subsingleton.elim i (0 : Fin 1) ▸ hx⟩
    choose a ha using hcover
    have huniq (x : X) {s t : G} (hs : s • x ∈ V 0) (ht : t • x ∈ V 0) : s = t := by
      apply mul_inv_eq_one.mp
      exact hd 0 (s * t⁻¹) (t • x) ht (by simpa [mul_smul] using hs)
    let f : X → G := fun x => (a x)⁻¹
    have hiff (g : G) (x : X) : f x = g ↔ g⁻¹ • x ∈ V 0 := by
      constructor
      · rintro rfl
        simpa only [f, inv_inv] using ha x
      · intro hx
        dsimp only [f]
        rw [huniq x (ha x) hx, inv_inv]
    have hcont : Continuous f := by
      apply continuous_def.mpr
      intro U _
      have heq : f ⁻¹' U = ⋃ g ∈ U, (fun x : X => g⁻¹ • x) ⁻¹' V 0 := by
        ext x
        simp only [mem_preimage, mem_iUnion]
        constructor
        · intro hx
          exact ⟨f x, hx, (hiff (f x) x).mp rfl⟩
        · rintro ⟨g, hg, hx⟩
          rwa [(hiff g x).mpr hx]
      rw [heq]
      exact isOpen_iUnion fun g => isOpen_iUnion fun _ =>
        (ho 0).preimage (continuous_const_smul g⁻¹)
    refine ⟨⟨f, hcont⟩, fun g x => ?_⟩
    change f (g • x) = g * f x
    apply (hiff (g * f x) (g • x)).mpr
    simpa [mul_inv_rev, mul_smul] using (hiff (f x) x).mp rfl
  · rintro ⟨f, hf⟩
    refine ⟨fun _ => {x | f x = 1}, fun _ => ⟨?_, fun g x hx hgx => ?_⟩, fun x => ?_⟩
    · exact (isOpen_discrete ({1} : Set G)).preimage f.continuous
    · change f x = 1 at hx
      change f (g • x) = 1 at hgx
      simpa only [hf, hx, mul_one] using hgx
    · refine ⟨0, (f x)⁻¹, ?_⟩
      change f ((f x)⁻¹ • x) = 1
      rw [hf, inv_mul_cancel]

/-- Numerical form of the one-slice characterization. -/
theorem genus_le_one_iff_exists_map :
    genus G X ≤ 1 ↔ ∃ f : C(X, G), ∀ (g : G) (x : X), f (g • x) = g * f x := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, genus_le_iff, genusLE_one_iff_exists_map]

/-- A nonempty space has genus one exactly when it maps equivariantly to the discrete group:
the one-set case of Definition 2.1 of arXiv:1211.5003. -/
theorem genus_eq_one_iff_exists_map [Nonempty X] :
    genus G X = 1 ↔ ∃ f : C(X, G), ∀ (g : G) (x : X), f (g • x) = g * f x := by
  rw [← genus_le_one_iff_exists_map]
  exact ⟨fun h => h.le, fun h => le_antisymm h (one_le_genus_iff.mpr inferInstance)⟩

/-- The one-slice characterization using bundled continuous equivariant maps. -/
theorem genusLE_one_iff_exists_equivariantMap :
    GenusLE G X 1 ↔ Nonempty (EquivariantMap G X G) := by
  rw [genusLE_one_iff_exists_map]
  exact ⟨fun ⟨f, hf⟩ => ⟨⟨f, hf⟩⟩, fun ⟨f⟩ => ⟨f.toContinuousMap, f.map_smul'⟩⟩

/-- A numerical genus bound of one is equivalent to a bundled map to the discrete group. -/
theorem genus_le_one_iff_exists_equivariantMap :
    genus G X ≤ 1 ↔ Nonempty (EquivariantMap G X G) := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, genus_le_iff,
    genusLE_one_iff_exists_equivariantMap]

/-- For a nonempty space, genus one is equivalent to a bundled map to the discrete group. -/
theorem genus_eq_one_iff_exists_equivariantMap [Nonempty X] :
    genus G X = 1 ↔ Nonempty (EquivariantMap G X G) := by
  rw [genus_eq_one_iff_exists_map]
  exact ⟨fun ⟨f, hf⟩ => ⟨⟨f, hf⟩⟩, fun ⟨f⟩ => ⟨f.toContinuousMap, f.map_smul'⟩⟩

variable (G) in
/-- A discrete group acting on itself by left multiplication has genus one. -/
theorem genus_self_eq_one : genus G G = 1 := by
  let : ContinuousConstSMul G G := ⟨fun _ => continuous_of_discreteTopology⟩
  exact genus_eq_one_iff_exists_map.mpr ⟨ContinuousMap.id G, fun _ _ => rfl⟩

/-- Definition 2.1 of arXiv:1211.5003 as printed: `GenusLE G X n` holds exactly when `X` is
covered by `n` open `G`-invariant subsets, each with a continuous equivariant map to the discrete
group `G`. The invariant sets are the saturations `G • V i` of the slices; conversely, a slice is
the fiber over the identity of a map to `G`. -/
theorem genusLE_iff_exists_invariant_cover {n : ℕ} :
    GenusLE G X n ↔ ∃ U : Fin n → SubMulAction G X, (∀ i, IsOpen (U i : Set X)) ∧
      (∀ x, ∃ i, x ∈ U i) ∧ ∀ i, Nonempty (EquivariantMap G (U i) G) := by
  classical
  constructor
  · rintro ⟨V, hs, hc⟩
    let U : Fin n → SubMulAction G X := fun i =>
      { carrier := {x | ∃ g : G, g • x ∈ V i}
        smul_mem' := fun k x ⟨g, hg⟩ => ⟨g * k⁻¹, by simpa [smul_smul] using hg⟩ }
    refine ⟨U, fun i => ?_, fun x => ?_, fun i => ?_⟩
    · have heq : (U i : Set X) = ⋃ g : G, (fun x : X => g • x) ⁻¹' V i := by
        ext x
        simp only [mem_iUnion, mem_preimage]
        exact Iff.rfl
      rw [heq]
      exact isOpen_iUnion fun g => (hs i).1.preimage (continuous_const_smul g)
    · obtain ⟨i, g, hg⟩ := hc x
      exact ⟨i, g, hg⟩
    · let : ContinuousConstSMul G (U i) :=
        ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
      refine genusLE_one_iff_exists_equivariantMap.mp
        ⟨fun _ => {x | (x : X) ∈ V i}, fun _ => ⟨(hs i).1.preimage continuous_subtype_val,
          fun g x hx hgx => (hs i).2 g x hx hgx⟩, fun x => ?_⟩
      obtain ⟨g, hg⟩ := x.2
      exact ⟨0, g, hg⟩
  · rintro ⟨U, ho, hc, hf⟩
    let f := fun i => (hf i).some
    refine ⟨fun i => Subtype.val '' ((f i) ⁻¹' {1}), fun i => ⟨?_, ?_⟩, fun x => ?_⟩
    · exact (ho i).isOpenMap_subtype_val _
        ((isOpen_discrete ({1} : Set G)).preimage (f i).continuous)
    · rintro g x ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
      have hz' : z = g • y := Subtype.ext hzy
      subst hz'
      simp only [mem_preimage, mem_singleton_iff] at hy hz
      simpa only [(f i).map_smul, hy, smul_eq_mul, mul_one] using hz
    · obtain ⟨i, hx⟩ := hc x
      let y : U i := ⟨x, hx⟩
      refine ⟨i, (f i y)⁻¹, (f i y)⁻¹ • y, ?_, rfl⟩
      simp only [mem_preimage, mem_singleton_iff]
      rw [(f i).map_smul, smul_eq_mul, inv_mul_cancel]

end TopComb.GroupGenus
