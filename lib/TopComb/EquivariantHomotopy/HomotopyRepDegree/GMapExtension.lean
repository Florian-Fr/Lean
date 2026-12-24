module

public import TopComb.EquivariantHomotopy.HomotopyRepDegree.CoherentOrientation
public import TopComb.GCW.HopfTheorem.Extension
public import TopComb.GCW.HopfTheorem.WeylPair

/-!
# Extension of maps between homotopy representations

Let `X` and `Y` be homotopy representations of a finite group `G` with the same dimension function.
A `G`-map which is defined on the points of `X` with isotropy groups in a closed family extends to
`X`, because `dim X^H = n(H)` and `Y^H` is `(n(H) - 1)`-connected (T. tom Dieck, *Transformation
Groups*, pp. 127 and 173).

* `TopComb.HomotopyRep.Geometric.connected_fixedPoints`: the connectivity of the fixed sets;
* `TopComb.HomotopyRep.Geometric.restrict`: restriction to a subgroup;
* `TopComb.HomotopyRep.exists_gmap_extension`: the extension of `G`-maps;
* `TopComb.HomotopyRep.exists_gmap_top_equiv`: a `G`-map which is a homotopy equivalence on `X^G`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open ContinuousMap (HomotopyEquiv)
open TopComb.RelGCWComplex (isotropyIn)

namespace TopComb.HomotopyRep

open HomotopySphere ConeCohomology

variable {G X Y : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [MulAction G X] [TopologicalSpace Y] [MulAction G Y] {d : Subgroup G → ℕ}

/-- A homotopy `n`-sphere is `(n - 1)`-connected. -/
theorem _root_.TopComb.HomotopySphere.HasIndex.subsingleton_homotopyGroup {S : Type}
    [TopologicalSpace S] {n : ℕ} (h : HasIndex S (n + 1)) {k : ℕ} (hk : k < n) (y : S) :
    Subsingleton (HomotopyGroup (Fin k) S y) := by
  obtain ⟨e⟩ := h
  have := subsingleton_homotopyGroup_model n k hk (e.toFun y)
  exact (HomotopyGroup.equivOfHomotopyEquiv (N := Fin k) e y).injective.subsingleton

/-- If `n(H) = n`, the fixed set `X^H` is `(n - 1)`-connected. -/
theorem Geometric.connected_fixedPoints (h : Geometric X d) {H : Subgroup G} {n : ℕ}
    (hd : d H = n + 1) {k : ℕ} (hk : k < n) (y : fixedPoints H X) :
    Subsingleton (HomotopyGroup (Fin k) (fixedPoints H X) y) :=
  HasIndex.subsingleton_homotopyGroup (hd ▸ h.spheres H (isClosed_discrete _)) hk y

/-- If `n(H) ≥ 0`, the fixed set `X^H` is not empty. -/
theorem Geometric.nonempty_fixedPoints (h : Geometric X d) {H : Subgroup G} (hd : d H ≠ 0) :
    Nonempty (fixedPoints H X) := by
  by_contra hn
  rw [not_nonempty_iff] at hn
  exact hd ((h.spheres H (isClosed_discrete _)).zero_iff.mpr hn)

variable [Finite G]

omit [Finite G] in
/-- **Extension of `G`-maps** between homotopy representations with the same dimension function: a
`G`-map on `X(𝔉)`, for a closed family `𝔉`, extends to `X`. -/
theorem exists_gmap_extension (hX : Geometric X d) (hY : Geometric Y d) {𝔉 : Set (Subgroup G)}
    (h𝔉 : IsClosedFamily 𝔉) (κ : X → Y) (hκ : ContinuousOn κ (isotropyIn 𝔉))
    (hκG : ∀ (g : G), ∀ x ∈ isotropyIn (X := X) 𝔉, κ (g • x) = g • κ x) :
    ∃ f : GMap G X Y, ∀ x ∈ isotropyIn (X := X) 𝔉, f.1 x = κ x := by
  have := hX.continuous
  have := hY.continuous
  have := hX.toGeneralized.t2Space
  obtain ⟨K, -⟩ := hX.bounded
  have hA := K.isSubcomplex_of_isClosedFamily h𝔉
  have hm (m : ℕ) (j : hA.rel.cell m) : m < d (hA.rel.isotropy m j) := by
    by_contra h
    have h1 := hA.rel.charMap_center_mem m j
    refine h1.2 (.inr (K.skeletonLT_mono (not_lt.mp h) (hX.fixedPoints_subset K _ fun l => ?_)))
    exact (hA.rel.stabilizer_charMap_center m j).ge l.2
  obtain ⟨L, hLc, hLG, hL⟩ := hA.rel.exists_extend_of_connected
    (fun m j => hY.nonempty_fixedPoints (Nat.ne_zero_of_lt (hm m j)))
    (fun m j k hk y => by
      have h1 := hm m j
      exact hY.connected_fixedPoints (n := d (hA.rel.isotropy m j) - 1) (by omega)
        (by omega) y) κ hκ hκG
  exact ⟨⟨⟨L, continuousOn_univ.1 hLc⟩, fun g x => hLG g x (mem_univ x)⟩, hL⟩

omit [Finite G] in
/-- There is a `G`-map which restricts to a homotopy equivalence `X^G → Y^G`. -/
theorem exists_gmap_top_equiv (hX : Geometric X d) (hY : Geometric Y d) :
    ∃ (f : GMap G X Y) (e : HomotopyEquiv (fixedPoints (⊤ : Subgroup G) X)
      (fixedPoints (⊤ : Subgroup G) Y)), fixedPointsMap f.1 f.2 ⊤ = e.toFun := by
  classical
  have := hX.continuous
  have h𝔉 : IsClosedFamily ({⊤} : Set (Subgroup G)) := by
    constructor
    · rintro _ rfl g
      exact Subgroup.map_top_of_surjective _ (MulAut.conj g).surjective
    · rintro _ rfl L hL
      exact top_le_iff.mp hL
  have hi : isotropyIn (X := X) ({⊤} : Set (Subgroup G)) = fixedPoints (⊤ : Subgroup G) X := by
    rw [← isotropyIn_Ici, Ici_top]
  let e : HomotopyEquiv (fixedPoints (⊤ : Subgroup G) X) (fixedPoints (⊤ : Subgroup G) Y) :=
    (hX.spheres ⊤ (isClosed_discrete _)).some.trans
      (hY.spheres ⊤ (isClosed_discrete _)).some.symm
  by_cases hX0 : Nonempty X
  · have hne : Nonempty Y := by
      obtain ⟨x⟩ := hX0
      have h1 : d (⊥ : Subgroup G) ≠ 0 := fun h => by
        have := (hX.spheres ⊥ (isClosed_discrete _)).zero_iff.mp h
        exact this.false ⟨x, fun g => by rw [Subsingleton.elim g 1, one_smul]⟩
      exact (hY.nonempty_fixedPoints h1).map Subtype.val
    let κ : X → Y := fun x =>
      if hx : x ∈ fixedPoints (⊤ : Subgroup G) X then e ⟨x, hx⟩ else hne.some
    have hκ (x : fixedPoints (⊤ : Subgroup G) X) : κ x = e x := dite_eq_left x.2
    obtain ⟨f, hf⟩ := exists_gmap_extension hX hY h𝔉 κ (by
      rw [hi, continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp e.toFun.continuous).congr fun x => (hκ x).symm) (by
      intro g x hx
      rw [hi] at hx
      have h1 : g • x = x := hx ⟨g, Subgroup.mem_top g⟩
      rw [h1, hκ ⟨x, hx⟩]
      exact ((e ⟨x, hx⟩).2 ⟨g, Subgroup.mem_top g⟩).symm)
    refine ⟨f, e, ContinuousMap.ext fun x => Subtype.ext ?_⟩
    exact (hf x (hi.ge x.2)).trans (hκ x)
  · rw [not_nonempty_iff] at hX0
    exact ⟨⟨⟨isEmptyElim, continuous_of_const fun x => isEmptyElim x⟩, fun _ x => isEmptyElim x⟩,
      e, ContinuousMap.ext fun x => isEmptyElim x.1⟩

/-- **Restriction to a subgroup.** A homotopy representation of `G` is a homotopy representation of
each subgroup `S`, with the restricted dimension function. -/
theorem Geometric.restrict (h : Geometric X d) (S : Subgroup G) :
    Geometric (G := S) X (fun H => d (H.map S.subtype)) := by
  have := h.continuous
  have := h.toGeneralized.t2Space
  have he (H : Subgroup S) : fixedPoints (H.map S.subtype) X = fixedPoints H X := by
    ext x
    constructor
    · exact fun hx s => hx ⟨s.1, _, s.2, rfl⟩
    · rintro hx ⟨_, s, hs, rfl⟩
      exact hx ⟨s, hs⟩
  refine { continuous := inferInstance, bounded := ?_, orbitTypes := ?_, spheres := ?_,
           dimension := ?_ }
  · obtain ⟨K, n, hn⟩ := h.bounded
    exact ⟨K.restrict S, n, hn⟩
  · exact Set.toFinite _
  · intro H _
    have h1 := h.spheres (H.map S.subtype) (isClosed_discrete _)
    rwa [he] at h1
  · intro H _
    have h1 := h.dimension (H.map S.subtype) (isClosed_discrete _)
    rwa [he] at h1

end TopComb.HomotopyRep
