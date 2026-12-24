module

public import TopComb.EquivariantHomotopy.HomotopyRep.JoinRepresentation
public import TopComb.GCW.BorelCofibration
public import TopComb.GCW.HopfTheorem.Extension

/-!
# Extension of maps between unions of fixed sets

Let `X` be a `G`-complex for a finite group `G`. For a set `𝔉` of subgroups which contains with a
group all larger groups, the points with isotropy group in `𝔉` form a subcomplex of the underlying
CW complex. If a union `X(𝔊)` of fixed sets has dimension at most `m`, maps to an
`(m - 1)`-connected space extend from `X(𝔉)` to `X(𝔊)`. This replaces the exact cohomology
sequences in the proofs of tom Dieck, *Transformation Groups*, II(10.12) and (10.13), p. 171.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti unitInterval
open TopComb.RelGCWComplex (isotropyIn)

namespace TopComb.HomotopyRep

/-- The trivial action of the one-element group. -/
@[implicit_reducible]
def trivialAction (X : Type) : MulAction PUnit.{1} X where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

omit [TopologicalSpace X] in
/-- For an upward closed family `𝔉`, `X(𝔉)` is the union of the fixed sets `X^H`, `H ∈ 𝔉`. -/
theorem isotropyIn_eq_biUnion {𝔉 : Set (Subgroup G)} (h𝔉 : IsUpperSet 𝔉) :
    isotropyIn (X := X) 𝔉 = ⋃ H ∈ 𝔉, fixedPoints H X := by
  ext x
  rw [mem_iUnion₂]
  exact ⟨fun hx => ⟨_, hx, fun g => g.2⟩, fun ⟨H, hH, hx⟩ => h𝔉 (fun g hg => hx ⟨g, hg⟩) hH⟩

omit [TopologicalSpace X] in
/-- The fixed set `X^H` as a set of points with prescribed isotropy groups. -/
theorem isotropyIn_Ici (H : Subgroup G) : isotropyIn (X := X) (Ici H) = fixedPoints H X :=
  Set.ext fun _ => ⟨fun hx g => hx g.2, fun hx g hg => hx ⟨g, hg⟩⟩

variable [Finite G] [TopologicalSpace G] [DiscreteTopology G] [T2Space X] [ContinuousSMul G X]

omit [DiscreteTopology G] in
/-- For an upward closed family `𝔉`, the subspace `X(𝔉)` is closed. -/
theorem isClosed_isotropyIn {𝔉 : Set (Subgroup G)} (h𝔉 : IsUpperSet 𝔉) :
    IsClosed (isotropyIn (X := X) 𝔉) := by
  rw [isotropyIn_eq_biUnion h𝔉]
  exact (toFinite 𝔉).isClosed_biUnion fun H _ => isClosed_fixedPoints_of_subgroup H

/-- The underlying CW complex of a `G`-complex: unions of fixed sets are subcomplexes. -/
theorem exists_underlying (K : GCWComplex.{0, 0} G (univ : Set X)) :
    letI := trivialAction X
    ∃ L : GCWComplex.{0, 0} PUnit.{1} (univ : Set X), (∀ n, L.skeletonLT n = K.skeletonLT n) ∧
      ∀ 𝔉 : Set (Subgroup G), IsUpperSet 𝔉 → L.IsSubcomplex (isotropyIn (G := G) 𝔉) ∅ := by
  have hK := K.isCellularAction
  have hs := fun n => K.coe_skeletonLT_toRelCWComplex n
  let _ := K.toCWComplex
  let _ := trivialAction X
  have : ContinuousSMul PUnit.{1} X := ⟨continuous_snd⟩
  have h : IsCellularAction PUnit.{1} (univ : Set X) :=
    ⟨fun g n i => ⟨i, Set.ext fun x => ⟨fun ⟨y, hy, h⟩ => (show y = x from h) ▸ hy,
      fun hx => ⟨x, hx, rfl⟩⟩⟩, fun _ _ _ _ _ _ => rfl⟩
  refine ⟨h.toGCWComplex, hs, fun 𝔉 h𝔉 => ?_⟩
  refine h.isSubcomplex (subset_univ _) (isClosed_isotropyIn h𝔉) (fun _ _ hx => hx) ?_
  rintro n i ⟨x, hx, hx𝔉⟩ y hy
  refine h𝔉 (fun g hg => ?_) hx𝔉
  exact hK.openCell_subset_fixedPoints (H := stabilizer G x) ⟨x, fun l => l.2, hx⟩ hy ⟨g, hg⟩

/-- The relative complex `(X(𝔊), X(𝔉))` of two unions of fixed sets, `𝔉 ⊆ 𝔊`. -/
theorem exists_relative (K : GCWComplex.{0, 0} G (univ : Set X)) {𝔉 𝔊 : Set (Subgroup G)}
    (h𝔉 : IsUpperSet 𝔉) (h𝔊 : IsUpperSet 𝔊) (h : 𝔉 ⊆ 𝔊) :
    letI := trivialAction X
    ∃ Q : RelGCWComplex.{0, 0} PUnit.{1} (isotropyIn (X := X) 𝔊) (isotropyIn (X := X) 𝔉),
      ∀ n, Q.skeletonLT n = isotropyIn 𝔊 ∩ (isotropyIn 𝔉 ∪ K.skeletonLT n) := by
  obtain ⟨L, hLK, hL⟩ := exists_underlying K
  let _ := trivialAction X
  have : ContinuousSMul PUnit.{1} X := ⟨continuous_snd⟩
  have hFG : isotropyIn (X := X) 𝔉 ⊆ isotropyIn 𝔊 := fun _ hx => h hx
  let R := (hL 𝔉 h𝔉).rel
  have hR : R.IsSubcomplex (isotropyIn (G := G) 𝔊) (isotropyIn (G := G) 𝔉) := by
    refine .of_openCell (subset_univ _) (hL 𝔊 h𝔊).isClosed (inter_eq_right.mpr hFG)
      (fun _ _ hx => hx) ?_
    rintro ⟨n, j⟩ hj
    obtain ⟨i, hi⟩ := (R.exists_openCell_eq_iff ((L.cells n).relUnion (L.isClosed_skeletonLT n) _
      (hL 𝔉 h𝔉).isClosed (hL 𝔉 h𝔉).smul_mem ((hL 𝔉 h𝔉).closedCell_subset n)) rfl rfl).1 j
    change (R.openCell n j ∩ _).Nonempty at hj
    change R.openCell n j ⊆ _
    rw [← hi] at hj ⊢
    exact (hL 𝔊 h𝔊).openCell_subset (j := i.1) hj
  exact ⟨hR.toRelGCWComplex, fun n => by rw [← hLK]; rfl⟩

/-- **Extension of maps between unions of fixed sets.** If `X(𝔊)` has dimension at most `m` and
`S` is nonempty and `(m - 1)`-connected, every map `X(𝔉) → S`, `𝔉 ⊆ 𝔊`, extends to `X(𝔊)`. -/
theorem exists_extend_isotropyIn (K : GCWComplex.{0, 0} G (univ : Set X)) {𝔉 𝔊 : Set (Subgroup G)}
    (h𝔉 : IsUpperSet 𝔉) (h𝔊 : IsUpperSet 𝔊) (h : 𝔉 ⊆ 𝔊) {m : ℕ}
    (hdim : isotropyIn (X := X) 𝔊 ⊆ K.skeletonLT (m + 1)) {S : Type} [TopologicalSpace S]
    [Nonempty S] (hS : ∀ k < m, ∀ y : S, Subsingleton (HomotopyGroup (Fin k) S y)) (κ : X → S)
    (hκ : ContinuousOn κ (isotropyIn (X := X) 𝔉)) :
    ∃ L : X → S, ContinuousOn L (isotropyIn (X := X) 𝔊) ∧
      ∀ a ∈ isotropyIn (X := X) 𝔉, L a = κ a := by
  obtain ⟨Q, hQ⟩ := exists_relative K h𝔉 h𝔊 h
  let _ := trivialAction X
  let _ := trivialAction S
  have : ContinuousSMul PUnit.{1} X := ⟨continuous_snd⟩
  have : ContinuousSMul PUnit.{1} S := ⟨continuous_snd⟩
  have hm (n : ℕ) (j : Q.cell n) : n ≤ m := by
    by_contra hn
    have h1 := Q.charMap_center_mem n j
    have hG := Q.skeletonLT_subset _ h1.1
    refine h1.2 (hQ n ▸ ⟨hG, .inr ?_⟩)
    exact K.skeletonLT_mono (by omega) (hdim hG)
  have hfix (H : Subgroup PUnit.{1}) : fixedPoints H S ≃ₜ S :=
    (Homeomorph.setCongr (eq_univ_of_forall fun _ _ => rfl)).trans (Homeomorph.Set.univ S)
  obtain ⟨f, hf, -, hfκ⟩ := Q.exists_extend_of_connected (Y := S)
    (fun n j => ⟨(hfix _).symm (Classical.arbitrary S)⟩) (fun n j k hk y => by
      have := hS k (hk.trans_le (hm n j)) ((hfix _).toHomotopyEquiv.toFun y)
      exact (HomotopyGroup.equivOfHomotopyEquiv (N := Fin k) (hfix _).toHomotopyEquiv
        y).injective.subsingleton) κ hκ fun _ _ _ => rfl
  exact ⟨f, hf, hfκ⟩

/-- **Homotopy extension for unions of fixed sets.** A homotopy on `X(𝔉)` of the restriction of
a map on `X(𝔊)`, `𝔉 ⊆ 𝔊`, extends to `X(𝔊)`. -/
theorem exists_extend_homotopy_isotropyIn (K : GCWComplex.{0, 0} G (univ : Set X))
    {𝔉 𝔊 : Set (Subgroup G)} (h𝔉 : IsUpperSet 𝔉) (h𝔊 : IsUpperSet 𝔊) (h : 𝔉 ⊆ 𝔊)
    {S : Type} [TopologicalSpace S] (φ : I × X → S)
    (hφ : ContinuousOn φ ({0} ×ˢ isotropyIn (X := X) 𝔊 ∪ univ ×ˢ isotropyIn (X := X) 𝔉)) :
    ∃ H : I × X → S, ContinuousOn H (univ ×ˢ isotropyIn (X := X) 𝔊) ∧
      ∀ p ∈ ({0} ×ˢ isotropyIn (X := X) 𝔊 ∪ univ ×ˢ isotropyIn (X := X) 𝔉 : Set (I × X)),
        H p = φ p := by
  obtain ⟨Q, -⟩ := exists_relative K h𝔉 h𝔊 h
  let _ := trivialAction X
  let _ := trivialAction S
  have : ContinuousSMul PUnit.{1} X := ⟨continuous_snd⟩
  have : ContinuousSMul PUnit.{1} S := ⟨continuous_snd⟩
  obtain ⟨H, -, hH, -, hHφ, -⟩ := Q.exists_extend_lift_of_isNuEquivalence (ν := fun _ => ⊤)
    (fun _ _ _ _ => le_top) (ContinuousMap.id S) (fun _ _ => rfl)
    (fun H _ m _ => (ContinuousMap.HomotopyEquiv.refl
      (fixedPoints H S)).isWeakHomotopyEquivalence.isNConnected m)
    φ hφ (fun _ _ _ _ => rfl) (fun a => φ (1, a))
    (hφ.comp (by fun_prop) fun a ha => .inr ⟨mem_univ _, ha⟩) (fun _ _ _ => rfl) fun _ _ => rfl
  exact ⟨H, hH, hHφ⟩

end TopComb.HomotopyRep
