module

public import TopComb.Manifold.Surface.A1HandleInduction
import TauCeti.AlgebraicTopology.Disk
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# One handle at a time

Half A1 of the normal form of closed surfaces (track SF of Theorem 1.7(b) of arXiv:2107.09816).
Milnor's handle attachment theorem attaches all the handles of one critical level at once. Here a
family attachment is split into single attachments: if a property `P X B` is closed under
attaching one handle (`SingleHandleClosed n P`), it is closed under attaching finitely many
handles with disjoint attaching regions (`SingleHandleClosed.handleClosed`), so the induction of
`HandleClosed.holds` only needs single handles.

The intermediate spaces are the closed subspaces `range j ∪ ⋃_{i ∈ S} range (χ i)` of the family
pushout `Y`; each is the pushout of the previous one and one handle, by the closed-cover
criterion `CategoryTheory.IsPushout.of_isClosedEmbedding_of_range_union_range` of TauCeti. The
points of `Y` are read off the pushout in `Type`: `j` and `Sigma.desc χ` are injective, and
`j x = χ i w` exactly when `w` lies in the attaching region over `x`.

## Main results

* `TopComb.Surface.SingleHandleClosed`: the closure properties with one handle.
* `TopComb.Surface.SingleHandleClosed.handleClosed`: they imply `HandleClosed`.
* `TopComb.Surface.SingleHandleClosed.holds`: `P M ∅` for every compact Hausdorff smooth
  boundaryless manifold `M` of dimension `n`.
* `TopComb.Surface.surfaceNormalFormStatement_of_singleHandleModelStatement`: the interface
  `SingleHandleModelStatement` for halves A2 and A3 gives `SurfaceNormalFormStatement`.
-/

@[expose] public section

open Set Function Topology CategoryTheory Limits
open scoped Manifold ContDiff

noncomputable section

universe u

namespace TopComb.Surface

/-- The closure properties of `HandleClosed` with one handle `𝔻 k × 𝔻 (n - k)` at a time: the
property holds for empty spaces, is invariant under homeomorphisms, and passes from `(X, B)` to
`(Y, B')` when the compact Hausdorff space `Y` is the pushout of the compact Hausdorff space `X`
and one handle attached along a closed embedding `α` of `∂𝔻 k × 𝔻 (n - k)` into `B`, where `B'`
consists of the top `𝔻 k × ∂𝔻 (n - k)` of the handle and of the points of `B` off the attaching
region. -/
structure SingleHandleClosed (n : ℕ) (P : ∀ (X : Type u) [TopologicalSpace X], Set X → Prop) :
    Prop where
  of_isEmpty : ∀ (X : Type u) [TopologicalSpace X] [IsEmpty X] (B : Set X), P X B
  of_homeomorph : ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (B : Set X), P X B → P Y (e '' B)
  of_isPushout : ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    [CompactSpace X] [T2Space Y] [CompactSpace Y] (k : ℕ), k ≤ n →
    ∀ (B : Set X) (B' : Set Y)
      (α : TopCat.of (TopCat.diskBoundary.{u} k × TopCat.disk.{u} (n - k)) ⟶ TopCat.of X)
      (χ : TopCat.of (TopCat.disk.{u} k × TopCat.disk.{u} (n - k)) ⟶ TopCat.of Y)
      (j : TopCat.of X ⟶ TopCat.of Y),
      IsPushout α (TopCat.ofHom
          ((TopCat.diskBoundaryInclusion k).hom.prodMap (ContinuousMap.id _))) j χ →
      IsClosedEmbedding α → (∀ s, α s ∈ B) →
      (∀ w, χ w ∈ B' ↔ w.2 ∈ range (TopCat.diskBoundaryInclusion (n - k))) →
      (∀ x, x ∉ range α → (j x ∈ B' ↔ x ∈ B)) →
      P X B → P Y B'

section FamilyPushout

variable {ι : Type u} {A D : ι → TopCat.{u}} {X Y : TopCat.{u}}

/-- The coprojections of a coproduct in `TopCat` are jointly injective. -/
theorem sigma_ι_eq_sigma_ι {i l : ι} {x : A i} {y : A l}
    (h : Sigma.ι A i x = Sigma.ι A l y) : (⟨i, x⟩ : Σ i, A i) = ⟨l, y⟩ := by
  have := congrArg (TopCat.sigmaIsoSigma.{u, u} A).hom h
  rwa [TopCat.sigmaIsoSigma_hom_ι_apply, TopCat.sigmaIsoSigma_hom_ι_apply] at this

theorem injective_sigma_desc {α : ∀ i, A i ⟶ X} (hα : ∀ i, Injective (α i))
    (hdisj : Pairwise (Disjoint on fun i ↦ range (α i))) : Injective (Sigma.desc α) := by
  intro a b hab
  obtain ⟨i, x, rfl⟩ := TopCat.exists_sigma_ι_eq A a
  obtain ⟨l, y, rfl⟩ := TopCat.exists_sigma_ι_eq A b
  simp only [Sigma.ι_comp_desc_apply] at hab
  rcases eq_or_ne i l with rfl | hil
  · rw [hα i hab]
  · exact absurd (hdisj hil) (not_disjoint_iff.mpr ⟨_, ⟨x, rfl⟩, y, hab.symm⟩)

theorem injective_sigma_map {m : ∀ i, A i ⟶ D i} (hm : ∀ i, Injective (m i)) :
    Injective (Limits.Sigma.map m) := by
  intro a b hab
  obtain ⟨i, x, rfl⟩ := TopCat.exists_sigma_ι_eq A a
  obtain ⟨l, y, rfl⟩ := TopCat.exists_sigma_ι_eq A b
  simp only [Sigma.ι_map_apply] at hab
  have h := sigma_ι_eq_sigma_ι hab
  obtain rfl : i = l := congrArg Sigma.fst h
  have h2 : m i x = m i y := eq_of_heq (Sigma.mk.inj h).2
  rw [hm i h2]

variable {α : ∀ i, A i ⟶ X} {m : ∀ i, A i ⟶ D i} {j : X ⟶ Y} {χ : ∀ i, D i ⟶ Y}
  (sq : IsPushout (Sigma.desc α) (Limits.Sigma.map m) j (Sigma.desc χ))
include sq

theorem injective_of_isPushout_sigma (hm : ∀ i, Injective (m i)) : Injective j := by
  have sqT := ((forget TopCat).map_isPushout sq).flip
  exact Types.pushoutCocone_inr_injective_of_isColimit sqT.isColimit (injective_sigma_map hm)

theorem injective_desc_of_isPushout_sigma (hα : ∀ i, Injective (α i))
    (hdisj : Pairwise (Disjoint on fun i ↦ range (α i))) : Injective (Sigma.desc χ) := by
  have sqT := (forget TopCat).map_isPushout sq
  exact Types.pushoutCocone_inr_injective_of_isColimit sqT.isColimit
    (injective_sigma_desc hα hdisj)

theorem apply_eq_iff_of_isPushout_sigma (hα : ∀ i, Injective (α i))
    (hdisj : Pairwise (Disjoint on fun i ↦ range (α i))) (x : X) (i : ι) (w : D i) :
    j x = χ i w ↔ ∃ s, α i s = x ∧ m i s = w := by
  have sqT := (forget TopCat).map_isPushout sq
  have h := Types.pushoutCocone_inl_eq_inr_iff_of_isColimit sqT.isColimit
    (injective_sigma_desc hα hdisj) x (Sigma.ι D i w)
  have hχ : (Sigma.desc χ) (Sigma.ι D i w) = χ i w := by simp
  change j x = (Sigma.desc χ) (Sigma.ι D i w) ↔ _ at h
  rw [hχ] at h
  rw [h]
  constructor
  · rintro ⟨s, hs₁, hs₂⟩
    obtain ⟨l, a, rfl⟩ := TopCat.exists_sigma_ι_eq A s
    change (Sigma.desc α) (Sigma.ι A l a) = x at hs₁
    change (Limits.Sigma.map m) (Sigma.ι A l a) = Sigma.ι D i w at hs₂
    simp only [Sigma.ι_comp_desc_apply] at hs₁
    simp only [Sigma.ι_map_apply] at hs₂
    have h' := sigma_ι_eq_sigma_ι hs₂
    obtain rfl : l = i := congrArg Sigma.fst h'
    exact ⟨a, hs₁, eq_of_heq (Sigma.mk.inj h').2⟩
  · rintro ⟨s, rfl, rfl⟩
    refine ⟨Sigma.ι A i s, by simp, ?_⟩
    change (Limits.Sigma.map m) (Sigma.ι A i s) = Sigma.ι D i (m i s)
    rw [← ConcreteCategory.comp_apply, Sigma.ι_map, ConcreteCategory.comp_apply]

theorem exists_of_isPushout_sigma (y : Y) : (∃ x, j x = y) ∨ ∃ i w, χ i w = y := by
  rcases TauCeti.TopCat.exists_eq_inl_or_exists_eq_inr_of_isPushout_sigma sq y with h | ⟨i, d, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨i, d, by simpa using h⟩

end FamilyPushout

namespace SingleHandleClosed

variable {n : ℕ} {P : ∀ (X : Type u) [TopologicalSpace X], Set X → Prop}

theorem injective_diskBoundaryInclusion (k : ℕ) :
    Injective (TopCat.diskBoundaryInclusion.{u} k) :=
  (TopCat.mono_iff_injective _).mp inferInstance

/-- **Single attachments give family attachments.** -/
theorem handleClosed (hP : SingleHandleClosed n P) : HandleClosed n P := by
  refine ⟨hP.of_isEmpty, hP.of_homeomorph, ?_⟩
  intro X Y ι _ _ _ _ _ _ _ k hk B B' α χ j sq hemb hdisj hαB hχB hjB _ hPX
  classical
  have : Fintype ι := Fintype.ofFinite ι
  -- the incidences in the family pushout
  set mf : ∀ i, TopCat.of (TopCat.diskBoundary.{u} (k i) × TopCat.disk.{u} (n - k i)) ⟶
      TopCat.of (TopCat.disk.{u} (k i) × TopCat.disk.{u} (n - k i)) := fun i ↦ TopCat.ofHom
    ((TopCat.diskBoundaryInclusion (k i)).hom.prodMap (ContinuousMap.id _)) with hmf
  have hmfinj : ∀ i, Injective (mf i) := fun i a b h => by
    have h' : ((TopCat.diskBoundaryInclusion (k i)) a.1, a.2) =
        ((TopCat.diskBoundaryInclusion (k i)) b.1, b.2) := h
    have h'' : (a : TopCat.diskBoundary.{u} (k i) × TopCat.disk.{u} (n - k i)) = b :=
      Prod.ext (injective_diskBoundaryInclusion _ (Prod.mk.inj h').1) (Prod.mk.inj h').2
    exact h''
  have hαinj : ∀ i, Injective (α i) := fun i => (hemb i).injective
  have hjinj : Injective j := injective_of_isPushout_sigma sq hmfinj
  have hdinj : Injective (Sigma.desc χ) := injective_desc_of_isPushout_sigma sq hαinj hdisj
  have hχinj : ∀ i, Injective (χ i) := fun i a b h => by
    have : (Sigma.desc χ) (Sigma.ι (fun i ↦ TopCat.of (TopCat.disk.{u} (k i) ×
        TopCat.disk.{u} (n - k i))) i a) = (Sigma.desc χ) (Sigma.ι (fun i ↦ TopCat.of
        (TopCat.disk.{u} (k i) × TopCat.disk.{u} (n - k i))) i b) := by
      rw [Sigma.ι_comp_desc_apply, Sigma.ι_comp_desc_apply]; exact h
    have h2 := sigma_ι_eq_sigma_ι (hdinj this)
    exact eq_of_heq (Sigma.mk.inj h2).2
  have hχdisj : ∀ i l, i ≠ l → ∀ a b, χ i a ≠ χ l b := fun i l hil a b h => by
    have : (Sigma.desc χ) (Sigma.ι (fun i ↦ TopCat.of (TopCat.disk.{u} (k i) ×
        TopCat.disk.{u} (n - k i))) i a) = (Sigma.desc χ) (Sigma.ι (fun i ↦ TopCat.of
        (TopCat.disk.{u} (k i) × TopCat.disk.{u} (n - k i))) l b) := by
      rw [Sigma.ι_comp_desc_apply, Sigma.ι_comp_desc_apply]; exact h
    exact hil (congrArg Sigma.fst (sigma_ι_eq_sigma_ι (hdinj this)))
  have hjχ := apply_eq_iff_of_isPushout_sigma sq hαinj hdisj
  have hcov := exists_of_isPushout_sigma sq
  have hjα : ∀ i s, j (α i s) = χ i (mf i s) := fun i s => (hjχ _ i _).mpr ⟨s, rfl, rfl⟩
  have hjcont : Continuous j := j.hom.continuous
  -- the intermediate spaces and their distinguished sets
  let tops : ∀ i, Set (TopCat.of (TopCat.disk.{u} (k i) × TopCat.disk.{u} (n - k i))) :=
    fun i => {w | w.2 ∈ range (TopCat.diskBoundaryInclusion (n - k i))}
  let YS : Finset ι → Set Y := fun S => range j ∪ ⋃ i ∈ S, range (χ i)
  let BS : Finset ι → Set Y := fun S =>
    j '' (B \ ⋃ i ∈ S, range (α i)) ∪ ⋃ i ∈ S, χ i '' tops i
  have hYSc : ∀ S, IsClosed (YS S) := fun S =>
    (isCompact_range hjcont).isClosed.union (S.finite_toSet.isClosed_biUnion fun i _ =>
      (isCompact_range (χ i).hom.continuous).isClosed)
  have hrangeχ : ∀ i w, χ i w ∈ range j → w ∈ range (mf i) := fun i w ⟨x, hx⟩ => by
    obtain ⟨s, -, hs⟩ := (hjχ x i w).mp hx
    exact ⟨s, hs⟩
  have key : ∀ S : Finset ι, P (YS S) {y | (y : Y) ∈ BS S} := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have hje : IsClosedEmbedding j := hjcont.isClosedEmbedding hjinj
      have hset : range j = YS ∅ := by simp [YS]
      let e : X ≃ₜ YS ∅ := hje.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hset)
      have h := hP.of_homeomorph _ _ e B hPX
      convert h using 1
      ext y
      simp only [mem_ofPred_eq, BS, Finset.notMem_empty, iUnion_of_empty, iUnion_empty,
        sdiff_empty, union_empty, mem_image]
      constructor
      · rintro ⟨x, hx, hxy⟩
        exact ⟨x, hx, Subtype.ext hxy⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
    | @insert p S hpS ih =>
      have hsub : YS S ⊆ YS (insert p S) := by
        rintro y (hy | hy)
        · exact Or.inl hy
        · obtain ⟨i, hi, hy⟩ := mem_iUnion₂.mp hy
          exact Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hi, hy⟩)
      have : CompactSpace (YS S) := isCompact_iff_compactSpace.mp (hYSc S).isCompact
      have : CompactSpace (YS (insert p S)) :=
        isCompact_iff_compactSpace.mp (hYSc (insert p S)).isCompact
      let α' : TopCat.of (TopCat.diskBoundary.{u} (k p) × TopCat.disk.{u} (n - k p)) ⟶
          TopCat.of (YS S) :=
        TopCat.ofHom ⟨fun s => ⟨j (α p s), Or.inl ⟨_, rfl⟩⟩,
          (hjcont.comp (α p).hom.continuous).subtype_mk _⟩
      let χ' : TopCat.of (TopCat.disk.{u} (k p) × TopCat.disk.{u} (n - k p)) ⟶
          TopCat.of (YS (insert p S)) :=
        TopCat.ofHom ⟨fun w => ⟨χ p w, Or.inr (mem_iUnion₂.mpr
          ⟨p, Finset.mem_insert_self p S, w, rfl⟩)⟩, (χ p).hom.continuous.subtype_mk _⟩
      let j' : TopCat.of (YS S) ⟶ TopCat.of (YS (insert p S)) :=
        TopCat.ofHom ⟨inclusion hsub, continuous_inclusion hsub⟩
      have hα' : ∀ s, (α' s : Y) = j (α p s) := fun _ => rfl
      have hχ' : ∀ w, (χ' w : Y) = χ p w := fun _ => rfl
      have hj' : ∀ z, (j' z : Y) = z := fun _ => rfl
      -- a point of `YS S` on the handle `p` lies on its attaching region
      have honS : ∀ (z : YS S) w, (z : Y) = χ p w → ∃ s, α' s = z ∧ mf p s = w := by
        rintro ⟨y, hy⟩ w hyw
        rcases hy with ⟨x, rfl⟩ | hy
        · obtain ⟨s, hs, hsw⟩ := (hjχ x p w).mp hyw
          exact ⟨s, Subtype.ext (by rw [hα', hs]), hsw⟩
        · obtain ⟨i, hi, w', rfl⟩ := mem_iUnion₂.mp hy
          exact absurd hyw (hχdisj i p (fun h => hpS (h ▸ hi)) w' w)
      have hsq : IsPushout α' (mf p) j' χ' := by
        refine IsPushout.of_isClosedEmbedding_of_range_union_range ?_ ?_ ?_ ?_ ?_
        · ext s
          rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
          exact hjα p s
        · exact (continuous_inclusion hsub).isClosedEmbedding (inclusion_injective hsub)
        · exact (χ' : _ ⟶ _).hom.continuous.isClosedEmbedding fun a b h =>
            hχinj p (congrArg Subtype.val h)
        · refine eq_univ_of_forall fun ⟨y, hy⟩ => ?_
          rcases hy with hy | hy
          · exact Or.inl ⟨⟨y, Or.inl hy⟩, rfl⟩
          · obtain ⟨i, hi, w, rfl⟩ := mem_iUnion₂.mp hy
            rcases Finset.mem_insert.mp hi with rfl | hi
            · exact Or.inr ⟨w, rfl⟩
            · exact Or.inl ⟨⟨χ i w, Or.inr (mem_iUnion₂.mpr ⟨i, hi, w, rfl⟩)⟩, rfl⟩
        · intro a b hab
          exact honS a b (congrArg Subtype.val hab)
      refine hP.of_isPushout _ _ (k p) (hk p) _ _ α' χ' j' hsq ?_ ?_ ?_ ?_ ih
      · exact (α' : _ ⟶ _).hom.continuous.isClosedEmbedding fun a b h =>
          hαinj p (hjinj (congrArg Subtype.val h))
      · intro s
        refine Or.inl ⟨α p s, ⟨hαB p s, fun h => ?_⟩, rfl⟩
        obtain ⟨i, hi, s', hs'⟩ := mem_iUnion₂.mp h
        have hip : i ≠ p := fun h => hpS (h ▸ hi)
        exact absurd (hdisj hip) (not_disjoint_iff.mpr ⟨_, ⟨s', hs'⟩, s, rfl⟩)
      · intro w
        change χ p w ∈ BS (insert p S) ↔ _
        constructor
        · rintro (⟨x, ⟨-, hx⟩, hxw⟩ | hw)
          · obtain ⟨s, hs, -⟩ := (hjχ x p w).mp hxw
            exact absurd (mem_iUnion₂.mpr ⟨p, Finset.mem_insert_self p S,
              (⟨s, hs⟩ : x ∈ range (α p))⟩) hx
          · obtain ⟨i, -, w', hw', hww⟩ := mem_iUnion₂.mp hw
            rcases eq_or_ne i p with rfl | hip
            · rwa [← hχinj i hww]
            · exact absurd hww (hχdisj i p hip w' w)
        · intro hw
          exact Or.inr (mem_iUnion₂.mpr ⟨p, Finset.mem_insert_self p S, w, hw, rfl⟩)
      · intro z hz
        change (z : Y) ∈ BS (insert p S) ↔ (z : Y) ∈ BS S
        constructor
        · rintro (⟨x, ⟨hxB, hx⟩, hxz⟩ | hw)
          · refine Or.inl ⟨x, ⟨hxB, fun h => hx ?_⟩, hxz⟩
            obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp h
            exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hi, hxi⟩
          · obtain ⟨i, hi, w, hw, hwz⟩ := mem_iUnion₂.mp hw
            rcases Finset.mem_insert.mp hi with rfl | hi
            · obtain ⟨s, hs, -⟩ := honS z w hwz.symm
              exact absurd ⟨s, hs⟩ hz
            · exact Or.inr (mem_iUnion₂.mpr ⟨i, hi, w, hw, hwz⟩)
        · rintro (⟨x, ⟨hxB, hx⟩, hxz⟩ | hw)
          · refine Or.inl ⟨x, ⟨hxB, fun h => ?_⟩, hxz⟩
            obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp h
            rcases Finset.mem_insert.mp hi with rfl | hi
            · obtain ⟨s, rfl⟩ := hxi
              exact hz ⟨s, Subtype.ext (by rw [hα', hxz])⟩
            · exact hx (mem_iUnion₂.mpr ⟨i, hi, hxi⟩)
          · obtain ⟨i, hi, hw⟩ := mem_iUnion₂.mp hw
            exact Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hi, hw⟩)
  -- all handles attached
  have huniv : YS Finset.univ = univ := eq_univ_of_forall fun y => by
    rcases hcov y with ⟨x, rfl⟩ | ⟨i, w, rfl⟩
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, w, rfl⟩)
  let e : YS Finset.univ ≃ₜ Y := (Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ Y)
  have h := hP.of_homeomorph _ _ e _ (key Finset.univ)
  convert h using 1
  ext y
  have hmem : y ∈ B' ↔ y ∈ BS Finset.univ := by
    by_cases hχy : ∃ i w, χ i w = y
    · obtain ⟨i, w, rfl⟩ := hχy
      rw [hχB i w]
      constructor
      · intro hw
        exact Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, w, hw, rfl⟩)
      · rintro (⟨x, ⟨-, hx⟩, hxw⟩ | hw)
        · obtain ⟨s, hs, -⟩ := (hjχ x i w).mp hxw
          exact absurd (mem_iUnion₂.mpr ⟨i, Finset.mem_univ i,
            (⟨s, hs⟩ : x ∈ range (α i))⟩) hx
        · obtain ⟨l, -, w', hw', hww⟩ := mem_iUnion₂.mp hw
          rcases eq_or_ne l i with rfl | hli
          · rwa [← hχinj l hww]
          · exact absurd hww (hχdisj l i hli w' w)
    · obtain ⟨x, rfl⟩ := (hcov y).resolve_right hχy
      have hxα : ∀ i, x ∉ range (α i) := fun i ⟨s, hs⟩ =>
        hχy ⟨i, mf i s, by rw [← hs, hjα]⟩
      rw [hjB x hxα]
      constructor
      · intro hxB
        refine Or.inl ⟨x, ⟨hxB, fun h => ?_⟩, rfl⟩
        obtain ⟨i, -, hxi⟩ := mem_iUnion₂.mp h
        exact hxα i hxi
      · rintro (⟨x', ⟨hx'B, -⟩, hx'⟩ | hw)
        · rwa [← hjinj hx']
        · obtain ⟨i, -, w, -, hw⟩ := mem_iUnion₂.mp hw
          exact absurd ⟨i, w, hw⟩ hχy
  rw [hmem]
  constructor
  · intro hy
    exact ⟨⟨y, huniv ▸ mem_univ y⟩, hy, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact hz

/-- **The induction over handles with single handles**: `P M ∅` for every compact Hausdorff
smooth boundaryless manifold `M` of dimension `n = finrank ℝ E`. -/
theorem holds {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [CompactSpace M] (hP : SingleHandleClosed (Module.finrank ℝ E) P) : P M ∅ :=
  hP.handleClosed.holds (I := I)

end SingleHandleClosed

/-- **Interface for halves A2 and A3, one handle at a time**: a property closed under single
handle attachments in dimension `2` that identifies compact connected Hausdorff spaces with empty
distinguished set with polygon models. -/
def SingleHandleModelStatement : Prop :=
  ∃ P : ∀ (X : Type u) [TopologicalSpace X], Set X → Prop, SingleHandleClosed 2 P ∧
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X],
      P X ∅ → ∃ (n : ℕ) (w : EdgePairing n), Nonempty (X ≃ₜ Polygon w)

theorem handleModelStatement_of_singleHandleModelStatement
    (h : SingleHandleModelStatement.{u}) : HandleModelStatement.{u} := by
  obtain ⟨P, hP, hmodel⟩ := h
  exact ⟨P, hP.handleClosed, hmodel⟩

/-- **Assembly of half A, one handle at a time.** -/
theorem surfaceNormalFormStatement_of_singleHandleModelStatement
    (h : SingleHandleModelStatement.{u}) : SurfaceNormalFormStatement.{u} :=
  surfaceNormalFormStatement_of_handleModelStatement
    (handleModelStatement_of_singleHandleModelStatement h)

end TopComb.Surface
