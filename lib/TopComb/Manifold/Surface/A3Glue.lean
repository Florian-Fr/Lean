module

public import TopComb.Manifold.Surface.A2Handle
public import TauCeti.AlgebraicTopology.Disk
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Attaching a handle to a polygon complex

Half A3 of the normal form of closed surfaces (track SF of Theorem 1.7(b) of arXiv:2107.09816).
Let `Y` be the pushout, in `TopCat`, of a space `X ≃ₜ P.Space` and a handle
`𝔻 k × 𝔻 (2 - k)` along an injective attaching map `α` of `∂𝔻 k × 𝔻 (2 - k)`, and let
`G : P.GlueData` attach a new disc to `P`. If a homeomorphism `H` of the closed disc onto the
handle carries the glued edges of the new disc onto the attaching region, compatibly with `α` and
the edge parametrizations, then `Y ≃ₜ G.toComplex.Space`
(`exists_homeomorph_glue`), carrying the new boundary of `Y` onto the free boundary of the new
complex when the free edges of the new disc go to the top `𝔻 k × ∂𝔻 (2 - k)` of the handle and
the old free edges not glued meet the attaching region only in the top.

The homeomorphism is the inverse of the continuous bijection `Quot G.Rel → Y` induced by `X` and
the handle (compact onto Hausdorff), followed by `G.glueHomeomorph`; the points of `Y` are read
off the pushout in `Type`.
-/

@[expose] public section

open Set Topology Function CategoryTheory Limits

noncomputable section

universe u

namespace TopComb.Surface

namespace PolyComplex.GlueData

variable {P : PolyComplex} (G : P.GlueData)

/-- The inclusion of the old complex into the new one. -/
def incl (q : P.Space) : G.toComplex.Space := G.glueHomeomorph (Quot.mk G.Rel (.inl q))

theorem incl_proj (a : P.Pt) : G.incl (P.proj a) = G.toComplex.proj (G.lift a) :=
  G.glueHomeomorph_inl a

/-- The points of a glued edge of the new disc are the points of the old edge. -/
theorem proj_none_glued {l : ℕ} (hl : l < G.m) {f : P.ι × ℕ} (hf : G.att l = some f) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    G.toComplex.proj ⟨none, edgeDisk G.m l τ⟩ =
      G.incl (P.proj (P.point f (flipParam (G.flag l) τ))) := by
  rw [incl, ← glueHomeomorph_inr]
  congr 1
  exact Quot.sound ⟨l, hl, f, hf, τ, hτ, rfl, rfl⟩

end PolyComplex.GlueData

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

/-- **A handle attached to a polygon complex is a new disc of the complex.** -/
theorem exists_homeomorph_glue (k : ℕ) (B : Set X) (B' : Set Y)
    (α : TopCat.of (TopCat.diskBoundary.{u} k × TopCat.disk.{u} (2 - k)) ⟶ TopCat.of X)
    (χ : TopCat.of (TopCat.disk.{u} k × TopCat.disk.{u} (2 - k)) ⟶ TopCat.of Y)
    (j : TopCat.of X ⟶ TopCat.of Y)
    (sq : IsPushout α (TopCat.ofHom
      ((TopCat.diskBoundaryInclusion k).hom.prodMap (ContinuousMap.id _))) j χ)
    (hαinj : Injective α)
    (hχB : ∀ w, χ w ∈ B' ↔ w.2 ∈ range (TopCat.diskBoundaryInclusion (2 - k)))
    (hjB : ∀ x, x ∉ range α → (j x ∈ B' ↔ x ∈ B))
    (P : PolyComplex) (e : X ≃ₜ P.Space) (he : e '' B = P.freeBoundary)
    (G : P.GlueData) (H : Disk ≃ₜ (TopCat.disk.{u} k × TopCat.disk.{u} (2 - k)))
    (h1 : ∀ z, (H z).1 ∈ range (TopCat.diskBoundaryInclusion k) ↔
      ∃ l < G.m, ∃ f, G.att l = some f ∧ ∃ τ ∈ Icc (0 : ℝ) 1, z = edgeDisk G.m l τ)
    (h2 : ∀ l < G.m, ∀ f, G.att l = some f → ∀ τ ∈ Icc (0 : ℝ) 1,
      ∀ s : TopCat.diskBoundary.{u} k × TopCat.disk.{u} (2 - k),
        (TopCat.diskBoundaryInclusion k s.1, s.2) = H (edgeDisk G.m l τ) →
          e (α s) = P.proj (P.point f (flipParam (G.flag l) τ)))
    (h3 : ∀ z, (H z).2 ∈ range (TopCat.diskBoundaryInclusion (2 - k)) ↔
      ∃ l < G.m, G.att l = none ∧ ∃ τ ∈ Icc (0 : ℝ) 1, z = edgeDisk G.m l τ)
    (h4 : ∀ f, P.IsEdge f → P.pair f = f → G.src f = none → ∀ τ ∈ Icc (0 : ℝ) 1,
      ∀ s : TopCat.diskBoundary.{u} k × TopCat.disk.{u} (2 - k),
        e (α s) = P.proj (P.point f τ) → s.2 ∈ range (TopCat.diskBoundaryInclusion (2 - k))) :
    ∃ Ψ : Y ≃ₜ G.toComplex.Space, Ψ '' B' = G.toComplex.freeBoundary ∧
      (∀ x, Ψ (j x) = G.incl (e x)) ∧ (∀ z, Ψ (χ (H z)) = G.toComplex.proj ⟨none, z⟩) ∧
      Injective G.incl ∧
      (∀ z z', G.toComplex.proj ⟨none, z⟩ = G.toComplex.proj ⟨none, z'⟩ → z = z') ∧
      (∀ z q, G.toComplex.proj ⟨none, z⟩ = G.incl q →
        ∃ s : TopCat.diskBoundary.{u} k × TopCat.disk.{u} (2 - k),
          (TopCat.diskBoundaryInclusion k s.1, s.2) = H z ∧ e (α s) = q) := by
  classical
  set mm := TopCat.ofHom ((TopCat.diskBoundaryInclusion.{u} k).hom.prodMap
    (ContinuousMap.id (TopCat.disk.{u} (2 - k)))) with hmm
  have hmm_apply : ∀ s : TopCat.diskBoundary.{u} k × TopCat.disk.{u} (2 - k),
      mm s = (TopCat.diskBoundaryInclusion k s.1, s.2) := fun _ => rfl
  have hincl : Injective (TopCat.diskBoundaryInclusion.{u} k) :=
    (TopCat.mono_iff_injective _).mp inferInstance
  have hmminj : Injective mm := fun a b h => by
    rw [hmm_apply, hmm_apply] at h
    exact Prod.ext (hincl (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have sqT := (forget TopCat).map_isPushout sq
  have hjinj : Injective j :=
    Types.pushoutCocone_inr_injective_of_isColimit sqT.flip.isColimit hmminj
  have hχinj : Injective χ :=
    Types.pushoutCocone_inr_injective_of_isColimit sqT.isColimit hαinj
  have hjχ : ∀ x w, j x = χ w ↔ ∃ s, α s = x ∧ mm s = w := fun x w =>
    Types.pushoutCocone_inl_eq_inr_iff_of_isColimit sqT.isColimit hαinj x w
  have hcov : ∀ y, (∃ x, j x = y) ∨ ∃ w, χ w = y := fun y =>
    Types.eq_or_eq_of_isPushout sqT y
  have hjα : ∀ s, j (α s) = χ (mm s) := fun s => (hjχ _ _).2 ⟨s, rfl, rfl⟩
  -- the map from the adjunction space
  have hwd : ∀ u v, G.Rel u v →
      Sum.elim (fun q => j (e.symm q)) (fun z => χ (H z)) u =
        Sum.elim (fun q => j (e.symm q)) (fun z => χ (H z)) v := by
    rintro u v ⟨l, hl, f, hf, τ, hτ, rfl, rfl⟩
    obtain ⟨b, hb⟩ := (h1 _).2 ⟨l, hl, f, hf, τ, hτ, rfl⟩
    have hs : (TopCat.diskBoundaryInclusion k (b, (H (edgeDisk G.m l τ)).2).1,
        (b, (H (edgeDisk G.m l τ)).2).2) = H (edgeDisk G.m l τ) := Prod.ext hb rfl
    have he2 := h2 l hl f hf τ hτ _ hs
    simp only [Sum.elim_inr, Sum.elim_inl]
    rw [← he2, e.symm_apply_apply, hjα, hmm_apply, hs]
  let Φ : Quot G.Rel → Y := Quot.lift (Sum.elim (fun q => j (e.symm q)) (fun z => χ (H z))) hwd
  have hΦc : Continuous Φ := by
    refine continuous_quot_lift _ ?_
    exact Continuous.sumElim (j.hom.continuous.comp e.symm.continuous)
      (χ.hom.continuous.comp H.continuous)
  have hΦl : ∀ q, Φ (Quot.mk _ (.inl q)) = j (e.symm q) := fun _ => rfl
  have hΦr : ∀ z, Φ (Quot.mk _ (.inr z)) = χ (H z) := fun _ => rfl
  have hΦs : Surjective Φ := by
    intro y
    rcases hcov y with ⟨x, rfl⟩ | ⟨w, rfl⟩
    · exact ⟨Quot.mk _ (.inl (e x)), by rw [hΦl, e.symm_apply_apply]⟩
    · exact ⟨Quot.mk _ (.inr (H.symm w)), by rw [hΦr, H.apply_symm_apply]⟩
  -- a point of the new disc on a point of the old complex
  have hmix : ∀ q z, j (e.symm q) = χ (H z) → ∃ s, mm s = H z ∧ e (α s) = q ∧
      Quot.mk G.Rel (.inl q) = Quot.mk G.Rel (.inr z) := by
    intro q z h
    obtain ⟨s, hs1, hs2⟩ := (hjχ _ _).1 h
    have hz : (H z).1 ∈ range (TopCat.diskBoundaryInclusion k) := ⟨s.1, by rw [← hs2]; rfl⟩
    obtain ⟨l, hl, f, hf, τ, hτ, rfl⟩ := (h1 z).1 hz
    have he2 := h2 l hl f hf τ hτ s (by rw [← hmm_apply, hs2])
    refine ⟨s, hs2, by rw [hs1, e.apply_symm_apply], ?_⟩
    refine (Quot.sound ⟨l, hl, f, hf, τ, hτ, rfl, ?_⟩).symm
    rw [← he2, hs1, e.apply_symm_apply]
  have hΦi : Injective Φ := by
    intro a b hab
    induction a using Quot.ind with | _ a => ?_
    induction b using Quot.ind with | _ b => ?_
    rcases a with q | z <;> rcases b with q' | z'
    · rw [hΦl, hΦl] at hab
      rw [e.symm.injective (hjinj hab)]
    · obtain ⟨-, -, -, h⟩ := hmix q z' hab
      exact h
    · obtain ⟨-, -, -, h⟩ := hmix q' z hab.symm
      exact h.symm
    · rw [hΦr, hΦr] at hab
      rw [H.injective (hχinj hab)]
  let Φh : Quot G.Rel ≃ₜ Y :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ ⟨hΦi, hΦs⟩) hΦc
  have hΦh : ∀ a, Φh a = Φ a := fun _ => rfl
  let Ψ : Y ≃ₜ G.toComplex.Space := Φh.symm.trans G.glueHomeomorph
  have hΨj : ∀ x, Ψ (j x) = G.incl (e x) := by
    intro x
    have : Φh.symm (j x) = Quot.mk _ (.inl (e x)) := by
      apply Φh.injective
      rw [Φh.apply_symm_apply, hΦh, hΦl, e.symm_apply_apply]
    simp only [Ψ, Homeomorph.trans_apply, this]
    rfl
  have hΨχ : ∀ z, Ψ (χ (H z)) = G.toComplex.proj ⟨none, z⟩ := by
    intro z
    have : Φh.symm (χ (H z)) = Quot.mk _ (.inr z) := by
      apply Φh.injective
      rw [Φh.apply_symm_apply, hΦh, hΦr]
    simp only [Ψ, Homeomorph.trans_apply, this]
    exact G.glueHomeomorph_inr z
  have hinclinj : Injective G.incl := by
    intro q q' h
    have h' : Ψ (j (e.symm q)) = Ψ (j (e.symm q')) := by rw [hΨj, hΨj, e.apply_symm_apply,
      e.apply_symm_apply, h]
    exact e.symm.injective (hjinj (Ψ.injective h'))
  have hnone : ∀ z z', G.toComplex.proj ⟨none, z⟩ = G.toComplex.proj ⟨none, z'⟩ → z = z' := by
    intro z z' h
    rw [← hΨχ, ← hΨχ] at h
    exact H.injective (hχinj (Ψ.injective h))
  have hY3 : ∀ z q, G.toComplex.proj ⟨none, z⟩ = G.incl q → ∃ s,
      (TopCat.diskBoundaryInclusion k s.1, s.2) = H z ∧ e (α s) = q := by
    intro z q h
    have h' : χ (H z) = j (e.symm q) := by
      apply Ψ.injective; rw [hΨχ, hΨj, e.apply_symm_apply]; exact h
    obtain ⟨s, hs1, hs2, -⟩ := hmix q z h'.symm
    exact ⟨s, hs1, hs2⟩
  refine ⟨Ψ, ?_, hΨj, hΨχ, hinclinj, hnone, hY3⟩
  -- the boundaries
  have hmemFB : ∀ y, y ∈ B' ↔ Ψ y ∈ G.toComplex.freeBoundary := by
    intro y
    rw [G.freeBoundary_toComplex]
    by_cases hy : ∃ w, χ w = y
    · obtain ⟨w, rfl⟩ := hy
      obtain ⟨z, rfl⟩ := H.surjective w
      rw [hχB, hΨχ]
      constructor
      · intro hw
        obtain ⟨l, hl, hatt, τ, hτ, rfl⟩ := (h3 _).1 hw
        exact Or.inl ⟨l, hl, hatt, τ, hτ, rfl⟩
      · rintro (⟨l, hl, hatt, τ, hτ, hq⟩ | ⟨f, hf, hfree, hs, τ, hτ, hq⟩)
        · exact (h3 _).2 ⟨l, hl, hatt, τ, hτ, hnone _ _ hq⟩
        · rw [← G.incl_proj] at hq
          obtain ⟨s, hs1, hs2⟩ := hY3 _ _ hq
          rw [← hs1]
          exact h4 f hf hfree hs τ hτ s hs2
    · push Not at hy
      obtain ⟨x, rfl⟩ := (hcov y).resolve_right (fun ⟨w, hw⟩ => hy w hw)
      have hxα : x ∉ range α := fun ⟨s, hs⟩ => hy (mm s) (by rw [← hs, hjα])
      rw [hjB x hxα, hΨj]
      constructor
      · intro hx
        have hfb : e x ∈ P.freeBoundary := he ▸ mem_image_of_mem e hx
        obtain ⟨f, hf, hfree, τ, hτ, hq⟩ := hfb
        cases hsrc : G.src f with
        | none =>
          refine Or.inr ⟨f, hf, hfree, hsrc, τ, hτ, ?_⟩
          rw [hq, G.incl_proj]
        | some l =>
          exfalso
          obtain ⟨hl, hatt⟩ := G.src_eq_some_iff.1 hsrc
          have hτ' := flipParam_mem (b := G.flag l) hτ
          obtain ⟨b, hb⟩ := (h1 _).2 ⟨l, hl, f, hatt, _, hτ', rfl⟩
          have he2 := h2 l hl f hatt _ hτ' (b, (H (edgeDisk G.m l (flipParam (G.flag l) τ))).2)
            (Prod.ext hb rfl)
          rw [flipParam_flipParam, ← hq] at he2
          exact hxα ⟨_, e.injective he2⟩
      · rintro (⟨l, hl, hatt, τ, hτ, hq⟩ | ⟨f, hf, hfree, hs, τ, hτ, hq⟩)
        · exfalso
          apply hy (H (edgeDisk G.m l τ))
          apply Ψ.injective
          rw [hΨχ, hΨj, hq]
        · rw [← G.incl_proj] at hq
          have hfb : e x ∈ P.freeBoundary := by
            rw [hinclinj hq]; exact ⟨f, hf, hfree, τ, hτ, rfl⟩
          rw [← he] at hfb
          obtain ⟨x', hx', hxx⟩ := hfb
          rwa [e.injective hxx] at hx'
  ext q
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (hmemFB y).1 hy
  · intro hq
    exact ⟨Ψ.symm q, (hmemFB _).2 (by rw [Ψ.apply_symm_apply]; exact hq),
      Ψ.apply_symm_apply q⟩

end TopComb.Surface
