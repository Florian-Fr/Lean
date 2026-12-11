module

public import TauCeti.AlgebraicTopology.Homotopy.Whitehead
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Homotopic
public import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
public import TauCeti.Topology.CWComplex.Classical.Extension
public import TauCeti.Topology.CWComplex.Classical.CellularApproximation

@[expose] public section

/-!
# Lifting and uniqueness of maps from low-dimensional CW complexes

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/TruncatedAux.lean`. `TopologicalFLM/TruncatedAux.lean` adapts parts of
`AlgebraicTopology/Homotopy/Whitehead.lean` and `AlgebraicTopology/EilenbergMacLane/Homotopic.lean`
for truncated targets of TauCeti (TauCetiProject/TauCeti @ d91980bd, Apache-2.0, copyright (c) 2026
the Tau Ceti contributors).
-/

noncomputable section
universe u v
open Metric Set Topology Topology.RelCWComplex TauCeti ContinuousMap
open scoped unitInterval Topology.Homotopy
namespace TopComb.Truncated
def IsType (Y : Type*) [TopologicalSpace Y] (r : ℕ) :=
  ∀ n, r < n → ∀ y : Y, Subsingleton (π_ n Y y)
def Small {X : Type*} [TopologicalSpace X] (C : Set X) [CWComplex C] (r : ℕ) :=
  ∀ n, Nonempty (cell C n) → n ≤ r
section
variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y] {f : C(X, Y)}
variable {X' : Type*} [TopologicalSpace X'] [T2Space X'] {C : Set X'} [CWComplex C]
theorem lift_low {d : ℕ} (hf : f.IsNConnected d) (hc : Small C d) (g : C(C, Y)) :
    ∃ g' : C(C, X), (f.comp g').Homotopic g := by
  open TauCeti TauCeti.MappingCylinder in
  -- Compress `mkBase f ∘ g : C → M_f` into the bottom face `range (incl f)`, to which every point
  -- of the mapping cylinder is joined by a path.
  obtain ⟨g₁, hg₁, hrange⟩ := exists_homotopicRel_range_subset_of_relHomotopyGroup
    (C := C) (D := ∅) (Y := TopCat.of (MappingCylinder f)) (B := range (incl f))
    (fun _ ↦ exists_mem_range_incl_joined hf.exists_joined)
    (fun n hn b ↦ hf.subsingleton_relHomotopyGroup_mappingCylinder _ (by simpa using (show n < d from hc _ hn)) b) ((mkBase f).comp g)
    (fun _ hx ↦ absurd hx (notMem_empty _))
  -- Read the compressed map in `X` through the homeomorphism `X ≃ₜ range (incl f)`.
  let ψ := inclHomeomorph f
  let g' : C(C, X) := (ψ.symm : C(range (incl f), X)).comp
    ⟨fun c ↦ (⟨g₁ c, hrange (mem_range_self c)⟩ : range (incl f)), g₁.continuous.subtype_mk _⟩
  have hg' : (incl f).comp g' = g₁ := by
    ext c
    rw [ContinuousMap.comp_apply, ← inclHomeomorph_apply_coe]
    exact congrArg Subtype.val (ψ.apply_symm_apply ⟨g₁ c, hrange (mem_range_self c)⟩)
  -- Then `f ∘ g' = proj ∘ incl ∘ g' = proj ∘ g₁ ≃ proj ∘ mkBase ∘ g = g`.
  refine ⟨g', ?_⟩
  have h := (ContinuousMap.Homotopic.refl (proj f)).comp hg₁.homotopic.symm
  rwa [← comp_assoc, proj_comp_mkBase, id_comp, ← hg', ← comp_assoc, proj_comp_incl] at h

theorem unique_low {d : ℕ} (hf : f.IsNConnected (d+1)) (hc : Small C d)
    {g₀ g₁ : C(C, X)} (h : (f.comp g₀).Homotopic (f.comp g₁)) : g₀.Homotopic g₁ := by
  open TauCeti TauCeti.MappingCylinder in
  -- In `M_f`, `incl ∘ gᵢ ≃ mkBase ∘ f ∘ gᵢ` by the deformation onto the base.
  have hM : ((incl f).comp g₀).Homotopic ((incl f).comp g₁) := by
    have h₀ := (incl_homotopic_mkBase_comp (f := f)).comp (ContinuousMap.Homotopic.refl g₀)
    have h₁ := (incl_homotopic_mkBase_comp (f := f)).comp (ContinuousMap.Homotopic.refl g₁)
    rw [comp_assoc] at h₀ h₁
    exact h₀.trans (((ContinuousMap.Homotopic.refl (mkBase f)).comp h).trans h₁.symm)
  obtain ⟨F⟩ := hM
  -- Read `F` on the cylinder `C × I`, a CW complex relative to its two ends `C × {0, 1}`, which
  -- `F` maps into the bottom face; compress it into the bottom face relative to the ends.
  let _ := relCWComplexCylinder C (∅ : Set X')
  let Φ : C(↥(C ×ˢ (univ : Set I)), TopCat.of (MappingCylinder f)) :=
    ⟨fun p ↦ F (p.1.2, ⟨p.1.1, p.2.1⟩), by fun_prop⟩
  have hΦ : MapsTo Φ {p | (p : X' × I) ∈ C ×ˢ {0, 1} ∪ ∅ ×ˢ univ} (range (incl f)) := by
    rintro ⟨⟨x, t⟩, hx, -⟩ (⟨-, (rfl | rfl)⟩ | ⟨⟨⟩, -⟩)
    · exact ⟨g₀ ⟨x, hx⟩, (F.apply_zero _).symm⟩
    · exact ⟨g₁ ⟨x, hx⟩, (F.apply_one _).symm⟩
  obtain ⟨Φ', ⟨H⟩, hrange⟩ := exists_homotopicRel_range_subset_of_relHomotopyGroup
    (C := C ×ˢ (univ : Set I)) (D := C ×ˢ {0, 1} ∪ ∅ ×ˢ univ)
    (Y := TopCat.of (MappingCylinder f)) (B := range (incl f)) (fun h ↦ isEmptyElim h.some)
    (fun n hn b ↦ hf.subsingleton_relHomotopyGroup_mappingCylinder _ (by
      rw [Nat.card_fin]; exact Nat.lt_succ_of_le (hc n ⟨cellCylinderEquiv n hn.some⟩)) b) Φ hΦ
  -- The compressed homotopy agrees with `F` on the ends; read it in `X` through
  -- `X ≃ₜ range (incl f)`.
  let ψ := inclHomeomorph f
  let κ : C(I × C, ↥(C ×ˢ (univ : Set I))) :=
    ⟨fun q ↦ ⟨(q.2, q.1), q.2.2, mem_univ _⟩, by fun_prop⟩
  have hend (c : C) (t : I) (ht : t ∈ ({0, 1} : Set I)) : Φ' (κ (t, c)) = F (t, c) :=
    (H.fst_eq_snd (Or.inl ⟨c.2, ht⟩)).symm
  refine ⟨⟨(ψ.symm : C(range (incl f), X)).comp
    ((⟨fun p ↦ ⟨Φ' p, hrange (mem_range_self p)⟩, Φ'.continuous.subtype_mk _⟩ :
      C(↥(C ×ˢ (univ : Set I)), range (incl f))).comp κ), fun c ↦ ?_, fun c ↦ ?_⟩⟩
  · refine ψ.symm_apply_eq.2 (Subtype.ext ?_)
    exact (hend c 0 (Or.inl rfl)).trans ((F.apply_zero c).trans (inclHomeomorph_apply_coe _).symm)
  · refine ψ.symm_apply_eq.2 (Subtype.ext ?_)
    exact (hend c 1 (Or.inr rfl)).trans ((F.apply_one c).trans (inclHomeomorph_apply_coe _).symm)

end
variable {Y : Type v} [TopologicalSpace Y]
theorem diag (n : ℕ) (hY : ∀ y : Y, Subsingleton (π_ (n+1) Y y)) (b : diagonal Y) :
    Subsingleton (RelHomotopyGroup (Fin n)
      ⟨TopPair.ofSubset (X := TopCat.of (Y × Y)) (diagonal Y), b⟩) := by
  -- The diagonal is a retract of `Y × Y`, so its inclusion is injective on homotopy groups.
  let r : C(Y × Y, diagonal Y) := ⟨fun p ↦ ⟨(p.1, p.1), rfl⟩, by fun_prop⟩
  have hr : r (b : Y × Y) = b := Subtype.ext (Prod.ext rfl b.2)
  have hrι : r.comp (ContinuousMap.subtypeVal (diagonal Y)) = ContinuousMap.id _ := by
    ext ⟨p, hp⟩
    · simp [r]
    · simpa [r] using hp
  -- `π_{n+2}(Y × Y, b)` is the product of two homotopy groups of `Y`.
  have hY' (y : Y) : Subsingleton (HomotopyGroup (Option (Fin n)) Y y) :=
    (HomotopyGroup.congrEquiv (finSuccEquiv n)).subsingleton_congr.1 (hY y)
  have hYY : Subsingleton (HomotopyGroup (Option (Fin n)) (Y × Y) (b : Y × Y)) :=
    (HomotopyGroup.prodEquiv (b : Y × Y).1 (b : Y × Y).2).subsingleton_congr.2 inferInstance
  -- The absolute group of the pair is `π_{n+2}(Y × Y, b)` up to unfolding `TopPair.ofSubset`, so
  -- `hYY` is passed explicitly rather than found by instance search.
  exact RelHomotopyGroup.subsingleton_of_injective_of_surjective
    (Function.LeftInverse.injective (g := HomotopyGroup.map r hr)
      (HomotopyGroup.map_map_of_comp_eq_id r _ rfl hr hrι))
    (@Function.surjective_to_subsingleton _ _ _ hYY _)

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

theorem agree {r : ℕ} (low : ∀ n, Nonempty (cell C n) → r < n)
    (hY : IsType Y r) {f g : C(C, Y)}
    (hfg : ∀ x : C, (x : X) ∈ D → f x = g x) :
    f.HomotopicRel g {x : C | (x : X) ∈ D} := by
  -- Deform `(f, g)` into the diagonal relative to `D`, and project to either factor.
  obtain ⟨G, hG, hGΔ⟩ := exists_homotopicRel_range_subset_of_relHomotopyGroup
    (Y := TopCat.of (Y × Y)) (B := diagonal Y) (fun h ↦ (Nat.not_lt_zero _ (low _ h)).elim)
    (fun n hn b ↦ diag n (fun y => hY _ (low _ hn) y) b)
    (f.prodMk g) fun x hx ↦ hfg x hx
  have hG' : ContinuousMap.fst.comp G = ContinuousMap.snd.comp G := by
    ext x
    exact hGΔ ⟨x, rfl⟩
  have h₁ := hG.comp_continuousMap ContinuousMap.fst
  have h₂ := hG.comp_continuousMap ContinuousMap.snd
  have hf : ContinuousMap.fst.comp (f.prodMk g) = f := by ext; simp
  have hg : ContinuousMap.snd.comp (f.prodMk g) = g := by ext; simp
  rw [hf, hG'] at h₁
  rw [hg] at h₂
  exact h₁.trans h₂.symm

end TopComb.Truncated
