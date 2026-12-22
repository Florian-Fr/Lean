module

public import GHSpheres.KatzNeighborhood
public import GHSpheres.KatzSubdivision

@[expose] public section

/-!
# Comparing flag complexes using common neighborhoods

For an inclusion of flag complexes on the same vertices, consider the common
neighbors of each larger face using the smaller adjacency relation. If each
such set admits cones over its finite subsets, these sets carry a homotopy
inverse on the subdivision, and the inclusion is a homotopy equivalence.
-/

noncomputable section
namespace GHSpheres.Katz

open TopComb AbstractSimplicialComplex
open scoped ContinuousMap

variable {ι : Type*} {G H : FlagComplex.Data ι}
variable (g : FlagComplex.Refl G) (h : FlagComplex.Refl H)

local notation "K" => FlagComplex.complex G g
local notation "L" => FlagComplex.complex H h

private theorem homotopic_id (f : C((K).Realization, (K).Realization))
    (hf : ∀ x : (sd K).Realization, ∃ s ∈ x.1.support,
      f (baryHomeo K x) ∈ neighborhood g s.1) :
    f.Homotopic (ContinuousMap.id _) := by
  let D := antitoneCarrier K (neighborhood g)
    (fun _ _ _ _ hu => neighborhood_antitone g hu)
    (fun _ hs => contractible_neighborhood g (cones_of_face g hs))
  let b : C((sd K).Realization, (K).Realization) := baryHomeo K
  let c : C((K).Realization, (sd K).Realization) := (baryHomeo K).symm
  have h₁ : D.Carries (f.comp b) := hf
  have h₂ : D.Carries b := by
    intro x
    obtain ⟨s, hs, he, -⟩ := bary_support x
    refine ⟨s, hs, ?_⟩
    intro i hi
    change i ∈ (baryHomeo K x).1.support at hi
    rw [he] at hi
    exact s.2.2 i hi
  have hc : b.comp c = ContinuousMap.id _ :=
    ContinuousMap.ext fun _ => (baryHomeo K).apply_symm_apply _
  have ht := (D.homotopic h₁ h₂).comp (ContinuousMap.Homotopic.refl c)
  rw [ContinuousMap.comp_assoc, hc, ContinuousMap.comp_id] at ht
  exact ht

/-- The inclusion of two flag complexes from their edge relations. -/
theorem flag_le (hle : ∀ x y, G.R x y → H.R x y) : K ≤ L := by
  intro s hs
  exact ⟨hs.1, fun x hx y hy => hle x y (hs.2 _ hx _ hy)⟩

/-- The finite cone criterion makes the inclusion a homotopy equivalence. -/
theorem flag_equivalence (hle : ∀ x y, G.R x y → H.R x y)
    (hc : ∀ s ∈ L, Cones G s) :
    ∃ e : (K).Realization ≃ₕ (L).Realization,
      ∀ x, e x = realizationMap (flag_le g h hle) x := by
  let hKL := flag_le g h hle
  let i : C((K).Realization, (L).Realization) :=
    ⟨realizationMap hKL, continuous_realizationMap hKL⟩
  let D := antitoneCarrier L (neighborhood g)
    (fun _ _ _ _ hu => neighborhood_antitone g hu)
    (fun s hs => contractible_neighborhood g (hc s hs))
  obtain ⟨f, hf⟩ := D.exists_map
  let j : C((L).Realization, (K).Realization) :=
    f.comp ((baryHomeo L).symm : C((L).Realization, (sd L).Realization))
  refine ⟨⟨i, j, homotopic_id g (j.comp i) ?_, homotopic_id h (i.comp j) ?_⟩, fun _ => rfl⟩
  · intro x
    obtain ⟨s, hs, he⟩ := hf (sdMap hKL x)
    obtain ⟨t, ht, ht'⟩ := sdMap_support hKL x s hs
    refine ⟨t, ht, ?_⟩
    change f ((baryHomeo L).symm (realizationMap hKL (baryHomeo K x))) ∈ neighborhood g t.1
    rwa [← bary_sdMap, Homeomorph.symm_apply_apply, ht']
  · intro x
    obtain ⟨s, hs, he⟩ := hf x
    refine ⟨s, hs, ?_⟩
    change realizationMap hKL (f ((baryHomeo L).symm (baryHomeo L x))) ∈ neighborhood h s.1
    rw [Homeomorph.symm_apply_apply]
    intro a ha b hb
    rw [realizationMap_val] at ha
    exact hle _ _ (he ha b hb)

end GHSpheres.Katz
