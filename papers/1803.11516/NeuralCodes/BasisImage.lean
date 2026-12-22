module

public import NeuralCodes.CycleBasis
public import NeuralCodes.CellBasis

/-!
# Transporting a triangle cycle basis to natural number labels

An order embedding preserves the canonical orientation of every face. The induced
chain map is therefore a relabelling of coordinates. On triangle coordinates its
range consists exactly of the three-vertex chains of the image complex.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb.SetChain Finsupp

variable {V : Type} [LinearOrder V] (K : AbstractSimplicialComplex V) (e : V ↪o ℕ)

/-- An order embedding sends each oriented simplex to the increasing simplex
on the image face. -/
theorem chainMap_order : chainMap ℤ e = lmapDomain ℤ ℤ (Finset.image e) := by
  apply Finsupp.lhom_ext
  intro s r
  have hp : ((s.sort (· ≤ ·)).map e).Pairwise (· < ·) :=
    s.sortedLT_sort.pairwise.map e (fun _ _ h => e.strictMono h)
  have he : ((s.sort (· ≤ ·)).map e).toFinset = s.image e := by ext; simp
  rw [chainMap_single, oriented_of_pairwise ℤ hp, he, smul_single_one,
    lmapDomain_apply, mapDomain_single]

private theorem image_faces :
    faces (aug (K.toPreAbstractSimplicialComplex.map e)) 3 =
      Set.range (Finset.image e ∘ (Subtype.val : Tri K → Finset V)) := by
  ext s
  constructor
  · rintro ⟨(rfl | hs), hc⟩
    · simp at hc
    obtain ⟨t, ht, rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hs
    rw [Finset.card_image_of_injective _ e.injective] at hc
    exact ⟨⟨t, ht, hc⟩, rfl⟩
  · rintro ⟨⟨t, ht, hc⟩, rfl⟩
    exact ⟨Or.inr (PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨t, ht, rfl⟩),
      (Finset.card_image_of_injective t e.injective).trans hc⟩

/-- Push forward a basis of integral two-cycles to a copy of the complex on ℕ. -/
theorem basis_image {n : ℕ} {b : Fin n → (Tri K →₀ ℤ)} (h : CycleBasis K b) :
    BasisOn (K.toPreAbstractSimplicialComplex.map e)
      (fun i => chainMap ℤ e ((b i).mapDomain Subtype.val)) := by
  let F := chainMap ℤ e ∘ₗ lmapDomain ℤ ℤ (Subtype.val : Tri K → Finset V)
  have hi : Function.Injective (chainMap ℤ e) := by
    rw [chainMap_order]
    exact mapDomain_injective (Finset.image_injective e.injective)
  have hF : Function.Injective F := hi.comp (mapDomain_injective Subtype.val_injective)
  have hr : F.range = supported ℤ ℤ (faces (aug (K.toPreAbstractSimplicialComplex.map e)) 3) := by
    unfold F
    rw [chainMap_order, ← lmapDomain_comp, range_lmapDomain,
      supported_eq_span_single, image_faces, ← Set.range_comp]
    rfl
  refine ⟨fun i => ⟨?_, ?_⟩, ?_, h.independent.map' F (LinearMap.ker_eq_bot.mpr hF)⟩
  · rw [supp, ← hr]
    exact LinearMap.mem_range_self F (b i)
  · rw [bd_chainMap ℤ e.injective, h.cycle, map_zero]
  intro z hz hb
  rw [supp, ← hr] at hz
  obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hz
  change bd ℤ (chainMap ℤ e (w.mapDomain Subtype.val)) = 0 at hb
  rw [bd_chainMap ℤ e.injective] at hb
  obtain ⟨f, hf⟩ := h.span w (hi (hb.trans (map_zero _).symm))
  refine ⟨f, ?_⟩
  simpa only [map_sum, map_smul] using! congrArg F hf

end NeuralCodes.Cells
