module

public import TopComb.HW.FKTLemma5Sub
public import TopComb.HW.FKTLemma6
public import TopComb.HW.PWZ

@[expose] public section

/-!
# Step B of Weber's theorem: double points in the situation of Prop. 7

The situation is that of Weber's Prop. 7 (`WeberProp7Stmt`): `f` affine on a subdivision `L₁` of
`K` with Weber's invariant, injective on the faces `S` of `L`, `σ ∉ S` new and maximal, `τ ∈ S` the
first face that does not meet `σ` cleanly.

* `notMem_facet_of_double`: a double point of `(σ, τ)` off `f(σ ∩ τ)` misses the images of the
  facets of `σ` and `τ` (the double points lie in the open faces, `mem_openFace_of_double`);
* `mem_of_product`: a set that is a product in a two-sided collar contains the base of each of its
  collar points;
* `exists_tgp_of_mem`: for a face `T ∈ S` disjoint from `σ`, `f(T) ∩ f(τ)` lies in the images of
  the facets of `τ`.

## References

* [We67] C. Weber, *Plongements de polyèdres dans le domaine métastable*, Comment. Math. Helv. 42
  (1967) 1–27, §6.
-/

noncomputable section

open Set Filter Topology Metric Geometry
open scoped Finset

namespace TopComb.HW

variable {N d : ℕ}

/-- Closed faces are monotone in their vertex sets. -/
theorem face_subset_face_of_subset {σ τ : Finset (Fin (N + 1))} (h : σ ⊆ τ) : face σ ⊆ face τ :=
  fun _ hx => ⟨hx.1, hx.2.trans h⟩

/-- A property of all `δ ∈ (0, δ₀]` holds for all small `δ > 0`. -/
theorem eventually_of_forall_le {P : ℝ → Prop} (h : ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → P δ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), P δ := by
  obtain ⟨δ₀, hδ₀, h⟩ := h
  filter_upwards [Ioc_mem_nhdsGT hδ₀] with δ hδ using h δ hδ.1 hδ.2

/-- **Double points of `(σ, τ)` off `f(σ ∩ τ)` miss the images of the facets** in the situation
of Prop. 7: they come from points of the open faces (`mem_openFace_of_double`), and `f` is
injective on `σ` and on `τ`. -/
theorem notMem_facet_of_double {K : Cx N} {S : Set (Finset (Fin (N + 1)))}
    {σ τ : Finset (Fin (N + 1))} (hSK : S ⊆ K.faces) (hσK : σ ∈ K.faces) (hσS : σ ∉ S)
    (hlow : ∀ τ ∈ K.faces, #τ < #σ → τ ∈ S) (hdown : ∀ τ ∈ S, ∀ τ' ⊆ τ, τ'.Nonempty → τ' ∈ S)
    {rank : Finset (Fin (N + 1)) → ℕ} (hmono : ∀ τ ∈ S, ∀ τ' ∈ S, τ' ⊂ τ → rank τ' < rank τ)
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : WInv K f) (hfS : InjOn f (spaceOf S))
    (hτS : τ ∈ S) (hfirst : ∀ τ' ∈ S, rank τ' < rank τ → Clean f σ τ') {z : Fin d → ℝ}
    (hzσ : z ∈ f '' face σ) (hzτ : z ∈ f '' face τ) (hzρ : z ∉ f '' face (σ ∩ τ)) :
    (∀ i ∈ σ, z ∉ f '' face (σ.erase i)) ∧ (∀ i ∈ τ, z ∉ f '' face (τ.erase i)) := by
  obtain ⟨x, hx, rfl⟩ := hzσ
  obtain ⟨y, hy, hyx⟩ := hzτ
  have hτK : τ ∈ K.faces := hSK hτS
  have hne : x ≠ y := by
    rintro rfl
    exact hzρ ⟨x, (face_inter σ τ).symm ▸ ⟨hx, hy⟩, rfl⟩
  obtain ⟨hxo, hyo, -⟩ :=
    mem_openFace_of_double hSK hσK hσS hlow hdown hmono hf hfS hτS hfirst hx hy hyx.symm hne
  refine ⟨fun i hi ⟨w, hw, hwx⟩ => ?_, fun i hi ⟨w, hw, hwy⟩ => ?_⟩
  · have hw' : w ∈ face σ := ⟨hw.1, hw.2.trans (Finset.erase_subset i σ)⟩
    have hwx' : w = x := hf.2.1 σ hσK hw' hx hwx
    rw [hwx'] at hw
    exact Finset.notMem_erase i σ (hw.2 (by rw [hxo.2]; exact hi))
  · have hw' : w ∈ face τ := ⟨hw.1, hw.2.trans (Finset.erase_subset i τ)⟩
    have hwy' : w = y := hf.2.1 τ hτK hw' hy (hwy.trans hyx.symm)
    rw [hwy'] at hw
    exact Finset.notMem_erase i τ (hw.2 (by rw [hyo.2]; exact hi))

section Collar

variable {Q L : Set (Fin d → ℝ)} {κ : (Fin d → ℝ) × ℝ → Fin d → ℝ}
  {ρ' : (Fin d → ℝ) → (Fin d → ℝ) × ℝ} {g : (Fin d → ℝ) → ℝ}

/-- **A set that is a product in the collar contains the base of each of its collar points.** -/
theorem mem_of_product {G : (Fin d → ℝ) → ℝ}
    (hc : RelRegNbhd.IsTwoSidedCollar Q {z | G z = 1} κ ρ' g) {W : Set (Fin d → ℝ)} {a b : ℝ}
    (hW : κ '' ((W ∩ {z | G z = 1}) ×ˢ Icc (-1 : ℝ) 1) = W ∩ {z | a ≤ G z ∧ G z ≤ b})
    {y : Fin d → ℝ} (hy : G y = 1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (hsh : a ≤ G (κ (y, t)))
    (hsh' : G (κ (y, t)) ≤ b) (hyt : κ (y, t) ∈ W) : y ∈ W := by
  have hm : κ (y, t) ∈ W ∩ {z | a ≤ G z ∧ G z ≤ b} := ⟨hyt, hsh, hsh'⟩
  rw [← hW] at hm
  obtain ⟨⟨y', t'⟩, ⟨hy', ht'⟩, he⟩ := hm
  have h1 := hc.ρκ (y', t') ⟨hy'.2, ht'⟩
  rw [he, hc.ρκ (y, t) ⟨hy, ht⟩] at h1
  rw [Prod.mk.injEq] at h1
  rw [h1.1]
  exact hy'.1

end Collar

section Weber

variable {K : Cx N} {L₁ : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
  {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {σ τ : Finset (Fin (N + 1))}
  {γ : Finset (Fin (N + 1) → ℝ)}

/-- **The general-position hypothesis of Weber's Lemma 5 for the faces `T ∈ S` disjoint from `σ`**:
in the situation of Prop. 7, `f(T) ∩ f(τ)` lies in the images of the facets of `τ`
(`prop7_face_hyps`), so the extra set can be taken empty. -/
theorem exists_tgp_of_mem {K : Cx N} {S : Set (Finset (Fin (N + 1)))}
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : WInv K f) (hfS : InjOn f (spaceOf S))
    {σ τ T : Finset (Fin (N + 1))} (hσK : σ ∈ K.faces) (hσS : σ ∉ S)
    (hdown : ∀ τ ∈ S, ∀ τ' ⊆ τ, τ'.Nonempty → τ' ∈ S) (hρne : (σ ∩ τ).Nonempty) (hτS : τ ∈ S)
    (hTK : T ∈ K.faces) (hTS : T ∈ S) (hTσ : Disjoint σ T) (m : ℤ) :
    ∃ Z : Set (Fin d → ℝ), DimLE Z m ∧
      f '' face T ∩ f '' face τ ⊆ (⋃ i ∈ τ, f '' face (τ.erase i)) ∪ Z :=
  ⟨∅, dimLE_empty m, fun _ hx => Or.inl ((prop7_face_hyps hfS hσS hdown
    (hρne.mono Finset.inter_subset_left) hτS hTS (clean_of_disjoint hf hσK hTK hTσ)
    (not_subset_of_disjoint hρne hTσ)).2.1 hx)⟩

end Weber

end TopComb.HW
