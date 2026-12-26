module

public import TopComb.CubeComplexes.CubicalComplex
public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Invariant cubes of group actions on median graphs

* `TopComb.CubeComplexes.IsMedianGraph.finite_geodHull`: the convex hull of a finite set of vertices
  of a median graph is finite. (The graph need not be locally finite.)
* `TopComb.CubeComplexes.IsMedianGraph.exists_invariant_cube`: **a group that acts on a median graph
  with a finite orbit leaves a cube invariant.** So the centre of the cube is a fixed point in the
  cube complex.
* `TopComb.CubeComplexes.IsMedianGraph.exists_invariant_cube_of_finite`: the case of a finite group.

A minimal nonempty invariant finite convex set `K` is a cube: the translates of a minimal halfspace
`A` of `K` and Helly's theorem show that the complement of `A` is a translate of `A`, so any two
hyperplanes of `K` cross.

## References

* M. Roller, *Poc sets, median algebras and group actions*, Habilitationsschrift, Regensburg, 1998.
* M. Sageev, *CAT(0) cube complexes and groups*, lecture notes.
-/

@[expose] public section

open Set Function

namespace TopComb.CubeComplexes

variable {V : Type*} {G : SimpleGraph V}

/-- The convex hull of a set of vertices: the intersection of the convex sets that contain it. -/
def geodHull (G : SimpleGraph V) (O : Set V) : Set V := ⋂₀ {C | IsGeodConvex G C ∧ O ⊆ C}

theorem isGeodConvex_geodHull (O : Set V) : IsGeodConvex G (geodHull G O) :=
  isGeodConvex_sInter fun _ hC => hC.1

theorem subset_geodHull (O : Set V) : O ⊆ geodHull G O := subset_sInter fun _ hC => hC.2

theorem geodHull_subset {O C : Set V} (hC : IsGeodConvex G C) (h : O ⊆ C) : geodHull G O ⊆ C :=
  sInter_subset_of_mem ⟨hC, h⟩

namespace IsMedianGraph

variable (h : IsMedianGraph G)

include h

/-- **The convex hull of a finite set** of vertices of a median graph is finite. -/
theorem finite_geodHull {O : Set V} (hO : O.Finite) : (geodHull G O).Finite := by
  rcases O.eq_empty_or_nonempty with rfl | ⟨o, ho⟩
  · exact finite_empty.subset (geodHull_subset (fun _ (hx : _ ∈ (∅ : Set V)) => hx.elim) subset_rfl)
  let S (x : V) : Set (Set V) := {H | IsHalfspace G H ∧ x ∈ H ∧ o ∉ H}
  have hfin : (⋃ y ∈ O, separating G y o).Finite := hO.biUnion fun y _ => h.finite_separating y o
  refine Finite.of_finite_image (f := S) (hfin.finite_subsets.subset ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩ H ⟨hH, hxH, hoH⟩
    by_contra hn
    refine geodHull_subset hH.2 (fun y hy hyH => hn ?_) hx hxH
    exact mem_biUnion hy ⟨hH, hyH, hoH⟩
  · intro x _ y _ hxy
    have key (H : Set V) (hH : IsHalfspace G H) (hoH : o ∉ H) : x ∈ H ↔ y ∈ H := by
      have := Set.ext_iff.1 hxy H
      exact ⟨fun hx => (this.1 ⟨hH, hx, hoH⟩).2.1, fun hy => (this.2 ⟨hH, hy, hoH⟩).2.1⟩
    refine h.eq_of_forall_mem_iff fun H hH => ?_
    by_cases hoH : o ∈ H
    · exact not_iff_not.1 (key Hᶜ hH.compl (not_not.2 hoH))
    · exact key H hH hoH

/-- **Sets in which any two hyperplanes cross are cubes.** Let `K` be a nonempty finite convex set
of vertices such that any two halfspaces `A ≠ B` of `K` that are not complementary meet. Then `K` is
the vertex set of a cube. -/
theorem mem_cubesOf_of_crossing {K : Set V} (hK : IsGeodConvex G K) (hfin : K.Finite)
    (hne : K.Nonempty) (hcross : ∀ H, IsHalfspace G H → ∀ H', IsHalfspace G H' →
      (H ∩ K).Nonempty → (H' ∩ K).Nonempty → H' ∩ K ≠ Hᶜ ∩ K → (H ∩ H' ∩ K).Nonempty) :
    K ∈ cubesOf G := by
  classical
  obtain ⟨v, hv⟩ := hne
  -- the halfspaces of `K` that do not contain `v`
  let W : Set (Set V) := {A | A.Nonempty ∧ v ∉ A ∧ ∃ H, IsHalfspace G H ∧ A = H ∩ K}
  have hW : W.Finite := hfin.finite_subsets.subset (by
    rintro _ ⟨-, -, H, -, rfl⟩; exact inter_subset_right)
  have := hW.to_subtype
  have := Fintype.ofFinite W
  have hmem (H : Set V) (hH : IsHalfspace G H) (hvH : v ∉ H) (x : V) (hx : x ∈ K) (hxH : x ∈ H) :
      H ∩ K ∈ W := ⟨⟨x, hxH, hx⟩, fun h => hvH h.1, H, hH, rfl⟩
  -- a vertex of `K` is determined by the members of `W` that contain it
  have hext {x y : V} (hx : x ∈ K) (hy : y ∈ K) (hxy : ∀ A ∈ W, x ∈ A ↔ y ∈ A) : x = y := by
    have key (H : Set V) (hH : IsHalfspace G H) (hvH : v ∉ H) : x ∈ H ↔ y ∈ H := by
      constructor
      · exact fun h' => ((hxy _ (hmem H hH hvH x hx h')).1 ⟨h', hx⟩).1
      · exact fun h' => ((hxy _ (hmem H hH hvH y hy h')).2 ⟨h', hy⟩).1
    refine h.eq_of_forall_mem_iff fun H hH => ?_
    by_cases hvH : v ∈ H
    · exact not_iff_not.1 (key Hᶜ hH.compl (not_not.2 hvH))
    · exact key H hH hvH
  -- all choices of sides are realized
  have hex (T : Finset W) : ∃ x ∈ K, ∀ A : W, x ∈ A.1 ↔ A ∈ T := by
    choose H hH hAH using fun A : W => A.2.2.2
    let D (A : W) : Set V := if A ∈ T then H A else (H A)ᶜ
    have hD (A : W) : IsHalfspace G (D A) := by
      by_cases hA : A ∈ T
      · simpa only [D, ite_eq_left hA] using hH A
      · simpa only [D, ite_eq_right hA] using (hH A).compl
    have hDK (A : W) : (D A ∩ K).Nonempty := by
      by_cases hA : A ∈ T
      · simpa only [D, ite_eq_left hA, ← hAH] using A.2.1
      · simp only [D, ite_eq_right hA]
        exact ⟨v, fun hv' => A.2.2.1 (hAH A ▸ ⟨hv', hv⟩), hv⟩
    have hDD (A B : W) : (D A ∩ D B ∩ K).Nonempty := by
      rcases eq_or_ne A B with rfl | hAB
      · rw [inter_self]; exact hDK A
      refine hcross _ (hD A) _ (hD B) (hDK A) (hDK B) fun heq => ?_
      have hvD (A : W) : v ∈ D A ↔ A ∉ T := by
        have hvA : v ∉ H A := fun hv' => A.2.2.1 (hAH A ▸ ⟨hv', hv⟩)
        by_cases hA : A ∈ T <;> simp [D, hA, hvA]
      have h₁ : v ∈ D B ↔ v ∉ D A := by simpa [hv] using Set.ext_iff.1 heq v
      rw [hvD, hvD, not_not] at h₁
      refine hAB (Subtype.ext ?_)
      rw [hAH A, hAH B]
      by_cases hB : B ∈ T
      · have hA : A ∉ T := fun hA => h₁.2 hA hB
        simpa [D, hA, hB] using heq.symm
      · have hA : A ∈ T := h₁.1 hB
        have h₂ : (H B)ᶜ ∩ K = (H A)ᶜ ∩ K := by simpa [D, hA, hB] using heq
        ext x
        have h₃ := Set.ext_iff.1 h₂ x
        simp only [mem_inter_iff, mem_compl_iff] at h₃ ⊢
        tauto
    obtain ⟨x, hx⟩ := h.exists_mem_forall_of_pairwise_inter Finset.univ
      (fun A : Option W => A.elim K fun A => D A ∩ K) (by
        rintro (_ | A) -
        exacts [hK, (hD A).1.inter hK]) (by
        rintro (_ | A) - (_ | B) -
        · exact ⟨v, hv, hv⟩
        · exact (hDK B).mono fun x (hx : x ∈ D B ∩ K) => ⟨hx.2, hx⟩
        · exact (hDK A).mono fun x (hx : x ∈ D A ∩ K) => ⟨hx, hx.2⟩
        · exact (hDD A B).mono fun x (hx : x ∈ D A ∩ D B ∩ K) =>
            ⟨⟨hx.1.1, hx.2⟩, hx.1.2, hx.2⟩)
    have hxK : x ∈ K := hx none (Finset.mem_univ _)
    refine ⟨x, hxK, fun A => ?_⟩
    have hxA : x ∈ D A := (hx (some A) (Finset.mem_univ _)).1
    rw [hAH A]
    by_cases hA : A ∈ T
    · simp only [D, ite_eq_left hA] at hxA; simp [hA, hxA, hxK]
    · simp only [D, ite_eq_right hA] at hxA; simp [hA, show x ∉ H A from hxA]
  choose φ hφK hφ using hex
  have hφinj : Injective φ := fun S T hST => Finset.ext fun A => by rw [← hφ S, ← hφ T, hST]
  have hcube : IsCubeMap G φ := by
    refine ⟨hφinj, fun T A hA => ?_⟩
    have hne : φ (insert A T) ≠ φ T := fun he =>
      hA (hφinj he ▸ Finset.mem_insert_self A T)
    obtain ⟨w, hw, hd⟩ := exists_adj_dist_add_one h.connected hne
    have hwI : w ∈ geodInterval G (φ (insert A T)) (φ T) := by
      rw [mem_geodInterval, SimpleGraph.dist_eq_one_iff_adj.2 hw, hd]
    have hwK := hK (hφK _) (hφK _) hwI
    -- `w` agrees with one of the two vertices
    have hoff (B : W) (hB : B ≠ A) : w ∈ B.1 ↔ φ T ∈ B.1 := by
      obtain ⟨-, -, H, hH, hBH⟩ := B.2
      have h₁ : φ (insert A T) ∈ B.1 ↔ φ T ∈ B.1 := by simp [hφ, hB]
      by_cases hT : φ T ∈ B.1
      · refine iff_of_true ?_ hT
        rw [hBH] at h₁ hT ⊢
        exact ⟨hH.1 (h₁.2 hT).1 hT.1 hwI, hwK⟩
      · refine iff_of_false ?_ hT
        have h₂ := mt h₁.1 hT
        rw [hBH] at hT h₂ ⊢
        exact fun hw' => hH.2 (fun h' => h₂ ⟨h', hφK _⟩) (fun h' => hT ⟨h', hφK _⟩) hwI hw'.1
    by_cases hwA : w ∈ A.1
    · have : w = φ (insert A T) := hext hwK (hφK _) fun B hB => by
        rcases eq_or_ne (⟨B, hB⟩ : W) A with rfl | hBA
        · exact iff_of_true hwA ((hφ _ ⟨B, hB⟩).2 (Finset.mem_insert_self _ _))
        · rw [hoff ⟨B, hB⟩ hBA, hφ T ⟨B, hB⟩, hφ (insert A T) ⟨B, hB⟩, Finset.mem_insert,
            or_iff_right hBA]
      exact this ▸ hw
    · refine absurd (hext hwK (hφK _) fun B hB => ?_) hw.ne
      rcases eq_or_ne (⟨B, hB⟩ : W) A with rfl | hBA
      · exact iff_of_false hwA (mt (hφ _ ⟨B, hB⟩).1 hA)
      · exact hoff ⟨B, hB⟩ hBA
  have hrange : range φ = K := by
    refine Subset.antisymm (range_subset_iff.2 hφK) fun x hx => ?_
    refine ⟨Finset.univ.filter fun A : W => x ∈ A.1, hext (hφK _) hx fun A hA => ?_⟩
    exact (hφ _ ⟨A, hA⟩).trans (by simp)
  exact hrange ▸ hcube.range_mem

variable {Γ : Type*} [Group Γ] [MulAction Γ V]

/-- **Invariant cubes.** If a group acts on a median graph by automorphisms and has a finite orbit,
then it leaves a cube invariant. -/
theorem exists_invariant_cube (hΓ : ∀ (g : Γ) x y, G.Adj x y → G.Adj (g • x) (g • y))
    (x₀ : V) (hx₀ : (MulAction.orbit Γ x₀).Finite) :
    ∃ C ∈ cubesOf G, ∀ g : Γ, (g • ·) '' C = C := by
  classical
  let e (g : Γ) : G ≃g G := ⟨MulAction.toPerm g, fun {x y} => ⟨fun hxy => by
    simpa using hΓ g⁻¹ _ _ hxy, hΓ g x y⟩⟩
  have hconv {C : Set V} (hC : IsGeodConvex G C) (g : Γ) : IsGeodConvex G ((g • ·) '' C) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z hz
    refine ⟨g⁻¹ • z, hC hx hy ?_, smul_inv_smul g z⟩
    have hd (a b : V) : G.dist (g • a) (g • b) = G.dist a b := (e g).dist_eq a b
    rw [mem_geodInterval] at hz ⊢
    rw [← hd x, ← hd _ y, ← hd x y, smul_inv_smul]
    exact hz
  have hcompl (C : Set V) (g : Γ) : ((g • ·) '' C)ᶜ = (g • ·) '' Cᶜ :=
    (image_compl_eq (MulAction.bijective g)).symm
  have hhalf {H : Set V} (hH : IsHalfspace G H) (g : Γ) : IsHalfspace G ((g • ·) '' H) :=
    ⟨hconv hH.1 g, by rw [hcompl]; exact hconv hH.2 g⟩
  have hsub {C : Set V} (hC : ∀ (g : Γ), ∀ x ∈ C, g • x ∈ C) (g : Γ) : (g • ·) '' C = C := by
    refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hC g x hx) fun x hx => ?_
    exact ⟨g⁻¹ • x, hC _ x hx, smul_inv_smul g x⟩
  -- a minimal nonempty finite convex invariant set
  let 𝒦 : Set (Set V) := {K | IsGeodConvex G K ∧ K.Finite ∧ K.Nonempty ∧ ∀ g : Γ, (g • ·) '' K = K}
  have h𝒦 : geodHull G (MulAction.orbit Γ x₀) ∈ 𝒦 := by
    refine ⟨isGeodConvex_geodHull _, h.finite_geodHull hx₀,
      ⟨x₀, subset_geodHull _ (MulAction.mem_orbit_self x₀)⟩, hsub fun g x hx => ?_⟩
    rintro C ⟨hC, hOC⟩
    have := geodHull_subset (hconv hC g⁻¹) (O := MulAction.orbit Γ x₀) (fun y hy =>
      ⟨g • y, hOC (MulAction.mem_orbit_of_mem_orbit g hy), inv_smul_smul g y⟩) hx
    obtain ⟨y, hy, rfl⟩ := this
    simpa using hy
  obtain ⟨K, ⟨hK, hKfin, hKne, hKinv⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT (· ∈ 𝒦) Set.ncard
    ⟨_, h𝒦⟩
  replace hmin (L : Set V) (hL : L ∈ 𝒦) (hLK : L ⊆ K) : L = K :=
    eq_of_subset_of_ncard_le hLK (hmin hL (ncard_le_ncard hLK hKfin)) hKfin
  refine ⟨K, ?_, hKinv⟩
  -- the halfspaces of `K`
  let W : Set (Set V) := {A | A.Nonempty ∧ A ≠ K ∧ ∃ H, IsHalfspace G H ∧ A = H ∩ K}
  have hWK {A : Set V} (hA : A ∈ W) : A ⊆ K := by
    obtain ⟨-, -, H, -, rfl⟩ := hA; exact inter_subset_right
  have hWfin : W.Finite := hKfin.finite_subsets.subset fun A hA => hWK hA
  have hWconv {A : Set V} (hA : A ∈ W) : IsGeodConvex G A := by
    obtain ⟨-, -, H, hH, rfl⟩ := hA; exact hH.1.inter hK
  have hWcompl {A : Set V} (hA : A ∈ W) : K \ A ∈ W := by
    refine ⟨sdiff_nonempty.2 fun hKA => hA.2.1 ((hWK hA).antisymm hKA), fun hKA => ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hA.1
      exact ((Set.ext_iff.1 hKA x).2 (hWK hA hx)).2 hx
    · obtain ⟨-, -, H, hH, rfl⟩ := hA
      exact ⟨Hᶜ, hH.compl, by ext x; simp; tauto⟩
  have hWg {A : Set V} (hA : A ∈ W) (g : Γ) : (g • ·) '' A ∈ W := by
    refine ⟨hA.1.image _, fun hgA => hA.2.1 ?_, ?_⟩
    · rw [← hKinv g] at hgA
      exact (MulAction.injective g).image_injective hgA
    · obtain ⟨-, -, H, hH, rfl⟩ := hA
      exact ⟨_, hhalf hH g, by rw [image_inter (MulAction.injective g), hKinv]⟩
  have hWmin {A : Set V} (hA : Minimal (· ∈ W) A) (g : Γ) : Minimal (· ∈ W) ((g • ·) '' A) := by
    refine ⟨hWg hA.1 g, fun B hB hBA => ?_⟩
    have h₁ : (g⁻¹ • ·) '' B ⊆ A := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hBA hx
      simpa using hy
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hA.2 (hWg hB g⁻¹) h₁ hx
    simpa using hy
  -- the complement of a minimal halfspace is minimal
  have hmincompl {A : Set V} (hA : Minimal (· ∈ W) A) : Minimal (· ∈ W) (K \ A) := by
    have hTfin : (range fun g : Γ => (g • ·) '' A).Finite :=
      hWfin.subset (range_subset_iff.2 (hWg hA.1))
    obtain ⟨g, g', hgg⟩ : ∃ g g' : Γ, (K \ (g • ·) '' A) ∩ (K \ (g' • ·) '' A) = ∅ := by
      by_contra hcon
      push Not at hcon
      obtain ⟨x, hx⟩ := h.exists_mem_forall_of_pairwise_inter hTfin.toFinset (fun B => K \ B)
        (fun B hB => by
          obtain ⟨g, rfl⟩ := hTfin.mem_toFinset.1 hB
          exact hWconv (hWcompl (hWg hA.1 g))) (fun B hB D hD => by
          obtain ⟨g, rfl⟩ := hTfin.mem_toFinset.1 hB
          obtain ⟨g', rfl⟩ := hTfin.mem_toFinset.1 hD
          exact hcon g g')
      have hx' (g : Γ) : x ∈ K \ (g • ·) '' A := hx _ (hTfin.mem_toFinset.2 ⟨g, rfl⟩)
      let L : Set V := ⋂ g : Γ, K \ (g • ·) '' A
      have hLK : L ⊆ K := fun y hy => (mem_iInter.1 hy 1).1
      have hL : L ∈ 𝒦 := by
        refine ⟨?_, hKfin.subset hLK, ⟨x, mem_iInter.2 hx'⟩, hsub fun g y hy => ?_⟩
        · change IsGeodConvex G (⋂ g : Γ, K \ (g • ·) '' A)
          rw [← sInter_range]
          refine isGeodConvex_sInter ?_
          rintro _ ⟨g, rfl⟩
          exact hWconv (hWcompl (hWg hA.1 g))
        · refine mem_iInter.2 fun g' => ⟨hKinv g ▸ ⟨y, hLK hy, rfl⟩, ?_⟩
          rintro ⟨a, ha, hga⟩
          refine (mem_iInter.1 hy (g⁻¹ * g')).2 ⟨a, ha, ?_⟩
          change (g⁻¹ * g') • a = y
          rw [mul_smul, show g' • a = g • y from hga, inv_smul_smul]
      obtain ⟨a, ha⟩ := hA.1.1
      have haL : a ∈ L := (hmin L hL hLK).symm ▸ hWK hA.1 ha
      exact (mem_iInter.1 haL 1).2 ⟨a, ha, one_smul Γ a⟩
    have h₁ : K \ (g • ·) '' A = (g' • ·) '' A := by
      have h₂ : K \ (g • ·) '' A ⊆ (g' • ·) '' A := fun y hy => by
        by_contra hy'
        exact (Set.ext_iff.1 hgg y).1 ⟨hy, hy.1, hy'⟩
      exact h₂.antisymm ((hWmin hA g').2 (hWcompl (hWg hA.1 g)) h₂)
    have h₂ : K \ A = ((g⁻¹ * g') • ·) '' A := by
      have h₃ : (g⁻¹ • ·) '' (K \ (g • ·) '' A) = (g⁻¹ • ·) '' ((g' • ·) '' A) := by rw [h₁]
      rw [image_sdiff (MulAction.injective g⁻¹), hKinv, image_image, image_image] at h₃
      simpa [mul_smul] using h₃
    rw [h₂]
    exact hWmin hA _
  -- so all halfspaces of `K` are minimal
  have hall {A : Set V} (hA : A ∈ W) : Minimal (· ∈ W) A := by
    obtain ⟨B, hBA, hB⟩ := hWfin.exists_le_minimal hA
    have h₁ : K \ A ⊆ K \ B := sdiff_subset_sdiff_right hBA
    have h₂ := h₁.antisymm ((hmincompl hB).2 (hWcompl hA) h₁)
    have h₃ : A = B := by
      rw [← sdiff_sdiff_cancel_left (hWK hA), h₂, sdiff_sdiff_cancel_left (hWK hB.1)]
    exact h₃ ▸ hB
  refine h.mem_cubesOf_of_crossing hK hKfin hKne fun H hH H' hH' hne hne' hcompl' => ?_
  by_contra hcon
  rw [not_nonempty_iff_eq_empty] at hcon
  have hdisj (x : V) (hx : x ∈ H) (hx' : x ∈ H') (hxK : x ∈ K) : False :=
    (Set.ext_iff.1 hcon x).1 ⟨⟨hx, hx'⟩, hxK⟩
  have hA : H ∩ K ∈ W := by
    refine ⟨hne, fun hHK => ?_, H, hH, rfl⟩
    obtain ⟨x, hx, hxK⟩ := hne'
    exact hdisj x ((Set.ext_iff.1 hHK x).2 hxK).1 hx hxK
  have hB : H' ∩ K ∈ W := by
    refine ⟨hne', fun hHK => ?_, H', hH', rfl⟩
    obtain ⟨x, hx, hxK⟩ := hne
    exact hdisj x hx ((Set.ext_iff.1 hHK x).2 hxK).1 hxK
  have hsub' : H' ∩ K ⊆ K \ (H ∩ K) := fun x hx => ⟨hx.2, fun hx' => hdisj x hx'.1 hx.1 hx.2⟩
  refine hcompl' ((hsub'.antisymm ((hall (hWcompl hA)).2 hB hsub')).trans ?_)
  ext x; simp; tauto

/-- **A finite group acting on a median graph leaves a cube invariant.** -/
theorem exists_invariant_cube_of_finite [Finite Γ]
    (hΓ : ∀ (g : Γ) x y, G.Adj x y → G.Adj (g • x) (g • y)) :
    ∃ C ∈ cubesOf G, ∀ g : Γ, (g • ·) '' C = C := by
  obtain ⟨x₀⟩ := h.connected.nonempty
  exact h.exists_invariant_cube hΓ x₀ (finite_range _)

end IsMedianGraph

end TopComb.CubeComplexes
