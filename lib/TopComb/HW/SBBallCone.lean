module

public import TopComb.HW.SBBallPrelim

@[expose] public section

/-!
# Step B by the single ball: the generic cones of Lemma 3

For the proof of Lemma 3 of the single-ball proof of Step B: the generic
cone observation, in the two forms used there.

* `exists_sheetCone`: the cone `C_P` on a polyhedron `B ⊆ P = f(σ)` of dimension `≤ k`, the image
  of the straight cone on `f⁻¹(B) ∩ σ` from a generic point of the open face (`2k + 3 ≤ #σ`). It
  is an embedded cone with base `B`, of dimension `≤ k + 1`, lies off its base in `f(σ̊)`, and
  meets a given set `Y` of dimension `≤ m` (`k + m + 3 ≤ #σ`) only in `B`.
* `exists_ambientCone`: the straight cone on a polyhedron `X ⊆ ℝ^d` of dimension `≤ k`
  (`2k + 2 ≤ d`) from a generic apex: an embedded cone with base `X`, of dimension `≤ k + 1`,
  meeting given sets `Yⱼ` of dimension `≤ mⱼ` (`k + mⱼ + 2 ≤ d`) only in `X` (`traceGP`).
-/

noncomputable section

open Set Finset Module

namespace TopComb.HW

variable {N d : ℕ}

/-- **The cone in a sheet** (the cones `C_P`, `C_Q` of Lemma 3). Let `f` be PL and
injective on `face σ`, `B ⊆ f(σ)` a nonempty compact polyhedron of dimension `≤ k` with
`2k + 3 ≤ #σ`, and `Y` a set of dimension `≤ m` with `k + m + 3 ≤ #σ`. The image of the straight
cone on `f⁻¹(B) ∩ σ` from a generic point of the open face `σ` is an embedded cone `C` with base
`B`, a compact polyhedron of dimension `≤ k + 1` in `f(σ)`, lying off `B` in `f(σ̊)`, and meeting
`Y` only in `B`. -/
theorem exists_sheetCone {σ : Finset (Fin (N + 1))} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hpa : TauCeti.IsPiecewiseAffineOn f (face σ)) (hinj : InjOn f (face σ))
    {B : Set (Fin d → ℝ)} (hBp : IsCompactPolyhedron B) (hBne : B.Nonempty)
    (hBP : B ⊆ f '' face σ) {k : ℤ} (hBk : DimLE B k) (hk : 2 * k + 3 ≤ #σ)
    {Y : Set (Fin d → ℝ)} {m : ℤ} (hY : DimLE Y m) (hkm : k + m + 3 ≤ #σ) :
    ∃ C : Set (Fin d → ℝ), IsPLCone C B ∧ IsCompactPolyhedron C ∧ DimLE C (k + 1) ∧
      C ⊆ f '' face σ ∧ C \ B ⊆ f '' openFace σ ∧ C ∩ Y ⊆ B := by
  classical
  have hσp := isCompactPolyhedron_face' σ
  have hpl := hpa.isPLOn
  have hk0 : 0 ≤ k := by
    by_contra hneg
    rw [hBk.eq_empty (by omega)] at hBne
    exact Set.not_nonempty_empty hBne
  have hσne : σ.Nonempty := Finset.card_pos.1 (by omega)
  set Bs := face σ ∩ f ⁻¹' B with hBsdef
  have hBsp : IsCompactPolyhedron Bs := hσp.inter_preimage hpl hBp
  have hBsne : Bs.Nonempty := by
    obtain ⟨z, hz⟩ := hBne
    obtain ⟨x, hx, rfl⟩ := hBP hz
    exact ⟨x, hx, hz⟩
  obtain ⟨nB, PB, hBsP, hPB⟩ := dimLE_inter_preimage hσp hpl hinj hBk
  obtain ⟨nY, QY, hYsQ, hQY⟩ := dimLE_inter_preimage hσp hpl hinj hY
  let Qs : Finset (AffineSubspace ℝ (Fin (N + 1) → ℝ)) :=
    (Finset.univ.image fun ij : Fin nB × Fin nB => PB ij.1 ⊔ PB ij.2) ∪
      (Finset.univ.image fun ij : Fin nB × Fin nY => PB ij.1 ⊔ QY ij.2)
  obtain ⟨a, haO, ha⟩ := MW.exists_mem_openFace_forall_notMem hσne Qs (by
    intro Q hQ
    rcases Finset.mem_union.1 hQ with hQ | hQ
    · obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.1 hQ
      have h := finrank_direction_sup_le (PB i) (PB j)
      have hi := hPB i
      have hj := hPB j
      have h' : (finrank ℝ (PB i ⊔ PB j).direction : ℤ) ≤
          finrank ℝ (PB i).direction + finrank ℝ (PB j).direction + 1 := by exact_mod_cast h
      simp only
      omega
    · obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.1 hQ
      have h := finrank_direction_sup_le (PB i) (QY j)
      have hi := hPB i
      have hj := hQY j
      have h' : (finrank ℝ (PB i ⊔ QY j).direction : ℤ) ≤
          finrank ℝ (PB i).direction + finrank ℝ (QY j).direction + 1 := by exact_mod_cast h
      simp only
      omega)
  have ha1 : ∀ i j, a ∉ PB i ⊔ PB j := fun i j => ha _ (Finset.mem_union_left _
    (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩))
  have ha2 : ∀ i j, a ∉ PB i ⊔ QY j := fun i j => ha _ (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩))
  have hci : IsConeInjective a Bs := isConeInjective_of_not_mem_sup hBsP ha1
  have haBs : a ∉ Bs := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hBsP h)
    exact ha1 i i (le_sup_left (a := PB i) (b := PB i) hi)
  have hcol := collapses_coneSet hBsp hBsne hci
  have hKp := isCompactPolyhedron_of_collapses_point hcol
  have hKσ : coneSet a Bs ⊆ face σ :=
    coneSet_subset_face (openFace_subset_face σ haO) inter_subset_left
  have hKY : coneSet a Bs ∩ (face σ ∩ f ⁻¹' Y) ⊆ Bs := coneSet_inter_subset hBsP hYsQ ha2
  have hfB : f '' Bs = B := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · intro hz
      obtain ⟨x, hx, rfl⟩ := hBP hz
      exact ⟨x, ⟨hx, hz⟩, rfl⟩
  refine ⟨f '' coneSet a Bs, ?_, hKp.image (hpl.mono hKσ), ?_, image_mono hKσ, ?_, ?_⟩
  · have := (isPLCone_coneSet hBsp hBsne haBs hci).image hKp (hpl.mono hKσ) (hinj.mono hKσ)
    rwa [hfB] at this
  · exact DimLE.image_of_isPiecewiseAffineOn hpa (DimLE.coneSet ⟨nB, PB, hBsP, hPB⟩ a) hKσ
  · rintro _ ⟨⟨x, hx, rfl⟩, hxB⟩
    refine ⟨x, coneSet_diff_subset_openFace haO inter_subset_left ⟨hx, fun hxs => ?_⟩, rfl⟩
    exact hxB hxs.2
  · rintro _ ⟨⟨x, hx, rfl⟩, hxY⟩
    exact (hKY ⟨hx, hKσ hx, hxY⟩).2

/-- **The ambient cone** (the cone `C` of Lemma 3). A nonempty compact polyhedron
`X ⊆ ℝ^d` of dimension `≤ k` with `2k + 2 ≤ d`, and finitely many sets `Yⱼ` of dimension
`≤ mⱼ` with `k + mⱼ + 2 ≤ d`: the straight cone on `X` from a generic apex is an embedded cone
with base `X`, a compact polyhedron of dimension `≤ k + 1`, meeting each `Yⱼ` only in `X`. -/
theorem exists_ambientCone {X : Set (Fin d → ℝ)} (hXp : IsCompactPolyhedron X) (hXne : X.Nonempty)
    {k : ℤ} (hXk : DimLE X k) (hk : 2 * k + 2 ≤ d) {r : ℕ} (Y : Fin r → Set (Fin d → ℝ))
    (m : Fin r → ℤ) (hY : ∀ j, DimLE (Y j) (m j)) (hYk : ∀ j, k + m j + 2 ≤ d) :
    ∃ C : Set (Fin d → ℝ), IsPLCone C X ∧ IsCompactPolyhedron C ∧ DimLE C (k + 1) ∧
      ∀ j, C ∩ Y j ⊆ X := by
  obtain ⟨b, -, hb⟩ := genericFilter.exists_mem isOpen_univ univ_nonempty
    (hXk.eventually_genericFilter_not_mem (by rw [finrank_fin_fun]; omega))
  obtain ⟨a, haO, hinj, -, hpoly, hdim, hYa⟩ := traceGP d k X hXp hXne hXk hk r Y m hY hYk
    Xᶜ hXp.isCompact.isClosed.isOpen_compl ⟨b, hb⟩
  exact ⟨coneSet a X, isPLCone_coneSet hXp hXne haO hinj, hpoly, hdim, hYa⟩

end TopComb.HW
