module

public import TopComb.MW.GenPos.PushOffAll
public import TopComb.MW.LML.SliceChart
public import TopComb.Unknot.CollarPush

@[expose] public section

/-!
# Continuing the given annulus past its terminal sphere

Use the whole image of the given annulus as the obstacle for the all-dimensional
push-off theorem. The new annulus begins at the prescribed endpoint and meets
the original annulus only there. Gluing the two parametrizations leaves the
original interval fixed pointwise. Thus the core is internal to an embedded
cylinder, as required for a normal product around the seam.
-/

noncomputable section

open Set Metric Module TopComb TauCeti

namespace TopComb.MW.LML

open LinearFrame

private theorem dimLE_annulusDomain (k : ℕ) :
    DimLE (CubeBd (k+1) ×ˢ Icc (0:ℝ) 1) ((k : ℤ) + 1) := by
  obtain ⟨N,P,hP,hd⟩ := dimLE_cubeBd k
  refine ⟨N, fun i => (P i).prod (⊤ : AffineSubspace ℝ ℝ), ?_, fun i => ?_⟩
  · intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.1 (hP hp.1)
    apply mem_iUnion.2 ⟨i,?_⟩
    change p ∈ ((P i).prod (⊤ : AffineSubspace ℝ ℝ) : Set _)
    rw [AffineSubspace.coe_prod]
    exact ⟨hi,trivial⟩
  · have hh := Submodule.finrank_mono (AffineSubspace.direction_prod_le (P i) (⊤ : AffineSubspace ℝ ℝ))
    rw [AffineSubspace.direction_top, (Submodule.prodEquiv _ _).finrank_eq, finrank_prod, finrank_top, finrank_self] at hh
    change (finrank ℝ ((P i).prod (⊤ : AffineSubspace ℝ ℝ)).direction : ℤ) ≤ k + 1
    have := hd i
    omega

/-- A PL embedded continuation of the prescribed annulus, fixed on its entire
first half, including the terminal sphere. All parameters up to time two map
inside the open slice. -/
theorem exists_annulusContinuation {d ni nr k : ℕ} (D : SurgeryData d ni nr k)
    {A : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ}
    (hA : IsPiecewiseAffineOn A (CubeBd (k+1) ×ˢ Icc 0 1))
    (hai : InjOn A (CubeBd (k+1) ×ˢ Icc 0 1)) (hcore : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x)
    (ham : MapsTo A (CubeBd (k+1) ×ˢ Icc 0 1) (D.M ∩ ball 0 1))
    (hm : 2 * k + 3 ≤ ni + nr - d) :
    ∃ J : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ,
      IsPiecewiseAffineOn J (CubeBd (k+1) ×ˢ Icc 0 2) ∧ InjOn J (CubeBd (k+1) ×ˢ Icc 0 2) ∧
      MapsTo J (CubeBd (k+1) ×ˢ Icc 0 2) (D.M ∩ ball 0 1) ∧ EqOn J A (CubeBd (k+1) ×ˢ Icc 0 1) := by
  classical
  let X := CubeBd (k+1) ×ˢ Icc (0:ℝ) 1
  let Y := CubeBd (k+1) ×ˢ Icc (1:ℝ) 2
  let O := A '' X
  have hdom (a b : ℝ) : IsCompactPolyhedron (CubeBd (k+1) ×ˢ Icc a b) :=
    UKCollar.isCompactPolyhedron_prod (isCompactPolyhedron_cubeBd _) (UKCollar.isCompactPolyhedron_Icc a b)
  have hX := hdom 0 1
  have hY := hdom 1 2
  have hO : IsCompactPolyhedron O := hX.image hA.isPLOn
  have hOd := GenPosFam.dimLE_image_of_isPiecewiseAffineOn hA subset_rfl (dimLE_annulusDomain k)
  have hOm : O ⊆ D.M ∩ ball 0 1 := ham.image_subset
  have hu (x) (hx : x ∈ CubeBd (k+1)) : D.u x ∈ O := ⟨(x,1),⟨hx,zero_le_one,le_rfl⟩,hcore x hx⟩
  obtain ⟨B,hB,hbi,hb0,hbm,hcontact⟩ := pushOffStmt k nr (ni + nr - d) k D.M O ∅ D.M_mfd le_rfl
    (by omega) hO hOd (hOm.trans inter_subset_left) (hOm.trans inter_subset_right)
    (fun _ hy => D.isPLInteriorPoint_of_mem_openSlice (hOm hy)) (by rw [empty_inter]; exact dimLE_empty _)
    D.u D.u_pl D.u_inj hu
  let down : ((Fin (k+1) → ℝ) × ℝ) →ᴬ[ℝ] ((Fin (k+1) → ℝ) × ℝ) :=
    (ContinuousAffineMap.id ℝ _) - (.const ℝ _ (0,1))
  have hdown (p) : down p = (p.1, p.2-1) := Prod.ext (by simp [down]) rfl
  have hd : MapsTo down Y X := fun p hp => by
    rw [hdown]
    exact ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hdi : Function.Injective down := by
    intro p q he
    change p - (0,1) = q - (0,1) at he
    exact sub_left_inj.mp he
  have hag : EqOn A (B ∘ down) (X ∩ Y) := by
    rintro ⟨x,t⟩ ⟨hx,hy⟩
    have ht : t = 1 := le_antisymm hx.2.2 hy.2.1
    subst t
    simp only [Function.comp_apply, hdown, sub_self]
    exact (hcore x hx.1).trans (hb0 x hx.1).symm
  let J := X.piecewise A (B ∘ down)
  have hl (p) (hp : p ∈ X) : J p = A p := Set.piecewise_eq_of_mem _ _ _ hp
  have hr (p) (hp : p ∈ Y) : J p = B (down p) := by
    by_cases h : p ∈ X
    · exact (hl p h).trans (hag ⟨h,hp⟩)
    · exact Set.piecewise_eq_of_notMem _ _ _ h
  have hsplit : X ∪ Y = CubeBd (k+1) ×ˢ Icc (0:ℝ) 2 := by
    ext p
    change (p.1 ∈ _ ∧ _ ≤ p.2 ∧ p.2 ≤ _) ∨ (p.1 ∈ _ ∧ _ ≤ p.2 ∧ p.2 ≤ _) ↔ p.1 ∈ _ ∧ _ ≤ p.2 ∧ p.2 ≤ _
    grind
  have hcross (p) (hp : p ∈ X) (q) (hq : q ∈ Y) (he : A p = B (down q)) : p = q := by
    have ho : B (down q) ∈ O := he ▸ mem_image_of_mem A hp
    obtain ⟨x,hx,he'⟩ := hcontact ⟨mem_image_of_mem _ (hd hq), Or.inl ho⟩
    have hx0 : (x,0) ∈ X := ⟨hx,le_rfl,zero_le_one⟩
    have hx1 : (x,1) ∈ X := ⟨hx,zero_le_one,le_rfl⟩
    have hq' := hbi (hd hq) hx0 (he'.symm.trans (hb0 x hx).symm)
    have hp' := hai hp hx1 (he.trans (he'.symm.trans (hcore x hx).symm))
    rw [hp']
    apply hdi
    rw [hq', hdown]
    simp
  refine ⟨J, hsplit ▸ hA.piecewise hX.isPolyhedron hY.isPolyhedron
    (hB.comp (isPiecewiseAffineOn_continuousAffineMap down _) hd) hag, ?_, ?_, hl⟩
  · rw [← hsplit]
    rintro p (hp|hp) q (hq|hq) he
    · exact hai hp hq ((hl p hp).symm.trans (he.trans (hl q hq)))
    · exact hcross p hp q hq ((hl p hp).symm.trans (he.trans (hr q hq)))
    · exact (hcross q hq p hp ((hl q hq).symm.trans (he.symm.trans (hr p hp)))).symm
    · exact hdi (hbi (hd hp) (hd hq) ((hr p hp).symm.trans (he.trans (hr q hq))))
  · rw [← hsplit]
    rintro p (hp|hp)
    · rw [hl p hp]; exact ham hp
    · rw [hr p hp]; exact hbm (hd hp)

end TopComb.MW.LML
