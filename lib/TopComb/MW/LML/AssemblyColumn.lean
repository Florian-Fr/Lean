module

public import TopComb.MW.LML.AssemblyDiskConcordance
public import TopComb.MW.LML.AssemblyAlexander
public import TopComb.MW.PLB.Support
public import TopComb.Unknot.ColumnPair
public import TopComb.Unknot.CubeForms

@[expose] public section

/-!
# Extending a boundary concordance over the disk column

On a column, the two prescribed end disks and a concordance on their bounding spheres
give a PL map of the entire boundary. Radially coning this map fixes the segment between
the centers whenever the two end maps fix their centers.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti TopComb.UKCollar

local notation "V" => fun n : ℕ => Fin n → ℝ

variable {n : ℕ}

private def side (n : ℕ) : Set (V n × ℝ) := CubeBd n ×ˢ Icc (-1) 1
private def cap (n : ℕ) (t : ℝ) : Set (V n × ℝ) := Cube n ×ˢ {t}

private theorem cap_poly (t : ℝ) : IsCompactPolyhedron (cap n t) := by
  have hs : IsCompactPolyhedron ({t} : Set ℝ) := by
    simpa using isCompactPolyhedron_convexHull_finset ({t} : Finset ℝ)
  exact isCompactPolyhedron_prod (isCell_closedBall_zero 1).isCompactPolyhedron hs

private theorem side_poly : IsCompactPolyhedron (side n) :=
  isCompactPolyhedron_prod (TopComb.MW.L4.isCompactPolyhedron_sphere _) (isCompactPolyhedron_Icc _ _)

private theorem ends_side : cap n (-1) ∪ cap n 1 ∪ side n = sphere 0 1 := by
  ext p
  simp only [cap, side, Cube, CubeBd, mem_union, mem_prod, mem_sphere_zero_iff_norm,
    mem_closedBall_zero_iff, mem_singleton_iff, mem_Icc, Prod.norm_def, Real.norm_eq_abs]
  rw [abs_le.symm]
  grind [abs_eq_max_neg]

private theorem column_ray_mem {x : V n × ℝ} (hx : x ∈ sphere 0 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : t • x ∈ symmetricColumn n := by
  apply mem_closedBall_zero_iff.2
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, mem_sphere_zero_iff_norm.1 hx, mul_one]
  exact ht.2

private theorem radial_on_column (b : PLEquiv (sphere (0 : V n × ℝ) 1) (sphere (0 : V n × ℝ) 1)) :
    ∃ H : PLEquiv (symmetricColumn n) (symmetricColumn n), ∀ x : sphere (0 : V n × ℝ) 1,
      ∀ t (ht : t ∈ Icc (0 : ℝ) 1),
        (H.toHomeomorph ⟨t • (x : V n × ℝ), column_ray_mem x.2 ht⟩ : V n × ℝ) =
          t • (b.toHomeomorph x : V n × ℝ) := by
  have hI : (interior (Cube n)).Nonempty := by
    rw [Cube, interior_closedBall _ one_ne_zero]
    exact ⟨0, mem_ball_self one_pos⟩
  obtain ⟨hB,hbd,_⟩ := column_facts (isCell_closedBall n) hI (show (-1 : ℝ)<1 by norm_num)
  rw [←symmetricColumn_eq_prod] at hB hbd
  have hS := hB.isPLSphere_plBoundary
  rw [hbd, symmetricColumn, frontier_closedBall _ one_ne_zero] at hS
  have hinj : IsConeInjective (0 : V n × ℝ) (sphere 0 1) := by
    intro y hy z hz t ht u hu eq
    simp only [smul_zero, add_zero] at eq
    have hn := congrArg norm eq
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ht.1, abs_of_nonneg hu.1, mem_sphere_zero_iff_norm.1 hy,
      mem_sphere_zero_iff_norm.1 hz, mul_one, mul_one] at hn
    subst u
    rcases eq_or_ne t 0 with rfl | ht0
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,smul_right_injective _ ht0 eq⟩
  have hcone : coneSet (0 : V n × ℝ) (sphere 0 1) = symmetricColumn n := by
    ext x
    constructor
    · rintro ⟨v,hv,t,ht,rfl⟩
      simpa only [smul_zero, add_zero] using column_ray_mem hv ht
    · intro hx
      rcases eq_or_ne x 0 with rfl | hx'
      · refine ⟨(0,1), mem_sphere_zero_iff_norm.2 ?_, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
        simp [Prod.norm_def]
      · have hn := norm_pos_iff.2 hx'
        refine ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 ?_, ‖x‖,
          ⟨hn.le,mem_closedBall_zero_iff.1 hx⟩, ?_⟩
        · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
        · rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul, smul_zero, add_zero]
  obtain ⟨H, hh⟩ := b.exists_coneExtension hS hinj hinj
  refine ⟨H.cast hcone hcone, fun x t ht => ?_⟩
  have hm : t • (x : V n × ℝ) + (1-t) • 0 ∈ coneSet 0 (sphere 0 1) :=
    ⟨x, x.2, t, ht, rfl⟩
  have eq := hh x x.2 t ht hm
  simp only [smul_zero, add_zero] at eq
  rw [PLEquiv.cast_apply]
  exact eq

private theorem cap_map (f : PLEquiv (Cube n) (Cube n)) (t : ℝ) :
    ∃ F : PLEquiv (cap n t) (cap n t), ∀ z : cap n t,
      (F.toHomeomorph z : V n × ℝ) = ((f.toHomeomorph ⟨z.val.1,z.2.1⟩ : V n),t) := by
  obtain ⟨F,h⟩ := exists_product_map f (PLEquiv.refl ({t} : Set ℝ))
  exact ⟨F,fun z => (h z).trans (Prod.ext rfl z.2.2)⟩

private theorem on_side (f : PLEquiv (Cube n) (Cube n)) (x : Cube n) :
    (f.toHomeomorph x : V n) ∈ CubeBd n ↔ (x : V n) ∈ CubeBd n := by
  have h := f.image_plBoundary (isPLBall_closedBall n) x
  rwa [plBoundary_closedBall] at h

/-- A concordance relative to a prescribed family of radial directions: if the two end
disks and the sphere concordance fix that family, coning fixes its entire cylinder. -/
theorem exists_diskConcordance_fixing {f g : PLEquiv (Cube n) (Cube n)}
    (e : PLEquiv (CubeBd n ×ˢ Icc (-1 : ℝ) 1) (CubeBd n ×ˢ Icc (-1 : ℝ) 1))
    (lower : ∀ x : CubeBd n,
      (e.toHomeomorph ⟨((x : V n),-1),x.2,by norm_num⟩ : V n × ℝ) =
      ((f.toHomeomorph ⟨x,sphere_subset_closedBall x.2⟩ : V n),-1))
    (upper : ∀ x : CubeBd n,
      (e.toHomeomorph ⟨((x : V n),1),x.2,by norm_num⟩ : V n × ℝ) =
      ((g.toHomeomorph ⟨x,sphere_subset_closedBall x.2⟩ : V n),1))
    (Q : Set (V n)) (hQ : ∀ x ∈ Q, ∀ a : ℝ, 0 < a → a • x ∈ Q)
    (hf : ∀ x : Cube n, (x : V n) ∈ Q → (f.toHomeomorph x : V n) = x)
    (hg : ∀ x : Cube n, (x : V n) ∈ Q → (g.toHomeomorph x : V n) = x)
    (he : ∀ z : CubeBd n ×ˢ Icc (-1 : ℝ) 1, z.val.1 ∈ Q → (e.toHomeomorph z : V n × ℝ) = z) :
    ∃ H : PLEquiv (symmetricColumn n) (symmetricColumn n),
      (∀ x : Cube n, (H.toHomeomorph ⟨((x : V n),-1),diskEndMem x _ (by norm_num)⟩ : V n × ℝ) =
        ((f.toHomeomorph x : V n),-1)) ∧
      (∀ x : Cube n, (H.toHomeomorph ⟨((x : V n),1),diskEndMem x _ (by norm_num)⟩ : V n × ℝ) =
        ((g.toHomeomorph x : V n),1)) ∧
      ∀ p : symmetricColumn n, p.val.1 ∈ Q → (H.toHomeomorph p : V n × ℝ) = p := by
  obtain ⟨F,hF⟩ := cap_map f (-1)
  obtain ⟨G,hG⟩ := cap_map g 1
  have disj {z : V n × ℝ} (h₀ : z ∈ cap n (-1)) (h₁ : z ∈ cap n 1) : False := by
    have h := (show z.2 = -1 from h₀.2).symm.trans (show z.2 = 1 from h₁.2)
    norm_num at h
  obtain ⟨endMap,H₀,H₁⟩ := PLEquiv.exists_union (cap_poly (-1)) (cap_poly 1) F G
    (fun _ h₀ h₁ => (disj h₀ h₁).elim) (fun _ h => (disj h.1 h.2).elim)
  have l (x : V n) (hx : x ∈ Cube n) :
      (endMap.toHomeomorph ⟨(x,-1),Or.inl (show (x,-1) ∈ cap n (-1) from ⟨hx,rfl⟩)⟩ : V n × ℝ) =
        ((f.toHomeomorph ⟨x,hx⟩ : V n), -1) := (H₀ (x,-1) ⟨hx,rfl⟩).trans (hF ⟨(x,-1),hx,rfl⟩)
  have u (x : V n) (hx : x ∈ Cube n) :
      (endMap.toHomeomorph ⟨(x,1),Or.inr (show (x,1) ∈ cap n 1 from ⟨hx,rfl⟩)⟩ : V n × ℝ) =
        ((g.toHomeomorph ⟨x,hx⟩ : V n), 1) := (H₁ (x,1) ⟨hx,rfl⟩).trans (hG ⟨(x,1),hx,rfl⟩)
  obtain ⟨B,ends,wall⟩ := PLEquiv.exists_union ((cap_poly (-1)).union (cap_poly 1)) side_poly endMap e
    (fun ⟨x,t⟩ hh hs => by
      rcases hh with hh | hh
      · obtain rfl : t = -1 := hh.2
        exact (l x hh.1).trans (lower ⟨x,hs.1⟩).symm
      · obtain rfl : t = 1 := hh.2
        exact (u x hh.1).trans (upper ⟨x,hs.1⟩).symm)
    (fun ⟨y,t⟩ h => by
      rcases h.1 with hc | hc
      · obtain rfl : t = -1 := hc.2
        let x := f.toHomeomorph.symm ⟨y,hc.1⟩
        have he : f.toHomeomorph x = ⟨y,hc.1⟩ := f.toHomeomorph.apply_symm_apply _
        have hx := (on_side f x).1 (he ▸ h.2.1)
        exact ⟨(x,-1), Or.inl ⟨x.2,rfl⟩, ⟨hx,by norm_num⟩,
          (congrArg (fun z : Cube n => ((z : V n),(-1 : ℝ))) he).symm.trans (l x x.2).symm⟩
      · obtain rfl : t = 1 := hc.2
        let x := g.toHomeomorph.symm ⟨y,hc.1⟩
        have he : g.toHomeomorph x = ⟨y,hc.1⟩ := g.toHomeomorph.apply_symm_apply _
        have hx := (on_side g x).1 (he ▸ h.2.1)
        exact ⟨(x,1), Or.inr ⟨x.2,rfl⟩, ⟨hx,by norm_num⟩,
          (congrArg (fun z : Cube n => ((z : V n),(1 : ℝ))) he).symm.trans (u x x.2).symm⟩)
  let b := B.cast ends_side ends_side
  obtain ⟨H,hH⟩ := radial_on_column b
  have boundary (x : sphere (0 : V n × ℝ) 1) :
      (H.toHomeomorph ⟨(x : V n × ℝ),sphere_subset_closedBall x.2⟩ : V n × ℝ) = b.toHomeomorph x := by
    simpa only [one_smul] using hH x 1 ⟨zero_le_one,le_rfl⟩
  refine ⟨H,fun x => ?_,fun x => ?_,fun p hp => ?_⟩
  · have hc : ((x : V n),-1) ∈ cap n (-1) := ⟨x.2,rfl⟩
    have hs : ((x : V n),-1) ∈ sphere (0 : V n × ℝ) 1 := ends_side ▸ Or.inl (Or.inl hc)
    exact (boundary ⟨_,hs⟩).trans ((PLEquiv.cast_apply _ _ _ _).trans ((ends _ (Or.inl hc)).trans (l x x.2)))
  · have hc : ((x : V n),1) ∈ cap n 1 := ⟨x.2,rfl⟩
    have hs : ((x : V n),1) ∈ sphere (0 : V n × ℝ) 1 := ends_side ▸ Or.inl (Or.inr hc)
    exact (boundary ⟨_,hs⟩).trans ((PLEquiv.cast_apply _ _ _ _).trans ((ends _ (Or.inr hc)).trans (u x x.2)))

  · have hfix (y : sphere (0 : V n × ℝ) 1) (hy : y.val.1 ∈ Q) : (b.toHomeomorph y : V n × ℝ) = y := by
      obtain ⟨⟨x,t⟩,hm⟩ := y
      change x ∈ Q at hy
      refine (B.cast_apply ends_side ends_side ⟨(x,t),hm⟩).trans ?_
      have hmem : (x,t) ∈ cap n (-1) ∪ cap n 1 ∪ side n := ends_side.symm ▸ hm
      rcases hmem with (hc | hc) | hside
      · obtain rfl : t = -1 := hc.2
        exact (ends _ (Or.inl hc)).trans ((l x hc.1).trans (Prod.ext (hf ⟨x,hc.1⟩ hy) rfl))
      · obtain rfl : t = 1 := hc.2
        exact (ends _ (Or.inr hc)).trans ((u x hc.1).trans (Prod.ext (hg ⟨x,hc.1⟩ hy) rfl))
      · exact (wall _ hside).trans (he ⟨_,hside⟩ hy)
    obtain ⟨z,hz⟩ := p
    rcases eq_or_ne z 0 with rfl | hne
    · let y : sphere (0 : V n × ℝ) 1 := ⟨(0,1),mem_sphere_zero_iff_norm.2 (by simp [Prod.norm_def])⟩
      simpa only [zero_smul] using hH y 0 ⟨le_rfl,zero_le_one⟩
    · let y := ‖z‖⁻¹ • z
      have hn := norm_pos_iff.2 hne
      have hy : y ∈ sphere 0 1 := mem_sphere_zero_iff_norm.2 (by
        rw [show y = ‖z‖⁻¹ • z from rfl,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hn.ne'])
      have hyQ : y.1 ∈ Q := hQ _ hp _ (inv_pos.2 hn)
      have eq : ‖z‖ • y = z := by rw [show y = ‖z‖⁻¹ • z from rfl,smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
      have h := hH ⟨y,hy⟩ ‖z‖ ⟨hn.le,mem_closedBall_zero_iff.1 hz⟩
      rw [hfix ⟨y,hy⟩ hyQ] at h
      simpa only [eq] using h

/-- Gluing the two prescribed end disks to a sphere concordance gives a disk concordance
with exactly the original parametrization on both whole end disks. -/
theorem diskConcordant_of_side {f g : PLEquiv (Cube n) (Cube n)}
    (e : PLEquiv (CubeBd n ×ˢ Icc (-1 : ℝ) 1) (CubeBd n ×ˢ Icc (-1 : ℝ) 1))
    (lower : ∀ x : CubeBd n,
      (e.toHomeomorph ⟨((x : V n),-1),x.2,by norm_num⟩ : V n × ℝ) =
      ((f.toHomeomorph ⟨x,sphere_subset_closedBall x.2⟩ : V n),-1))
    (upper : ∀ x : CubeBd n,
      (e.toHomeomorph ⟨((x : V n),1),x.2,by norm_num⟩ : V n × ℝ) =
      ((g.toHomeomorph ⟨x,sphere_subset_closedBall x.2⟩ : V n),1)) : DiskConcordant f g := by
  obtain ⟨H,h₀,h₁,_⟩ := exists_diskConcordance_fixing e lower upper ∅
    (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim)
  exact ⟨H,h₀,h₁⟩

end TopComb.MW.LinearFrame.LML
