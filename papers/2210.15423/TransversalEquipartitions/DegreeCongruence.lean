module

public import TransversalEquipartitions.DegreeCoordinates
public import TransversalEquipartitions.NonfreeHomotopy

@[expose] public section

/-! # The degree congruence and the restriction to the product of equators -/

noncomputable section

open Set Metric Module TauCeti TopComb TopComb.Dihedral TopComb.EquivHopf
open TopComb.MassPartition TopComb.SphereDegree

namespace TransversalEquipartitions

private theorem degree_modEq_of_dihedral_homotopy {n D : ℕ} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fact (finrank ℝ V = D + 1)]
    (A : SphAct (Wk 2) 2 n V) (hn₂ : 2 ≤ n) (hD : 2 * n = D)
    (o : HomologicalOrientation (Pt n) (Fin 2 → EuclideanSpace ℝ (Fin n)) D)
    (hE : finrank ℝ (Fin 2 → EuclideanSpace ℝ (Fin n)) = D)
    (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin D)) D)
    (φ ψ : C(Pt n, sphere (0 : V) 1))
    (K : C(ℝ × (Pt n), V))
    (hK₀ : ∀ x, K (0, x) = (φ x : V)) (hK₁ : ∀ x, K (1, x) = (ψ x : V))
    (hKact : ∀ g t x, K (t, A.actM g x) = A.rep g (K (t, x)))
    (hKne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (∃ g ≠ (1 : Wk 2), A.actM g x = x) → K (t, x) ≠ 0) :
    o.degree oS hE φ ≡ o.degree oS hE ψ
      [ZMOD 8] := by
  obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
  have hdiv := card_dvd_degree_sub_of_homotopy A hn₂ hD o hE oS φ ψ K hK₀ hK₁ hKact hKne
  have hdiv8 : (8 : ℤ) ∣ o.degree oS hE φ - o.degree oS hE ψ := by
    simpa [card_wk] using hdiv
  exact (Int.modEq_iff_dvd.mpr hdiv8).symm

private theorem nonFree_of_wkAct_eq {n : ℕ} {g : Wk 2} (hg : g ≠ 1) {x : Pt n}
    (hx : wkAct g x = x) : NonFree x := by
  by_contra h
  apply not_mem_freeConfig_of_wkAct_eq hg hx
  have hn : x 1 ≠ x 0 ∧ x 1 ≠ -x 0 := not_or.mp h
  intro r s hrs
  fin_cases r <;> fin_cases s
  · exact (hrs rfl).elim
  · refine ⟨fun h' => hn.1 h'.symm, fun h' => hn.2 ?_⟩
    change x 0 = -x 1 at h'
    rw [h', neg_neg]
  · exact hn
  · exact (hrs rfl).elim

private theorem degreeMap_not_mem_zeroSet {n m e : ℕ}
    (f : C(Pt n, sphere (0 : DegreeTarget m e) 1))
    (hc : Continuous fun x => (f x : DegreeTarget m e))
    (he : ∀ g x, (f (wkAct g x) : DegreeTarget m e) = degreeRep m e g (f x)) (x : Pt n) :
    x ∉ zeroSet (degreeMapF fun y => (f y : DegreeTarget m e))
      (degreeMapG fun y => (f y : DegreeTarget m e)) := by
  intro hx
  have hr := degreeTargetEquiv_coordMap_degreeMaps hc he x
  rw [(coordMap_eq_zero_iff (isD4Map_degreeMaps hc he).sum_eq_zero x).2 hx, map_zero] at hr
  have hnorm := norm_eq_of_mem_sphere (f x)
  rw [← hr, norm_zero] at hnorm
  norm_num at hnorm

/-- Equation (5.1) of arXiv:2210.15423. The degrees of two equivariant sphere-valued maps
on the smaller product agree modulo eight, for every choice of orientations. Proposition 5.3
gives the required homotopy on the non-free part. -/
theorem equation_5_1 {n m e : ℕ} (hm : 2 ≤ m) (hn : n + 1 = (3 * m + 1) / 2 + e)
    [Fact (finrank ℝ (DegreeTarget m e) = 2 * n + 1)]
    (o : HomologicalOrientation (Pt n) (Fin 2 → EuclideanSpace ℝ (Fin n)) (2 * n))
    (oS : HomologicalOrientation (sphere (0 : DegreeTarget m e) 1)
      (EuclideanSpace ℝ (Fin (2 * n))) (2 * n))
    (φ ψ : C(Pt n, sphere (0 : DegreeTarget m e) 1))
    (hφ : ∀ g x, (φ (wkAct g x) : DegreeTarget m e) = degreeRep m e g (φ x))
    (hψ : ∀ g x, (ψ (wkAct g x) : DegreeTarget m e) = degreeRep m e g (ψ x)) :
    o.degree oS (finrank_spherePowModel 2 n) φ ≡ o.degree oS (finrank_spherePowModel 2 n) ψ
      [ZMOD 8] := by
  have hcφ : Continuous fun x => (φ x : DegreeTarget m e) :=
    continuous_subtype_val.comp φ.continuous
  have hcψ : Continuous fun x => (ψ x : DegreeTarget m e) :=
    continuous_subtype_val.comp ψ.continuous
  obtain ⟨H, hc, h₀, h₁, hflip, hswap, hnonzero⟩ := proposition_5_3 hm hn
    (isD4Map_degreeMaps hcφ hφ) (isD4Map_degreeMaps hcψ hψ)
    (fun x _ => degreeMap_not_mem_zeroSet φ hcφ hφ x)
    (fun x _ => degreeMap_not_mem_zeroSet ψ hcψ hψ x)
  let K : C(ℝ × Pt n, DegreeTarget m e) :=
    ⟨fun p => degreeTargetEquiv m e (H p), (degreeTargetEquiv m e).continuous.comp hc⟩
  have hK₀ : ∀ x, K (0, x) = (φ x : DegreeTarget m e) := fun x => by
    change degreeTargetEquiv m e (H (0, x)) = _
    rw [h₀, degreeTargetEquiv_coordMap_degreeMaps hcφ hφ]
  have hK₁ : ∀ x, K (1, x) = (ψ x : DegreeTarget m e) := fun x => by
    change degreeTargetEquiv m e (H (1, x)) = _
    rw [h₁, degreeTargetEquiv_coordMap_degreeMaps hcψ hψ]
  let A := degreeSphAct m e n
  have hKact : ∀ g t x, K (t, A.actM g x) = A.rep g (K (t, x)) := by
    intro g t x
    change K (t, (degreeSphAct m e n).actM g x) = degreeRep m e g (K (t, x))
    rw [degreeSphAct_actM]
    apply degreeEquivariance_of_generators (fun y => K (t, y)) _ _ g x
    · intro y i
      change degreeTargetEquiv m e (H (t, Function.update y i (-y i))) = _
      rw [hflip, degreeTargetEquiv_crdNeg]
      rfl
    · intro y
      change degreeTargetEquiv m e (H (t, y ∘ Equiv.swap 0 1)) = _
      rw [hswap, degreeTargetEquiv_crdSwap]
      rfl
  have hKne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (∃ g ≠ (1 : Wk 2), A.actM g x = x) → K (t, x) ≠ 0 := by
    rintro t ht x ⟨g, hg, hx⟩ hz
    have hfix : (degreeSphAct m e n).actM g x = x := hx
    rw [degreeSphAct_actM] at hfix
    apply hnonzero t ht x (nonFree_of_wkAct_eq hg hfix)
    exact (degreeTargetEquiv m e).injective (hz.trans (map_zero _).symm)
  exact degree_modEq_of_dihedral_homotopy A (by omega) rfl o
    (finrank_spherePowModel 2 n) oS φ ψ K hK₀ hK₁ hKact hKne

/-- Equation (5.3) of arXiv:2210.15423. The radial projection of a nonvanishing map on the
larger product has degree zero on the product of equators. In fact the inclusion of the product
of equators is nullhomotopic, which proves the vanishing for every choice of orientations. -/
theorem equation_5_3 {n : ℕ} {Y V : Type} [TopologicalSpace Y] [T2Space Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [ChartedSpace V Y]
    [PreconnectedSpace Y] [Nontrivial Y]
    (o : HomologicalOrientation (Fin 2 → Examples.Sphere n) (Fin 2 → EuclideanSpace ℝ (Fin n))
      (2 * n))
    (oY : HomologicalOrientation Y V (2 * n)) (hE : finrank ℝ V = 2 * n)
    (F : C(Fin 2 → Examples.Sphere (n + 1), Y)) :
    o.degree oY (finrank_spherePowModel 2 n) (F.comp (equatorPow 2 n)) = 0 :=
  degree_comp_equatorPow_eq_zero o oY hE F

end TransversalEquipartitions
