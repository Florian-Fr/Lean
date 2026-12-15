module

public import TopComb.Simplicial.CSTriangulation
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

@[expose] public section

/-!
# Faces of a complex embedded in a sphere

If the realization of an abstract simplicial complex `K` maps continuously and injectively into
`Sᵈ`, every face of `K` has at most `d + 1` vertices
(`AbstractSimplicialComplex.card_le_of_injective_sphere`): the open simplex of a face with
`d + 2` vertices would give, by invariance of domain, a nonempty open subset of `ℝᵈ⁺¹` inside
the sphere, which has empty interior. In particular the faces of a centrally symmetric
triangulation of `Sᵈ` have at most `d + 1` vertices (`TopComb.CSTriangulation.card_le`).
-/

noncomputable section

open Set Finset Function Metric TopComb.Examples

attribute [local instance] Classical.decEq

namespace AbstractSimplicialComplex

variable {ι : Type*} {K : AbstractSimplicialComplex ι} {d : ℕ}

/-- The weights `(1, |t₀|, …, |t_d|)` of the vertices of a face with `d + 2` vertices. -/
private def wt (t : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin (d + 2)) : ℝ :=
  Fin.cases 1 (fun i => |t i|) j

private def wsum (t : EuclideanSpace ℝ (Fin (d + 1))) : ℝ := 1 + ∑ i, |t i|

private theorem wsum_pos (t : EuclideanSpace ℝ (Fin (d + 1))) : 0 < wsum t := by
  unfold wsum
  have := Finset.sum_nonneg fun i (_ : i ∈ (univ : Finset (Fin (d + 1)))) => abs_nonneg (t i)
  linarith

private theorem sum_wt (t : EuclideanSpace ℝ (Fin (d + 1))) : ∑ j, wt t j = wsum t := by
  rw [Fin.sum_univ_succ]
  simp [wt, wsum]

/-- **Faces of a complex in a sphere.** If `h : |K| → Sᵈ` is continuous and injective, every
face of `K` has at most `d + 1` vertices. -/
theorem card_le_of_injective_sphere {h : K.Realization → Sphere d} (hc : Continuous h)
    (hi : Injective h) {σ : Finset ι} (hσ : σ ∈ K) : #σ ≤ d + 1 := by
  by_contra hlt
  obtain ⟨τ, hτσ, hτ⟩ := Finset.exists_subset_card_eq (s := σ) (n := d + 2) (by omega)
  have hτne : τ.Nonempty := Finset.card_pos.1 (by omega)
  have hτK : τ ∈ K := (K.isRelLowerSet_faces hσ).2 hτσ hτne
  -- an enumeration of the vertices of `τ`
  let v : Fin (d + 2) → ι := fun j => (τ.equivFin.symm (finCongr hτ.symm j) : ι)
  have hv : Injective v := fun a b hab =>
    (finCongr hτ.symm).injective (τ.equivFin.symm.injective (Subtype.ext hab))
  have hvτ : ∀ j, v j ∈ τ := fun j => (τ.equivFin.symm _).2
  -- the barycentric point with weights `wt t / wsum t`
  let P : EuclideanSpace ℝ (Fin (d + 1)) → ι →₀ ℝ :=
    fun t => ∑ j, (wt t j / wsum t) • Finsupp.single (v j) 1
  have hP : ∀ t, P t ∈ convexHull ℝ (τ.image (fun w => Finsupp.single w (1 : ℝ)) : Set _) :=
    fun t => (convex_convexHull ℝ _).sum_mem
      (fun j _ => div_nonneg (by
        refine Fin.cases ?_ (fun i => ?_) j <;> simp [wt]) (wsum_pos t).le)
      (by rw [← Finset.sum_div, sum_wt, div_self (wsum_pos t).ne'])
      (fun j _ => subset_convexHull ℝ _ (by rw [Finset.coe_image]; exact ⟨v j, hvτ j, rfl⟩))
  have hPv : ∀ t k, P t (v k) = wt t k / wsum t := by
    intro t k
    simp only [P, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, hv.eq_iff,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let x : EuclideanSpace ℝ (Fin (d + 1)) → K.Realization :=
    fun t => faceInclusion K ⟨τ, hτK⟩ ⟨P t, hP t⟩
  have hxc : Continuous x := by
    refine (continuous_faceInclusion K _).comp (continuous_induced_rng.2 ?_)
    change Continuous fun t => ⇑(P t)
    simp only [P, Finsupp.coe_finsetSum, Finsupp.coe_smul]
    refine continuous_finsetSum _ fun j _ => ?_
    refine Continuous.smul (f := fun t => wt t j / wsum t)
      (g := fun _ => ⇑(Finsupp.single (v j) (1 : ℝ))) ?_ continuous_const
    refine Continuous.div ?_ ?_ fun t => (wsum_pos t).ne'
    · refine Fin.cases ?_ (fun i => ?_) j
      · simp only [wt, Fin.cases_zero]; exact continuous_const
      · simp only [wt, Fin.cases_succ]; exact (PiLp.continuous_apply 2 _ i).abs
    · exact continuous_const.add (continuous_finsetSum _ fun i _ =>
        (PiLp.continuous_apply 2 _ i).abs)
  let W : Set (EuclideanSpace ℝ (Fin (d + 1))) := {t | ∀ i, 0 < t i}
  have hWo : IsOpen W := by
    have : W = ⋂ i, (fun t : EuclideanSpace ℝ (Fin (d + 1)) => t i) ⁻¹' Ioi 0 := by
      ext t; simp [W]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ i)
  have hxinj : InjOn x W := by
    intro a ha b hb hab
    have hPab : P a = P b := by
      have := congrArg (fun z : K.Realization => (z : ι →₀ ℝ)) hab
      simpa [x] using this
    have h0 := hPv a 0
    rw [hPab, hPv b 0] at h0
    simp only [wt, Fin.cases_zero] at h0
    have hs : wsum a = wsum b := by
      rw [one_div, one_div, inv_inj] at h0
      exact h0.symm
    ext i
    have hi := hPv a i.succ
    rw [hPab, hPv b i.succ, hs] at hi
    simp only [wt, Fin.cases_succ] at hi
    have := (div_left_inj₀ (wsum_pos b).ne').1 hi
    rw [abs_of_pos (hb i), abs_of_pos (ha i)] at this
    exact this.symm
  -- the image of `W` is open by invariance of domain, but lies in the sphere
  let g : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun t => (h (x t) : EuclideanSpace ℝ (Fin (d + 1)))
  have hgo : IsOpen (g '' W) :=
    IsOpen.image_of_continuousOn_of_injOn (E := EuclideanSpace ℝ (Fin (d + 1)))
      (F := EuclideanSpace ℝ (Fin (d + 1))) hWo
      (continuous_subtype_val.comp (hc.comp hxc)).continuousOn
      (fun a ha b hb hab => hxinj ha hb (hi (Subtype.ext hab))) rfl
  have hsub : g '' W ⊆ interior (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    interior_maximal (by rintro _ ⟨t, _, rfl⟩; exact (h (x t)).2) hgo
  rw [interior_sphere 0 one_ne_zero] at hsub
  have h1 : (WithLp.toLp 2 fun _ => (1 : ℝ) : EuclideanSpace ℝ (Fin (d + 1))) ∈ W :=
    fun i => by simp
  exact hsub ⟨_, h1, rfl⟩

end AbstractSimplicialComplex

namespace TopComb

/-- Every face of a centrally symmetric triangulation of `Sᵈ` has at most `d + 1` vertices. -/
theorem CSTriangulation.card_le {d : ℕ} {V : Type*} (T : CSTriangulation d V) {σ : Finset V}
    (hσ : σ ∈ T.K) : #σ ≤ d + 1 :=
  AbstractSimplicialComplex.card_le_of_injective_sphere T.h.continuous T.h.injective hσ

end TopComb
