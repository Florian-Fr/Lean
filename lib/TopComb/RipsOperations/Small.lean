module

public import TopComb.RipsOperations.Transition
public import TopComb.RipsOperations.Approximation

/-!
# Coherent projections onto the original metric space

The spherical and projective barycenter maps preserve the open ball
bounds of the supporting vertices at small scales. This lets the same
finite sample work at every such scale.
-/

@[expose] public section

noncomputable section

open CategoryTheory AbstractSimplicialComplex Metric
open TopComb.OperationStability TopComb.Persistence
open Real NormedSpace TauCeti Topology
open TauCeti.RealProjectiveSpace
open scoped Classical RealInnerProductSpace

namespace TopComb.RipsOperations

variable {X : Type} [MetricSpace X] {s t : ℝ} {n : ℕ}

/-- Inclusion of vertex sets. -/
abbrev grow (X : Type) [MetricSpace X] (h : s ≤ t) :=
  onVerticesMap id ((short_id (X := X)).faces h)

theorem inc_avg (h : s ≤ t) (z : VR X s) (v : Vert X t → Surface n) :
    avg v (inc X h z) = avg (v ∘ grow X h) z := by
  have he : (inc X h z).val = z.val.mapDomain (grow X h) :=
    (grow X h).realizationMap_val _
  change (inc X h z).val.sum (fun i a => a • (v i).val) = _
  rw [he, Finsupp.sum_mapDomain_index (h := fun i (a : ℝ) => a • (v i).val)
    (fun _ => zero_smul _ _)
    (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem mem_grow (h : s ≤ t) (z : VR X s) (i) (hi : i ∈ z.val.support) :
    grow X h i ∈ (inc X h z).val.support := by
  have he : (inc X h z).val = z.val.mapDomain (grow X h) :=
    (grow X h).realizationMap_val _
  have hz : 0 ≤ z.val := fun j => Realization.nonneg (K X s) z j
  rw [he, Finsupp.support_mapDomain_of_nonneg hz]
  exact Finset.mem_image_of_mem _ hi

theorem Round.natural (S : Round X n) (h : s ≤ t) (ht : t < cutoff) (z : VR X s) :
    S.project ht (inc X h z) = S.project (h.trans_lt ht) z := by
  apply S.coord.symm.injective.eq_iff.mpr
  apply Subtype.ext
  exact congrArg NormedSpace.normalize (inc_avg h z (fun i => S.coord i.val))

theorem Projective.natural (P : Projective X n) (h : s ≤ t) (ht : t ≤ 2 * π / 3)
    (z : VR X s) : P.center ht (inc X h z) = P.center (h.trans ht) z := by
  obtain ⟨v, hv⟩ := P.exists_coherent ht (support_mem (K X t) (inc X h z))
  have hw : P.Coherent z.val.support (v ∘ grow X h) :=
    ⟨fun i => hv.projects (grow X h i), fun i hi j hj =>
      hv.positive _ (mem_grow h z i hi) _ (mem_grow h z j hj)⟩
  refine (P.center_eq ht _ hv).trans (Eq.trans ?_ (P.center_eq (h.trans ht) _ hw).symm)
  exact congrArg (RealProjectiveSpace.mk n)
    (Subtype.ext (congrArg NormedSpace.normalize (inc_avg h z v)))

theorem Projective.near (P : Projective X n) (hs : s ≤ 2 * π / 3)
    (z : VR X s) (i) (hi : i ∈ z.val.support) :
    dist i.val (P.coord.symm (P.center hs z)) < s := by
  obtain ⟨v, hv⟩ := P.exists_coherent hs (support_mem (K X s) z)
  have hp := dist_nonneg.trans_lt (support_close z hi hi)
  have hc : 0 < cos (s/2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have h (j) (hj : j ∈ z.val.support) : cos (s/2) < ⟪(v i).val, (v j).val⟫ := by
    have h₁ := P.dist_eq (v i) (v j)
    rw [hv.projects, hv.projects, P.coord.symm_apply_apply, P.coord.symm_apply_apply,
      abs_of_pos (hv.positive i hi j hj)] at h₁
    have hb := abs_le.mp (unit_bound (v i) (v j))
    exact (cos_lt_cos_of_nonneg_of_le_pi (arccos_nonneg _) (by linarith [pi_pos])
      (by linarith [support_close z hi hj])).trans_eq (cos_arccos hb.1 hb.2)
  let u := radial _ hv.avg_ne
  have e := P.dist_eq (v i) u
  rw [hv.projects, P.coord.symm_apply_apply] at e
  have ha : cos (s/2) < |⟪(v i).val, u.val⟫| :=
    (radial_inner v z (v i) hv.avg_ne hc.le h).trans_le (le_abs_self _)
  have hb := (arccos_lt_arccos (neg_one_le_cos _) ha (unit_bound (v i) u)).trans_eq
    (arccos_cos (by linarith) (by linarith [pi_pos]))
  change dist i.val (P.coord.symm (P.centerFun hs z)) < s
  rw [P.center_eq _ _ hv]
  change dist i.val (P.coord.symm (RealProjectiveSpace.mk n u)) < s
  linarith


theorem Round.homotopic (S : Round X n) (f : C(X, X))
    (h : ∀ x, dist x (f x) < cutoff) : (ContinuousMap.id X).Homotopic f := by
  let v (x : X) := (S.coord x).val
  let g (z : unitInterval × X) :=
    (1 - (z.1 : ℝ)) • v z.2 + (z.1 : ℝ) • v (f z.2)
  have hg : Continuous g := by unfold g v; fun_prop
  have hn (z : unitInterval × X) : g z ≠ 0 := by
    intro he
    have hh := congrArg (fun u => ⟪v z.2, u⟫) he
    have hp := h z.2
    rw [S.dist_eq, cutoff, arccos_lt_pi_div_two] at hp
    simp only [g, v, inner_add_right, real_inner_smul_right, unit_self,
      mul_one, inner_zero_right] at hh
    rcases z.1.2.1.eq_or_lt with ht | ht
    · rw [← ht] at hh
      linarith
    · linarith [mul_pos ht hp, z.1.2.2]
  refine ⟨{ toFun := fun z => S.coord.symm (radial _ (hn z))
            continuous_toFun := S.coord.symm.continuous.comp (continuous_radial hg hn)
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro x
    refine (congrArg S.coord.symm ?_).trans (S.coord.symm_apply_apply x)
    apply Subtype.ext
    change normalize (g (0,x)) = _
    simpa [g, v] using normalize_eq_self_of_norm_eq_one (unit_norm (S.coord x))
  · intro x
    refine (congrArg S.coord.symm ?_).trans (S.coord.symm_apply_apply (f x))
    apply Subtype.ext
    change normalize (g (1,x)) = _
    simpa [g, v] using normalize_eq_self_of_norm_eq_one (unit_norm (S.coord (f x)))

theorem Projective.homotopic (P : Projective X n) (f : C(X, X))
    (h : ∀ x, dist x (f x) < cutoff) : (ContinuousMap.id X).Homotopic f := by
  let p : C(X, RealProjectiveSpace n) := P.coord
  let q : C(RealProjectiveSpace n, X) := P.coord.symm
  let g := p.comp (f.comp q)
  have hg : (ContinuousMap.id _).Homotopic g := by
    apply nonorthogonal_homotopy
    intro x
    have h' := h (P.coord.symm (RealProjectiveSpace.mk n x))
    have hp : cutoff < 2 * π / 3 := by unfold cutoff; linarith [pi_pos]
    have he := P.inner_large (h'.trans hp) x (rep (g (RealProjectiveSpace.mk n x)))
      (P.coord.apply_symm_apply _).symm (mk_rep _)
    exact abs_pos.mp (lt_trans (by norm_num) he)
  have hf := (ContinuousMap.Homotopic.refl q).comp
    (hg.comp (ContinuousMap.Homotopic.refl p))
  have h₁ : q.comp ((ContinuousMap.id _).comp p) = ContinuousMap.id X :=
    ContinuousMap.ext fun x => P.coord.symm_apply_apply x
  have h₂ : q.comp (g.comp p) = f := ContinuousMap.ext fun x => by
    change P.coord.symm (P.coord (f (P.coord.symm (P.coord x)))) = _
    rw [P.coord.symm_apply_apply, P.coord.symm_apply_apply]
  rwa [h₁, h₂] at hf

end TopComb.RipsOperations
