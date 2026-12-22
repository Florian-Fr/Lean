module

public import TopComb.Index.EquivHopf.CylinderDegree
public import TopComb.Index.JoinMaps
public import TopComb.TransformationGroups.SphereAction
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Degree of a join of sphere maps

The join of self-maps of two positive-dimensional spheres has degree the product
of their degrees (Kushkuley and Balanov, Remark 1.2). The join coordinate is the
squared norm of the second block. The map preserves this coordinate, so the whole
fibre over an interior point lies on the open cylinder of the two factors.
-/

@[expose] public section

noncomputable section

open Set Topology Module TauCeti Metric
open TopComb.Examples TopComb.SphereJoin

namespace TopComb.EquivHopf

variable {a b : ℕ} (f : C(Sphere a, Sphere a)) (g : C(Sphere b, Sphere b))

/-- Join coordinates after applying the two sphere maps. -/
def joinedParameters : C(Domain a b, Sphere (a + b + 1)) :=
  ⟨fun p => SphereJoin.map (f p.1, g p.2.1, p.2.2), (continuous_map a b).comp
    ((f.continuous.comp continuous_fst).prodMk
      ((g.continuous.comp continuous_snd.fst).prodMk continuous_snd.snd))⟩

theorem factors_joinedParameters :
    Function.FactorsThrough (joinedParameters f g) (@SphereJoin.map a b) := by
  rintro ⟨x,y,t⟩ ⟨x',y',t'⟩ h
  obtain ⟨ht, hx, hy⟩ := parameters_of_eq h
  have he : t' = t := Subtype.ext ht.symm
  subst t'
  change t.val < 1 → x = x' at hx
  change 0 < t.val → y = y' at hy
  change SphereJoin.map (f x, g y, t) = SphereJoin.map (f x', g y', t)
  rcases t.property.1.eq_or_lt with h0 | hpos
  · rw [hx (by linarith)]
    exact map_zero _ _ _ _ h0.symm
  rw [hy hpos]
  rcases t.property.2.lt_or_eq with hlt | h1
  · rw [hx hlt]
  exact map_one _ _ _ _ h1

/-- The quotient projection from join parameters to the round sphere. -/
def joinProjection (a b : ℕ) : C(Domain a b, Sphere (a + b + 1)) :=
  ⟨SphereJoin.map, continuous_map a b⟩

theorem isQuotientMap_joinProjection (a b : ℕ) : IsQuotientMap (joinProjection a b) :=
  isQuotientMap_map a b

/-- The join of two sphere self-maps, acting on their blocks and preserving
the interval coordinate. -/
def sphereJoinMap : C(Sphere (a + b + 1), Sphere (a + b + 1)) :=
  (isQuotientMap_joinProjection a b).lift (joinedParameters f g) (factors_joinedParameters f g)

theorem sphereJoinMap_apply (x : Sphere a) (y : Sphere b) (t : Interval) :
    sphereJoinMap f g (SphereJoin.map (x, y, t)) = SphereJoin.map (f x, g y, t) :=
  ContinuousMap.congr_fun ((isQuotientMap_joinProjection a b).lift_comp (joinedParameters f g)
    (factors_joinedParameters f g)) (x, y, t)

/-- The join away from its two ends is the product with the open interval. -/
def joinInterior (a b : ℕ) : C((Sphere a × Sphere b) × ioo, Sphere (a + b + 1)) :=
  ⟨fun p => SphereJoin.map (p.1.1, p.1.2, (cylι _ p).2), (continuous_map a b).comp
    (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk (continuous_cylι _).snd))⟩

private abbrev L (n : ℕ) := EuclideanSpace ℝ (Fin n)

attribute [local instance] prodModel

/-- The join parametrization restricts to an open embedding on the open interval. -/
theorem isOpenEmbedding_joinInterior (a b : ℕ) : IsOpenEmbedding (joinInterior a b) := by
  refine (joinInterior a b).continuous.isOpenEmbedding_of_injective
    (E := (L a × L b) × ℝ) (F := L (a + b + 1)) ?_ (by simp [L, finrank_prod])
  intro p q h
  obtain ⟨ht, hx, hy⟩ := parameters_of_eq (p := (p.1.1, p.1.2, (cylι _ p).2))
    (q := (q.1.1, q.1.2, (cylι _ q).2)) h
  exact Prod.ext (Prod.ext (hx p.2.2.2) (hy p.2.2.1)) (Subtype.ext ht)

theorem joinInterior_preimage_subset (z : (Sphere a × Sphere b) × ioo) :
    sphereJoinMap f g ⁻¹' {joinInterior a b z} ⊆ range (joinInterior a b) := by
  intro w hw
  obtain ⟨⟨x, y, t⟩, rfl⟩ := map_surjective a b w
  change sphereJoinMap f g (SphereJoin.map (x, y, t)) =
    SphereJoin.map (z.1.1, z.1.2, (cylι _ z).2) at hw
  rw [sphereJoinMap_apply] at hw
  have ht : t = (cylι _ z).2 := Subtype.ext (parameters_of_eq hw).1
  exact ⟨((x, y), z.2), by rw [ht]; rfl⟩

private theorem connected_sphere {d : ℕ} (hd : 0 < d) : ConnectedSpace (Sphere d) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have : Fact (finrank ℝ (L (m + 1 + 1)) = m + 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact BoundaryDegree.connectedSpace_sphere (V := L (m + 1 + 1)) (m := m)

/-- The homological degree of a join of sphere self-maps equals the product of
degrees. The three orientations may be chosen independently. -/
theorem degree_sphereJoinMap (ha : 0 < a) (hb : 0 < b)
    (o : HomologicalOrientation (Sphere a) (EuclideanSpace ℝ (Fin a)) a)
    (p : HomologicalOrientation (Sphere b) (EuclideanSpace ℝ (Fin b)) b)
    (q : HomologicalOrientation (Sphere (a + b + 1))
      (EuclideanSpace ℝ (Fin (a + b + 1))) (a + b + 1)) :
    q.degree q finrank_euclideanSpace_fin (sphereJoinMap f g) =
      o.degree o finrank_euclideanSpace_fin f * p.degree p finrank_euclideanSpace_fin g := by
  have : ConnectedSpace (Sphere a) := connected_sphere ha
  have : ConnectedSpace (Sphere b) := connected_sphere hb
  have : ConnectedSpace (Sphere (a + b + 1)) := connected_sphere (Nat.succ_pos _)
  have : ContractibleSpace ioo :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace (nonempty_Ioo.2 one_pos)
  let t := prodOrientation finrank_euclideanSpace_fin finrank_euclideanSpace_fin o p
  have hT : finrank ℝ (L a × L b) = a + b := by simp [L, finrank_prod]
  obtain ⟨u⟩ := nonempty_cylinder_orientation t hT
  let m := f.prodMap g
  let k := m.prodMap (ContinuousMap.id ioo)
  have hk : IsProperMap k := m.continuous.isProperMap.prodMap isProperMap_id
  have hc : (sphereJoinMap f g).comp (joinInterior a b) = (joinInterior a b).comp k :=
    ContinuousMap.ext fun x => sphereJoinMap_apply f g x.1.1 x.1.2 (cylι _ x).2
  have hu : finrank ℝ ((L a × L b) × ℝ) = a + b + 1 := by rw [finrank_prod, hT, finrank_self]
  let z : (Sphere a × Sphere b) × ioo := Classical.arbitrary _
  rw [degree_self_of_openEmbedding u hu q finrank_euclideanSpace_fin
    (isOpenEmbedding_joinInterior a b) hk _ hc z (joinInterior_preimage_subset f g z),
    degree_prodMap_id_ioo t hT u hu m]
  exact degree_prodMap finrank_euclideanSpace_fin finrank_euclideanSpace_fin o p
    finrank_euclideanSpace_fin finrank_euclideanSpace_fin o p f g

section Action

variable {G : Type*} [Group G]

local notation "R" n => G →* (EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))

/-- The direct sum of two real representations, in the coordinates of the round join. -/
def joinRepresentation (τ : R a) (σ : R b) : R (a + b + 1) where
  toFun k := ((split a b).trans ((τ k).prodCongr (σ k))).trans (split a b).symm
  map_one' := by
    apply ContinuousLinearEquiv.ext
    funext v
    simp only [_root_.map_one, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.prodCongr_apply]
    exact (split a b).symm_apply_apply v
  map_mul' k l := by
    apply ContinuousLinearEquiv.ext
    funext v
    change (split a b).symm (((τ (k * l)).prodCongr (σ (k * l))) (split a b v)) =
      (split a b).symm (((τ k).prodCongr (σ k))
        (split a b ((split a b).symm (((τ l).prodCongr (σ l)) (split a b v)))))
    rw [ContinuousLinearEquiv.apply_symm_apply, map_mul, map_mul]
    rfl

/-- The direct sum of two orthogonal actions is orthogonal. -/
theorem norm_joinRepresentation (τ : R a) (σ : R b)
    (hτ : ∀ k v, ‖τ k v‖ = ‖v‖) (hσ : ∀ k v, ‖σ k v‖ = ‖v‖)
    (k : G) (v : EuclideanSpace ℝ (Fin (a + b + 1 + 1))) :
    ‖joinRepresentation τ σ k v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [split_norm_sq a b, split_norm_sq a b v]
  have h : split a b (joinRepresentation τ σ k v) =
      ((τ k).prodCongr (σ k)) (split a b v) := (split a b).apply_symm_apply _
  rw [h, ContinuousLinearEquiv.prodCongr_apply, hτ, hσ]

/-- The action on the join preserves the interval coordinate and acts on each factor. -/
theorem sphereActionHom_join (τ : R a) (σ : R b)
    (hτ : ∀ k v, ‖τ k v‖ = ‖v‖) (hσ : ∀ k v, ‖σ k v‖ = ‖v‖)
    (k : G) (x : Sphere a) (y : Sphere b) (t : Interval) :
    sphereActionHom (joinRepresentation τ σ) (norm_joinRepresentation τ σ hτ hσ) k
      (SphereJoin.map (x, y, t)) =
      SphereJoin.map (sphereActionHom τ hτ k x, sphereActionHom σ hσ k y, t) := by
  apply Subtype.ext
  change (split a b).symm (((τ k).prodCongr (σ k)) (split a b (vector (x, y, t)))) =
    vector (sphereActionHom τ hτ k x, sphereActionHom σ hσ k y, t)
  simp only [vector, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.prodCongr_apply,
    map_smul, sphereActionHom_apply]

/-- Joining two equivariant maps intertwines the two direct-sum actions. The actions
on the source spheres may differ from those on the target spheres. -/
theorem sphereJoinMap_equivariant (τ : R a) (σ : R b)
    (hτ : ∀ k v, ‖τ k v‖ = ‖v‖) (hσ : ∀ k v, ‖σ k v‖ = ‖v‖)
    (τ' : R a) (σ' : R b)
    (hτ' : ∀ k v, ‖τ' k v‖ = ‖v‖) (hσ' : ∀ k v, ‖σ' k v‖ = ‖v‖)
    (hf : ∀ k x, f (sphereActionHom τ hτ k x) = sphereActionHom τ' hτ' k (f x))
    (hg : ∀ k y, g (sphereActionHom σ hσ k y) = sphereActionHom σ' hσ' k (g y))
    (k : G) (z : Sphere (a + b + 1)) :
    sphereJoinMap f g
      (sphereActionHom (joinRepresentation τ σ) (norm_joinRepresentation τ σ hτ hσ) k z) =
      sphereActionHom (joinRepresentation τ' σ') (norm_joinRepresentation τ' σ' hτ' hσ') k
        (sphereJoinMap f g z) := by
  obtain ⟨⟨x, y, t⟩, rfl⟩ := map_surjective a b z
  rw [sphereActionHom_join τ σ hτ hσ, sphereJoinMap_apply, sphereJoinMap_apply,
    sphereActionHom_join τ' σ' hτ' hσ', hf, hg]

end Action

end TopComb.EquivHopf
