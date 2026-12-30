module

public import TopComb.Hedetniemi.Height.Transfer
public import TopComb.Hedetniemi.Endgame.CompactDetector
public import TopComb.Hedetniemi.Endgame.SmallBallNerve

/-!
# Finite simplicial detectors for nullhomotopy families

The domain circle and the time interval are compact, so the uniform metric on the nullhomotopy
family makes evaluation nonexpansive; averaging over a small-ball face and normalizing preserves
the endpoint and base conditions. This gives finite free simplicial complexes mapping to the
family with the height of a detecting compact subset.
-/

@[expose] public section

noncomputable section
open Set Topology Metric
open scoped unitInterval
open TopComb TopComb.Hedetniemi.Height AbstractSimplicialComplex
attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  AbstractSimplicialComplex.continuousConstSMul_realization
namespace TopComb.Hedetniemi.Endgame

/-- The action of the units of the integers on a nullhomotopy space by reversal. -/
@[instance_reducible, local instance] def nullUnitsAction (p : FixedCircle)
    (b : C(FixedCircle,FixedCircle)) (k : ℕ) :
    MulAction ℤˣ (NullSpace p b k) :=
  Z2.ofInvolution flip flip_involutive

theorem nullUnits_neg (p : FixedCircle) (b : C(FixedCircle,FixedCircle)) (k : ℕ)
    (H : NullSpace p b k) : (-1:ℤˣ) • H = flip H :=
  Z2.ofInvolution_neg_one_smul flip_involutive H

@[local instance] theorem nullUnitsContinuous (p : FixedCircle)
    (b : C(FixedCircle,FixedCircle)) (k : ℕ) :
    ContinuousConstSMul ℤˣ (NullSpace p b k) :=
  Z2.continuousConstSMul_ofInvolution flip_involutive flip_continuous

/-- The reflection is the identity on the two trivial coordinates and
minus the identity on the sign coordinates, preserving the product norm. -/
def reflectLinear (k : ℕ) : (V × Height.W k) ≃ₗᵢ[ℝ] (V × Height.W k) :=
  ⟨(LinearEquiv.refl ℝ V).prodCongr (LinearEquiv.neg ℝ), fun x => by
    simp [LinearEquiv.prodCongr_apply,Prod.norm_def]⟩

theorem reflectLinear_apply (k : ℕ) (x : V × Height.W k) :
    reflectLinear k x = (x.1,-x.2) := rfl

/-- The linear isometry by which a unit of the integers acts on the coordinates of the model sphere.
-/
def unitsLinear (k : ℕ) (g : ℤˣ) : (V × Height.W k) ≃ₗᵢ[ℝ] (V × Height.W k) :=
  if g=1 then LinearIsometryEquiv.refl ℝ _ else reflectLinear k

theorem reflect_isometry (k : ℕ) : Isometry (reflect (k:=k)) := by
  rw [isometry_iff_dist_eq]
  intro x y
  change dist (reflectLinear k x.val) (reflectLinear k y.val) = dist x.val y.val
  exact (reflectLinear k).isometry.dist_eq _ _

theorem flip_isometry (p : FixedCircle) (b : C(FixedCircle,FixedCircle)) (k : ℕ) :
    Isometry (flip (p:=p) (b:=b) (k:=k)) := by
  rw [isometry_iff_dist_eq]
  intro x y
  change dist (reflectCM.comp x.val) (reflectCM.comp y.val) = dist x.val y.val
  apply le_antisymm
  · rw [ContinuousMap.dist_le_iff_of_nonempty]
    intro t
    change dist (reflect (x.val t)) (reflect (y.val t)) ≤ dist x.val y.val
    rw [(reflect_isometry k).dist_eq]
    exact ContinuousMap.dist_apply_le_dist t
  · rw [ContinuousMap.dist_le_iff_of_nonempty]
    intro t
    have h := ContinuousMap.dist_apply_le_dist (f:=reflectCM.comp x.val) (g:=reflectCM.comp y.val) t
    change dist (reflect (x.val t)) (reflect (y.val t)) ≤ _ at h
    rw [(reflect_isometry k).dist_eq] at h
    exact h

theorem nullUnits_isometry (p : FixedCircle) (b : C(FixedCircle,FixedCircle)) (k : ℕ)
    (g : ℤˣ) : Isometry (fun H : NullSpace p b k => g • H) := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · simp only [one_smul]; exact isometry_id
  · simp only [nullUnits_neg]
    exact flip_isometry p b k

theorem nullUnits_eval (p : FixedCircle) (b : C(FixedCircle,FixedCircle)) (k : ℕ)
    (g : ℤˣ) (H : NullSpace p b k) (d : FixedCircle × I) :
    ((g • H).val d).val = unitsLinear k g (H.val d).val := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · simp [unitsLinear]
  · rw [nullUnits_neg,unitsLinear,ite_eq_right (by decide)]
    rfl

/-- If the nullhomotopy space has positive height, there is a finite free simplicial complex with
at least that height and a continuous equivariant map into it. The freeness hypothesis states
that no nullhomotopy is fixed by the reversal. -/
theorem finite_null_detector (p : FixedCircle) (b : C(FixedCircle,FixedCircle)) (k d : ℕ)
    (hd : 0<d) (hfree : ∀ H : NullSpace p b k, flip H ≠ H)
    (h : Z2.HeightGE (NullSpace p b k) d) :
    ∃ (T : Type) (_ : Fintype T) (_ : MulAction ℤˣ T)
      (K : AbstractSimplicialComplex T) (_ : K.IsSimplicialAction ℤˣ),
      IsCancelSMul ℤˣ K.Realization ∧ Z2.HeightGE K.Realization d ∧
      Nonempty (EquivariantMap ℤˣ K.Realization (NullSpace p b k)) := by
  let P := NullSpace p b k
  have hPfree : IsCancelSMul ℤˣ P := Z2.isCancelSMul_of_ne
    (fun H => by rw [nullUnits_neg]; exact hfree H)
  obtain ⟨A,hAc,hAh⟩ := height_compact_detector hd h
  have hAcompact : CompactSpace A := isCompact_iff_compactSpace.mp hAc
  let ε : ℝ := 1/2
  have hε : 0<ε := by norm_num [ε]
  have hε' : ε<1 := by norm_num [ε]
  obtain ⟨S,hS,cover⟩ := finite_invariant_centers (X := A) ε hε
  let := Fintype.ofFinite S
  let c : S → A := Subtype.val
  have hc : ∀ g : ℤˣ, ∀ v, c (g • v) = g • c v := fun _ _ => rfl
  have hi (g : ℤˣ) : Isometry (fun x : A => g • x) :=
    isometry_iff_dist_eq.mpr fun x y =>
      (nullUnits_isometry p b k g).dist_eq x.val y.val
  let K := ballNerve c ε hε
  have hKs : K.IsSimplicialAction ℤˣ := ballNerve_simplicialAction c ε hε hc hi
  let F : C(A × (FixedCircle × I),V × Height.W k) :=
    ⟨fun q => (q.1.val.val q.2).val,
      continuous_subtype_val.comp
        (continuous_eval.comp ((continuous_subtype_val.comp
          (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd))⟩
  have hunit (x : A) (e : FixedCircle × I) : ‖F (x,e)‖=1 :=
    mem_sphere_zero_iff_norm.mp (x.val.val e).property
  have hlip (x y : A) (e : FixedCircle × I) :
      dist (F (x,e)) (F (y,e)) ≤ dist x y :=
    ContinuousMap.dist_apply_le_dist (f := x.val.val) (g := y.val.val) e
  let Q := sphereFamily c ε hε F hε' hunit hlip
  have hF (g : ℤˣ) (x : A) (e : FixedCircle × I) :
      F (g • x,e) = unitsLinear k g (F (x,e)) :=
    nullUnits_eval p b k g x.val e
  let toNull : C(K.Realization,P) := by
    refine ⟨fun z => ⟨Q.curry z,?_,?_,?_⟩, Q.curry.continuous.subtype_mk _⟩
    · intro x
      exact sphereFamily_fixedValue c ε hε F hε' hunit hlip z (x,0) (inclusion (b x))
        (fun a => congrArg Subtype.val (a.val.property.1 x))
    · intro x
      exact sphereFamily_fixedValue c ε hε F hε' hunit hlip z (x,1) (inclusion p)
        (fun a => congrArg Subtype.val (a.val.property.2.1 x))
    · intro t
      exact sphereFamily_fixedValue c ε hε F hε' hunit hlip z (p,t) (inclusion p)
        (fun a => congrArg Subtype.val (a.val.property.2.2 t))
  let G : EquivariantMap ℤˣ K.Realization P :=
    ⟨toNull, fun g z => by
      apply Subtype.ext
      apply ContinuousMap.ext
      intro e
      apply Subtype.ext
      have hQ := sphereFamily_smul c ε hε F hc hi (unitsLinear k) hε' hunit hlip hF g z e
      change (Q (g • z,e)).val = ((g • toNull z).val e).val
      rw [hQ, nullUnits_eval]
      rfl⟩
  have hKfree : IsCancelSMul ℤˣ K.Realization :=
    Z2.isCancelSMul_of_ne (fun z hz => by
      have he := congrArg G hz
      change G.toContinuousMap ((-1 : ℤˣ) • z) = G.toContinuousMap z at he
      rw [G.map_smul'] at he
      exact Z2.neg_one_smul_ne (G z) he)
  let f : EquivariantMap ℤˣ A K.Realization :=
    ⟨ballNerveMap c ε hε cover, ballNerveMap_smul c ε hε hc hi cover⟩
  exact ⟨S, Fintype.ofFinite S, inferInstance, K, hKs, hKfree, hAh.map f, ⟨G⟩⟩

end TopComb.Hedetniemi.Endgame
