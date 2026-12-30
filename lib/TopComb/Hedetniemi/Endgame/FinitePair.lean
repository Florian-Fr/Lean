module

public import TopComb.Hedetniemi.Endgame.SmallBallNerve
public import TopComb.Hedetniemi.Endgame.SphereProduct
public import TopComb.Index.Spaces
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Finite simplicial witnesses from compact product-index witnesses

For compact Hausdorff free `C₂`-spaces `X` and `Y`, a product map `X × Y → Sⁿ` and a factor map
`Y → Sᵐ` induce `Y → C(X, Sⁿ) × Sᵐ` with compact image. A finite small-ball nerve of the image
preserves the factor and product upper bounds, and `Y` maps equivariantly to the nerve, preserving
lower bounds. Applied to both factors, this turns compact witnesses into finite simplicial
complexes with free simplicial involutions.
-/

@[expose] public section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Topology Metric Finset AbstractSimplicialComplex
open TopComb Examples
attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  AbstractSimplicialComplex.continuousConstSMul_realization
namespace TopComb.Hedetniemi.Endgame

section Diagonal
variable {X V D E : Type} [MetricSpace X] [Fintype V]
    [MulAction ℤˣ X] [MulAction ℤˣ V] [TopologicalSpace D] [MulAction ℤˣ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : V → X) (ε : ℝ) (hε : 0<ε)
    (F : C(X × D,E))
    (hc : ∀ g : ℤˣ, ∀ v, c (g • v) = g • c v)
    (hi : ∀ g : ℤˣ, Isometry (fun x : X => g • x))
    (ρ : ℤˣ → (E ≃ₗᵢ[ℝ] E))

theorem rawBarycenter_smul_diagonal
    (hF : ∀ g x d, F (g • x,g • d)=ρ g (F (x,d))) (g : ℤˣ)
    (z : (ballNerve c ε hε).Realization) (d : D) :
    letI := ballNerve_simplicialAction c ε hε hc hi
    rawBarycenter c ε hε F (g • z) (g • d) = ρ g (rawBarycenter c ε hε F z d) := by
  let := ballNerve_simplicialAction c ε hε hc hi
  unfold rawBarycenter
  simp_rw [TopComb.SimplicialJoin.realization_smul_apply,map_sum,map_smul]
  calc ∑ i, z.val (g⁻¹ • i) • F (c i,g • d) =
      ∑ i, z.val (g⁻¹ • (g • i)) • F (c (g • i),g • d) :=
        (Equiv.sum_comp (MulAction.toPerm g) _).symm
    _ = ∑ i, z.val i • ρ g (F (c i,d)) := by
      simp_rw [inv_smul_smul,hc,hF]

theorem sphereFamily_smul_diagonal
    (hε' : ε<1) (hunit : ∀ x d, ‖F (x,d)‖=1)
    (hlip : ∀ x y d, dist (F (x,d)) (F (y,d)) ≤ dist x y)
    (hF : ∀ g x d, F (g • x,g • d)=ρ g (F (x,d))) (g : ℤˣ)
    (z : (ballNerve c ε hε).Realization) (d : D) :
    letI := ballNerve_simplicialAction c ε hε hc hi
    (sphereFamily c ε hε F hε' hunit hlip (g • z,g • d)).val =
      ρ g (sphereFamily c ε hε F hε' hunit hlip (z,d)).val := by
  let := ballNerve_simplicialAction c ε hε hc hi
  change NormedSpace.normalize (rawBarycenter c ε hε F (g • z) (g • d)) =
    ρ g (NormedSpace.normalize (rawBarycenter c ε hε F z d))
  rw [rawBarycenter_smul_diagonal c ε hε F hc hi ρ hF]
  simp [NormedSpace.normalize]

end Diagonal

section Twisted
variable {X : Type} [TopologicalSpace X] [MulAction ℤˣ X] [ContinuousConstSMul ℤˣ X]

/-- A tagged copy of the function space, separating twisted from pointwise scalar action. -/
abbrev TwistedSpace (X : Type) [TopologicalSpace X] (n : ℕ) := {_H : C(X,Sphere n) // True}

/-- The action on a sphere-valued function sends H(x) to −H(−x). -/
def twistedFlip {n : ℕ} (h : TwistedSpace X n) : TwistedSpace X n :=
  ⟨(antipode n).comp (h.val.comp Z2.negOne), trivial⟩

theorem twistedFlip_apply {n : ℕ} (h : TwistedSpace X n) (x : X) :
    (twistedFlip h).val x = -h.val ((-1:ℤˣ) • x) := rfl

theorem twistedFlip_involutive (n : ℕ) : Function.Involutive (twistedFlip (X:=X) (n:=n)) := by
  intro h
  apply Subtype.ext
  ext x : 1
  rw [twistedFlip_apply,twistedFlip_apply,Z2.neg_one_smul_neg_one_smul,neg_neg]

theorem twistedFlip_continuous (n : ℕ) : Continuous (twistedFlip (X:=X) (n:=n)) :=
  ((ContinuousMap.continuous_postcomp (antipode n)).comp
    ((ContinuousMap.continuous_precomp Z2.negOne).comp continuous_subtype_val)).subtype_mk _

/-- The action of the units of the integers on the space of sphere-valued maps by `H ↦ -H(-·)`. -/
@[instance_reducible, local instance 2000] def twistedAction (n : ℕ) :
    MulAction ℤˣ (TwistedSpace X n) :=
  Z2.ofInvolution twistedFlip (twistedFlip_involutive n)

theorem twisted_neg (n : ℕ) (h : TwistedSpace X n) : (-1:ℤˣ) • h = twistedFlip h :=
  Z2.ofInvolution_neg_one_smul (twistedFlip_involutive n) h

theorem twisted_eval {n : ℕ} (g : ℤˣ) (h : TwistedSpace X n) (x : X) :
    (g • h).val (g • x) = g • h.val x := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · simp
  · rw [twisted_neg,twistedFlip_apply,Z2.neg_one_smul_neg_one_smul,TauCeti.Sphere.neg_one_smul]

variable [CompactSpace X] [Nonempty X]

/-- Negation is an isometry of the sphere. -/
theorem sphere_dist_neg_neg {n : ℕ} (a b : Sphere n) : dist (-a) (-b) = dist a b := by
  rw [Subtype.dist_eq, Subtype.dist_eq]
  exact _root_.dist_neg_neg _ _

theorem twisted_isometry (n : ℕ) (g : ℤˣ) :
    Isometry (fun h : TwistedSpace X n => g • h) := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · simp only [one_smul]; exact isometry_id
  · rw [isometry_iff_dist_eq]
    intro f h
    simp only [twisted_neg]
    change dist (twistedFlip f).val (twistedFlip h).val = dist f.val h.val
    apply le_antisymm
    · rw [ContinuousMap.dist_le_iff_of_nonempty]
      intro x
      rw [twistedFlip_apply,twistedFlip_apply]
      rw [sphere_dist_neg_neg]
      exact ContinuousMap.dist_apply_le_dist ((-1:ℤˣ) • x)
    · rw [ContinuousMap.dist_le_iff_of_nonempty]
      intro x
      have hh := ContinuousMap.dist_apply_le_dist
        (f := (twistedFlip f).val) (g := (twistedFlip h).val) ((-1:ℤˣ) • x)
      rw [twistedFlip_apply,twistedFlip_apply,Z2.neg_one_smul_neg_one_smul] at hh
      rw [sphere_dist_neg_neg] at hh
      exact hh

/-- The linear representation corresponding to the antipodal sphere action. -/
def signLinear (n : ℕ) (g : ℤˣ) : EuclideanSpace ℝ (Fin (n+1)) ≃ₗᵢ[ℝ]
    EuclideanSpace ℝ (Fin (n+1)) :=
  if g=1 then LinearIsometryEquiv.refl ℝ _ else LinearIsometryEquiv.neg ℝ

theorem signLinear_sphere (n : ℕ) (g : ℤˣ) (x : Sphere n) :
    (g • x).val = signLinear n g x.val := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · simp [signLinear]
  · rw [TauCeti.Sphere.neg_one_smul,signLinear,ite_eq_right (by decide)]
    rfl

theorem sphere_smul_isometry (n : ℕ) (g : ℤˣ) :
    Isometry (fun x : Sphere n => g • x) := by
  rw [isometry_iff_dist_eq]
  intro x y
  change dist (g • x).val (g • y).val = dist x.val y.val
  rw [signLinear_sphere,signLinear_sphere,(signLinear n g).isometry.dist_eq]

theorem pair_smul_isometry (n m : ℕ) (g : ℤˣ) :
    Isometry (fun x : TwistedSpace X n × Sphere m => g • x) := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [Prod.dist_eq,Prod.dist_eq]
  change max (dist (g • x.1) (g • y.1)) (dist (g • x.2) (g • y.2)) = _
  rw [(twisted_isometry n g).dist_eq,(sphere_smul_isometry m g).dist_eq]

/-- A compact pair with actual sphere bounds on the product and one factor
can replace that factor by a finite simplicial realization, retaining
both bounds and admitting an actual equivariant map from the old factor.
No finite CW or simplicial approximation assumptions. -/
theorem finite_replace_right {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [MulAction ℤˣ Y]
    {m n : ℕ} (hy : Z2.IndexLE Y m) (hxy : Z2.IndexLE (X × Y) n) :
    ∃ (T : Type) (_ : Fintype T) (_ : MulAction ℤˣ T)
      (K : AbstractSimplicialComplex T) (_ : K.IsSimplicialAction ℤˣ),
      IsCancelSMul ℤˣ K.Realization ∧ Z2.IndexLE K.Realization m ∧
      Z2.IndexLE (X × K.Realization) n ∧ Nonempty (EquivariantMap ℤˣ Y K.Realization) := by
  obtain ⟨f⟩ := exists_sphereMap hxy
  obtain ⟨u⟩ := exists_sphereMap hy
  let F : C(Y × X,Sphere n) :=
    f.toContinuousMap.comp ⟨Prod.swap,continuous_swap⟩
  let F' : C(Y,TwistedSpace X n) := ⟨fun y => ⟨F.curry y,trivial⟩, F.curry.continuous.subtype_mk _⟩
  let e : C(Y,TwistedSpace X n × Sphere m) := F'.prodMk u.toContinuousMap
  have he (g : ℤˣ) (y : Y) : e (g • y) = g • e y := by
    apply Prod.ext
    · change F' (g • y) = g • F' y
      rcases Int.units_eq_one_or g with rfl | rfl
      · simp
      · rw [twisted_neg]
        apply Subtype.ext
        ext x : 1
        rw [twistedFlip_apply]
        change f.toContinuousMap (x,(-1:ℤˣ) • y) =
          -f.toContinuousMap ((-1:ℤˣ) • x,y)
        have hf := f.map_smul' (-1:ℤˣ) ((-1:ℤˣ) • x,y)
        change f.toContinuousMap ((-1:ℤˣ) • ((-1:ℤˣ) • x),(-1:ℤˣ) • y) =
          (-1:ℤˣ) • f.toContinuousMap ((-1:ℤˣ) • x,y) at hf
        rw [Z2.neg_one_smul_neg_one_smul,TauCeti.Sphere.neg_one_smul] at hf
        exact hf
    · exact u.map_smul' g y
  let A : SubMulAction ℤˣ (TwistedSpace X n × Sphere m) :=
    { carrier := Set.range e
      smul_mem' := fun g x hx => by
        obtain ⟨y,rfl⟩ := hx
        exact ⟨g • y,he g y⟩ }
  have hA : CompactSpace A := isCompact_iff_compactSpace.mp (isCompact_range e.continuous)
  let eA : EquivariantMap ℤˣ Y A :=
    ⟨⟨fun y => ⟨e y,Set.mem_range_self y⟩,e.continuous.subtype_mk _⟩,
      fun g y => Subtype.ext (he g y)⟩
  let ε : ℝ := 1/2
  have hε : 0<ε := by norm_num [ε]
  have hε' : ε<1 := by norm_num [ε]
  obtain ⟨S,hS,cover⟩ := finite_invariant_centers (X := A) ε hε
  let := Fintype.ofFinite S
  let c : S → A := Subtype.val
  have hc : ∀ g : ℤˣ, ∀ v, c (g • v) = g • c v := fun _ _ => rfl
  have hi (g : ℤˣ) : Isometry (fun x : A => g • x) :=
    isometry_iff_dist_eq.mpr fun x y => (pair_smul_isometry n m g).dist_eq x.val y.val
  let K := ballNerve c ε hε
  have hKs : K.IsSimplicialAction ℤˣ := ballNerve_simplicialAction c ε hε hc hi
  let evalF : C(A × X, EuclideanSpace ℝ (Fin (n+1))) :=
    ⟨fun q => (q.1.val.1.val q.2).val,
      continuous_subtype_val.comp
        (continuous_eval.comp
            ((continuous_subtype_val.comp ((continuous_fst.comp continuous_subtype_val).comp
          continuous_fst)).prodMk continuous_snd))⟩
  have hunit (a : A) (x : X) : ‖evalF (a,x)‖=1 :=
    mem_sphere_zero_iff_norm.mp (a.val.1.val x).property
  have hlip (a b : A) (x : X) :
      dist (evalF (a,x)) (evalF (b,x)) ≤ dist a b := by
    exact (ContinuousMap.dist_apply_le_dist (f:=a.val.1.val) (g:=b.val.1.val) x).trans
      (le_max_left _ _)
  have hF (g : ℤˣ) (a : A) (x : X) :
      evalF (g • a,g • x) = signLinear n g (evalF (a,x)) := by
    change ((g • a.val.1).val (g • x)).val = _
    rw [twisted_eval,signLinear_sphere]
    rfl
  let Q := sphereFamily c ε hε evalF hε' hunit hlip
  let qprod : EquivariantMap ℤˣ (X × K.Realization) (Sphere n) :=
    ⟨Q.comp ⟨Prod.swap,continuous_swap⟩,fun g z => by
      apply Subtype.ext
      change (Q (g • z.2,g • z.1)).val = (g • Q (z.2,z.1)).val
      rw [sphereFamily_smul_diagonal c ε hε evalF hc hi (signLinear n) hε' hunit hlip hF,
        signLinear_sphere]⟩
  let evalU : C(A × X, EuclideanSpace ℝ (Fin (m+1))) :=
    ⟨fun q => q.1.val.2.val,continuous_subtype_val.comp
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))⟩
  have huunit (a : A) (x : X) : ‖evalU (a,x)‖=1 :=
    mem_sphere_zero_iff_norm.mp a.val.2.property
  have hulip (a b : A) (x : X) :
      dist (evalU (a,x)) (evalU (b,x)) ≤ dist a b := le_max_right _ _
  have huF (g : ℤˣ) (a : A) (x : X) :
      evalU (g • a,x) = signLinear m g (evalU (a,x)) :=
    signLinear_sphere m g a.val.2
  let QU := sphereFamily c ε hε evalU hε' huunit hulip
  let x₀ : X := Classical.arbitrary X
  let qu : EquivariantMap ℤˣ K.Realization (Sphere m) :=
    ⟨QU.comp ⟨fun z => (z,x₀),continuous_id.prodMk continuous_const⟩,
      fun g z => by
        apply Subtype.ext
        change (QU (g • z,x₀)).val = (g • QU (z,x₀)).val
        rw [sphereFamily_smul c ε hε evalU hc hi (signLinear m) hε' huunit hulip huF,
          signLinear_sphere]⟩
  have hKfree : IsCancelSMul ℤˣ K.Realization :=
    Z2.isCancelSMul_of_ne (fun z hz => by
      have heq := congrArg qu hz
      change qu.toContinuousMap ((-1:ℤˣ) • z) = qu.toContinuousMap z at heq
      rw [qu.map_smul'] at heq
      exact Z2.neg_one_smul_ne (qu z) heq)
  let qA : EquivariantMap ℤˣ A K.Realization :=
    ⟨ballNerveMap c ε hε cover,ballNerveMap_smul c ε hε hc hi cover⟩
  exact ⟨S,Fintype.ofFinite S,inferInstance,K,hKs,hKfree,
    (Z2.indexLE_sphere m).pullback qu,(Z2.indexLE_sphere n).pullback qprod,
    ⟨qA.comp eA⟩⟩

end Twisted

/-- Swap of factors with the diagonal action. -/
def swapEquivariant {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction ℤˣ X] [MulAction ℤˣ Y] : EquivariantMap ℤˣ (X × Y) (Y × X) :=
  ⟨⟨Prod.swap,continuous_swap⟩,fun _ _ => rfl⟩

/-- **Compact witnesses give finite free simplicial witnesses of exactly the
same three indices.** The product bounds survive by normalized interpolation;
the lower bounds follow by actual equivariant maps from the two old factor
spaces. Neither an equivariant CW structure on the compact spaces nor a
simplicial model for the original cylinder is needed. -/
theorem finite_pair_exact_indices {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y]
    [MulAction ℤˣ X] [MulAction ℤˣ Y]
    [ContinuousConstSMul ℤˣ X]
    {mx my n : ℕ} (hx : Z2.ind X=mx) (hy : Z2.ind Y=my)
    (hxy : Z2.ind (X × Y)=n) :
    ∃ (T : Type) (_ : Fintype T) (_ : MulAction ℤˣ T)
      (L : AbstractSimplicialComplex T) (_ : L.IsSimplicialAction ℤˣ)
      (U : Type) (_ : Fintype U) (_ : MulAction ℤˣ U)
      (K : AbstractSimplicialComplex U) (_ : K.IsSimplicialAction ℤˣ),
      IsCancelSMul ℤˣ L.Realization ∧ IsCancelSMul ℤˣ K.Realization ∧
      Z2.ind L.Realization = mx ∧ Z2.ind K.Realization = my ∧
      Z2.ind (L.Realization × K.Realization) = n := by
  have hxne := (Z2.natCast_le_ind_iff.mp hx.ge).1
  have hyne := (Z2.natCast_le_ind_iff.mp hy.ge).1
  obtain ⟨U,hU,hUa,K,hKa,hKfree,hKbound,hprodK,⟨gY⟩⟩ :=
    finite_replace_right (X := X) (Y := Y) (Z2.ind_le_iff.mp hy.le) (Z2.ind_le_iff.mp hxy.le)
  have hKcompact : CompactSpace K.Realization := inferInstance
  have hKne : Nonempty K.Realization := hyne.map gY
  have hprodKs : Z2.IndexLE (K.Realization × X) n := hprodK.pullback swapEquivariant
  obtain ⟨T,hT,hTa,L,hLa,hLfree,hLbound,hprodL,⟨gX⟩⟩ :=
    finite_replace_right (X := K.Realization) (Y := X) (Z2.ind_le_iff.mp hx.le) hprodKs
  refine ⟨T,hT,hTa,L,hLa,U,hU,hUa,K,hKa,hLfree,hKfree,?_,?_,?_⟩
  · apply le_antisymm (Z2.ind_le_iff.mpr hLbound)
    rw [← hx]
    exact Z2.ind_le_of_equivariantMap gX
  · apply le_antisymm (Z2.ind_le_iff.mpr hKbound)
    rw [← hy]
    exact Z2.ind_le_of_equivariantMap gY
  · apply le_antisymm (Z2.ind_le_iff.mpr (hprodL.pullback swapEquivariant))
    rw [← hxy]
    exact Z2.ind_le_of_equivariantMap (prodMap gX gY)

end TopComb.Hedetniemi.Endgame
