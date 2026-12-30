module

public import TopComb.Hedetniemi.Endgame.CylinderTopology
public import TopComb.Hedetniemi.KU.Geometry
public import TopComb.Hedetniemi.Endgame.LargeWitness

/-!
# The double mapping cylinder of the large witness

The compact Hausdorff free involution on the double mapping cylinder `actY 64 68`, its coindex at
least 395, and its index above 397. Given an equivariant homotopy between the two attaching maps,
it yields finite free simplicial complexes of index 398 whose product has index 395
(`finite_large_counterexample_of_homotopy`).
-/

@[expose] public section

noncomputable section
open Set Topology
open scoped unitInterval
open TopComb TopComb.Hedetniemi TopComb.Hedetniemi.KU Examples AbstractSimplicialComplex
attribute [local instance] AbstractSimplicialComplex.realizationMulAction
    AbstractSimplicialComplex.continuousConstSMul_realization
namespace TopComb.Hedetniemi.Endgame

theorem sphereNeg_involutive {V : Type} [NormedAddCommGroup V] :
    Function.Involutive (sphereNeg : UnitSphere V → UnitSphere V) := by
  intro x
  apply Subtype.ext
  exact neg_neg x.val

theorem sphereNeg_ne {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x : UnitSphere V) : sphereNeg x ≠ x := by
  intro h
  have hh : -x.val = x.val := congrArg Subtype.val h
  have hsum : (2:ℝ) • x.val=0 := by
    rw [two_smul]
    calc x.val+x.val = -x.val+x.val := congrArg (fun a => a+x.val) hh.symm
      _ = 0 := neg_add_cancel _
  have hz : x.val=0 := (smul_eq_zero.mp hsum).resolve_left (by norm_num)
  have hn := norm_eq_of_mem_sphere x
  rw [hz,norm_zero] at hn
  norm_num at hn

theorem negA_involutive (q r : ℕ) : Function.Involutive (negA q r) :=
  sphereNeg_involutive
theorem negD_involutive (q r : ℕ) : Function.Involutive (negD q r) := by
  rintro ⟨z,x⟩
  apply Prod.ext
  · exact neg_neg z
  · exact sphereNeg_involutive x

theorem negA_free (q r : ℕ) (a : SmallSphere q r) : negA q r a ≠ a :=
  sphereNeg_ne a
theorem negD_free (q r : ℕ) (d : AttachDom q r) : negD q r d ≠ d := by
  intro h
  exact sphereNeg_ne d.2 (congrArg Prod.snd h)

/-- The double mapping cylinder of the large witness, with parameters `64` and `68`. -/
abbrev LargeY := CylinderY 64 68

/-- The action of the units of the integers on the double mapping cylinder of the large witness. -/
@[instance_reducible] def largeYCylAction : MulAction ℤˣ LargeY :=
  cylinderUnitsAction (attachF 64 68) (attachC 64 68) (negA 64 68) (negD 64 68)
    (fun p=>attachF_odd 64 68 p.1 p.2) (fun p=>attachC_odd 64 68 p.1 p.2)
    (negA_involutive 64 68) (negD_involutive 64 68)

attribute [local instance] largeYCylAction

theorem largeY_neg (y : LargeY) : (-1:ℤˣ) • y = actY 64 68 y :=
  cylinderUnits_neg _ _ _ _ _ _ _ _ y

instance largeY_t2 : T2Space LargeY := cylinder_t2 _ _
instance largeY_cont : ContinuousConstSMul ℤˣ LargeY :=
  cylinderUnits_cont _ _ _ _ _ _ _ _
instance largeY_free : IsCancelSMul ℤˣ LargeY :=
  cylinderUnits_free _ _ _ _ _ _ _ _ (negA_free _ _) (negD_free _ _)

theorem largeY_notIndex397 : ¬Z2.IndexLE LargeY 397 := by
  intro h
  apply largeWitness_not_indexLE
  obtain ⟨g⟩ := exists_sphereMap h
  refine ⟨⟨fun p => (g p).val,continuous_subtype_val.comp g.continuous⟩,
    fun p => by change ‖(g p).val‖=1; simpa only [Metric.mem_sphere,dist_zero_right] using
        (g p).property,?_⟩
  intro p
  change (g (actY 64 68 p)).val= -(g p).val
  rw [←largeY_neg]
  change (g.toContinuousMap ((-1:ℤˣ) • p)).val = -(g.toContinuousMap p).val
  rw [g.map_smul',TauCeti.Sphere.neg_one_smul]
  rfl

theorem largeY_coindex395 : Z2.CoindexGE LargeY 395 := by
  have hb : Module.finrank ℝ (SmallSpace 64 68)=395+1 := by rw [small_finrank]
  let e := sphereModel hb
  apply cylinderCoindexGE (attachF 64 68) (attachC 64 68) (negA 64 68) (negD 64 68)
    (fun p=>attachF_odd 64 68 p.1 p.2) (fun p=>attachC_odd 64 68 p.1 p.2)
    (negA_involutive 64 68) (negD_involutive 64 68) ⟨e.symm,e.symm.continuous⟩
  intro x
  exact sphereModel_symm_odd hb x

attribute [local instance] TopComb.Hedetniemi.Endgame.nullUnitsAction
  TopComb.Hedetniemi.Endgame.nullUnitsContinuous

/-- The actual product bound from the geometric family, without any
locally compact assumption on the nullhomotopy parameter space. -/
theorem largeY_productIndex395_of_homotopy
    (H : C((AttachDom 64 68 × I) × LargeP,SmallSphere 64 68))
    (h0 : ∀ d x, H ((d,0),x) = attachF 64 68 d)
    (h1 : ∀ d x, H ((d,1),x) = attachC 64 68 d)
    (hodd : ∀ d t x, H ((negD 64 68 d,t), TopComb.Hedetniemi.Height.flip x) =
      sphereNeg (H ((d,t),x))) :
    Z2.IndexLE (LargeP × LargeY) 395 := by
  have hb : Module.finrank ℝ (SmallSpace 64 68)=395+1 := by rw [small_finrank]
  let e := sphereModel hb
  let e' : C(SmallSphere 64 68,Sphere 395) := ⟨e,e.continuous⟩
  let g : C(SmallSphere 64 68 × LargeP,Sphere 395) :=
    e'.comp ⟨Prod.fst,continuous_fst⟩
  let h := e'.comp H
  apply cylinderProductIndexLE (attachF 64 68) (attachC 64 68)
    (negA 64 68) (negD 64 68) (fun p=>attachF_odd 64 68 p.1 p.2)
    (fun p=>attachC_odd 64 68 p.1 p.2) (negA_involutive 64 68)
    (negD_involutive 64 68) g h
  · intro d x
    change e (H ((d,0),x))=e (attachF 64 68 d)
    rw [h0]
  · intro d x
    change e (H ((d,1),x))=e (attachC 64 68 d)
    rw [h1]
  · intro a x
    exact sphereModel_odd hb a
  · intro d t x
    change e (H ((negD 64 68 d,t),(-1:ℤˣ) • x)) = -e (H ((d,t),x))
    rw [nullUnits_neg, hodd]
    exact sphereModel_odd hb _

/-- Exact finite free simplicial witnesses, once the geometric product
family H is supplied; every remaining condition is discharged on the
actual cylinder. -/
theorem finite_large_counterexample_of_homotopy
    (H : C((AttachDom 64 68 × I) × LargeP,SmallSphere 64 68))
    (h0 : ∀ d x, H ((d,0),x) = attachF 64 68 d)
    (h1 : ∀ d x, H ((d,1),x) = attachC 64 68 d)
    (hodd : ∀ d t x, H ((negD 64 68 d,t), TopComb.Hedetniemi.Height.flip x) =
      sphereNeg (H ((d,t),x))) :
    ∃ (T : Type) (_ : Fintype T) (_ : MulAction ℤˣ T)
      (L : AbstractSimplicialComplex T) (_ : L.IsSimplicialAction ℤˣ)
      (U : Type) (_ : Fintype U) (_ : MulAction ℤˣ U)
      (K : AbstractSimplicialComplex U) (_ : K.IsSimplicialAction ℤˣ),
      IsCancelSMul ℤˣ L.Realization ∧ IsCancelSMul ℤˣ K.Realization ∧
      Z2.ind L.Realization = 398 ∧ Z2.ind K.Realization = 398 ∧
      Z2.ind (L.Realization × K.Realization) = 395 :=
  finite_large_counterexample_of_cylinder largeY_notIndex397 largeY_coindex395
    (largeY_productIndex395_of_homotopy H h0 h1 hodd)

end TopComb.Hedetniemi.Endgame
