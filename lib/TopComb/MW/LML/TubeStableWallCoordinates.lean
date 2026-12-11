module

public import TopComb.MW.LML.BlockStabilizeCoordinates
public import TopComb.MW.LML.TubeWallCoordinates
public import TopComb.Homotopy.CubeProd

@[expose] public section

/-!
# Coordinates for comparison with the stabilized wall

The original transverse parameters come first, followed by an inward annulus
time and then every auxiliary coordinate. In the ambient belt that time is
centered at the rim, hence is the negative of the inward parameter. The
resulting chart intertwines the actual physical action with repeated
stabilization even when the physical action changes the angular base.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML.TubeStableWall

open Set Metric TauCeti

local notation "V" => fun n : ℕ => Fin n → ℝ
variable {k p v r : ℕ}

/-- Keep vertical auxiliaries first, followed by the graph coordinates. -/
def auxiliary (v k : ℕ) : (V v × (V (k+1) × ℝ)) ≃L[ℝ] V (v+(k+2)) :=
  let realLast := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  let graph := ((ContinuousLinearEquiv.refl ℝ (V (k+1))).prodCongr realLast).trans
    (finAppendIsometry (k+1) 1).toContinuousLinearEquiv
  ((ContinuousLinearEquiv.refl ℝ (V v)).prodCongr graph).trans (finAppendIsometry v (k+2)).toContinuousLinearEquiv

/-- The normal coordinates of the externally stabilized physical product. -/
def source (p v k : ℕ) : ((V p × V v) × (V (k+1) × ℝ)) ≃L[ℝ] V (p+(v+(k+2))) :=
  ((ContinuousLinearEquiv.prodAssoc ℝ (V p) (V v) (V (k+1) × ℝ)).trans
    ((ContinuousLinearEquiv.refl ℝ (V p)).prodCongr (auxiliary v k))).trans (finAppendIsometry p (v+(k+2))).toContinuousLinearEquiv

theorem source_apply (w : V p) (h : V v) (a : V (k+1) × ℝ) :
    source p v k ((w,h),a) = Fin.append w (auxiliary v k (h,a)) := rfl

theorem source_rank {d ni nr : ℕ} (D : SurgeryData d ni nr k) (dim : 2*k+3 ≤ ni+nr-d) :
    (D.q'-1) + ((d-nr)+(k+2))=ni+1 := by
  have h := D.whitney_r
  dsimp [SurgeryData.q']
  omega

/-- Ordered wall normals as centered time and transverse belt coordinates. -/
def normal (p r : ℕ) : V ((p+1)+r) ≃L[ℝ] ℝ × V (p+r) :=
  let swap := ContinuousLinearEquiv.prodComm ℝ (V r) (ℝ × V p)
  let assoc := ContinuousLinearEquiv.prodAssoc ℝ ℝ (V p) (V r)
  let last := (LinearIsometryEquiv.neg (E:=ℝ) ℝ).toContinuousLinearEquiv.prodCongr (finAppendIsometry p r).toContinuousLinearEquiv
  (((rawAxes p r).trans swap).trans assoc).trans last

theorem normal_apply (y : V ((p+1)+r)) : normal p r y =
    (-(splitL (p+1) r y (Fin.last p)), Fin.append (Fin.init (splitL (p+1) r y)) (splitR (p+1) r y)) := rfl

theorem normal_norm (y : V ((p+1)+r)) : ‖normal p r y‖=‖y‖ := by
  rw [←rawAxes_norm p r y]
  change max ‖-((rawAxes p r y).2.1)‖ ‖Fin.append (rawAxes p r y).2.2 (rawAxes p r y).1‖
    = max ‖(rawAxes p r y).1‖ (max ‖(rawAxes p r y).2.1‖ ‖(rawAxes p r y).2.2‖)
  rw [norm_neg,norm_finAppend,max_comm ‖(rawAxes p r y).2.2‖ _,max_left_comm]

theorem normal_symmetric (τ : ℝ) (w : V (p+r)) : (normal p r).symm (τ,w) =
    Fin.append (Fin.snoc (splitL p r w) (-τ)) (splitR p r w) := by
  apply (normal p r).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,normal_apply,splitL_append,splitR_append,Fin.snoc_last,
    Fin.init_snoc,neg_neg,append_split]

/-- Put an angular wall at level t and retain the complete normal parameter. -/
def embed (p r : ℕ) (t : ℝ) (z : V k × V ((p+1)+r)) : ((V (k+1)) × ℝ) × V (p+r) :=
  ((Fin.snoc z.1 t,(normal p r z.2).1),(normal p r z.2).2)

def project (p r : ℕ) (z : ((V (k+1)) × ℝ) × V (p+r)) : V k × V ((p+1)+r) :=
  (Fin.init z.1.1,(normal p r).symm (z.1.2,z.2))

theorem project_embed (t : ℝ) (z : V k × V ((p+1)+r)) : project p r (embed p r t z)=z := by
  rcases z with ⟨x,y⟩
  simp [project,embed,Fin.init_snoc]

theorem embed_project {t : ℝ} (z : ((V (k+1)) × ℝ) × V (p+r)) (hz : angularHeight k z.1.1 = t) :
    embed p r t (project p r z)=z := by
  rcases z with ⟨⟨x,s⟩,w⟩
  change x (Fin.last k)=t at hz
  subst t
  simp [embed,project,Fin.snoc_init_self]

/-- Add the auxiliary coordinates to a physical input and center its time. -/
def localPoint (z : ((V (k+1)) × ℝ) × V p) (a : V r) : ((V (k+1)) × ℝ) × V (p+r) :=
  ((z.1.1,z.1.2-1),Fin.append z.2 a)

theorem embed_localPoint (t : ℝ) (z : V k × V ((p+1)+r)) :
    embed p r t z = localPoint (TubeWall.embed t (z.1,splitL (p+1) r z.2)) (splitR (p+1) r z.2) := by
  simp only [embed,normal_apply,localPoint,TubeWall.embed,Prod.mk.injEq,true_and,and_true]
  ring

/-- Stabilization in these coordinates is precisely the given, possibly
base-moving, physical wall action and the identity on all auxiliary coordinates. -/
theorem embed_stabilizeMany (f : PLEquiv (diskRim k (p+1)) (diskRim k (p+1))) (t : ℝ)
    (z : diskRim k ((p+1)+r)) :
    embed p r t ((stabilizeMany f r).toHomeomorph z).val =
      localPoint (TubeWall.embed t (f.toHomeomorph (rimPrefix r z)).val) (splitR (p+1) r z.val.2) := by
  obtain ⟨base,phys,aux⟩ := stabilizeMany_coords f r z
  rw [embed_localPoint]
  change localPoint (TubeWall.embed t (_, _)) _ = _
  rw [base,show splitL (p+1) r ((stabilizeMany f r).toHomeomorph z).val.2 =
    (f.toHomeomorph (rimPrefix r z)).val.2 from funext phys,
    show splitR (p+1) r ((stabilizeMany f r).toHomeomorph z).val.2=splitR (p+1) r z.val.2 from funext aux]

end TopComb.MW.LinearFrame.LML.TubeStableWall
