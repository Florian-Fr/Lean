module

public import TopComb.Hedetniemi.Height.Transfer
public import TauCeti.Topology.PathSpace.Prepend
public import TauCeti.Topology.MappingSpace.FreeLoop
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.AlgebraicTopology.Singular.Cubical.Based.Retraction

/-!
# Nullhomotopy spaces as double loop spaces

The based nullhomotopy spaces are path spaces in based mapping spaces. With reference paths chosen
compatibly with precomposition, they are identified with double loop spaces naturally
(`nullDoubleLoop_natural`); precomposition with the squaring and fourth-power maps of the circle
becomes the squaring and fourth power in the double loop space.
-/

@[expose] public section

set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 500000

noncomputable section
open Set Topology Metric TauCeti
open scoped unitInterval
namespace TopComb.Hedetniemi.Height

/-- Maps from the fixed circle to the model sphere that send `p` to its image under the inclusion.
-/
abbrev BasedFamily (p : FixedCircle) (k : ℕ) :=
  {f : C(FixedCircle,ModelSphere k) // f p = inclusion p}

/-- The based map `inclusion ∘ b`, the start of the nullhomotopies. -/
def basedStart (p : FixedCircle) (b : C(FixedCircle,FixedCircle)) (hb : b p=p)
    (k : ℕ) : BasedFamily p k :=
  ⟨⟨inclusion ∘ b,by
    exact (((continuous_subtype_val.comp b.continuous).prodMk continuous_const).subtype_mk _)⟩,
    by change inclusion (b p)=inclusion p; rw [hb]⟩

/-- The constant based map, the end of the nullhomotopies. -/
def basedEnd (p : FixedCircle) (k : ℕ) : BasedFamily p k :=
  ⟨ContinuousMap.const FixedCircle (inclusion p),rfl⟩

variable {p : FixedCircle} {b : C(FixedCircle,FixedCircle)} {k : ℕ}

/-- The based map obtained by evaluating a nullhomotopy at time `t`. -/
def sliceAt (H : NullSpace p b k) (t : I) : BasedFamily p k :=
  ⟨⟨fun x => H.1 (x,t), H.1.continuous.comp (continuous_id.prodMk continuous_const)⟩,H.2.2.2 t⟩

theorem sliceAt_continuous :
    Continuous (fun q : NullSpace p b k × I => sliceAt q.1 q.2) := by
  unfold sliceAt
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
    (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))

/-- A nullhomotopy as a path in the space of based maps. -/
def nullPath (hb : b p=p) (H : NullSpace p b k) : Path (basedStart p b hb k) (basedEnd p k) where
  toFun t := sliceAt H t
  continuous_toFun := sliceAt_continuous.comp (continuous_const.prodMk continuous_id)
  source' := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    exact H.2.1 x
  target' := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    exact H.2.2.1 x

/-- A path in the space of based maps as a nullhomotopy. -/
def pathNull (hb : b p=p) (γ : Path (basedStart p b hb k) (basedEnd p k)) : NullSpace p b k := by
  refine ⟨⟨fun q => (γ q.2).1 q.1,continuous_eval.comp
    ((continuous_subtype_val.comp (γ.continuous.comp continuous_snd)).prodMk
        continuous_fst)⟩,?_,?_,?_⟩
  · intro x
    change (γ 0).1 x=_
    rw [γ.source]
    rfl
  · intro x
    change (γ 1).1 x=_
    rw [γ.target]
    rfl
  · intro t
    exact (γ t).2

/-- Actual compact-open homeomorphism, not just a set bijection. -/
def nullPathHomeomorph (hb : b p=p) :
    NullSpace p b k ≃ₜ Path (basedStart p b hb k) (basedEnd p k) where
  toFun := nullPath hb
  invFun := pathNull hb
  left_inv H := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro v
    rfl
  right_inv γ := by
    apply Path.ext
    funext t
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    rfl
  continuous_toFun := by
    apply continuous_induced_rng.2
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact sliceAt_continuous
  continuous_invFun := by
    unfold pathNull
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hc : Continuous (fun γ : Path (basedStart p b hb k) (basedEnd p k) => γ.toContinuousMap) :=
      continuous_induced_dom
    have hEval : Continuous (fun q : Path (basedStart p b hb k) (basedEnd p k) × I =>
        q.1 q.2) := by
      change Continuous (fun q : Path (basedStart p b hb k) (basedEnd p k) × I =>
          q.1.toContinuousMap q.2)
      exact continuous_eval.comp ((hc.comp continuous_fst).prodMk continuous_snd)
    exact continuous_eval.comp ((continuous_subtype_val.comp
      (hEval.comp (continuous_fst.prodMk continuous_snd.snd))).prodMk continuous_snd.fst)

/-- Precomposition on the based mapping space. -/
def basedPrecomp (u : C(FixedCircle,FixedCircle)) (hu : u p=p) :
    C(BasedFamily p k,BasedFamily p k) := by
  refine ⟨fun f => ⟨f.1.comp u,by change f.1 (u p)=_; rw [hu]; exact f.2⟩,?_⟩
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (u.continuous.comp continuous_snd))

@[simp] theorem basedPrecomp_end (u : C(FixedCircle,FixedCircle)) (hu : u p=p) :
    basedPrecomp (k := k) u hu (basedEnd p k) = basedEnd p k := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  rfl

theorem basedPrecomp_start (u : C(FixedCircle,FixedCircle)) (hu : u p=p) (hb : b p=p) :
    basedPrecomp (k := k) u hu (basedStart p b hb k) =
      basedStart p (b.comp u) (by change b (u p)=p; rw [hu,hb]) k := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  rfl

theorem iterateCircle_fixed (u : C(FixedCircle,FixedCircle)) (hu : u p=p) (j : ℕ) :
    iterateCircle u j p=p := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change iterateCircle u j (u p)=p
    rw [hu,ih]

/-- Reference family from one explicit nullhomotopy, compatible with
every precomposition. -/
def reference (u : C(FixedCircle,FixedCircle)) (hu : u p=p) (d : ℕ)
    (z : TopComb.Examples.Sphere d) : (j : ℕ) → Pj p u (d+1) j
  | 0 => familyMap d p z
  | j+1 => nextEquiv p u hu (d+1) j (reference u hu d z j)

/-- The path of based maps given by the reference nullhomotopy `reference u hu d z j`. -/
def referencePath (u : C(FixedCircle,FixedCircle)) (hu : u p=p) (d : ℕ)
    (z : TopComb.Examples.Sphere d) (j : ℕ) :
    Path (basedStart p (iterateCircle u j) (iterateCircle_fixed u hu j) (d+1)) (basedEnd p (d+1)) :=
  nullPath (iterateCircle_fixed u hu j) (reference u hu d z j)

/-- Relative to its chosen reference path, the actual P_j is homotopy
equivalent to the loop space of the based mapping space. -/
def nullToLoop (u : C(FixedCircle,FixedCircle)) (hu : u p=p) (d : ℕ)
    (z : TopComb.Examples.Sphere d) (j : ℕ) :
    ContinuousMap.HomotopyEquiv (Pj p u (d+1) j) (Path (basedEnd p (d+1)) (basedEnd p (d+1))) :=
  (nullPathHomeomorph (iterateCircle_fixed u hu j)).toHomotopyEquiv.trans
    (Path.prependHomotopyEquiv (referencePath u hu d z j) (basedEnd p (d+1))).symm

theorem nullToLoop_apply (u : C(FixedCircle,FixedCircle)) (hu : u p=p) (d : ℕ)
    (z : TopComb.Examples.Sphere d) (j : ℕ) (H : Pj p u (d+1) j) :
    nullToLoop u hu d z j H =
      (referencePath u hu d z j).symm.trans (nullPath (iterateCircle_fixed u hu j) H) :=
  Path.prependHomotopyEquiv_symm_apply _ _

theorem nullToLoop_symm_apply (u : C(FixedCircle,FixedCircle)) (hu : u p=p) (d : ℕ)
    (z : TopComb.Examples.Sphere d) (j : ℕ) (γ : Path (basedEnd p (d+1)) (basedEnd p (d+1))) :
    (nullToLoop u hu d z j).symm γ =
      pathNull (iterateCircle_fixed u hu j)
        ((referencePath u hu d z j).trans γ) :=
  congrArg (nullPathHomeomorph (iterateCircle_fixed u hu j)).symm
    (Path.prependHomotopyEquiv_apply _ _)

/-- Apply the based mapping-space precomposition to loops at the
constant map. -/
def loopPrecomp (u : C(FixedCircle,FixedCircle)) (hu : u p=p)
    (γ : Path (basedEnd p k) (basedEnd p k)) :
    Path (basedEnd p k) (basedEnd p k) where
  toFun t := basedPrecomp u hu (γ t)
  continuous_toFun := (basedPrecomp u hu).continuous.comp γ.continuous
  source' := by rw [γ.source,basedPrecomp_end]
  target' := by rw [γ.target,basedPrecomp_end]

theorem nullToLoop_natural (u : C(FixedCircle,FixedCircle)) (hu : u p=p) (d : ℕ)
    (z : TopComb.Examples.Sphere d) (j : ℕ) (H : Pj p u (d+1) j) :
    nullToLoop u hu d z (j+1) (nextEquiv p u hu (d+1) j H) =
      loopPrecomp u hu (nullToLoop u hu d z j H) := by
  rw [nullToLoop_apply,nullToLoop_apply]
  apply Path.ext
  funext t
  change ((referencePath u hu d z (j+1)).symm.trans
    (nullPath (iterateCircle_fixed u hu (j+1)) (nextEquiv p u hu (d+1) j H))) t =
    basedPrecomp u hu (((referencePath u hu d z j).symm.trans
      (nullPath (iterateCircle_fixed u hu j) H)) t)
  rw [Path.trans_apply,Path.trans_apply]
  split_ifs <;> apply Subtype.ext <;> apply ContinuousMap.ext <;> intro x <;> rfl

theorem loopPrecomp_continuous (u : C(FixedCircle,FixedCircle)) (hu : u p=p) :
    Continuous (loopPrecomp (k := k) u hu) := by
  apply continuous_induced_rng.2
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hc : Continuous (fun γ : Path (basedEnd p k) (basedEnd p k) => γ.toContinuousMap) :=
    continuous_induced_dom
  change Continuous (fun q : Path (basedEnd p k) (basedEnd p k) × I => basedPrecomp u hu
      (q.1.toContinuousMap q.2))
  exact (basedPrecomp u hu).continuous.comp
      (continuous_eval.comp ((hc.comp continuous_fst).prodMk continuous_snd))

section CircleComparison

open TauCeti

/-- Transport the based circle map from the Euclidean unit circle to
the complex unit circle, and then read it as a loop. -/
def complexBasedHomeomorph (k : ℕ) :
    BasedFamily circlePt k ≃ₜ BasedMap Circle (ModelSphere k) 1 (inclusion circlePt) where
  toFun f := ⟨f.1.comp ⟨TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm,
      TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm.continuous⟩,f.2⟩
  invFun g := ⟨g.1.comp ⟨TauCeti.EuclideanSpace.sphereHomeomorphCircle,
      TauCeti.EuclideanSpace.sphereHomeomorphCircle.continuous⟩,by
    change g.1 (TauCeti.EuclideanSpace.sphereHomeomorphCircle circlePt)=_
    change g.1 (TauCeti.EuclideanSpace.sphereHomeomorphCircle
      (TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm 1)) = _
    rw [Homeomorph.apply_symm_apply]
    exact g.2⟩
  left_inv f := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    change f.1 (TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm
      (TauCeti.EuclideanSpace.sphereHomeomorphCircle x))=f.1 x
    rw [Homeomorph.symm_apply_apply]
  right_inv g := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    change g.1 (TauCeti.EuclideanSpace.sphereHomeomorphCircle
      (TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm x))=g.1 x
    rw [Homeomorph.apply_symm_apply]
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm.continuous.comp continuous_snd))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (TauCeti.EuclideanSpace.sphereHomeomorphCircle.continuous.comp continuous_snd))

/-- The homeomorphism from based maps of the circle to the loop space of the model sphere. -/
def basedFamilyLoopHomeomorph (k : ℕ) :
    BasedFamily circlePt k ≃ₜ Path (inclusion (k := k) circlePt) (inclusion circlePt) :=
  (complexBasedHomeomorph k).trans (basedMapCircleOneHomeomorphPath (inclusion circlePt))

theorem basedFamilyLoop_apply (k : ℕ) (f : BasedFamily circlePt k) (t : I) :
    basedFamilyLoopHomeomorph k f t =
      f.1 (TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm (unitToCircle t)) := by
  rw [basedFamilyLoopHomeomorph,Homeomorph.trans_apply,basedMapCircleOneHomeomorphPath_apply]
  rfl

theorem basedFamilyLoop_end (k : ℕ) :
    basedFamilyLoopHomeomorph k (basedEnd circlePt k) = Path.refl (inclusion circlePt) := by
  apply Path.ext
  funext t
  rw [basedFamilyLoop_apply]
  rfl

private theorem unitToCircle_sq_first (t : I) (ht : (t:ℝ) ≤ 1/2) :
    unitToCircle t ^ 2 =
      unitToCircle ⟨2 * (t:ℝ),by constructor <;> linarith [t.2.1,t.2.2]⟩ := by
  rw [unitToCircle_apply,unitToCircle_apply,← Circle.exp_natCast_mul]
  congr 1
  norm_num
  ring

private theorem unitToCircle_sq_second (t : I) (ht : ¬(t:ℝ) ≤ 1/2) :
    unitToCircle t ^ 2 =
      unitToCircle ⟨2 * (t:ℝ)-1,by constructor <;> linarith [t.2.1,t.2.2,lt_of_not_ge ht]⟩ := by
  rw [unitToCircle_apply,unitToCircle_apply,← Circle.exp_natCast_mul]
  change Circle.exp ((2:ℝ) * (2*Real.pi*(t:ℝ))) = Circle.exp (2*Real.pi*(2*(t:ℝ)-1))
  rw [show (2:ℝ) * (2*Real.pi*(t:ℝ)) = 2*Real.pi*(2*(t:ℝ)-1)+2*Real.pi by ring,
    Circle.exp_add]
  simp

/-- Precomposition by the literal degree-two circle map is exactly
concatenation of a loop with itself, in the standard loop model. -/
theorem basedFamilyLoop_square (k : ℕ) (f : BasedFamily circlePt k) :
    basedFamilyLoopHomeomorph k (basedPrecomp circleSquare circleSquare_fixed f) =
      (basedFamilyLoopHomeomorph k f).trans (basedFamilyLoopHomeomorph k f) := by
  apply Path.ext
  funext t
  rw [basedFamilyLoop_apply,Path.trans_apply]
  change f.1 (circleSquare
      (TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm (unitToCircle t))) = _
  unfold circleSquare
  simp only [ContinuousMap.coe_mk,Homeomorph.apply_symm_apply]
  split_ifs with h
  · rw [basedFamilyLoop_apply,unitToCircle_sq_first t h]
  · rw [basedFamilyLoop_apply,unitToCircle_sq_second t h]

/-- Transport loops along a basepoint-preserving homeomorphism. -/
def basedLoopCongr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (e : X ≃ₜ Y) (he : e x=y) : Path x x ≃ₜ Path y y where
  toFun γ := ⟨⟨fun t => e (γ t),e.continuous.comp γ.continuous⟩,
    by change e (γ 0)=y; rw [γ.source,he],
    by change e (γ 1)=y; rw [γ.target,he]⟩
  invFun γ := ⟨⟨fun t => e.symm (γ t),e.symm.continuous.comp γ.continuous⟩,
    by change e.symm (γ 0)=x; rw [γ.source,← he,Homeomorph.symm_apply_apply],
    by change e.symm (γ 1)=x; rw [γ.target,← he,Homeomorph.symm_apply_apply]⟩
  left_inv γ := by
    apply Path.ext
    funext t
    exact e.symm_apply_apply (γ t)
  right_inv γ := by
    apply Path.ext
    funext t
    exact e.apply_symm_apply (γ t)
  continuous_toFun := by
    apply continuous_induced_rng.2
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hc : Continuous (Path.toContinuousMap : Path x x → C(I,X)) := continuous_induced_dom
    change Continuous (fun q : Path x x × I => e (q.1.toContinuousMap q.2))
    exact e.continuous.comp (continuous_eval.comp ((hc.comp continuous_fst).prodMk continuous_snd))
  continuous_invFun := by
    apply continuous_induced_rng.2
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hc : Continuous (Path.toContinuousMap : Path y y → C(I,Y)) := continuous_induced_dom
    change Continuous (fun q : Path y y × I => e.symm (q.1.toContinuousMap q.2))
    exact e.symm.continuous.comp
        (continuous_eval.comp ((hc.comp continuous_fst).prodMk continuous_snd))

theorem basedLoopCongr_apply {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (e : X ≃ₜ Y) (he : e x=y) (γ : Path x x) (t : I) :
    basedLoopCongr e he γ t=e (γ t) := rfl

/-- The loop space of the model sphere at the base point. -/
abbrev InnerLoop (k : ℕ) := Path (inclusion (k := k) circlePt) (inclusion (k := k) circlePt)
/-- The double loop space of the model sphere at the base point. -/
abbrev DoubleLoop (k : ℕ) :=
    Path (Path.refl (inclusion (k := k) circlePt)) (Path.refl (inclusion (k := k) circlePt))

/-- The homeomorphism from loops of based maps at the constant map to the double loop space. -/
def basedFamilyDoubleLoop (k : ℕ) :
    Path (basedEnd circlePt k) (basedEnd circlePt k) ≃ₜ DoubleLoop k :=
  basedLoopCongr (basedFamilyLoopHomeomorph k) (basedFamilyLoop_end k)

/-- The actual squaring map on double loops in one loop coordinate:
pointwise concatenation of the inner loops. -/
def doubleLoopSquare (k : ℕ) : C(DoubleLoop k,DoubleLoop k) :=
  ((basedFamilyDoubleLoop k : C(_, _))).comp
    ((⟨loopPrecomp circleSquare circleSquare_fixed,loopPrecomp_continuous circleSquare
        circleSquare_fixed⟩ :
      C(Path (basedEnd circlePt k) (basedEnd circlePt k),Path (basedEnd circlePt k)
          (basedEnd circlePt k))).comp
      ((basedFamilyDoubleLoop k).symm : C(_, _)))

theorem doubleLoopSquare_apply (k : ℕ) (γ : DoubleLoop k) (t : I) :
    doubleLoopSquare k γ t = (γ t).trans (γ t) := by
  change basedFamilyDoubleLoop k (loopPrecomp circleSquare circleSquare_fixed
    ((basedFamilyDoubleLoop k).symm γ)) t = _
  rw [basedFamilyDoubleLoop,basedLoopCongr_apply]
  change basedFamilyLoopHomeomorph k (basedPrecomp circleSquare circleSquare_fixed
    (((basedFamilyDoubleLoop k).symm γ) t)) = _
  rw [basedFamilyLoop_square]
  have he := congrArg (fun q : DoubleLoop k => q t)
    ((basedFamilyDoubleLoop k).apply_symm_apply γ)
  change basedFamilyLoopHomeomorph k (((basedFamilyDoubleLoop k).symm γ) t)=γ t at he
  rw [he]

/-- Homotopy equivalence of the actual P_j with the native double-loop
space of the mixed representation sphere. -/
def nullDoubleLoop (d : ℕ) (z : TopComb.Examples.Sphere d) (j : ℕ) :
    ContinuousMap.HomotopyEquiv (Pj circlePt circleSquare (d+1) j) (DoubleLoop (d+1)) :=
  (nullToLoop circleSquare circleSquare_fixed d z j).trans
      (basedFamilyDoubleLoop (d+1)).toHomotopyEquiv

theorem nullDoubleLoop_natural (d : ℕ) (z : TopComb.Examples.Sphere d) (j : ℕ)
    (H : Pj circlePt circleSquare (d+1) j) :
    nullDoubleLoop d z (j+1) (nextEquiv circlePt circleSquare circleSquare_fixed (d+1) j H) =
      doubleLoopSquare (d+1) (nullDoubleLoop d z j H) := by
  change basedFamilyDoubleLoop (d+1) (nullToLoop circleSquare circleSquare_fixed d z (j+1)
    (nextEquiv circlePt circleSquare circleSquare_fixed (d+1) j H)) =
      basedFamilyDoubleLoop (d+1) (loopPrecomp circleSquare circleSquare_fixed
        ((basedFamilyDoubleLoop (d+1)).symm
          (basedFamilyDoubleLoop (d+1) (nullToLoop circleSquare circleSquare_fixed d z j H))))
  rw [nullToLoop_natural,Homeomorph.symm_apply_apply]

open CategoryTheory AlgebraicTopology Module
open scoped Topology

theorem modelSphere_finrank (k : ℕ) : finrank ℝ (V × W k) = (k+1)+1 := by
  rw [Module.finrank_prod,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]
  omega

/-- The native double-loop space is path connected once k≥2, and is
(k-2)-connected, as expected for Ω²S^{k+1}. -/
theorem doubleLoop_pathConnected (k : ℕ) (hk : 2≤k) : PathConnectedSpace (DoubleLoop k) :=
  (pathConnectedSpace_doubleLoopSpace_iff (inclusion (k := k) circlePt)).2
    (subsingleton_homotopyGroup_sphere_of_lt (modelSphere_finrank k) (by simp; omega) _)

theorem doubleLoop_homotopy_vanishing (k n : ℕ) (hn : n<k-1) :
    Subsingleton (π_ n (DoubleLoop k) (Path.refl (Path.refl (inclusion circlePt)))) := by
  apply (subsingleton_homotopyGroup_loopSpace_iff (Path.refl (inclusion (k := k) circlePt)) n).2
  apply (subsingleton_homotopyGroup_loopSpace_iff (inclusion (k := k) circlePt) (n+1)).2
  exact subsingleton_homotopyGroup_sphere_of_lt (modelSphere_finrank k) (by simp; omega) _

theorem doubleLoop_homology_vanishing (k n : ℕ) (hn0 : n≠0) (hn : n<k-1) :
    Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of (DoubleLoop k))) :=
  isZero_singularHomologyFunctor_of_subsingleton_homotopyGroup
    (fun j hj => doubleLoop_homotopy_vanishing k j hj) (ZMod 2) hn0 hn

/-- Continuous multiplication of double loops in the inner coordinate. -/
def doubleLoopMul (k : ℕ) : C(DoubleLoop k × DoubleLoop k,DoubleLoop k) := by
  let ev : C((DoubleLoop k × DoubleLoop k) × I,InnerLoop k × InnerLoop k) :=
    ⟨fun q => (q.1.1 q.2,q.1.2 q.2),by
      have hc : Continuous (Path.toContinuousMap : DoubleLoop k → C(I,InnerLoop k)) :=
          continuous_induced_dom
      exact (continuous_eval.comp ((hc.comp continuous_fst.fst).prodMk continuous_snd)).prodMk
        (continuous_eval.comp ((hc.comp continuous_fst.snd).prodMk continuous_snd))⟩
  let μ : C(InnerLoop k × InnerLoop k,InnerLoop k) :=
    ⟨fun q => q.1.trans q.2,Path.continuous_trans⟩
  refine ⟨fun q => ⟨((μ.comp ev).curry q),?_,?_⟩,?_⟩
  · change (q.1 0).trans (q.2 0)=_
    rw [q.1.source,q.2.source,Path.refl_trans_refl]
  · change (q.1 1).trans (q.2 1)=_
    rw [q.1.target,q.2.target,Path.refl_trans_refl]
  · exact continuous_induced_rng.2 (μ.comp ev).curry.continuous

theorem doubleLoopMul_apply (k : ℕ) (a b : DoubleLoop k) (t : I) :
    doubleLoopMul k (a,b) t=(a t).trans (b t) := rfl

theorem doubleLoopSquare_eq_mul_diag (k : ℕ) (a : DoubleLoop k) :
    doubleLoopSquare k a = doubleLoopMul k (a,a) := by
  apply Path.ext
  funext t
  rw [doubleLoopSquare_apply,doubleLoopMul_apply]

/-- Lift the inner reparametrization homotopy to double loops, keeping
the outer endpoints fixed. -/
def doubleLoopReparamHomotopy (k : ℕ) (f : I → I) (hf : Continuous f) (hf0 : f 0=0) (hf1 : f 1=1) :
    ContinuousMap.Homotopy (ContinuousMap.id (DoubleLoop k))
      (⟨fun γ : DoubleLoop k => ⟨⟨fun t => (γ t).reparam f hf hf0 hf1,
      (Path.continuous_reparam hf hf0 hf1).comp γ.continuous⟩,
      by change (γ 0).reparam f hf hf0 hf1=_; rw [γ.source]; rfl,
      by change (γ 1).reparam f hf hf0 hf1=_; rw [γ.target]; rfl⟩,by
        apply continuous_induced_rng.2
        apply ContinuousMap.continuous_of_continuous_uncurry
        have hc : Continuous (Path.toContinuousMap : DoubleLoop k → C(I,InnerLoop k)) :=
            continuous_induced_dom
        change Continuous (fun q : DoubleLoop k × I => (q.1.toContinuousMap q.2).reparam f hf
            hf0 hf1)
        exact (Path.continuous_reparam hf hf0 hf1).comp
          (continuous_eval.comp ((hc.comp continuous_fst).prodMk continuous_snd))⟩) where
  toFun q := ⟨⟨fun t => Path.reparamHomotopy f hf hf0 hf1 (q.1,q.2 t),
    (Path.reparamHomotopy f hf hf0 hf1).continuous.comp (continuous_const.prodMk q.2.continuous)⟩,
    by
      change Path.reparamHomotopy f hf hf0 hf1 (q.1,q.2 0)=_
      rw [q.2.source]; apply Path.ext; funext u
      simp [Path.Homotopy.eval, Path.Homotopy.reparam]; rfl,
    by
      change Path.reparamHomotopy f hf hf0 hf1 (q.1,q.2 1)=_
      rw [q.2.target]; apply Path.ext; funext u
      simp [Path.Homotopy.eval, Path.Homotopy.reparam]; rfl⟩
  continuous_toFun := by
    apply continuous_induced_rng.2
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hc : Continuous (Path.toContinuousMap : DoubleLoop k → C(I,InnerLoop k)) :=
        continuous_induced_dom
    exact (Path.reparamHomotopy f hf hf0 hf1).continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk
        (continuous_eval.comp ((hc.comp continuous_fst.snd).prodMk continuous_snd)))
  map_zero_left γ := by
    apply Path.ext
    funext t
    exact (Path.reparamHomotopy f hf hf0 hf1).map_zero_left (γ t)
  map_one_left γ := by
    apply Path.ext
    funext t
    change Path.reparamHomotopy f hf hf0 hf1 (1, γ t) = (γ t).reparam f hf hf0 hf1
    exact (Path.reparamHomotopy f hf hf0 hf1).map_one_left (γ t)

theorem doubleLoopMul_right_unit (k : ℕ) :
    (⟨fun γ : DoubleLoop k => doubleLoopMul k (γ,Path.refl _),
      (doubleLoopMul k).continuous.comp (continuous_id.prodMk continuous_const)⟩ : C(_,_)).Homotopic
        (ContinuousMap.id (DoubleLoop k)) := by
  let f : I → I := fun t =>
      ⟨Path.Homotopy.transReflReparamAux t,Path.Homotopy.transReflReparamAux_mem_I t⟩
  have hf : Continuous f := by fun_prop
  have h0 : f 0=0 := Subtype.ext Path.Homotopy.transReflReparamAux_zero
  have h1 : f 1=1 := Subtype.ext Path.Homotopy.transReflReparamAux_one
  refine ⟨(doubleLoopReparamHomotopy k f hf h0 h1).symm.cast ?_ rfl⟩
  apply ContinuousMap.ext
  intro γ
  apply Path.ext
  funext t
  exact (Path.Homotopy.trans_refl_reparam (γ t)).symm

theorem doubleLoopMul_left_unit (k : ℕ) :
    (⟨fun γ : DoubleLoop k => doubleLoopMul k (Path.refl _,γ),
      (doubleLoopMul k).continuous.comp (continuous_const.prodMk continuous_id)⟩ : C(_,_)).Homotopic
        (ContinuousMap.id (DoubleLoop k)) := by
  let f : I → I := fun t => Set.projIcc 0 1 zero_le_one (2*(t:ℝ)-1)
  have hf : Continuous f := by fun_prop
  have h0 : f 0=0 := Subtype.ext (by norm_num [f])
  have h1 : f 1=1 := Subtype.ext (by norm_num [f])
  refine ⟨(doubleLoopReparamHomotopy k f hf h0 h1).symm.cast ?_ rfl⟩
  apply ContinuousMap.ext
  intro γ
  apply Path.ext
  funext t
  exact (Path.refl_trans_eq_reparam (γ t)).symm

/-- The fourth power precomposition, keeping the same P_j family
definition and simply changing the circle self-map. -/
def circleFourth : C(FixedCircle,FixedCircle) := circleSquare.comp circleSquare

@[simp] theorem circleFourth_fixed : circleFourth circlePt = circlePt := by
  change circleSquare (circleSquare circlePt)=circlePt
  simp

/-- The fourth power `γ ↦ (γ²)²` of the double loop space. -/
def doubleLoopFourth (k : ℕ) : C(DoubleLoop k,DoubleLoop k) :=
  (doubleLoopSquare k).comp (doubleLoopSquare k)

/-- The homotopy equivalence from the iterated nullhomotopy family to the double loop space. -/
def nullDoubleLoopFor (u : C(FixedCircle,FixedCircle)) (hu : u circlePt=circlePt)
    (d : ℕ) (z : TopComb.Examples.Sphere d) (j : ℕ) :
    ContinuousMap.HomotopyEquiv (Pj circlePt u (d+1) j) (DoubleLoop (d+1)) :=
  (nullToLoop u hu d z j).trans (basedFamilyDoubleLoop (d+1)).toHomotopyEquiv

theorem loopPrecomp_fourth {k : ℕ} (γ : Path (basedEnd circlePt k) (basedEnd circlePt k)) :
    loopPrecomp circleFourth circleFourth_fixed γ =
      loopPrecomp circleSquare circleSquare_fixed
          (loopPrecomp circleSquare circleSquare_fixed γ) := by
  apply Path.ext
  funext t
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  rfl

end CircleComparison
end TopComb.Hedetniemi.Height
