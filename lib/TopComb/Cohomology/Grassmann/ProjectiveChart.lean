module

public import TopComb.Cohomology.Grassmann.ExactHeight
public import TopComb.ProjectiveConf.Flag
public import TauCeti.Topology.Grassmannian.Tautological

@[expose] public section

/-!
# Projective charts of the tautological real vector bundle

A local orthonormal frame identifies the lines in a varying plane with a fixed
projective space. The universal line class restricts to the antipodal class on each
fibre. This supplies the local data for the splitting principle for Grassmannians.
-/

noncomputable section

namespace TopComb.Geometry

open TauCeti ProjectiveConf Examples Postnikov Set Topology
open scoped RealInnerProductSpace

/-- Local orthonormal frames, obtained by projecting a basis and applying Gram–Schmidt. -/
theorem exists_orthonormal_section {k N : ℕ} (b : RGr k N) :
    ∃ U : Set (RGr k N), IsOpen U ∧ b ∈ U ∧
      ∃ s : C(U, finiteOrthonormalFrame ℝ k N),
        ∀ x : U, finiteGrassmannian.frameSpan (s x).toFullRankFrame = x.val := by
  obtain ⟨f, rfl⟩ := finiteGrassmannian.frameSpan_toFullRankFrame_surjective b
  let v (i : Fin k) : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (f.val i)
  let p (x : RGr k N) (i : Fin k) := (x.toEuclidean.starProjection (v i)).ofLp
  have cp : Continuous p := continuous_pi fun i =>
    (EuclideanSpace.equiv _ ℝ).continuous.comp
      (finiteGrassmannian.continuous_starProjection_toEuclidean.clm_apply
        (continuous_const (y := v i)))
  let U := {x : RGr k N | LinearIndependent ℝ (p x)}
  have hu : IsOpen U := isOpen_setOfPred_linearIndependent.preimage cp
  have hm : finiteGrassmannian.frameSpan f.toFullRankFrame ∈ U := by
    have h : p (finiteGrassmannian.frameSpan f.toFullRankFrame) = f.val := by
      funext i
      have hv : v i ∈ (finiteGrassmannian.frameSpan f.toFullRankFrame).toEuclidean := by
        rw [finiteGrassmannian.toEuclidean_frameSpan]
        exact Submodule.subset_span ⟨i, by simp [v]⟩
      simp only [p, Submodule.starProjection_eq_self_iff.mpr hv]
      rfl
    change LinearIndependent ℝ (p _)
    rw [h]
    simpa only [finiteOrthonormalFrame.coe_toFullRankFrame] using f.toFullRankFrame.property
  let g : C(U, finiteFullRankFrame ℝ k N) := ⟨fun x => ⟨p x, x.property⟩,
    (cp.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨U, hu, hm, ⟨fun x => (g x).orthonormalize,
    finiteFullRankFrame.continuous_orthonormalize.comp g.continuous⟩, fun x => ?_⟩
  change finiteGrassmannian.frameSpan (g x).orthonormalize.toFullRankFrame = _
  rw [finiteGrassmannian.frameSpan_toFullRankFrame_orthonormalize]
  apply finiteGrassmannian.toEuclidean_injective
  apply Submodule.eq_of_le_of_finrank_le _ (by simp)
  rw [finiteGrassmannian.toEuclidean_frameSpan]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact x.val.toEuclidean.starProjection_apply_mem (v i)

namespace ProjectiveChart

variable {d n : ℕ}

abbrev Frame (d n : ℕ) := finiteOrthonormalFrame ℝ (d + 1) (n + 1)

def includeVec (f : Frame d n) (u : Vec d) : Vec n :=
  ∑ i, u i • (WithLp.toLp 2 (f.val i) : Vec n)

lemma norm_include (f : Frame d n) (u : Vec d) : ‖includeVec f u‖ = ‖u‖ := by
  have h : ‖includeVec f u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, includeVec,
      f.property.inner_sum u.ofLp u.ofLp]
    simp [sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

lemma include_injective (f : Frame d n) : Function.Injective (includeVec f) := by
  intro u v h
  ext i
  have he (w : Vec d) : ⟪(WithLp.toLp 2 (f.val i) : Vec n), includeVec f w⟫ = w i :=
    f.property.inner_right_sum w.ofLp (Finset.mem_univ i)
  rw [← he, ← he v, h]

def onSphere (f : Frame d n) (u : Sphere d) : Sphere n :=
  ⟨includeVec f u, by simp [norm_include]⟩

lemma onSphere_neg (f : Frame d n) (u : Sphere d) :
    onSphere f (-u) = -onSphere f u := by
  apply Subtype.ext
  change includeVec f (-u.val) = -includeVec f u.val
  simp [includeVec, Finset.sum_neg_distrib]

lemma continuous_onSphere : Continuous fun z : Frame d n × Sphere d => onSphere z.1 z.2 := by
  unfold onSphere includeVec
  refine Continuous.subtype_mk ?_ _
  apply continuous_finsetSum
  intro i _
  exact ((PiLp.continuous_apply 2 _ i).comp
    (continuous_subtype_val.comp continuous_snd)).smul
    ((PiLp.continuous_toLp 2 _).comp
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)))

def qLine (d n : ℕ) : C(Frame d n × Sphere d, Frame d n × RP d) :=
  (ContinuousMap.id _).prodMap (projection d)

lemma quotient_line (d n : ℕ) : IsQuotientMap (qLine d n) :=
  (IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_projection d)).isQuotientMap

def toLine (d n : ℕ) : C(Frame d n × Sphere d, RP n) :=
  (projection n).comp ⟨_, continuous_onSphere⟩

lemma line_factors (d n : ℕ) : Function.FactorsThrough (toLine d n) (qLine d n) := by
    rintro ⟨f,u⟩ ⟨g,w⟩ h
    change (f, projection d u) = (g, projection d w) at h
    obtain ⟨rfl, h'⟩ := Prod.mk.inj h
    change projection n (onSphere _ u) = projection n (onSphere _ w)
    rcases (projection_eq_iff _ _).mp h' with rfl | rfl
    · rfl
    · rw [onSphere_neg, projection_neg]

def onLine (d n : ℕ) : C(Frame d n × RP d, RP n) :=
  (quotient_line d n).lift _ (line_factors d n)

lemma onLine_apply (f : Frame d n) (u : Sphere d) :
    onLine d n (f, projection d u) = projection n (onSphere f u) :=
  DFunLike.congr_fun ((quotient_line d n).lift_comp _ (line_factors d n)) (f,u)

lemma line_injective (f : Frame d n) :
    Function.Injective (fun l => onLine d n (f, l)) := by
  intro l m
  obtain ⟨u, rfl⟩ := (isOpenQuotientMap_projection d).surjective l
  obtain ⟨v, rfl⟩ := (isOpenQuotientMap_projection d).surjective m
  simp only [onLine_apply, projection_eq_iff]
  rintro (h|h)
  · exact Or.inl (Subtype.ext (include_injective f (congrArg Subtype.val h)))
  · rw [← onSphere_neg] at h
    exact Or.inr (Subtype.ext (include_injective f (congrArg Subtype.val h)))

lemma onSphere_mem (f : Frame d n) (u : Sphere d) :
    (onSphere f u).val ∈ (finiteGrassmannian.frameSpan f.toFullRankFrame).toEuclidean := by
  rw [finiteGrassmannian.toEuclidean_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame]
  exact (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨u.val.ofLp, rfl⟩

lemma sphere_onto (f : Frame d n) (x : Sphere n)
    (h : x.val ∈ (finiteGrassmannian.frameSpan f.toFullRankFrame).toEuclidean) :
    ∃ y : Sphere d, onSphere f y = x := by
  rw [finiteGrassmannian.toEuclidean_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame,
    Submodule.mem_span_range_iff_exists_fun] at h
  obtain ⟨u, hu⟩ := h
  let w : Vec d := WithLp.toLp 2 u
  have e : includeVec f w = x.val := hu
  have hw : ‖w‖ = 1 := by rw [← norm_include f, e, norm_eq_of_mem_sphere x]
  exact ⟨⟨w, by simp [hw]⟩, Subtype.ext e⟩

lemma onLine_pull (f : Frame d n) :
    pull (⟨fun l => onLine d n (f, l), by fun_prop⟩ : C(RP d, RP n))
      Height.R 1 (rpClass n) = antipodalClass d := by
  let s : C(Sphere d, Sphere n) :=
    ⟨onSphere f, continuous_onSphere.comp (continuous_const.prodMk continuous_id)⟩
  exact Height.DoubleCover.w₁_natural (isQuotientCoveringMap_projection d)
    (isQuotientCoveringMap_projection n) s
    ⟨fun l => onLine d n (f, l), by fun_prop⟩
    (fun u => (onLine_apply f u).symm) (by
      intro u
      rw [TauCeti.Sphere.neg_one_smul, TauCeti.Sphere.neg_one_smul]
      exact onSphere_neg f u)

/-- A continuous bijection from a product over the first factor with compact fibre is
a homeomorphism over that factor. -/
private theorem homeoOver {B F E : Type} [TopologicalSpace B] [TopologicalSpace F]
    [CompactSpace F] [TopologicalSpace E] [T2Space E] (p : C(E,B)) (g : C(B × F,E))
    (hg : Function.Bijective g) (hp : ∀ z, p (g z) = z.1) :
    ∃ e : (B × F) ≃ₜ E, ∀ z, e z = g z := by
  have hc : IsClosedMap g := by
    intro S hS
    let r : E × F → B × F := fun z => (p z.1, z.2)
    have hr : Continuous r := (p.continuous.comp continuous_fst).prodMk continuous_snd
    have h : g '' S = Prod.fst '' (r ⁻¹' S ∩ {z : E × F | g (r z) = z.1}) := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        have e : r (g z, z.2) = z := Prod.ext (hp z) rfl
        exact ⟨(g z, z.2), ⟨show r _ ∈ S by rwa [e], show g (r _) = _ by rw [e]⟩, rfl⟩
      · rintro ⟨z, ⟨hz, he⟩, rfl⟩
        exact ⟨r z, hz, he⟩
    rw [h]
    exact isClosedMap_fst_of_compactSpace _
      ((hS.preimage hr).inter (isClosed_eq (g.continuous.comp hr) continuous_fst))
  exact ⟨(Equiv.ofBijective g hg).toHomeomorphOfContinuousClosed g.continuous hc, fun _ => rfl⟩

/-- Incidence identifies a space over the Grassmannian with the projectivization
of its tautological bundle. A choice of orthonormal frame gives a local product. -/
theorem exists_chart {B E : Type} [TopologicalSpace B] [T2Space B]
    [TopologicalSpace E] [CompactSpace E] (P : C(B, RGr (d+1) (n+1)))
    (p : C(E, B)) (l : C(E, RP n))
    (hi : Function.Injective fun z => (p z, l z))
    (hm : ∀ (b : B) (u : Sphere n), u.val ∈ (P b).toEuclidean ↔
      ∃ z : E, p z = b ∧ l z = projection n u) (b : B) :
    ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ e : (↥U × RP d) ≃ₜ ↥(p ⁻¹' U), (∀ z, p (e z).val = z.1.val) ∧
        ∀ x : U, pull (⟨fun y : RP d => (e (x,y)).val, by fun_prop⟩ : C(RP d,E))
          Height.R 1 (pull l Height.R 1 (rpClass n)) = antipodalClass d := by
  classical
  let f : E → B × RP n := fun z => (p z,l z)
  have emb := Continuous.isClosedEmbedding (show Continuous f from
    p.continuous.prodMk l.continuous) hi
  let : T2Space E := emb.isEmbedding.t2Space
  obtain ⟨W, hw, hb, t, ht⟩ := exists_orthonormal_section (P b)
  let U := P ⁻¹' W
  have ho := hw.preimage P.continuous
  let s : C(U, Frame d n) := t.comp ⟨fun x => ⟨P x.val, x.property⟩, by fun_prop⟩
  have hs (x : U) : finiteGrassmannian.frameSpan (s x).toFullRankFrame = P x.val :=
    ht ⟨_, x.property⟩
  have hex (z : U × RP d) : ∃ y : E, p y = z.1.val ∧ l y = onLine d n (s z.1, z.2) := by
    rcases z with ⟨x,t⟩
    obtain ⟨u, rfl⟩ := (isOpenQuotientMap_projection d).surjective t
    simp only [onLine_apply, ← hm, ← hs x]
    exact onSphere_mem (s x) u
  choose g hg hl using hex
  have cg : Continuous g := by
    apply emb.isEmbedding.continuous_iff.mpr
    change Continuous fun z => (p (g z),l (g z))
    simp only [hg, hl]
    fun_prop
  let G : C(U × RP d, ↥(p ⁻¹' U)) :=
    ⟨fun z => ⟨g z, show p (g z) ∈ U by rw [hg]; exact z.1.property⟩, cg.subtype_mk _⟩
  have hbij : Function.Bijective G := by
    constructor
    · rintro ⟨x,r⟩ ⟨y,t⟩ h
      have h' : g (x,r) = g (y,t) := congrArg Subtype.val h
      have he : x = y := Subtype.ext ((hg (x,r)).symm.trans ((congrArg p h').trans (hg (y,t))))
      subst y
      have he' := (hl (x,r)).symm.trans ((congrArg l h').trans (hl (x,t)))
      exact Prod.ext rfl (line_injective (s x) he')
    · intro y
      let x : U := ⟨p y.val, y.property⟩
      obtain ⟨u,hu⟩ := (isOpenQuotientMap_projection n).surjective (l y.val)
      have hv : u.val ∈ (finiteGrassmannian.frameSpan (s x).toFullRankFrame).toEuclidean := by
        rw [hs, hm]
        exact ⟨y.val, rfl, hu.symm⟩
      obtain ⟨v,hv⟩ := sphere_onto (s x) u hv
      refine ⟨(x,projection d v), Subtype.ext (hi (Prod.ext (hg _) ?_))⟩
      exact (hl _).trans ((onLine_apply (s x) v).trans ((congrArg (projection n) hv).trans hu))
  let P : C(↥(p ⁻¹' U), U) := ⟨fun y => ⟨p y.val,y.property⟩,
    (p.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨e, he⟩ := homeoOver P G hbij (fun z => Subtype.ext (hg z))
  refine ⟨U,ho,hb,e,fun z => by rw [he]; exact hg z, fun x => ?_⟩
  rw [← pull_comp]
  have hh : l.comp (⟨fun y : RP d => (e (x,y)).val, by fun_prop⟩ : C(RP d,E)) =
      ⟨fun r => onLine d n (s x,r), by fun_prop⟩ := by
    ext r
    change l (e (x,r)).val = _
    rw [he]
    exact hl (x,r)
  rw [hh]
  exact onLine_pull (s x)

end ProjectiveChart
end TopComb.Geometry
