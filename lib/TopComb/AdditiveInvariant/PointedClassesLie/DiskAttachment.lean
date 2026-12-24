module

public import TopComb.AdditiveInvariant.PointedClassesLie.BoundedComplexes
public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.IsotropyLifting

/-!
# Attaching a product with a disk

Let `B` be obtained from the `G`-space `A` by attaching `W × Dⁿ` along a `G`-map `W × S^{n-1} → A`,
for a `G`-space `W` and the trivial action on the disk. If `A`, `W` and `W × S^{n-1}` are dominated
by finite-dimensional `G`-complexes with finitely many orbit types, then so is `B`: the space `B` is
dominated by the double mapping cylinder of `A ← W × S^{n-1} → W`.

* `DiskAttachment G A W B n`: the data of such an attachment;
* `DiskAttachment.exists_desc`: maps out of `B`, with parameters;
* `DiskAttachment.isBoundedlyDominated`: the statement on domination.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open scoped unitInterval

namespace TopComb

/-! ### Scaling in the disk -/

namespace FixedDisk

variable {G : Type*} {n : ℕ}

/-- The point `s x` of the disk, for `s ∈ [0, 1]`. -/
def scale (s : I) (x : FixedDisk G n) : FixedDisk G n :=
  (⟨(s : ℝ) • (show CubeDisk n from x).1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg s.2.1]
    exact (mul_le_mul s.2.2 (show CubeDisk n from x).norm_le_one (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1)⟩ : CubeDisk n)

/-- The multiplication of points of the disk by numbers is continuous. -/
@[fun_prop]
theorem continuous_scale {Z : Type*} [TopologicalSpace Z] {s : Z → I} {x : Z → FixedDisk G n}
    (hs : Continuous s) (hx : Continuous x) : Continuous fun z ↦ scale (s z) (x z) := by
  have h : Continuous fun z ↦ (show CubeDisk n from x z).1 := continuous_subtype_val.comp hx
  exact Continuous.subtype_mk ((continuous_subtype_val.comp hs).smul h) _

/-- The multiplication by `1` is the identity. -/
theorem scale_one (x : FixedDisk G n) : scale 1 x = x :=
  Subtype.ext (one_smul ℝ (show CubeDisk n from x).1)

/-- The multiplication by numbers is associative. -/
theorem scale_scale (s t : I) (x : FixedDisk G n) : scale s (scale t x) = scale (s * t) x :=
  Subtype.ext (smul_smul (s : ℝ) t (show CubeDisk n from x).1)

/-- A criterion for the equality of two multiples. -/
theorem scale_eq_scale {s t : I} {x y : FixedDisk G n}
    (h : (s : ℝ) • (show CubeDisk n from x).1 = (t : ℝ) • (show CubeDisk n from y).1) :
    scale s x = scale t y := Subtype.ext h

/-- The factor `max (2 r - 1, 0) / max (r, 1 / 2)` of the radial map of the disk which is constant
on the disk of radius `1 / 2`. -/
def stretchFactor (x : FixedDisk G n) : I :=
  ⟨max (2 * x.radius - 1) 0 / max x.radius (1 / 2), div_nonneg (le_max_right _ _)
    ((norm_nonneg _).trans (le_max_left _ _)), by
    have h : x.radius ≤ 1 := (show CubeDisk n from x).norm_le_one
    have h' : 0 ≤ x.radius := norm_nonneg _
    refine div_le_one_of_le₀ (max_le ?_ (le_max_of_le_left h')) (le_max_of_le_left h')
    exact le_max_of_le_left (by linarith)⟩

/-- The stretching factor is continuous. -/
@[fun_prop]
theorem continuous_stretchFactor : Continuous (stretchFactor : FixedDisk G n → I) := by
  have h := continuous_radius (L := G) (n := n)
  refine Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun x ↦ ?_) _
  have : (0 : ℝ) < max x.radius (1 / 2) := lt_max_of_lt_right (by norm_num)
  exact this.ne'

/-- The stretching factor is `1` on the boundary sphere. -/
theorem stretchFactor_of_radius_eq_one {x : FixedDisk G n} (h : x.radius = 1) :
    stretchFactor x = 1 := by
  refine Subtype.ext ?_
  change max (2 * x.radius - 1) 0 / max x.radius (1 / 2) = 1
  rw [h]
  norm_num

/-- The stretching factor vanishes on the points of radius at most `1/2`. -/
theorem stretchFactor_of_le {x : FixedDisk G n} (h : x.radius ≤ 1 / 2) : stretchFactor x = 0 := by
  refine Subtype.ext ?_
  change max (2 * x.radius - 1) 0 / max x.radius (1 / 2) = 0
  rw [max_eq_right (by linarith), zero_div]

variable [Group G]

/-- The radial projection of a point of the disk with radius at least `1 / 2` to the boundary. -/
def toSphere (x : {x : FixedDisk G n // 1 / 2 ≤ x.radius}) : sphere G n :=
  have hr : (0 : ℝ) < x.1.radius := lt_of_lt_of_le (by norm_num) x.2
  have h : ‖(x.1.radius)⁻¹ • (show CubeDisk n from x.1).1‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le]
    exact inv_mul_cancel₀ hr.ne'
  ⟨(⟨_, mem_closedBall_zero_iff.2 h.le⟩ : CubeDisk n), h⟩

/-- The radial projection to the sphere is continuous. -/
theorem continuous_toSphere : Continuous (toSphere : _ → sphere G n) := by
  have h : Continuous fun x : {x : FixedDisk G n // 1 / 2 ≤ x.radius} ↦ x.1.radius :=
    continuous_radius.comp continuous_subtype_val
  have h' : Continuous fun x : {x : FixedDisk G n // 1 / 2 ≤ x.radius} ↦
      (show CubeDisk n from x.1).1 := continuous_subtype_val.comp continuous_subtype_val
  have hc := (h.inv₀ fun x ↦ (lt_of_lt_of_le (by norm_num) x.2 : (0 : ℝ) < x.1.radius).ne').smul h'
  exact Continuous.subtype_mk (Continuous.subtype_mk hc _) _

/-- The radial projection is the identity on the sphere. -/
theorem toSphere_of_radius_eq_one (x : sphere G n) (h : 1 / 2 ≤ x.1.radius) :
    toSphere ⟨x.1, h⟩ = x := by
  refine Subtype.ext (Subtype.ext ?_)
  change (x.1.radius)⁻¹ • (show CubeDisk n from x.1).1 = _
  rw [show x.1.radius = 1 from x.2, inv_one, one_smul]

/-- A point is the multiple of its radial projection. -/
theorem scale_toSphere (x : {x : FixedDisk G n // 1 / 2 ≤ x.radius}) :
    scale (σ (toI (2 - 2 * x.1.radius))) (toSphere x).1 = scale (stretchFactor x.1) x.1 := by
  have hr : (0 : ℝ) < x.1.radius := lt_of_lt_of_le (by norm_num) x.2
  have h1 : x.1.radius ≤ 1 := (show CubeDisk n from x.1).norm_le_one
  have h2 := x.2
  refine scale_eq_scale ?_
  change (1 - ((toI (2 - 2 * x.1.radius) : I) : ℝ)) • ((x.1.radius)⁻¹ • _) =
    (max (2 * x.1.radius - 1) 0 / max x.1.radius (1 / 2)) • _
  rw [toI, projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩, max_eq_left (by linarith),
    max_eq_left h2, smul_smul]
  exact congrArg (· • (show CubeDisk n from x.1).1)
    (by ring : (1 - (2 - 2 * x.1.radius)) * (x.1.radius)⁻¹ = (2 * x.1.radius - 1) / x.1.radius)

end FixedDisk

/-! ### Attachments -/

/-- The `G`-space `B` is obtained from the `G`-space `A` by attaching `W × Dⁿ` along a `G`-map
`W × S^{n-1} → A`. The space `W` need not be a disjoint union of orbits. -/
structure DiskAttachment (G A W B : Type*) [Group G] [TopologicalSpace A] [TopologicalSpace W]
    [TopologicalSpace B] [MulAction G A] [MulAction G W] [MulAction G B] (n : ℕ) where
  /-- The inclusion of `A`. -/
  incl : GMap G A B
  /-- The characteristic map. -/
  char : GMap G (W × FixedDisk G n) B
  /-- The attaching map. -/
  attach : GMap G (W × FixedDisk.sphere G n) A
  isQuotientMap : IsQuotientMap (Sum.elim incl.1 char.1)
  char_boundary : ∀ w (x : FixedDisk.sphere G n), char.1 (w, x.1) = incl.1 (attach.1 (w, x))
  incl_injective : Function.Injective incl.1
  char_injective : ∀ p p', p.2.radius < 1 → char.1 p = char.1 p' → p = p'
  char_ne_incl : ∀ p a, p.2.radius < 1 → char.1 p ≠ incl.1 a

namespace DiskAttachment

variable {G : Type} [Group G] {A W B Z : Type} [TopologicalSpace A] [TopologicalSpace W]
  [TopologicalSpace B] [TopologicalSpace Z] [MulAction G A] [MulAction G W] [MulAction G B]
  [MulAction G Z] {n : ℕ} (D : DiskAttachment G A W B n)

include D in
/-- Functions on `A` and on `W × Dⁿ` which are compatible with the attaching map define a function
on `B`. -/
theorem factorsThrough {T : Type*} (a : A → T) (b : W × FixedDisk G n → T)
    (h : ∀ w (x : FixedDisk.sphere G n), b (w, x.1) = a (D.attach.1 (w, x))) :
    Function.FactorsThrough (Sum.elim a b) (Sum.elim D.incl.1 D.char.1) := by
  have key (x : A) (p : W × FixedDisk G n) (hp : D.incl.1 x = D.char.1 p) : a x = b p := by
    have h1 := p.2.radius_lt_one_or.resolve_left fun h ↦ D.char_ne_incl p x h hp.symm
    have h2 := hp.trans (D.char_boundary p.1 ⟨p.2, h1⟩)
    exact (congrArg a (D.incl_injective h2)).trans (h p.1 ⟨p.2, h1⟩).symm
  rintro (x | p) (x' | p') he
  · exact congrArg a (D.incl_injective he)
  · exact key x p' he
  · exact (key x' p he.symm).symm
  · rcases p.2.radius_lt_one_or with hp | hp
    · exact congrArg b (D.char_injective p p' hp he)
    · have h1 := (D.char_boundary p.1 ⟨p.2, hp⟩).symm.trans he
      exact (h p.1 ⟨p.2, hp⟩).trans (key _ p' h1)

/-- **Families of maps out of `B`** with a locally compact space of parameters. -/
theorem exists_desc {T : Type*} [TopologicalSpace T] [LocallyCompactSpace T] (a : T × A → Z)
    (b : T × (W × FixedDisk G n) → Z) (ha : Continuous a) (hb : Continuous b)
    (h : ∀ t w (x : FixedDisk.sphere G n), b (t, (w, x.1)) = a (t, D.attach.1 (w, x)))
    (haG : ∀ (g : G) t x, a (t, g • x) = g • a (t, x))
    (hbG : ∀ (g : G) t p, b (t, g • p) = g • b (t, p)) :
    ∃ F : C(T × B, Z), (∀ (g : G) t z, F (t, g • z) = g • F (t, z)) ∧
      (∀ t x, F (t, D.incl.1 x) = a (t, x)) ∧ ∀ t p, F (t, D.char.1 p) = b (t, p) := by
  have hs (z : B) := D.isQuotientMap.surjective z
  let s : B → A ⊕ (W × FixedDisk G n) := fun z ↦ (hs z).choose
  have hF (t : T) := D.factorsThrough (fun x ↦ a (t, x)) (fun p ↦ b (t, p)) (h t)
  let F : T × B → Z := fun p ↦ Sum.elim (fun x ↦ a (p.1, x)) (fun q ↦ b (p.1, q)) (s p.2)
  have key (t : T) (y : A ⊕ (W × FixedDisk G n)) : F (t, Sum.elim D.incl.1 D.char.1 y) =
      Sum.elim (fun x ↦ a (t, x)) (fun q ↦ b (t, q)) y := hF t (hs _).choose_spec
  have hFc : Continuous F := by
    refine D.isQuotientMap.continuous_lift_prod_right (continuous_prod_sum_iff.2 ⟨?_, ?_⟩)
    · exact ha.congr fun p ↦ (key p.1 (.inl p.2)).symm
    · exact hb.congr fun p ↦ (key p.1 (.inr p.2)).symm
  refine ⟨⟨F, hFc⟩, fun g t z ↦ ?_, fun t x ↦ key t (.inl x), fun t p ↦ key t (.inr p)⟩
  obtain ⟨x | p, rfl⟩ := hs z
  · change F (t, g • D.incl.1 x) = g • F (t, D.incl.1 x)
    rw [← D.incl.2]
    exact (key t (.inl _)).trans ((haG g t x).trans (congrArg (g • ·) (key t (.inl x)).symm))
  · change F (t, g • D.char.1 p) = g • F (t, D.char.1 p)
    rw [← D.char.2]
    exact (key t (.inr _)).trans ((hbG g t p).trans (congrArg (g • ·) (key t (.inr p)).symm))

/-- The map `W × S^{n-1} → A → A ⊕ W`. -/
def left : GMap G (W × FixedDisk.sphere G n) (A ⊕ W) :=
  ⟨⟨fun p ↦ .inl (D.attach.1 p), by fun_prop⟩, fun g p ↦ congrArg Sum.inl (D.attach.2 g p)⟩

variable (G A W n) in
/-- The map `W × S^{n-1} → W → A ⊕ W`. -/
def right : GMap G (W × FixedDisk.sphere G n) (A ⊕ W) :=
  ⟨⟨fun p ↦ .inr p.1, by fun_prop⟩, fun _ _ ↦ rfl⟩

/-- The space `B` is dominated by the double mapping cylinder of `A ← W × S^{n-1} → W`. -/
theorem gDominated : GDominated G B (HoCoeq D.left (right G A W n)) := by
  classical
  let b := HoCoeq.base D.left (right G A W n)
  let c := HoCoeq.cyl D.left (right G A W n)
  have hc : Continuous c := HoCoeq.continuous_cyl _ _
  -- the map on the cell
  let f : W × FixedDisk G n → HoCoeq D.left (right G A W n) := fun p ↦
    if h : 1 / 2 ≤ p.2.radius then
      c (toI (2 - 2 * p.2.radius), (p.1, FixedDisk.toSphere ⟨p.2, h⟩)) else b.1 (.inr p.1)
  have hf1 (p : W × FixedDisk G n) (h : 1 / 2 ≤ p.2.radius) :
      f p = c (toI (2 - 2 * p.2.radius), (p.1, FixedDisk.toSphere ⟨p.2, h⟩)) := dite_eq_left h
  have hf2 (p : W × FixedDisk G n) (h : p.2.radius ≤ 1 / 2) : f p = b.1 (.inr p.1) := by
    rcases h.eq_or_lt with h | h
    · rw [hf1 p h.symm.le, toI_of_one_le (by rw [h]; norm_num)]
      exact HoCoeq.cyl_one _ _ _
    · exact dite_eq_right h.not_ge
  have hr : Continuous fun p : W × FixedDisk G n ↦ p.2.radius :=
    FixedDisk.continuous_radius.comp continuous_snd
  have hf : Continuous f := by
    rw [← continuousOn_univ, ← eq_univ_of_forall (s := {p : W × FixedDisk G n | p.2.radius ≤ 1 / 2}
      ∪ {p | 1 / 2 ≤ p.2.radius}) fun p ↦ le_total p.2.radius (1 / 2)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le hr continuous_const)
      (isClosed_le continuous_const hr)
    · exact ContinuousOn.congr (f := fun p ↦ b.1 (.inr p.1)) (by fun_prop) fun p hp ↦ hf2 p hp
    · rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous fun p : {p : W × FixedDisk G n | 1 / 2 ≤ p.2.radius} ↦
          c (toI (2 - 2 * p.1.2.radius), (p.1.1, FixedDisk.toSphere ⟨p.1.2, p.2⟩)) := by
        have h2 := hr.comp (continuous_subtype_val
          (p := fun p : W × FixedDisk G n ↦ 1 / 2 ≤ p.2.radius))
        have h3 : Continuous fun p : {p : W × FixedDisk G n | 1 / 2 ≤ p.2.radius} ↦
            FixedDisk.toSphere ⟨p.1.2, p.2⟩ := FixedDisk.continuous_toSphere.comp
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
        exact hc.comp ((continuous_toI.comp (continuous_const.sub (continuous_const.mul h2))).prodMk
          ((continuous_fst.comp continuous_subtype_val).prodMk h3))
      exact h1.congr fun p ↦ (hf1 p.1 p.2).symm
  have hfb (w : W) (x : FixedDisk.sphere G n) : f (w, x.1) = b.1 (.inl (D.attach.1 (w, x))) := by
    have h1 : x.1.radius = 1 := x.2
    rw [hf1 (w, x.1) (by change 1 / 2 ≤ x.1.radius; rw [h1]; norm_num),
      toI_of_le_zero (by change 2 - 2 * x.1.radius ≤ 0; rw [h1]; norm_num),
      FixedDisk.toSphere_of_radius_eq_one]
    exact HoCoeq.cyl_zero _ _ _
  have hfG (g : G) (p : W × FixedDisk G n) : f (g • p) = g • f p := by
    by_cases h : 1 / 2 ≤ p.2.radius
    · rw [hf1 p h, hf1 (g • p) h]
      rfl
    · rw [hf2 p (not_le.1 h).le, hf2 (g • p) (not_le.1 h).le]
      exact b.2 g (.inr p.1)
  obtain ⟨F, hFG, hFa, hFc⟩ := D.exists_desc (T := Unit) (fun p ↦ b.1 (.inl p.2)) (fun p ↦ f p.2)
    (by fun_prop) (by fun_prop) (fun _ ↦ hfb) (fun g _ x ↦ b.2 g (.inl x)) fun g _ ↦ hfG g
  -- the map in the other direction
  let e : GMap G (A ⊕ W) B := ⟨⟨Sum.elim D.incl.1 fun w ↦ D.char.1 (w, FixedDisk.scale 0
      (show FixedDisk G n from CubeDisk.center n)), by fun_prop⟩, by
    rintro g (x | w)
    exacts [D.incl.2 g x, D.char.2 g (w, _)]⟩
  have hzero (x : FixedDisk G n) : FixedDisk.scale 0 x =
      FixedDisk.scale 0 (show FixedDisk G n from CubeDisk.center n) :=
    FixedDisk.scale_eq_scale (by simp)
  obtain ⟨R, hRe, hRc⟩ := HoCoeq.exists_map (f₀ := D.left) (f₁ := right G A W n) e
    (fun p ↦ D.char.1 (p.2.1, FixedDisk.scale (σ p.1) p.2.2.1)) (by fun_prop) (fun q ↦ by
      simp only [unitInterval.symm_zero, FixedDisk.scale_one]
      exact D.char_boundary q.1 q.2) (fun q ↦ by
      simp only [unitInterval.symm_one, hzero q.2.1]
      rfl) (fun g t q ↦ D.char.2 g (q.1, FixedDisk.scale (σ t) q.2.1))
  have hRf (p : W × FixedDisk G n) :
      R.1 (f p) = D.char.1 (p.1, FixedDisk.scale (FixedDisk.stretchFactor p.2) p.2) := by
    rcases le_total (1 / 2) p.2.radius with h | h
    · rw [hf1 p h, hRc]
      exact congrArg (fun y ↦ D.char.1 (p.1, y)) (FixedDisk.scale_toSphere ⟨p.2, h⟩)
    · rw [hf2 p h, hRe, FixedDisk.stretchFactor_of_le h, hzero]
      rfl
  -- the homotopy
  obtain ⟨H, hHG, hHa, hHc⟩ := D.exists_desc (T := I) (fun p ↦ D.incl.1 p.2)
    (fun p ↦ D.char.1 (p.2.1, FixedDisk.scale (max p.1 (FixedDisk.stretchFactor p.2.2)) p.2.2))
    (by fun_prop) (by fun_prop) (fun t w x ↦ by
      simp only [FixedDisk.stretchFactor_of_radius_eq_one x.2, max_eq_right unitInterval.le_one',
        FixedDisk.scale_one]
      exact D.char_boundary w x) (fun g _ x ↦ D.incl.2 g x) (fun g t p ↦
        D.char.2 g (p.1, FixedDisk.scale (max t (FixedDisk.stretchFactor p.2)) p.2))
  refine ⟨⟨F.comp ⟨fun z ↦ ((), z), by fun_prop⟩, fun g z ↦ hFG g () z⟩, R, H, hHG,
    fun z ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨x | p, rfl⟩ := D.isQuotientMap.surjective z
    · refine (hHa 0 x).trans (Eq.symm ?_)
      exact (congrArg R.1 (hFa () x)).trans (hRe _)
    · refine (hHc 0 p).trans (Eq.symm ?_)
      refine (congrArg R.1 (hFc () p)).trans ((hRf p).trans ?_)
      simp only [max_eq_right unitInterval.nonneg']
  · obtain ⟨x | p, rfl⟩ := D.isQuotientMap.surjective z
    · exact hHa 1 x
    · refine (hHc 1 p).trans ?_
      simp only [max_eq_left unitInterval.le_one', FixedDisk.scale_one]
      rfl

include D in
/-- **Domination of attachments.** If `A`, `W` and `W × S^{n-1}` are dominated by finite-dimensional
`G`-complexes with finitely many orbit types, then so is the space obtained from `A` by attaching
`W × Dⁿ`. -/
theorem isBoundedlyDominated [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (hA : IsBoundedlyDominated G A) (hW : IsBoundedlyDominated G W)
    (hS : IsBoundedlyDominated G (W × FixedDisk.sphere G n)) : IsBoundedlyDominated G B :=
  .of_dominated D.gDominated (hS.hoCoeq (hA.sum hW) _ _)

end DiskAttachment

end TopComb
