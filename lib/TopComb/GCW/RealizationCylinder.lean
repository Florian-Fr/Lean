module

public import TopComb.GCW.RealizationClass

/-!
# The relative obstruction to extending a homotopy

For maps on an n-dimensional complex, a homotopy below dimension n defines a
map on the n-skeleton of the relative cylinder. The primary obstruction on that
cylinder depends only on the base homotopy and the two endpoint maps. Exactness
on the cylinder gives the criterion for extending the prescribed base homotopy.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology unitInterval

namespace TopComb.RelGCWComplex

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  {K : RelGCWComplex.{0, 0} G C D} {Y : Type} [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] {n : ℕ}

omit [DiscreteTopology G] [T2Space X] [ContinuousSMul G X] [TopologicalSpace G]
  [TopologicalSpace X] in
/-- Freeness outside the base passes to the relative cylinder. -/
theorem cylinder_free
    (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥) :
    ∀ p ∈ {p : GCyl X | p.2 ∈ C}, p ∉ cylBase (C := C) (D := D) →
      MulAction.stabilizer G p = ⊥ := by
  intro p hp hpB
  rw [GCyl.stabilizer_eq]
  exact hfree _ hp (fun hx ↦ hpB (.inr hx))

namespace SkeletonGMap.BelowHomotopy

variable {a b : SkeletonGMap K (Y := Y) n}

/-- A cylinder map with the prescribed endpoint maps and the given homotopy
on the cylinder of the lower skeleton. -/
structure Traces (k : a.BelowHomotopy b) (f : SkeletonGMap K.cylinder (Y := Y) n) : Prop where
  bot : ∀ (x : K.skeletonLT (n + 1)), f.toFun
    ⟨(0, x.1), .inl (.inl ⟨.inl rfl, K.skeletonLT_subset _ x.2⟩)⟩ = a.toFun x
  top : ∀ (x : K.skeletonLT (n + 1)), f.toFun
    ⟨(1, x.1), .inl (.inl ⟨.inr rfl, K.skeletonLT_subset _ x.2⟩)⟩ = b.toFun x
  side : ∀ (t : I) (x : K.skeletonLT n),
    f.toFun ⟨(t, x.1), .inr x.2⟩ = k.homotopy (t, x)

omit [ContinuousSMul G Y] in
theorem Traces.isBoundary {k : a.BelowHomotopy b} {f : SkeletonGMap K.cylinder (Y := Y) n}
    (e : k.Traces f) :
    letI := K.toRelCWComplex
    letI := K.cylinder.toRelCWComplex
    k.IsBoundary (TopPair.Hom.snd (K.suspPairMap n) ≫ f.top) := by
  let := K.toRelCWComplex
  let := K.cylinder.toRelCWComplex
  exact ⟨by ext x; exact e.bot ⟨x.1, (K.mem_skeletonLT_toRelCWComplex).1 x.2⟩,
    by ext x; exact e.top ⟨x.1, (K.mem_skeletonLT_toRelCWComplex).1 x.2⟩,
    fun t x ↦ e.side t ⟨x.1.1, (K.mem_skeletonLT_toRelCWComplex).1 x.2⟩⟩

omit [ContinuousSMul G Y] in
/-- Glue the two ends and the lower homotopy equivariantly on the relative cylinder. -/
theorem exists_traces (k : a.BelowHomotopy b) (hX : C ⊆ K.skeletonLT (n + 1)) :
    ∃ f : SkeletonGMap K.cylinder (Y := Y) n, k.Traces f := by
  let := K.toRelCWComplex
  obtain ⟨H, h₀, h₁, hl⟩ := k.exists_boundary
  let S := K.cylinder.skeletonLT (n + 1)
  have hx (z : S) : z.1.2 ∈ K.skeletonLT (n + 1) :=
    hX (K.cylinder.skeletonLT_subset _ z.2)
  let T := (TauCeti.skeletonPair C n).fst
  let p : S → T := fun z ↦ ⟨z.1.2, (K.mem_skeletonLT_toRelCWComplex).2 (hx z)⟩
  have hb (z : S) : (z.1.1, p z) ∈ RelativeSuspension.base (K.skelQ n) := by
    rcases z.2 with (⟨h | h, -⟩ | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ((K.mem_skeletonLT_toRelCWComplex).2 (K.base_subset_skeletonLT n h)))
    · exact .inr (.inr ((K.mem_skeletonLT_toRelCWComplex).2 h))
  let F : C(S, Y) := H.hom.comp ⟨fun z ↦ ⟨(z.1.1, p z), hb z⟩, by
    have hc : Continuous (fun z : S ↦ (z.1 : GCyl X)) := continuous_subtype_val
    have hp : Continuous p := (continuous_snd.comp
      (GCyl.homeomorphProd.continuous.comp hc)).subtype_mk _
    exact ((continuous_fst.comp (GCyl.homeomorphProd.continuous.comp hc)).prodMk hp).subtype_mk _⟩
  have e₀ : ∀ x (hx : x ∈ K.skeletonLT (n + 1)), F
      ⟨(0, x), .inl (.inl ⟨.inl rfl, K.skeletonLT_subset _ hx⟩)⟩ = a.toFun ⟨x, hx⟩ :=
    fun x hx ↦ ConcreteCategory.congr_hom h₀ ⟨x, (K.mem_skeletonLT_toRelCWComplex).2 hx⟩
  have e₁ : ∀ x (hx : x ∈ K.skeletonLT (n + 1)), F
      ⟨(1, x), .inl (.inl ⟨.inr rfl, K.skeletonLT_subset _ hx⟩)⟩ = b.toFun ⟨x, hx⟩ :=
    fun x hx ↦ ConcreteCategory.congr_hom h₁ ⟨x, (K.mem_skeletonLT_toRelCWComplex).2 hx⟩
  have el : ∀ t x (hx : x ∈ K.skeletonLT n),
      F ⟨(t, x), .inr hx⟩ = k.homotopy (t, ⟨x, hx⟩) :=
    fun t x hx ↦ hl t ⟨⟨x, (K.mem_skeletonLT_toRelCWComplex).2 (K.skeletonLT_subset_succ n hx)⟩,
      (K.mem_skeletonLT_toRelCWComplex).2 hx⟩
  refine ⟨⟨F, ?_⟩, fun x ↦ e₀ _ x.2, fun x ↦ e₁ _ x.2, fun t x ↦ el t _ x.2⟩
  rintro γ ⟨⟨t, x⟩, hz⟩
  have hs : t = 0 ∧ x ∈ C ∨ t = 1 ∧ x ∈ C ∨ x ∈ K.skeletonLT n := by
    rcases hz with (⟨h | h, h'⟩ | h) | h
    exacts [.inl ⟨h, h'⟩, .inr (.inl ⟨h, h'⟩), .inr (.inr (K.base_subset_skeletonLT _ h)),
      .inr (.inr h)]
  rcases hs with ⟨rfl, h⟩ | ⟨rfl, h⟩ | h
  · exact (e₀ _ (K.smul_mem_skeletonLT γ (hX h))).trans
      ((a.map_smul γ ⟨x, hX h⟩).trans (congrArg (γ • ·) (e₀ _ (hX h)).symm))
  · exact (e₁ _ (K.smul_mem_skeletonLT γ (hX h))).trans
      ((b.map_smul γ ⟨x, hX h⟩).trans (congrArg (γ • ·) (e₁ _ (hX h)).symm))
  · exact (el t _ (K.smul_mem_skeletonLT γ h)).trans
      ((k.map_smul γ t ⟨x, h⟩).trans (congrArg (γ • ·) (el t _ h).symm))

/-- Restriction of a lower homotopy to the base. -/
def atBase (k : a.BelowHomotopy b) (t : I) (x : D) : Y :=
  k.homotopy (t, ⟨x.1, K.base_subset_skeletonLT n x.2⟩)

omit [DiscreteTopology G] [T2Space X] [ContinuousSMul G Y] in
theorem Traces.eq_base {k l : a.BelowHomotopy b}
    {f g : SkeletonGMap K.cylinder (Y := Y) n} (hf : k.Traces f) (hg : l.Traces g)
    (hX : C ⊆ K.skeletonLT (n + 1)) (h : ∀ t x, k.atBase t x = l.atBase t x)
    (p : GCyl X) (hp : p ∈ cylBase (C := C) (D := D)) :
    f.toFun ⟨p, K.cylinder.base_subset_skeletonLT _ hp⟩ =
      g.toFun ⟨p, K.cylinder.base_subset_skeletonLT _ hp⟩ := by
  rcases p with ⟨t, x⟩
  rcases hp with ⟨h0 | h1, hx⟩ | hx
  · change t = 0 at h0
    subst t
    exact (hf.bot ⟨x, hX hx⟩).trans (hg.bot _).symm
  · change t = 1 at h1
    subst t
    exact (hf.top ⟨x, hX hx⟩).trans (hg.top _).symm
  · exact (hf.side t ⟨x, K.base_subset_skeletonLT _ hx⟩).trans
      ((h t ⟨x, hx⟩).trans (hg.side t _).symm)

end SkeletonGMap.BelowHomotopy

namespace SkeletonGMap

variable {a b : SkeletonGMap K (Y := Y) n}

/-- Equivariance at every parameter value of a homotopy on the n-skeleton. -/
def IsEquivariant (a b : SkeletonGMap K (Y := Y) n) (F : a.toFun.Homotopy b.toFun) : Prop :=
  ∀ (γ : G) (t : I) (x : K.skeletonLT (n + 1)),
    F (t, ⟨γ • x.1, K.smul_mem_skeletonLT γ x.2⟩) = γ • F (t, x)

/-- Restrict a homotopy to the lower skeleton. -/
def restrictHomotopy (F : a.toFun.Homotopy b.toFun) (hF : a.IsEquivariant b F) :
    a.BelowHomotopy b where
  homotopy := F.compContinuousMap
    ⟨Set.inclusion (K.skeletonLT_subset_succ n), continuous_inclusion _⟩
  map_smul γ t x := hF γ t ⟨x.1, K.skeletonLT_subset_succ n x.2⟩

namespace BelowHomotopy

variable [Nonempty Y] {m : ℕ} {a b : SkeletonGMap K (Y := Y) (m + 2)}
  (hY : ∀ k < m + 2, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y))
  (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥)

include hY hfree

/-- **II(3.16), independence.** Only the restriction of the lower homotopy to
the base matters for the class of the difference. -/
theorem gamma_eq_of_eqOnBase (hX : C ⊆ K.skeletonLT (m + 3))
    (k l : a.BelowHomotopy b) (h : ∀ t x, k.atBase t x = l.atBase t x) :
    k.gamma hX = l.gamma hX := by
  obtain ⟨f, hf⟩ := k.exists_traces hX
  obtain ⟨g, hg⟩ := l.exists_traces hX
  exact (gamma_eq_iff_cylinder hX k l f g hf.isBoundary hg.isBoundary).2
    (K.cylinder.obstructionClass_eq_of_free ℤ (cylinder_free hfree) hY f g
      (hf.eq_base hg hX h))

/-- **II(3.16), vanishing criterion.** The class vanishes precisely when the
prescribed base homotopy extends equivariantly between the given endpoints. -/
theorem gamma_zero_iff (hX : C ⊆ K.skeletonLT (m + 3)) (k : a.BelowHomotopy b) :
    k.gamma hX = 0 ↔ ∃ F : a.toFun.Homotopy b.toFun, a.IsEquivariant b F ∧
      ∀ (t : I) (x : D), F (t, ⟨x.1, K.base_subset_skeletonLT _ x.2⟩) = k.atBase t x := by
  constructor
  · intro hz
    obtain ⟨f, hf⟩ := k.exists_traces hX
    have ho := (gamma_zero_iff_cylinder hX k f hf.isBoundary).1 hz
    have hcf := cylinder_free hfree
    obtain ⟨g, e⟩ := (obstructionClass_eq_zero_iff_exists_extension hY
      (K.cylinder.isotropy_eq_bot_of_free hcf _) (K.cylinder.isotropy_eq_bot_of_free hcf _) f).1 ho
    have eh : ∀ p (hp : p ∈ cylBase (C := C) (D := D)),
        g.toFun ⟨p, K.cylinder.base_subset_skeletonLT _ hp⟩ =
          f.toFun ⟨p, K.cylinder.base_subset_skeletonLT _ hp⟩ :=
      fun p hp ↦ (e p (K.cylinder.base_subset_skeletonLT _ hp)).symm
    let F : a.toFun.Homotopy b.toFun := {
      toFun := fun z ↦ g.toFun ⟨(z.1, z.2.1), .inr z.2.2⟩
      continuous_toFun := g.toFun.continuous.comp
        ((GCyl.homeomorphProd.symm.continuous.comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
      map_zero_left := fun x ↦ (eh (0, x.1) (.inl ⟨.inl rfl, K.skeletonLT_subset _ x.2⟩)).trans
        (hf.bot x)
      map_one_left := fun x ↦ (eh (1, x.1) (.inl ⟨.inr rfl, K.skeletonLT_subset _ x.2⟩)).trans
        (hf.top x) }
    exact ⟨F, fun γ t x ↦ g.map_smul γ ⟨(t, x.1), .inr x.2⟩,
      fun t x ↦ (eh (t, x.1) (.inr x.2)).trans
        (hf.side t ⟨x.1, K.base_subset_skeletonLT _ x.2⟩)⟩
  · rintro ⟨F, hF, hb⟩
    let l := restrictHomotopy F hF
    exact (gamma_eq_of_eqOnBase hY hfree hX k l (fun t x ↦ (hb t x).symm)).trans
      (l.gamma_zero_of_difference_zero hX (l.difference_zero_of_extends ℤ F (fun _ _ ↦ rfl)))

end BelowHomotopy

end SkeletonGMap

end TopComb.RelGCWComplex
