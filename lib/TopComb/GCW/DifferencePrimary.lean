module

public import TopComb.GCW.DifferenceClass

/-!
# The primary obstruction for free relative complexes

For a nonempty target with vanishing homotopy groups below n, an equivariant map on
the base extends over the n-skeleton. A specified equivariant homotopy on the base
between the restrictions of two maps extends over the lower skeleton with both
endpoints retained. Consequently their homological obstruction classes coincide.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology unitInterval

namespace TopComb.RelGCWComplex

universe u

variable {G X : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  {K : RelGCWComplex.{u, u} G C D} {Y : Type u} [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] [Nonempty Y] {n : ℕ}

/-- Restriction of a skeletal map to the base. -/
def SkeletonGMap.baseMap (a : SkeletonGMap K (Y := Y) n) : C(D, Y) :=
  a.toFun.comp ⟨Set.inclusion (K.base_subset_skeletonLT _), continuous_inclusion _⟩

variable (K)
  (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥)
  (hY : ∀ k < n, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y))

include hfree hY

omit [DiscreteTopology G] [T2Space X] in
/-- Every equivariant map on the base extends over the n-skeleton. -/
theorem exists_skeletal_extension (f : C(D, Y))
    (hf : ∀ (γ : G) (x : D), f ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • f x) :
    ∃ a : SkeletonGMap K (Y := Y) n, a.baseMap = f := by
  classical
  obtain ⟨y⟩ := ‹Nonempty Y›
  let κ : X → Y := fun x ↦ if hx : x ∈ D then f ⟨x, hx⟩ else y
  have e : ∀ x (hx : x ∈ D), κ x = f ⟨x, hx⟩ := fun _ hx ↦ dite_eq_left hx
  have hc : ContinuousOn κ D := continuousOn_iff_continuous_domRestrict.2
    (f.continuous.congr fun x ↦ (e _ x.2).symm)
  have hG : ∀ (γ : G), ∀ x ∈ D, κ (γ • x) = γ • κ x := by
    intro γ x hx
    rw [e _ (K.smul_mem_base γ hx), e _ hx]
    exact hf γ ⟨x, hx⟩
  obtain ⟨L, hL, hLG, hLD⟩ := K.exists_extend_skeletonLT_of_free hfree hY κ hc hG
  exact ⟨⟨⟨fun x ↦ L x, continuousOn_iff_continuous_domRestrict.1 hL⟩, fun γ x ↦ hLG γ _ x.2⟩,
    ContinuousMap.ext fun x ↦ (hLD _ x.2).trans (e _ x.2)⟩

omit [DiscreteTopology G] [T2Space X] in
/-- A prescribed equivariant homotopy on the base extends over `Xₙ₋₁` between the
two given maps. The cylinder has free relative cells of dimension at most n. -/
theorem exists_belowHomotopy (a b : SkeletonGMap K (Y := Y) n)
    (H : a.baseMap.Homotopy b.baseMap)
    (hG : ∀ (γ : G) (t : I) (x : D),
      H (t, ⟨γ • x.1, K.smul_mem_base γ x.2⟩) = γ • H (t, x)) :
    ∃ k : a.BelowHomotopy b, ∀ (t : I) (x : D),
      k.homotopy (t, ⟨x.1, K.base_subset_skeletonLT n x.2⟩) = H (t, x) := by
  classical
  obtain ⟨y⟩ := ‹Nonempty Y›
  let κ : GCyl X → Y := fun p ↦ if h : p.2 ∈ D then H (p.1, ⟨p.2, h⟩)
    else if h : p.2 ∈ K.skeletonLT n then
      if p.1 = 0 then a.below ⟨p.2, h⟩ else b.below ⟨p.2, h⟩ else y
  have side : ∀ t x (hx : x ∈ D), κ (t, x) = H (t, ⟨x, hx⟩) :=
    fun _ _ hx ↦ dite_eq_left hx
  have bot : ∀ x (hx : x ∈ K.skeletonLT n), κ (0, x) = a.below ⟨x, hx⟩ := by
    intro x hx
    by_cases h : x ∈ D
    · exact (side 0 x h).trans (H.map_zero_left _)
    · simp only [κ, h, hx, ↓reduceDIte, ↓reduceIte]
  have top : ∀ x (hx : x ∈ K.skeletonLT n), κ (1, x) = b.below ⟨x, hx⟩ := by
    intro x hx
    by_cases h : x ∈ D
    · exact (side 1 x h).trans (H.map_one_left _)
    · simp only [κ, h, hx, ↓reduceDIte, one_ne_zero, ↓reduceIte]
  have ends (t : I) (f : C(K.skeletonLT n, Y))
      (e : ∀ x (hx : x ∈ K.skeletonLT n), κ (t, x) = f ⟨x, hx⟩) :
      ContinuousOn κ {p : GCyl X | p.1 = t ∧ p.2 ∈ K.skeletonLT n} := by
    apply continuousOn_iff_continuous_domRestrict.2
    refine (f.continuous.comp (f := fun p : ↥{p : I × X | p.1 = t ∧ p.2 ∈ K.skeletonLT n} ↦
      (⟨p.1.2, p.2.2⟩ : K.skeletonLT n))
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)).congr ?_
    rintro ⟨⟨s, x⟩, hs, hx⟩
    change s = t at hs
    subst s
    exact (e _ hx).symm
  have hside : ContinuousOn κ {p : GCyl X | p.2 ∈ D} := by
    apply continuousOn_iff_continuous_domRestrict.2
    exact (H.continuous.comp (f := fun p : ↥{p : I × X | p.2 ∈ D} ↦
      (p.1.1, (⟨p.1.2, p.2⟩ : D))) ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _))).congr
        fun p ↦ (side _ _ p.2).symm
  have closedEnd (t : I) : IsClosed {p : GCyl X | p.1 = t ∧ p.2 ∈ K.skeletonLT n} :=
    (isClosed_singleton.preimage (continuous_fst (X := I) (Y := X))).inter
      ((K.isClosed_skeletonLT n).preimage (continuous_snd (X := I) (Y := X)))
  have hc : ContinuousOn κ (cylBase (C := K.skeletonLT n) (D := D)) := by
    refine (((ends 0 a.below bot).union_of_isClosed (ends 1 b.below top)
      (closedEnd 0) (closedEnd 1)).union_of_isClosed hside ((closedEnd 0).union (closedEnd 1))
      (K.isClosed_base.preimage (continuous_snd (X := I) (Y := X)))).mono ?_
    rintro p (⟨h | h, hx⟩ | hx)
    exacts [.inl (.inl ⟨h, hx⟩), .inl (.inr ⟨h, hx⟩), .inr hx]
  have hg : ∀ (γ : G), ∀ p ∈ cylBase (C := K.skeletonLT n) (D := D), κ (γ • p) = γ • κ p := by
    rintro γ ⟨t, x⟩ hp
    change κ (t, γ • x) = γ • κ (t, x)
    rcases hp with ⟨h | h, hx⟩ | hx
    · change t = 0 at h
      subst t
      rw [bot _ (K.smul_mem_skeletonLT γ hx), bot _ hx]
      exact a.map_smul γ ⟨x, K.skeletonLT_subset_succ n hx⟩
    · change t = 1 at h
      subst t
      rw [top _ (K.smul_mem_skeletonLT γ hx), top _ hx]
      exact b.map_smul γ ⟨x, K.skeletonLT_subset_succ n hx⟩
    · rw [side _ _ (K.smul_mem_base γ hx), side _ _ hx]
      exact hG γ t ⟨x, hx⟩
  let KC := (K.isSubcomplex_skeletonLT n).toRelGCWComplex.cylinder
  have hfreeC : ∀ p ∈ {p : GCyl X | p.2 ∈ K.skeletonLT n},
      p ∉ cylBase (C := K.skeletonLT n) (D := D) → MulAction.stabilizer G p = ⊥ := by
    intro p hp hpB
    rw [GCyl.stabilizer_eq]
    exact hfree _ (K.skeletonLT_subset n hp) fun hx ↦ hpB (.inr hx)
  obtain ⟨L, hLc, hLG, hLB⟩ := KC.exists_extend_skeletonLT_of_free hfreeC hY κ hc hg
  have hsk : ∀ p : GCyl X, p.2 ∈ K.skeletonLT n → p ∈ KC.skeletonLT (n + 1) :=
    fun p hp ↦ .inr ⟨hp, hp⟩
  let F : a.below.Homotopy b.below := {
    toFun := fun p ↦ L (p.1, p.2.1)
    continuous_toFun := hLc.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      fun p ↦ hsk _ p.2.2
    map_zero_left := fun x ↦ (hLB (0, x.1) (.inl ⟨.inl rfl, x.2⟩)).trans (bot _ x.2)
    map_one_left := fun x ↦ (hLB (1, x.1) (.inl ⟨.inr rfl, x.2⟩)).trans (top _ x.2) }
  exact ⟨⟨F, fun γ t x ↦ hLG γ (t, x.1) (hsk _ x.2)⟩,
    fun t x ↦ (hLB (t, x.1) (.inr x.2)).trans (side _ _ x.2)⟩

omit [DiscreteTopology G] [T2Space X] in
/-- Maps agreeing on the base are equivariantly homotopic relative to the base
after restriction to the lower skeleton. -/
theorem exists_belowHomotopy_rel (a b : SkeletonGMap K (Y := Y) n)
    (e : a.baseMap = b.baseMap) :
    ∃ k : a.BelowHomotopy b, ∀ (t : I) (x : D),
      k.homotopy (t, ⟨x.1, K.base_subset_skeletonLT n x.2⟩) = a.baseMap x := by
  let H : a.baseMap.Homotopy b.baseMap := {
    toFun := fun z ↦ a.baseMap z.2
    continuous_toFun := a.baseMap.continuous.comp continuous_snd
    map_zero_left := fun _ ↦ rfl
    map_one_left := fun x ↦ DFunLike.congr_fun e x }
  exact K.exists_belowHomotopy hfree hY a b H
    fun γ _ x ↦ a.map_smul γ ⟨x.1, K.base_subset_skeletonLT _ x.2⟩

variable (R : Type u) [CommRing R]

/-- The primary obstruction of a base map, with values in equivariant cohomology. -/
def primaryObstruction (f : C(D, Y))
    (hf : ∀ (γ : G) (x : D), f ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • f x) :
    K.cellularCohomology R (homologyRep G R Y n) (n + 1) :=
  K.obstructionClass R (K.exists_skeletal_extension hfree hY f hf).choose

/-- Any skeletal extension computes the primary obstruction. -/
theorem primaryObstruction_eq (f : C(D, Y))
    (hf : ∀ (γ : G) (x : D), f ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • f x)
    (a : SkeletonGMap K (Y := Y) n) (ha : a.baseMap = f) :
    K.primaryObstruction hfree hY R f hf = K.obstructionClass R a := by
  let E := K.exists_skeletal_extension hfree hY f hf
  obtain ⟨k, -⟩ := K.exists_belowHomotopy_rel hfree hY E.choose a (E.choose_spec.trans ha.symm)
  exact K.obstructionClass_eq_of_belowHomotopy R k

/-- The primary obstruction depends only on the equivariant homotopy class of the base map. -/
theorem primaryObstruction_eq_of_homotopy (f g : C(D, Y))
    (hf : ∀ (γ : G) (x : D), f ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • f x)
    (hg : ∀ (γ : G) (x : D), g ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • g x)
    (H : f.Homotopy g) (hG : ∀ (γ : G) (t : I) (x : D),
      H (t, ⟨γ • x.1, K.smul_mem_base γ x.2⟩) = γ • H (t, x)) :
    K.primaryObstruction hfree hY R f hf = K.primaryObstruction hfree hY R g hg := by
  obtain ⟨a, rfl⟩ := K.exists_skeletal_extension hfree hY f hf
  obtain ⟨b, rfl⟩ := K.exists_skeletal_extension hfree hY g hg
  obtain ⟨k, -⟩ := K.exists_belowHomotopy hfree hY a b H hG
  rw [K.primaryObstruction_eq hfree hY R _ hf a rfl,
    K.primaryObstruction_eq hfree hY R _ hg b rfl]
  exact K.obstructionClass_eq_of_belowHomotopy R k

/-- An extension to the next skeleton forces the primary obstruction to vanish. -/
theorem primaryObstruction_zero_of_extension (f : C(D, Y))
    (hf : ∀ (γ : G) (x : D), f ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • f x)
    (b : SkeletonGMap K (Y := Y) (n + 1)) (hb : b.baseMap = f) :
    K.primaryObstruction hfree hY R f hf = 0 :=
  (K.primaryObstruction_eq hfree hY R _ hf b.restrictSucc hb).trans
    (K.obstructionClass_restrictSucc R b)

end TopComb.RelGCWComplex
