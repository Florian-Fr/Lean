module

public import TopComb.EquivariantHomotopy.TorusRep.Classification

/-!
# Homotopy representations of a torus with the same dimension function

Let `X` and `X'` be homotopy representations of a torus `T` and let `S` and `S'` be unit spheres of
sums of nontrivial characters. If the joins `X * S` and `X' * S'` have the same dimension function,
they are `T`-homotopy equivalent. For empty spheres this is T. tom Dieck, *Transformation Groups*,
III (5.16)(i): homotopy representations of a torus are classified by the dimension function.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopologicalSpace
open scoped unitInterval

namespace TopComb.TorusRep

universe u v

variable {T : Type v} {X : Type u} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]
  [CompactSpace T] [TopologicalSpace X] [MulAction T X] [ContinuousSMul T X] [T2Space X]
  {Z : Type*} [TopologicalSpace Z] [MulAction T Z] [ContinuousSMul T Z] {m k : ℕ}
  {χ : Fin m → T →ₜ* Circle} {d dZ : Subgroup T → ℕ}

/-- The inclusion of the sphere in the join. -/
def sphereIncl (χ : Fin m → T →ₜ* Circle) (X : Type*) [TopologicalSpace X] :
    C(PolySphere χ, PairJoin X (PolySphere χ)) where
  toFun w := ⟨0, fun h => (lt_irrefl _ h).elim, fun _ => w⟩
  continuous_toFun := PairJoin.continuous_of continuous_const
    (continuous_iff_continuousAt.mpr fun w => (lt_irrefl _ w.2).elim) continuous_subtype_val

omit [IsTopologicalGroup T] [CompactSpace T] [ContinuousSMul T X] [T2Space X] in
theorem sphereIncl_smul (g : T) (w : PolySphere χ) :
    sphereIncl χ X (g • w) = g • sphereIncl χ X w :=
  PairJoin.ext rfl (fun h _ => (lt_irrefl _ h).elim) fun _ _ => rfl

omit [IsTopologicalGroup T] [CompactSpace T] [MulAction T X] [ContinuousSMul T X] [T2Space X] in
theorem joinMap_sphere (w : PolySphere χ) (x : X) : joinMap χ X (w.1, x) = sphereIncl χ X w := by
  have h0 : σ (mag w.1) = 0 := by rw [mag_sphere, unitInterval.symm_one]
  refine PairJoin.ext h0 (fun h _ => ?_) fun h _ => ?_
  · exact ((h0 ▸ (show 0 < σ (mag w.1) from h)).ne rfl).elim
  · change dir w.1 (PairJoin.symm_lt_one h) = w
    have key (w' : Poly χ) (hw : w' = scale 1 w.1) (h : 0 < mag w') : dir w' h = w := by
      subst hw
      exact dir_scale _ _ _
    exact key _ (scale_one _).symm _

omit [IsTopologicalGroup T] [CompactSpace T] in
theorem size_origin (i : Fin m) : size (origin χ) i ≠ 1 := by
  change ‖(0 : ℂ)‖ ≠ 1
  rw [norm_zero]
  exact zero_ne_one

omit [IsTopologicalGroup T] [CompactSpace T] [ContinuousSMul T X] [T2Space X]
  [ContinuousSMul T Z] in
/-- A map on the join is homotopic to its composition with the end of the clamping homotopy. -/
theorem comp_clamp (F : GMap T (PairJoin X (PolySphere χ)) Z) : IsGHomotopic T F.1
    (F.1.comp ((clamp X (PolySphere χ)).comp ⟨fun p => (1, p), by fun_prop⟩)) :=
  ⟨F.1.comp (clamp X (PolySphere χ)), fun g t p => by
    change F.1 (clamp _ _ (t, g • p)) = g • F.1 (clamp _ _ (t, p))
    rw [clamp_smul, F.2], fun p => congrArg F.1 (clamp_zero _ _ p), fun _ => rfl⟩

variable (e : T ≃ₜ* (Fin k → Circle)) (hχ : ∀ i, Function.Surjective (χ i))
  (hX : HomotopyRep.Geometric X d) (hZ : HomotopyRep.HasDimensions Z dZ)
  (hdZ : ∀ L : Subgroup T, IsClosed (L : Set T) → dZ L = d L + 2 * count χ L)

include e hX hZ hdZ in
omit [IsTopologicalGroup T] [CompactSpace T] [ContinuousSMul T X] [T2Space X]
  [ContinuousSMul T Z] in
/-- If `Z` is empty, the join is empty. -/
theorem isEmpty_join (h : IsEmpty Z) : IsEmpty (PairJoin X (PolySphere χ)) := by
  classical
  have : T2Space T := e.symm.toHomeomorph.t2Space
  have hb : IsClosed ((⊥ : Subgroup T) : Set T) := by
    rw [Subgroup.coe_bot]; exact isClosed_singleton
  have h₁ : dZ ⊥ = 0 := (hZ ⊥ hb).zero_iff.mpr ⟨fun z => h.false z.1⟩
  have h₂ := hdZ ⊥ hb
  have h₃ : IsEmpty (fixedPoints (⊥ : Subgroup T) X) :=
    (hX.spheres ⊥ hb).zero_iff.mp (by omega)
  have h₄ : count χ ⊥ = m := by
    refine (Finset.sum_congr rfl fun i _ => ite_eq_left (bot_le (α := Subgroup T))).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [← not_nonempty_iff, PairJoin.nonempty_iff]
  rintro (⟨⟨x⟩⟩ | ⟨⟨w⟩⟩)
  · refine h₃.false ⟨x, fun g => ?_⟩
    have hg : g = 1 := Subsingleton.elim _ _
    rw [hg, one_smul]
  · obtain ⟨i, -⟩ := w.2
    have := i.pos
    omega

include hχ hZ hdZ in
omit [IsTopologicalGroup T] in
/-- There is a `T`-map `S → Z`. -/
theorem exists_sphere_map [Nonempty Z] :
    ∃ s : C(PolySphere χ, Z), ∀ (g : T) w, s (g • w) = g • s w := by
  have h0 (u : CubeDisk 0) : u ∉ CubeDisk.boundary 0 := fun h => by
    have h1 : ‖(u : Fin 0 → ℝ)‖ = 1 := h
    rw [Subsingleton.elim (u : Fin 0 → ℝ) 0, norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨F, hF, -⟩ := extends_sphere (Y := Z) χ hχ 0 (fun L hL _ p hp =>
      diskExtension_of_hasIndex (hZ L hL) (by have := hdZ L hL; omega))
    (fun _ => Classical.arbitrary Z) continuousOn_const fun _ _ p hp => (h0 p.1 hp).elim
  exact ⟨⟨fun w => F (CubeDisk.center 0, w), F.continuous.comp
    (continuous_const.prodMk continuous_id)⟩, fun g w => hF g trivial (CubeDisk.center 0, w)⟩

include hχ hZ hdZ in
omit [IsTopologicalGroup T] in
/-- Two `T`-maps `S → Z` are `T`-homotopic. -/
theorem exists_sphere_homotopy (s₀ s₁ : C(PolySphere χ, Z))
    (h₀ : ∀ (g : T) w, s₀ (g • w) = g • s₀ w) (h₁ : ∀ (g : T) w, s₁ (g • w) = g • s₁ w) :
    ∃ s : C(I × PolySphere χ, Z), (∀ (g : T) t w, s (t, g • w) = g • s (t, w)) ∧
      (∀ w, s (0, w) = s₀ w) ∧ ∀ w, s (1, w) = s₁ w := by
  classical
  let f : Triv (CubeDisk 1) × PolySphere χ → Z := fun p =>
    if (cubeSuccHomeomorph 0 p.1).1 = (0 : I) then s₀ p.2 else s₁ p.2
  have hc : Continuous fun p : Triv (CubeDisk 1) × PolySphere χ => (cubeSuccHomeomorph 0 p.1).1 :=
    continuous_fst.comp ((cubeSuccHomeomorph 0).continuous.comp
      (continuous_fst (X := CubeDisk 1) (Y := PolySphere χ)))
  have hb (u : CubeDisk 1) : u ∈ CubeDisk.boundary 1 ↔
      (cubeSuccHomeomorph 0 u).1 = 0 ∨ (cubeSuccHomeomorph 0 u).1 = 1 := by
    rw [← cubeSuccHomeomorph_mem_iff]
    refine or_congr Iff.rfl (or_iff_left fun h => ?_)
    have h1 : ‖((cubeSuccHomeomorph 0 u).2 : Fin 0 → ℝ)‖ = 1 := h
    rw [Subsingleton.elim ((cubeSuccHomeomorph 0 u).2 : Fin 0 → ℝ) 0, norm_zero] at h1
    exact zero_ne_one h1
  have hf₀ (p : Triv (CubeDisk 1) × PolySphere χ) (h : (cubeSuccHomeomorph 0 p.1).1 = (0 : I)) :
      f p = s₀ p.2 := ite_eq_left h
  have hf₁ (p : Triv (CubeDisk 1) × PolySphere χ) (h : (cubeSuccHomeomorph 0 p.1).1 = (1 : I)) :
      f p = s₁ p.2 := ite_eq_right (h ▸ one_ne_zero)
  obtain ⟨F, hF, hFf⟩ := extends_sphere (Y := Z) χ hχ 1 (fun L hL _ p hp =>
      diskExtension_of_hasIndex (hZ L hL) (by have := hdZ L hL; omega)) f (by
    have h : {p : Triv (CubeDisk 1) × PolySphere χ | p.1 ∈ CubeDisk.boundary 1} =
        {p | (cubeSuccHomeomorph 0 p.1).1 = (0 : I)} ∪
          {p | (cubeSuccHomeomorph 0 p.1).1 = (1 : I)} :=
      Set.ext fun p => hb p.1
    rw [h]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_singleton.preimage hc)
      (isClosed_singleton.preimage hc)
    · exact (s₀.continuous.comp continuous_snd).continuousOn.congr hf₀
    · exact (s₁.continuous.comp continuous_snd).continuousOn.congr hf₁) (by
    rintro g - p hp
    rcases (hb p.1).mp hp with h | h
    · rw [hf₀ p h, hf₀ (g • p) h]
      exact h₀ g p.2
    · rw [hf₁ p h, hf₁ (g • p) h]
      exact h₁ g p.2)
  let c : C(I × PolySphere χ, Triv (CubeDisk 1) × PolySphere χ) :=
    ⟨fun p => ((cubeSuccHomeomorph 0).symm (p.1, CubeDisk.center 0), p.2),
      ((cubeSuccHomeomorph 0).symm.continuous.comp
        (continuous_fst.prodMk continuous_const)).prodMk continuous_snd⟩
  have hc1 (t : I) (w : PolySphere χ) : (cubeSuccHomeomorph 0 (c (t, w)).1).1 = t :=
    congrArg Prod.fst ((cubeSuccHomeomorph 0).apply_symm_apply (t, CubeDisk.center 0))
  refine ⟨F.comp c, fun g t w => hF g trivial (c (t, w)), fun w => ?_, fun w => ?_⟩
  · exact (hFf _ ((hb _).mpr (.inl (hc1 0 w)))).trans (hf₀ _ (hc1 0 w))
  · exact (hFf _ ((hb _).mpr (.inr (hc1 1 w)))).trans (hf₁ _ (hc1 1 w))

include e hχ hX hZ hdZ

/-- **Existence of maps on the join.** A map `X^T → Z^T` extends to a `T`-map `X * S → Z`. -/
theorem exists_join_map (f : C(fixedPoints T X, Z)) (hf : ∀ (g : T) x, g • f x = f x) :
    ∃ F : GMap T (PairJoin X (PolySphere χ)) Z, ∀ x : fixedPoints T X,
      F.1 (joinMap χ X (origin χ, x)) = f x := by
  classical
  rcases isEmpty_or_nonempty Z with h | h
  · have := isEmpty_join e hX hZ hdZ h
    exact ⟨⟨⟨isEmptyElim, continuous_of_const fun p => isEmptyElim p⟩, fun _ p => isEmptyElim p⟩,
      fun x => (h.false (f x)).elim⟩
  obtain ⟨s, hs⟩ := exists_sphere_map hχ hZ hdZ
  let b : Poly χ × X → Z := fun p => if h : ∃ i, size p.1 i = 1 then s ⟨p.1, h⟩ else
    if h : p.2 ∈ fixedPoints T X then f ⟨p.2, h⟩ else Classical.arbitrary Z
  have hb₁ (p : Poly χ × X) (h : ∃ i, size p.1 i = 1) : b p = s ⟨p.1, h⟩ := dite_eq_left h
  have hb₂ (p : Poly χ × X) (h : p.1 = origin χ ∧ p.2 ∈ fixedPoints T X) : b p = f ⟨p.2, h.2⟩ :=
    (dite_eq_right fun ⟨i, hi⟩ => size_origin i (h.1 ▸ hi)).trans (dite_eq_left h.2)
  obtain ⟨K, -⟩ := hX.bounded
  obtain ⟨F, hF, hFb⟩ := exists_extend_map K e hχ hX.dimension hZ hdZ rfl b (by
      have h₁ : IsClosed {p : Poly χ × X | ∃ i, size p.1 i = 1} :=
        (isClosed_polySphere χ).preimage continuous_fst
      have h₂ : IsClosed {p : Poly χ × X | p.1 = origin χ ∧ p.2 ∈ fixedPoints T X} :=
        (isClosed_singleton.preimage continuous_fst).inter
          (isClosed_stationary.preimage continuous_snd)
      refine ContinuousOn.union_of_isClosed ?_ ?_ h₁ h₂
      · rw [continuousOn_iff_continuous_domRestrict]
        refine Continuous.congr (f := fun p : {p : Poly χ × X | ∃ i, size p.1 i = 1} =>
          s ⟨p.1.1, p.2⟩) ?_ fun p => (hb₁ p.1 p.2).symm
        exact s.continuous.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
      · rw [continuousOn_iff_continuous_domRestrict]
        refine Continuous.congr (f := fun p : {p : Poly χ × X | p.1 = origin χ ∧
          p.2 ∈ fixedPoints T X} => f ⟨p.1.2, p.2.2⟩) ?_ fun p => (hb₂ p.1 p.2).symm
        exact f.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)) (by
    rintro g p hp
    rcases hp with hp | hp
    · have hp' : ∃ i, size (g • p).1 i = 1 := hp.imp fun i hi => (size_smul g _ i).trans hi
      rw [hb₁ p hp, hb₁ _ hp']
      exact hs g ⟨p.1, hp⟩
    · have hp' : (g • p).1 = origin χ ∧ (g • p).2 ∈ fixedPoints T X := by
        refine ⟨(congrArg (g • ·) hp.1).trans (smul_origin g), ?_⟩
        change g • p.2 ∈ _
        rw [hp.2 g]; exact hp.2
      rw [hb₂ p hp, hb₂ _ hp', hf]
      exact congrArg f (Subtype.ext (hp.2 g)))
  obtain ⟨F', hF', hF'o, -⟩ := exists_join_family (χ := χ) (X := X)
    (F.comp ⟨Prod.snd, continuous_snd⟩) (s.comp ⟨Prod.snd, continuous_snd⟩)
    (fun t w x => (hFb (w.1, x) (.inl w.2)).trans (hb₁ (w.1, x) w.2)) (fun g _ p => hF g p)
    fun g _ w => hs g w
  refine ⟨⟨F'.comp ⟨fun p => (0, p), by fun_prop⟩, fun g p => hF' g 0 p⟩, fun x => ?_⟩
  refine (hF'o 0 x.1).trans ((hFb (origin χ, x.1) (.inr ⟨rfl, x.2⟩)).trans ?_)
  exact hb₂ (origin χ, x.1) ⟨rfl, x.2⟩

/-- **Uniqueness of maps on the join.** Two `T`-maps `X * S → Z` are `T`-homotopic if their
restrictions to `X^T` are homotopic in `Z^T`. -/
theorem join_isGHomotopic (F₀ F₁ : GMap T (PairJoin X (PolySphere χ)) Z)
    (l : C(I × fixedPoints T X, Z)) (hl : ∀ (g : T) p, g • l p = l p)
    (hl₀ : ∀ x : fixedPoints T X, l (0, x) = F₀.1 (joinMap χ X (origin χ, x)))
    (hl₁ : ∀ x : fixedPoints T X, l (1, x) = F₁.1 (joinMap χ X (origin χ, x))) :
    IsGHomotopic T F₀.1 F₁.1 := by
  classical
  obtain ⟨s, hs, hs₀, hs₁⟩ := exists_sphere_homotopy hχ hZ hdZ (F₀.1.comp (sphereIncl χ X))
    (F₁.1.comp (sphereIncl χ X))
    (fun g w => (congrArg F₀.1 (sphereIncl_smul g w)).trans (F₀.2 g _))
    (fun g w => (congrArg F₁.1 (sphereIncl_smul g w)).trans (F₁.2 g _))
  let b : (Triv I × Poly χ) × X → Z := fun p =>
    if p.1.1 = (0 : I) then F₀.1 (joinMap χ X (p.1.2, p.2)) else
    if p.1.1 = (1 : I) then F₁.1 (joinMap χ X (p.1.2, p.2)) else
    if h : ∃ i, size p.1.2 i = 1 then s (p.1.1, ⟨p.1.2, h⟩) else
    if h : p.2 ∈ fixedPoints T X then l (p.1.1, ⟨p.2, h⟩) else F₀.1 (joinMap χ X (p.1.2, p.2))
  have hb₀ (p : (Triv I × Poly χ) × X) (h : p.1.1 = (0 : I)) :
      b p = F₀.1 (joinMap χ X (p.1.2, p.2)) := ite_eq_left h
  have hb₁ (p : (Triv I × Poly χ) × X) (h : p.1.1 = (1 : I)) :
      b p = F₁.1 (joinMap χ X (p.1.2, p.2)) :=
    (ite_eq_right (h ▸ (one_ne_zero : (1 : I) ≠ 0))).trans (ite_eq_left h)
  have hb₂ (p : (Triv I × Poly χ) × X) (h : ∃ i, size p.1.2 i = 1) :
      b p = s (p.1.1, ⟨p.1.2, h⟩) := by
    obtain ⟨⟨t, w⟩, x⟩ := p
    by_cases h₀ : t = (0 : I)
    · subst h₀
      exact (hb₀ _ rfl).trans ((congrArg F₀.1 (joinMap_sphere ⟨w, h⟩ x)).trans
        (hs₀ ⟨w, h⟩).symm)
    by_cases h₁ : t = (1 : I)
    · subst h₁
      exact (hb₁ _ rfl).trans ((congrArg F₁.1 (joinMap_sphere ⟨w, h⟩ x)).trans
        (hs₁ ⟨w, h⟩).symm)
    exact (ite_eq_right h₀).trans ((ite_eq_right h₁).trans (dite_eq_left h))
  have hb₃' (t : I) (x : X) (hx : x ∈ fixedPoints T X) :
      b ((t, origin χ), x) = l (t, ⟨x, hx⟩) := by
    by_cases h₀ : t = (0 : I)
    · subst h₀
      exact (hb₀ _ rfl).trans (hl₀ ⟨x, hx⟩).symm
    by_cases h₁ : t = (1 : I)
    · subst h₁
      exact (hb₁ _ rfl).trans (hl₁ ⟨x, hx⟩).symm
    exact (ite_eq_right h₀).trans ((ite_eq_right h₁).trans
      ((dite_eq_right fun ⟨i, hi⟩ => size_origin i hi).trans (dite_eq_left hx)))
  have hb₃ : ∀ (p : (Triv I × Poly χ) × X) (h : p.1.2 = origin χ ∧ p.2 ∈ fixedPoints T X),
      b p = l (p.1.1, ⟨p.2, h.2⟩) := by
    rintro ⟨⟨t, w⟩, x⟩ ⟨h, hx⟩
    change w = origin χ at h
    subst h
    exact hb₃' t x hx
  have hpr : Continuous fun p : (Triv I × Poly χ) × X => (p.1.2, p.2) :=
    (continuous_snd.comp continuous_fst).prodMk continuous_snd
  obtain ⟨K, -⟩ := hX.bounded
  obtain ⟨F, hF, hFb⟩ := exists_extend_homotopy K e hχ hX.dimension hZ hdZ rfl b (by
      have c₀ : IsClosed {p : (Triv I × Poly χ) × X | p.1.1 = (0 : I)} :=
        isClosed_singleton.preimage (continuous_fst.comp continuous_fst)
      have c₁ : IsClosed {p : (Triv I × Poly χ) × X | p.1.1 = (1 : I)} :=
        isClosed_singleton.preimage (continuous_fst.comp continuous_fst)
      have c₂ : IsClosed {p : (Triv I × Poly χ) × X | ∃ i, size p.1.2 i = 1} :=
        (isClosed_polySphere χ).preimage (continuous_snd.comp continuous_fst)
      have c₃ : IsClosed {p : (Triv I × Poly χ) × X |
          p.1.2 = origin χ ∧ p.2 ∈ fixedPoints T X} :=
        (isClosed_singleton.preimage (continuous_snd.comp continuous_fst)).inter
          (isClosed_stationary.preimage continuous_snd)
      have k₀ : ContinuousOn b {p | p.1.1 = (0 : I)} :=
        (F₀.1.continuous.comp ((joinMap χ X).continuous.comp hpr)).continuousOn.congr hb₀
      have k₁ : ContinuousOn b {p | p.1.1 = (1 : I)} :=
        (F₁.1.continuous.comp ((joinMap χ X).continuous.comp hpr)).continuousOn.congr hb₁
      have k₂ : ContinuousOn b {p | ∃ i, size p.1.2 i = 1} := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine Continuous.congr (f := fun p : {p : (Triv I × Poly χ) × X |
          ∃ i, size p.1.2 i = 1} => s (p.1.1.1, ⟨p.1.1.2, p.2⟩)) ?_ fun p => (hb₂ p.1 p.2).symm
        have hq : Continuous fun p : {p : (Triv I × Poly χ) × X | ∃ i, size p.1.2 i = 1} => p.1.1 :=
          continuous_fst.comp continuous_subtype_val
        exact s.continuous.comp ((continuous_fst.comp hq).prodMk
          ((continuous_snd.comp hq).subtype_mk _))
      have k₃ : ContinuousOn b {p | p.1.2 = origin χ ∧ p.2 ∈ fixedPoints T X} := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine Continuous.congr (f := fun p : {p : (Triv I × Poly χ) × X |
          p.1.2 = origin χ ∧ p.2 ∈ fixedPoints T X} => l (p.1.1.1, ⟨p.1.2, p.2.2⟩)) ?_
            fun p => (hb₃ p.1 p.2).symm
        exact l.continuous.comp ((continuous_fst.comp (continuous_fst.comp
          continuous_subtype_val)).prodMk
            ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
      have k := (k₀.union_of_isClosed (k₁.union_of_isClosed k₂ c₁ c₂) c₀
        (c₁.union c₂)).union_of_isClosed k₃ (c₀.union (c₁.union c₂)) c₃
      exact k) (by
    rintro g p ((hp | hp | hp) | hp)
    · rw [hb₀ p hp, hb₀ (g • p) hp, ← F₀.2 g, ← joinMap_smul]
      rfl
    · rw [hb₁ p hp, hb₁ (g • p) hp, ← F₁.2 g, ← joinMap_smul]
      rfl
    · have hp' : ∃ i, size (g • p).1.2 i = 1 := hp.imp fun i hi => (size_smul g _ i).trans hi
      rw [hb₂ p hp, hb₂ _ hp']
      exact hs g _ ⟨p.1.2, hp⟩
    · have hp' : (g • p).1.2 = origin χ ∧ (g • p).2 ∈ fixedPoints T X := by
        refine ⟨(congrArg (g • ·) hp.1).trans (smul_origin g), ?_⟩
        change g • p.2 ∈ _
        rw [hp.2 g]; exact hp.2
      rw [hb₃ p hp, hb₃ _ hp', hl]
      exact congrArg l (Prod.ext rfl (Subtype.ext (hp.2 g))))
  obtain ⟨F', hF', -, hF'e⟩ := exists_join_family (χ := χ) (X := X)
    ⟨fun p => F ((p.1, p.2.1), p.2.2), F.continuous.comp ((continuous_fst.prodMk
      (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))⟩ s
    (fun t w x => (hFb ((t, w.1), x) (.inl (.inr (.inr w.2)))).trans (hb₂ ((t, w.1), x) w.2))
    (fun g t p => hF g ((t, p.1), p.2)) hs
  have h₀ (p) : F' (0, p) = F₀.1 (clampOne p) := hF'e 0 F₀.1
    (fun p => (hFb ((_, p.1), p.2) (.inl (.inl rfl))).trans (hb₀ ((_, p.1), p.2) rfl)) hs₀ p
  have h₁ (p) : F' (1, p) = F₁.1 (clampOne p) := hF'e 1 F₁.1
    (fun p => (hFb ((_, p.1), p.2) (.inl (.inr (.inl rfl)))).trans (hb₁ ((_, p.1), p.2) rfl)) hs₁ p
  exact (comp_clamp F₀).trans (IsGHomotopic.trans ⟨F', hF', h₀, h₁⟩ (comp_clamp F₁).symm)

end TopComb.TorusRep
