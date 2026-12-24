module

public import TopComb.EquivariantHomotopy.TorusRep.JoinClassification
public import TopComb.EquivariantHomotopy.TorusRep.EquivalenceByDimension
public import TopComb.EquivariantHomotopy.HomotopyRepPicard.Injectivity

/-!
# Degrees of maps between homotopy representations of a torus

Let `X` and `Y` be homotopy representations of a torus `T` with the same dimension function. For a
`T`-map `f : X → Y` the degrees of all the maps `f^H` agree up to sign with the degree of `f^T`
(T. tom Dieck, *Transformation Groups*, II (10.18)).

A `T`-map on the join of `X` with a sphere on which `T` acts trivially is determined by its
restriction to the stationary set. For a self-map `f` of `X` the maps `f * id` and `id * z`, where
`z` is a self-map of the trivial sphere with the degree of `f^T`, have homotopic restrictions to the
stationary set. Hence they are `T`-homotopic, and their degrees on the fixed sets are compared.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopologicalSpace
open scoped unitInterval

namespace TopComb

open HomotopySphere ConeCohomology

/-! ### Self-maps of homotopy spheres -/

section Spheres

/-- The trivial representation of the trivial group on `ℝᵏ`. -/
abbrev trivialRep (k : ℕ) :
    PUnit.{1} →* (EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) :=
  1

/-- A self-map of the unit sphere as a map for the trivial group. -/
def modelMap {k : ℕ} (f : C(Model k, Model k)) :
    GMap PUnit.{1} (RepSphere (trivialRep k)) (RepSphere (trivialRep k)) :=
  ⟨⟨f.toFun, f.continuous⟩, fun _ _ => rfl⟩

/-- The spheres of dimension at least two are stable homotopy representations of the trivial
group. -/
theorem isStable_model {k : ℕ} (hk : 3 ≤ k) :
    HomotopyRep.IsStable (RepSphere (trivialRep k)) (RepSphere.dim (trivialRep k)) ∧
      ∀ H, RepSphere.dim (trivialRep k) H = k := by
  have hd (H) : RepSphere.dim (trivialRep k) H = k := by
    have h : RepSphere.fixedSpace (trivialRep k) H = ⊤ := eq_top_iff.mpr fun v _ g _ => rfl
    rw [RepSphere.dim, h, finrank_top, finrank_euclideanSpace_fin]
  refine ⟨HomotopyRep.IsLarge.isStable ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1,
    fun _ => EuclideanSpace.single ⟨1, by omega⟩ 1, ?_, fun _ => rfl,
    fun H => ⟨?_, ?_, fun g => ?_⟩⟩,
    fun H => (hd H).symm ▸ hk, fun H L h => ?_⟩, hd⟩
  · rw [PiLp.norm_single, norm_one]
  · rw [PiLp.norm_single, norm_one]
  · rw [EuclideanSpace.inner_single_left, PiLp.single_apply, ite_eq_right (by simp), mul_zero]
  · exact iff_of_true rfl (Subsingleton.elim 1 g ▸ H.one_mem)
  · exact (h.ne (Subsingleton.elim _ _)).elim

variable {A : Type} [TopologicalSpace A] {k : ℕ}

/-- The degree on the model as a value of the degree function of the trivial group. -/
theorem selfDegree_model (hk : 3 ≤ k) (f : C(Model k, Model k)) (H : Subgroup PUnit.{1}) :
    HomotopyRep.selfDegree (RepSphere.dim (trivialRep k)) (modelMap f) H = degree k f := by
  rw [HomotopyRep.selfDegree, (isStable_model hk).2]
  let e : fixedPoints H (RepSphere (trivialRep k)) ≃ₜ Model k :=
    { toFun := fun x => x.1
      invFun := fun x => ⟨x, fun _ => rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  exact degree_conj k e.toHomotopyEquiv _ _ (ContinuousMap.Homotopic.refl _)

/-- **Self-maps of homotopy spheres are determined by the degree.** -/
theorem homotopic_of_degree_eq (hA : HasIndex A k) (hk : 3 ≤ k) {f g : C(A, A)}
    (h : degree k f = degree k g) : f.Homotopic g := by
  obtain ⟨e⟩ := hA
  let c (f : C(A, A)) : C(Model k, Model k) := e.toFun.comp (f.comp e.invFun)
  have hc (f : C(A, A)) : degree k f = degree k (c f) := by
    refine degree_conj k e _ _ ?_
    have h1 := (ContinuousMap.Homotopic.refl (e.toFun.comp f)).comp e.left_inv
    exact h1.symm
  have hcc (f : C(A, A)) : (e.invFun.comp ((c f).comp e.toFun)).Homotopic f :=
    e.left_inv.comp ((ContinuousMap.Homotopic.refl f).comp e.left_inv)
  have hs := isStable_model hk
  obtain ⟨o⟩ := HomotopyRep.exists_repOrientation' hs.1.toGeometric
  have h1 := HomotopyRep.isGHomotopic_of_degreeFunction_eq hs.1 hs.1.toGeometric o o
    (f₀ := modelMap (c f)) (f₁ := modelMap (c g)) fun H => by
      have hi (H : Subgroup PUnit.{1}) := hs.1.spheres H (isClosed_discrete _)
      rw [HomotopyRep.degreeFunction_self hi, HomotopyRep.degreeFunction_self hi,
        selfDegree_model hk, selfDegree_model hk, ← hc, ← hc, h]
  obtain ⟨F, -, hF₀, hF₁⟩ := h1
  have h2 : (c f).Homotopic (c g) := ⟨⟨F, hF₀, hF₁⟩⟩
  exact (hcc f).symm.trans (((ContinuousMap.Homotopic.refl e.invFun).comp
    (h2.comp (ContinuousMap.Homotopic.refl e.toFun))).trans (hcc g))

/-- **Every integer is the degree of a self-map** of a homotopy sphere. -/
theorem exists_degree_eq (hA : HasIndex A k) (hk : 3 ≤ k) (z : ℤ) :
    ∃ f : C(A, A), degree k f = z := by
  obtain ⟨e⟩ := hA
  obtain ⟨f, hf⟩ := (isStable_model hk).1.realize z
  let f' : C(Model k, Model k) := ⟨f.1.toFun, f.1.continuous⟩
  refine ⟨e.invFun.comp (f'.comp e.toFun), ?_⟩
  have h1 : degree k f' = z := by
    rw [← selfDegree_model hk f' ⊤]
    exact (hf ⊤).trans (map_intCast _ z)
  rw [← h1]
  exact degree_conj k e _ _ (e.right_inv.comp (ContinuousMap.Homotopic.refl _))

end Spheres

namespace TorusRep

section Uniqueness

universe u v

variable {T : Type v} {X : Type u} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]
  [CompactSpace T] [TopologicalSpace X] [MulAction T X] [ContinuousSMul T X] [T2Space X]
  {Z : Type*} [TopologicalSpace Z] [MulAction T Z] [ContinuousSMul T Z] {m k : ℕ}
  {χ : Fin m → T →ₜ* Circle} {d dZ : Subgroup T → ℕ}

/-- **Maps on the join with a trivial sphere** are determined up to `T`-homotopy by their
restriction to the stationary set. -/
theorem join_isGHomotopic_of_trivial (e : T ≃ₜ* (Fin k → Circle)) (hχ : ∀ i g, χ i g = 1)
    (hX : HomotopyRep.Geometric X d) (hZ : HomotopyRep.HasDimensions Z dZ)
    (hdZ : ∀ L : Subgroup T, IsClosed (L : Set T) → dZ L = d L + 2 * count χ L)
    (F₀ F₁ : GMap T (PairJoin X (PolySphere χ)) Z)
    (l : C(I × fixedPoints T (PairJoin X (PolySphere χ)), Z)) (hl : ∀ (g : T) p, g • l p = l p)
    (hl₀ : ∀ x, l (0, x) = F₀.1 x) (hl₁ : ∀ x, l (1, x) = F₁.1 x) :
    IsGHomotopic T F₀.1 F₁.1 := by
  classical
  have hw (g : T) (w : Poly χ) : g • w = w := funext fun i => Subtype.ext (by
    change (χ i g : ℂ) * (w i).1 = (w i).1
    rw [hχ, Circle.coe_one, one_mul])
  have hfix (w : Poly χ) {x : X} (hx : x ∈ fixedPoints T X) :
      joinMap χ X (w, x) ∈ fixedPoints T (PairJoin X (PolySphere χ)) := fun g => by
    rw [← joinMap_smul]
    exact congrArg _ (Prod.ext (hw g w) (hx g))
  have hsph (w : PolySphere χ) :
      sphereIncl χ X w ∈ fixedPoints T (PairJoin X (PolySphere χ)) := fun g => by
    rw [← sphereIncl_smul]
    exact congrArg _ (Subtype.ext (hw g w.1))
  let s : C(I × PolySphere χ, Z) := l.comp ⟨fun p => (p.1, ⟨sphereIncl χ X p.2, hsph p.2⟩),
    continuous_fst.prodMk (((sphereIncl χ X).continuous.comp continuous_snd).subtype_mk _)⟩
  have hs (g : T) (t : I) (w : PolySphere χ) : s (t, g • w) = g • s (t, w) := by
    rw [show g • w = w from Subtype.ext (hw g w.1)]
    exact (hl g _).symm
  let base : Set ((Triv I × Poly χ) × X) := {p | p.1.1 = (0 : I) ∨ p.1.1 = (1 : I) ∨
    (∃ i, size p.1.2 i = 1) ∨ p.2 ∈ fixedPoints T X}
  let b : (Triv I × Poly χ) × X → Z := fun p =>
    if p.1.1 = (0 : I) then F₀.1 (joinMap χ X (p.1.2, p.2)) else
    if p.1.1 = (1 : I) then F₁.1 (joinMap χ X (p.1.2, p.2)) else
    if h : ∃ i, size p.1.2 i = 1 then s (p.1.1, ⟨p.1.2, h⟩) else
    if h : p.2 ∈ fixedPoints T X then l (p.1.1, ⟨joinMap χ X (p.1.2, p.2), hfix p.1.2 h⟩)
    else F₀.1 (joinMap χ X (p.1.2, p.2))
  have hb₀ (p : (Triv I × Poly χ) × X) (h : p.1.1 = (0 : I)) :
      b p = F₀.1 (joinMap χ X (p.1.2, p.2)) := ite_eq_left h
  have hb₁ (p : (Triv I × Poly χ) × X) (h : p.1.1 = (1 : I)) :
      b p = F₁.1 (joinMap χ X (p.1.2, p.2)) :=
    (ite_eq_right (h ▸ (one_ne_zero : (1 : I) ≠ 0))).trans (ite_eq_left h)
  have hs₀ (w : PolySphere χ) : s (0, w) = F₀.1 (sphereIncl χ X w) := hl₀ _
  have hs₁ (w : PolySphere χ) : s (1, w) = F₁.1 (sphereIncl χ X w) := hl₁ _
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
  have hb₃ (p : (Triv I × Poly χ) × X) (h : p.2 ∈ fixedPoints T X) :
      b p = l (p.1.1, ⟨joinMap χ X (p.1.2, p.2), hfix p.1.2 h⟩) := by
    obtain ⟨⟨t, w⟩, x⟩ := p
    by_cases h₂ : ∃ i, size w i = 1
    · refine (hb₂ _ h₂).trans (congrArg l (Prod.ext rfl (Subtype.ext ?_)))
      exact (joinMap_sphere ⟨w, h₂⟩ x).symm
    by_cases h₀ : t = (0 : I)
    · subst h₀
      exact (hb₀ _ rfl).trans (hl₀ ⟨_, hfix w h⟩).symm
    by_cases h₁ : t = (1 : I)
    · subst h₁
      exact (hb₁ _ rfl).trans (hl₁ ⟨_, hfix w h⟩).symm
    exact (ite_eq_right h₀).trans ((ite_eq_right h₁).trans
      ((dite_eq_right h₂).trans (dite_eq_left h)))
  have hpr : Continuous fun p : (Triv I × Poly χ) × X => (p.1.2, p.2) :=
    (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have c₀ : IsClosed {p : (Triv I × Poly χ) × X | p.1.1 = (0 : I)} :=
    isClosed_singleton.preimage (continuous_fst.comp continuous_fst)
  have c₁ : IsClosed {p : (Triv I × Poly χ) × X | p.1.1 = (1 : I)} :=
    isClosed_singleton.preimage (continuous_fst.comp continuous_fst)
  have c₂ : IsClosed {p : (Triv I × Poly χ) × X | ∃ i, size p.1.2 i = 1} :=
    (isClosed_polySphere χ).preimage (continuous_snd.comp continuous_fst)
  have c₃ : IsClosed {p : (Triv I × Poly χ) × X | p.2 ∈ fixedPoints T X} :=
    isClosed_stationary.preimage continuous_snd
  have hbc : ContinuousOn b base := by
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
    have k₃ : ContinuousOn b {p | p.2 ∈ fixedPoints T X} := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.congr (f := fun p : {p : (Triv I × Poly χ) × X | p.2 ∈ fixedPoints T X} =>
        l (p.1.1.1, ⟨joinMap χ X (p.1.1.2, p.1.2), hfix p.1.1.2 p.2⟩)) ?_
          fun p => (hb₃ p.1 p.2).symm
      exact l.continuous.comp ((continuous_fst.comp (continuous_fst.comp
        continuous_subtype_val)).prodMk
          (((joinMap χ X).continuous.comp (hpr.comp continuous_subtype_val)).subtype_mk _))
    exact k₀.union_of_isClosed (k₁.union_of_isClosed (k₂.union_of_isClosed k₃ c₂ c₃) c₁
      (c₂.union c₃)) c₀ (c₁.union (c₂.union c₃))
  have hbG (g : T) (p : (Triv I × Poly χ) × X) (hp : p ∈ base) : b (g • p) = g • b p := by
    rcases hp with hp | hp | hp | hp
    · rw [hb₀ p hp, hb₀ (g • p) hp, ← F₀.2 g, ← joinMap_smul]
      rfl
    · rw [hb₁ p hp, hb₁ (g • p) hp, ← F₁.2 g, ← joinMap_smul]
      rfl
    · have hp' : ∃ i, size (g • p).1.2 i = 1 := hp.imp fun i hi => (size_smul g _ i).trans hi
      rw [hb₂ p hp, hb₂ _ hp']
      exact hs g _ ⟨p.1.2, hp⟩
    · have hp' : (g • p) = p := Prod.ext (Prod.ext rfl (hw g _)) (hp g)
      rw [hp', hb₃ p hp, hl]
  obtain ⟨K, -⟩ := hX.bounded
  obtain ⟨F, hF, hFb⟩ := K.exists_extend_equivariant (f := b) (E := base)
    (c₀.union (c₁.union (c₂.union c₃))) (fun g p hp => by
      rcases hp with hp | hp | hp | hp
      · exact .inl hp
      · exact .inr (.inl hp)
      · exact .inr (.inr (.inl (hp.imp fun i hi => (size_smul g _ i).trans hi)))
      · exact .inr (.inr (.inr (by rw [show (g • p).2 = p.2 from hp g]; exact hp))))
    (fun _ _ h => h.elim) hbc hbG fun n j => by
      have hc := (K.cells n).isClosed_isotropy j
      by_cases hj : K.isotropy n j = ⊤
      · intro f hf hfG
        have hall : cellProblem base (K.charMap n j) = univ := eq_univ_of_forall fun p =>
          .inr (.inr (.inr (.inr fun g => (K.cells n).smul_charMap j g (by
            change g ∈ K.isotropy n j
            rw [hj]; trivial) p.1)))
        rw [hall] at hf hfG
        exact ⟨⟨f, continuousOn_univ.mp hf⟩, fun h hh p => hfG h hh p trivial, fun _ _ => rfl⟩
      · refine (extends_polydisc χ (n + 1) hc fun L hL hLH p hp =>
          diskExtension_of_hasIndex (hZ L hL) ?_).congr (cellHomeomorph n χ) (fun g p => rfl)
            fun p => ?_
        · have h1 := cell_succ_lt K e hX.dimension n j hj
          have h2 := dimension_antitone hX.dimension hc hL hLH
          have h3 := hdZ L hL
          change n + 1 < d ((K.cells n).isotropy j) at h1
          omega
        · have hb := cellHomeomorph_boundary (χ := χ) n p
          change ((cellHomeomorph n χ p).1 ∈ CubeDisk.boundary n ∨
            (cellHomeomorph n χ p).2.1 = (0 : I) ∨ (cellHomeomorph n χ p).2.1 = (1 : I) ∨
              (∃ i, size p.2 i = 1) ∨ _) ↔ (p.1 ∈ CubeDisk.boundary (n + 1) ∨ ∃ i, size p.2 i = 1)
          by_cases hu : (cellHomeomorph n χ p).1 ∈ CubeDisk.boundary n
          · exact iff_of_true (.inl hu) (.inl (hb.mpr (.inr (.inr hu))))
          · have h2 : ¬ K.charMap n j (cellHomeomorph n χ p).1 ∈ fixedPoints T X := fun h =>
              hj ((stationary_iff K n j _ hu).mp h)
            rw [hb]
            tauto
  obtain ⟨F', hF', -, hF'e⟩ := exists_join_family (χ := χ) (X := X)
    ⟨fun p => F ((p.1, p.2.1), p.2.2), F.continuous.comp ((continuous_fst.prodMk
      (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))⟩ s
    (fun t w x => (hFb ((t, w.1), x) (.inr (.inr (.inl w.2)))).trans (hb₂ ((t, w.1), x) w.2))
    (fun g t p => hF g ((t, p.1), p.2)) hs
  have h₀ (p) : F' (0, p) = F₀.1 (clampOne p) := hF'e 0 F₀.1
    (fun p => (hFb ((_, p.1), p.2) (.inl rfl)).trans (hb₀ ((_, p.1), p.2) rfl)) hs₀ p
  have h₁ (p) : F' (1, p) = F₁.1 (clampOne p) := hF'e 1 F₁.1
    (fun p => (hFb ((_, p.1), p.2) (.inr (.inl rfl))).trans (hb₁ ((_, p.1), p.2) rfl)) hs₁ p
  exact ((comp_clamp F₀).trans (IsGHomotopic.trans ⟨F', hF', h₀, h₁⟩ (comp_clamp F₁).symm))

end Uniqueness

section Degrees

open HomotopyRep

variable {T X Y : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
  [TopologicalSpace X] [MulAction T X] [TopologicalSpace Y] [MulAction T Y] {d : Subgroup T → ℕ}
  {k : ℕ}

omit [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T] in
/-- The degrees of the join of two self-maps are the products of the degrees. -/
theorem selfDegree_gmap {W : Type} [TopologicalSpace W] [MulAction T W] {d' : Subgroup T → ℕ}
    (f : GMap T X X) (g : GMap T W W) {H : Subgroup T} (hX : HasIndex (fixedPoints H X) (d H))
    (hW : HasIndex (fixedPoints H W) (d' H)) :
    selfDegree (d + d') (PairJoin.gmap f g) H = selfDegree d f H * selfDegree d' g H := by
  rw [selfDegree, selfDegree, selfDegree, ← degree_map hX hW]
  exact degree_conj _ (PairJoin.fixed H).toHomotopyEquiv _ _ (ContinuousMap.Homotopic.refl _)

omit [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T] in
/-- The degrees are invariant under equivariant homotopies. -/
theorem selfDegree_congr {f g : GMap T X X} (h : IsGHomotopic T f.1 g.1) (H : Subgroup T) :
    selfDegree d f H = selfDegree d g H := degree_homotopic _ (h.fixed H)

/-- **Self-maps of homotopy representations of a torus** have the same degree on all fixed sets. -/
theorem selfDegree_eq_top (e : T ≃ₜ* (Fin k → Circle)) (hX : Geometric X d) (f : GMap T X X)
    {H : Subgroup T} (hH : IsClosed (H : Set T)) : selfDegree d f H = selfDegree d f ⊤ := by
  have := hX.continuous
  have := t2Space_of_generalized hX.toGeneralized
  let χ : Fin 2 → T →ₜ* Circle := fun _ => 1
  let W := PolySphere χ
  let dW : Subgroup T → ℕ := fun L => 2 * count χ L
  have hdW (L : Subgroup T) : dW L = 4 := by
    have h : count χ L = 2 := by
      refine (Finset.sum_congr rfl fun i _ => ite_eq_left fun g _ => rfl).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    change 2 * count χ L = 4
    rw [h]
  have hW : HasDimensions W dW := hasDimensions_polySphere χ
  have htriv (g : T) (w : W) : g • w = w := Subtype.ext (funext fun i => Subtype.ext (one_mul _))
  let i (L : Subgroup T) : fixedPoints L W ≃ₜ W :=
    { toFun := fun x => x.1
      invFun := fun x => ⟨x, fun g => htriv g.1 x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  have hW4 : HasIndex W 4 := by
    obtain ⟨a⟩ := hW ⊤ isClosed_univ
    rw [hdW] at a
    exact ⟨(i ⊤).symm.toHomotopyEquiv.trans a⟩
  obtain ⟨z, hz⟩ := exists_degree_eq hW4 (by norm_num) (selfDegree d f ⊤)
  let z' : GMap T W W := ⟨z, fun g w => by rw [htriv, htriv]⟩
  have hz' (L : Subgroup T) : selfDegree dW z' L = selfDegree d f ⊤ := by
    rw [← hz, selfDegree, hdW]
    exact degree_conj 4 (i L).toHomotopyEquiv _ _ (ContinuousMap.Homotopic.refl _)
  let F₀ : GMap T (PairJoin X W) (PairJoin X W) := PairJoin.gmap f GMap.id
  let F₁ : GMap T (PairJoin X W) (PairJoin X W) := PairJoin.gmap GMap.id z'
  have hF₀ (L : Subgroup T) (hL : IsClosed (L : Set T)) :
      selfDegree (d + dW) F₀ L = selfDegree d f L := by
    rw [selfDegree_gmap _ _ (hX.spheres L hL) (hW L hL), selfDegree_id, mul_one]
  have hF₁ (L : Subgroup T) (hL : IsClosed (L : Set T)) :
      selfDegree (d + dW) F₁ L = selfDegree d f ⊤ := by
    rw [selfDegree_gmap _ _ (hX.spheres L hL) (hW L hL), selfDegree_id, one_mul, hz']
  have hs : HasDimensions (PairJoin X W) (d + dW) := hX.spheres.join hW
  have htop : (fixedPointsMap F₀.1 F₀.2 ⊤).Homotopic (fixedPointsMap F₁.1 F₁.2 ⊤) :=
    homotopic_of_degree_eq (hs ⊤ isClosed_univ)
      (by change 3 ≤ d ⊤ + dW ⊤; rw [hdW]; omega)
      ((hF₀ ⊤ isClosed_univ).trans (hF₁ ⊤ isClosed_univ).symm)
  obtain ⟨l⟩ := htop
  let j : C(fixedPoints T (PairJoin X W), fixedPoints (⊤ : Subgroup T) (PairJoin X W)) :=
    ⟨fun x => ⟨x.1, fun g => x.2 g.1⟩, continuous_subtype_val.subtype_mk _⟩
  have key : IsGHomotopic T F₀.1 F₁.1 :=
    join_isGHomotopic_of_trivial e (χ := χ) (fun _ _ => rfl) hX hs (fun _ _ => rfl) F₀ F₁
      ⟨fun p => (l (p.1, j p.2)).1, continuous_subtype_val.comp
        (l.continuous.comp (continuous_fst.prodMk (j.continuous.comp continuous_snd)))⟩
      (fun g p => (l (p.1, j p.2)).2 ⟨g, trivial⟩)
      (fun x => congrArg Subtype.val (l.apply_zero (j x)))
      fun x => congrArg Subtype.val (l.apply_one (j x))
  rw [← hF₀ H hH, ← hF₁ H hH]
  exact selfDegree_congr key H

/-- **Degrees of maps between homotopy representations of a torus.** If `X` and `Y` have the same
dimension function, the degrees of `f^H` and `f^T` agree up to sign, for all closed subgroups `H`
(T. tom Dieck, *Transformation Groups*, II (10.18)). -/
theorem associated_degreeFunction_top (e : T ≃ₜ* (Fin k → Circle)) (hX : Geometric X d)
    (hY : Geometric Y d) (oX : RepOrientation X d) (oY : RepOrientation Y d) (f : GMap T X Y)
    {H : Subgroup T} (hH : IsClosed (H : Set T)) :
    Associated (degreeFunction oX oY f H) (degreeFunction oX oY f ⊤) := by
  obtain ⟨u, v, huv, hvu⟩ := gHomotopyEquivalent_of_dimensions e hX hY fun _ _ => rfl
  have hu (L : Subgroup T) : IsUnit (degreeFunction oY oX v L) := by
    refine IsUnit.of_mul_eq_one (degreeFunction oX oY u L) ?_
    rw [← degreeFunction_comp, degreeFunction_congr oX oX (f' := GMap.id) huv, degreeFunction_id]
  have key (L : Subgroup T) (hL : IsClosed (L : Set T)) :
      Associated (degreeFunction oX oY f L) (selfDegree d (v.comp f) L) := by
    have h : degreeFunction oX oX (v.comp f) L = selfDegree d (v.comp f) L := by
      rcases Nat.eq_zero_or_eq_succ_pred (d L) with h | h
      · have he := (hX.spheres L hL).zero_iff.mp h
        rw [degreeFunction_of_eq_zero _ _ _ h, selfDegree,
          show fixedPointsMap (v.comp f).1 (v.comp f).2 L = .id _ from
            ContinuousMap.ext fun x => (he.false x).elim, degree_id]
      · rw [degreeFunction_eq _ _ _ h, coneDegree_self (h ▸ hX.spheres L hL), selfDegree, h]
        rfl
    rw [← h, degreeFunction_comp oX oY oX]
    exact (associated_unit_mul_left _ _ (hu L)).symm
  have h1 := key H hH
  rw [selfDegree_eq_top e hX _ hH] at h1
  exact h1.trans (key ⊤ isClosed_univ).symm

end Degrees

end TorusRep

end TopComb
