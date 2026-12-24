module

public import TopComb.EquivariantHomotopy.LocalizationLie.Exhaustion
public import TopComb.EquivariantHomotopy.LocalizationLie.LocalAction
public import TopComb.EquivariantHomotopy.LocalizationLie.OrbitGauge

/-!
# The Euler classes act by isomorphisms on homology with families, for compact Lie groups

Let `S` be a class of continuous complex representations of the compact Lie group `G`, closed under
direct sums, and let `E = (E₁, E₂)` be a pair of classifying spaces for the family `𝔉_∞` of all
subgroups and the family `𝔉_S` of the isotropy groups on the unit spheres of the representations of
`S` (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III.(3.11), p. 194). For each `V` in
`S` the zero section `E ∧ X → S^V ∧ E ∧ X` has a left inverse up to homotopy
(`TopComb.IsFamilyPair.exists_retraction_zeroSection_of_isLieGroup`), so that multiplication by the
Euler class of `V` is an isomorphism on `h_*(E ∧ X)`
(`TopComb.StableHomologyTheoryOver.bijective_euler_relSmash`).

The proof is that of `TopComb.EquivariantHomotopy.LocalizationFamilies.LocalPairs` for finite
groups; the invariant norm on `V` is the maximum of the numbers `‖g v‖` instead of their sum.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval TauCeti OnePoint

universe u v w

namespace TopComb

open PointedGSpace AdmissibleReps StableHomologyTheoryOver

/-! ### Maps of `V × E` to `E` -/

section Retraction

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  {S : AddSubmonoid (ComplexRepClass G)} {E : GTopPair G} (V : ComplexRep G) [ContinuousSMul G V]

/-- The pair `(V × E₁, V × E₂ ∪ {‖v‖ ≥ 1} × E₁)`, where `‖v‖` is the invariant norm `orbitGauge`. -/
def gaugePair (E : GTopPair G) (V : ComplexRep G) [ContinuousSMul G V] : GTopPair G :=
  { carrier := E.carrier × V
    sub :=
      { carrier := {p | p.1 ∈ E.sub ∨ 1 ≤ V.orbitGauge p.2}
        smul_mem' := fun g p hp ↦ hp.imp (E.sub.smul_mem g) fun h ↦ by
          rwa [Prod.smul_snd, V.orbitGauge_smul] } }

/-- The two coordinates of a point of the pair. -/
def gaugePairEquiv : (gaugePair E V).carrier ≃ₜ E.carrier × V := .refl _

/-- The first coordinate is continuous. -/
theorem continuous_gaugePair_fst : Continuous fun p : (gaugePair E V).carrier ↦
    (gaugePairEquiv V p).1 := continuous_fst

/-- The second coordinate is continuous. -/
theorem continuous_gaugePair_snd : Continuous fun p : (gaugePair E V).carrier ↦
    (gaugePairEquiv V p).2 := continuous_snd

/-- The points of the subspace of the pair. -/
theorem mem_gaugePair_sub (e : E.carrier) (v : V) :
    (gaugePairEquiv V).symm (e, v) ∈ (gaugePair E V).sub ↔ e ∈ E.sub ∨ 1 ≤ V.orbitGauge v := .rfl

/-- The subspace of the pair is a halo retract. -/
theorem isGHaloRetract_gaugePair (hE : IsGHaloRetract E.sub) :
    IsGHaloRetract (gaugePair E V).sub := by
  obtain ⟨u, R, hu, hu0, hRG, hR0, hRA, hR1⟩ := hE
  have hg : Continuous fun p : E.carrier × V ↦ V.orbitGauge p.2 := V.continuous_orbitGauge.comp
    continuous_snd
  have hu' : Continuous fun p : E.carrier × V ↦
      min (max 0 (u p.1)) (max 0 (2 - 2 * V.orbitGauge p.2)) :=
    (continuous_const.max (u.continuous.comp continuous_fst)).min
      (continuous_const.max (continuous_const.sub (continuous_const.mul hg)))
  have hR : Continuous fun p : I × (E.carrier × V) ↦
      ((R (p.1, p.2.1), (1 + (p.1 : ℝ)) • p.2.2) : E.carrier × V) :=
    (R.continuous.comp (by fun_prop)).prodMk (by fun_prop)
  refine ⟨⟨fun p : (gaugePair E V).carrier ↦ min (max 0 (u (gaugePairEquiv V p).1))
      (max 0 (2 - 2 * V.orbitGauge (gaugePairEquiv V p).2)), hu'⟩,
    ⟨fun p : I × (gaugePair E V).carrier ↦ (gaugePairEquiv V).symm
      (R (p.1, (gaugePairEquiv V p.2).1),
      (1 + (p.1 : ℝ)) • (gaugePairEquiv V p.2).2), hR⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro g ⟨e, v⟩
    change min (max 0 (u (g • e))) (max 0 (2 - 2 * V.orbitGauge (g • v))) = _
    rw [hu, V.orbitGauge_smul]
    rfl
  · rintro ⟨e, v⟩ (h | h)
    · change min (max 0 (u e)) (max 0 (2 - 2 * V.orbitGauge v)) = 0
      rw [hu0 e h, max_self, min_eq_left (le_max_left _ _)]
    · change min (max 0 (u e)) (max 0 (2 - 2 * V.orbitGauge v)) = 0
      have h : 1 ≤ V.orbitGauge v := h
      rw [max_eq_left (by linarith : 2 - 2 * V.orbitGauge v ≤ 0), min_eq_right (le_max_left _ _)]
  · rintro t g ⟨e, v⟩
    exact Prod.ext (hRG t g e) (smul_comm g (1 + (t : ℝ)) v).symm
  · rintro ⟨e, v⟩
    refine Prod.ext (hR0 e) ?_
    change (1 + ((0 : I) : ℝ)) • v = v
    rw [Icc.coe_zero, add_zero, one_smul]
  · rintro t ⟨e, v⟩ (h | h)
    · exact Or.inl (hRA t e h)
    · refine Or.inr ?_
      have h : 1 ≤ V.orbitGauge v := h
      change 1 ≤ V.orbitGauge ((1 + (t : ℝ)) • v)
      have ht := t.2.1
      rw [V.orbitGauge_real_smul, abs_of_nonneg (by linarith)]
      nlinarith
  · rintro ⟨e, v⟩ h
    rcases min_lt_iff.1 h with h | h
    · exact Or.inl (hR1 e (lt_of_le_of_lt (le_max_right _ _) h))
    · refine Or.inr ?_
      have h : 2 - 2 * V.orbitGauge v < 1 := lt_of_le_of_lt (le_max_right _ _) h
      change 1 ≤ V.orbitGauge ((1 + ((1 : I) : ℝ)) • v)
      rw [V.orbitGauge_real_smul, Icc.coe_one, abs_of_nonneg (by norm_num)]
      linarith

/-- The subspace of the pair is `𝔉_S`-numerable, if `V` belongs to `S` and `E₂` is
`𝔉_S`-numerable. -/
theorem isFamilyNumerable_gaugePair [IsTopologicalGroup G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hV : ComplexRepClass.mk V ∈ S)
      (hE : IsGHaloRetract E.sub)
    (hE2 : IsFamilyNumerable (eulerFamily S) E.sub) :
    IsFamilyNumerable (eulerFamily S) (gaugePair E V).sub := by
  obtain ⟨u, R, hu, hu0, hRG, hR0, hRA, hR1⟩ := hE
  -- the functions `a = max(0, 2 ‖v‖ - 1)` and `b = max(0, 1 - 2 u)`
  let a : (gaugePair E V).sub → ℝ := fun p ↦ max 0 (2 * V.orbitGauge (gaugePairEquiv V p.1).2 - 1)
  let b : (gaugePair E V).sub → ℝ := fun p ↦ max 0 (1 - 2 * u (gaugePairEquiv V p.1).1)
  have h1 : Continuous fun p : (gaugePair E V).sub ↦ ((gaugePairEquiv V p.1).1 : E.carrier) :=
    (continuous_gaugePair_fst V).comp continuous_subtype_val
  have h2 : Continuous fun p : (gaugePair E V).sub ↦ ((gaugePairEquiv V p.1).2 : V) :=
    (continuous_gaugePair_snd V).comp continuous_subtype_val
  have ha : Continuous a := continuous_const.max ((continuous_const.mul
    (V.continuous_orbitGauge.comp h2)).sub continuous_const)
  have hb : Continuous b := continuous_const.max (continuous_const.sub (continuous_const.mul
    (u.continuous.comp h1)))
  have ha0 : ∀ p, 0 ≤ a p := fun p ↦ le_max_left _ _
  have hb0 : ∀ p, 0 ≤ b p := fun p ↦ le_max_left _ _
  have hab : ∀ p, 0 < a p + b p := fun p ↦ by
    rcases p.2 with h | h
    · have h3 : b p = 1 := by
        change max 0 (1 - 2 * u (gaugePairEquiv V p.1).1) = 1
        rw [show u (gaugePairEquiv V p.1).1 = 0 from hu0 _ h]
        norm_num
      linarith [ha0 p]
    · have h : 1 ≤ V.orbitGauge (gaugePairEquiv V p.1).2 := h
      have h3 : 1 ≤ a p := le_max_of_le_right (by linarith)
      linarith [hb0 p]
  have haG : ∀ (g : G) p, a (g • p) = a p := fun g p ↦
    congrArg (fun r ↦ max 0 (2 * r - 1)) (V.orbitGauge_smul g (gaugePairEquiv V p.1).2)
  have hbG : ∀ (g : G) p, b (g • p) = b p := fun g p ↦
    congrArg (fun r ↦ max 0 (1 - 2 * r)) (hu g (gaugePairEquiv V p.1).1)
  let w : Bool → C((gaugePair E V).sub, ℝ) := fun i ↦
    ⟨fun p ↦ cond i (a p) (b p) / (a p + b p), by
      cases i
      · exact hb.div (ha.add hb) fun p ↦ (hab p).ne'
      · exact ha.div (ha.add hb) fun p ↦ (hab p).ne'⟩
  have hwG : ∀ i (g : G) p, w i (g • p) = w i p := fun i g p ↦ by
    change cond i (a (g • p)) (b (g • p)) / (a (g • p) + b (g • p)) = _
    rw [haG, hbG]
    rfl
  have hpos : ∀ i p, 0 < w i p → 0 < cond i (a p) (b p) := fun i p h ↦ by
    by_contra h'
    exact not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h') (hab p).le) h
  refine .of_posSet w (fun i p ↦ div_nonneg ?_ (hab p).le) (fun p ↦ ?_) hwG fun i ↦ ?_
  · cases i
    exacts [hb0 p, ha0 p]
  · convert hasSum_fintype (fun i ↦ w i p) using 1
    rw [Fintype.sum_bool]
    change 1 = a p / (a p + b p) + b p / (a p + b p)
    rw [← add_div, div_self (hab p).ne']
  · cases i
    · -- where `b > 0` the homotopy ends in `E₂`
      have h3 : ∀ p : posSet (w false) (hwG false),
          R (1, (gaugePairEquiv V p.1.1).1) ∈ E.sub := fun p ↦ by
        have h4 : 0 < max 0 (1 - 2 * u (gaugePairEquiv V p.1.1).1) := hpos false p.1 p.2
        refine hR1 _ ?_
        rcases lt_max_iff.1 h4 with h4 | h4
        · exact absurd h4 (lt_irrefl _)
        · linarith
      exact hE2.comap ⟨⟨fun p ↦ ⟨R (1, (gaugePairEquiv V p.1.1).1), h3 p⟩, (R.continuous.comp
        (continuous_const.prodMk (h1.comp continuous_subtype_val))).subtype_mk _⟩, fun g p ↦
          Subtype.ext (hRG 1 g (gaugePairEquiv V p.1.1).1)⟩
    · -- where `a > 0` the vector `v` is not zero
      have h3 : ∀ p : posSet (w true) (hwG true),
          (gaugePairEquiv V p.1.1).2 ≠ (0 : V) := fun p h0 ↦ by
        have h4 : 0 < max 0 (2 * V.orbitGauge (gaugePairEquiv V p.1.1).2 - 1) := hpos true p.1 p.2
        rw [h0, V.orbitGauge_zero] at h4
        norm_num at h4
      exact (V.isFamilyNumerable_nonzero_of_isLieGroup hG hV).comap
        ⟨⟨fun p ↦ ⟨(gaugePairEquiv V p.1.1).2, h3 p⟩,
        (h2.comp continuous_subtype_val).subtype_mk _⟩, fun g p ↦ rfl⟩

/-- There is a map of pairs `(V × E₁, V × E₂ ∪ {‖v‖ ≥ 1} × E₁) → (E₁, E₂)`. -/
theorem IsFamilyPair.nonempty_hom_gaugePair [IsTopologicalGroup G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hE : IsFamilyPair univ (eulerFamily S) E)
    (hV : ComplexRepClass.mk V ∈ S) : Nonempty (gaugePair E V ⟶ E) :=
  hE.nonempty_hom (hE.space.isFamilyNumerable.comap ⟨⟨fun p ↦ (gaugePairEquiv V p).1,
      continuous_gaugePair_fst V⟩, fun _ _ ↦ rfl⟩)
    (isFamilyNumerable_gaugePair V hG hV hE.halo hE.sub.isFamilyNumerable)
    (isGHaloRetract_gaugePair V hE.halo)

section Fun

variable {D : GTopPair G} {V} (m : gaugePair D V ⟶ E) (X : PointedGSpace.{u} G)

/-- The function `S^V × (D ∧ X) → E ∧ X`, `(v, d ∧ x) ↦ m(d, v) ∧ x`, given by a map of pairs `m`
from `(V × D₁, V × D₂ ∪ {‖v‖ ≥ 1} × D₁)` to `E`. It is constant for `v = ∞`. -/
def gaugePairFun : OnePoint V → relSmash D X → relSmash E X
  | ∞ => fun _ ↦ (relSmash E X).pt
  | (v : V) => AdjunctionSpace.desc
      ⟨fun p : D.carrier × X ↦ RelSmash.mk E X (m.toMap ((gaugePairEquiv V).symm (p.1, v))) p.2,
        (m.toMap.continuous.comp ((gaugePairEquiv V).symm.continuous.comp
          (continuous_fst.prodMk continuous_const))).relSmash_mk continuous_snd⟩
      (ContinuousMap.const _ (relSmash E X).pt) (fun a : relSmashSub D X ↦ a.2.elim
        (fun h ↦ RelSmash.mk_of_mem (m.mapsTo _ (.inl h)) _) fun h ↦
          (congrArg (RelSmash.mk E X _) h).trans (RelSmash.mk_pt _))

/-- The function is constant for `v = ∞`. -/
theorem gaugePairFun_infty (z : relSmash D X) : gaugePairFun m X ∞ z = (relSmash E X).pt := rfl

/-- The value `m(d, v) ∧ x` at `(v, d ∧ x)`. -/
theorem gaugePairFun_mk (v : V) (e : D.carrier) (x : X) :
    gaugePairFun m X v (RelSmash.mk D X e x) =
      RelSmash.mk E X (m.toMap ((gaugePairEquiv V).symm (e, v))) x := rfl

/-- The base point is mapped to the base point for each `v`. -/
theorem gaugePairFun_pt (v : OnePoint V) :
    gaugePairFun m X v (relSmash D X).pt = (relSmash E X).pt := by
  cases v <;> rfl

/-- The function is equivariant. -/
theorem gaugePairFun_smul (g : G) (v : OnePoint V) (z : relSmash D X) :
    gaugePairFun m X (g • v) (g • z) = g • gaugePairFun m X v z := by
  cases v with
  | infty => exact ((relSmash E X).smul_pt g).symm
  | coe v =>
    induction z using RelSmash.induction with
    | h e x =>
      change RelSmash.mk E X (m.toMap (g • (gaugePairEquiv V).symm (e, v))) (g • x) = _
      rw [m.toMap.map_smul]
      rfl
    | hpt => rw [(relSmash D X).smul_pt, gaugePairFun_pt, gaugePairFun_pt, (relSmash E X).smul_pt]

/-- The function is continuous. -/
theorem continuous_gaugePairFun :
    Continuous fun p : OnePoint V × relSmash D X ↦ gaugePairFun m X p.1 p.2 := by
  refine RelSmash.continuous_prod_iff.2 ⟨?_, continuous_const.congr fun v ↦
    (gaugePairFun_pt m X v).symm⟩
  refine continuous_iff_continuousAt.2 ?_
  rintro ⟨v, e, x⟩
  cases v with
  | infty =>
    -- near `∞` the function is constant
    have hK := V.isCompact_orbitGauge_le 1
    have hU : (((↑) '' {v : V | V.orbitGauge v ≤ 1} : Set (OnePoint V))ᶜ) ∈ 𝓝 (∞ : OnePoint V) :=
      (isOpen_compl_image_coe.2 ⟨isClosed_le V.continuous_orbitGauge continuous_const, hK⟩).mem_nhds
        (by simp)
    refine (continuousAt_const (y := (relSmash E X).pt)).congr ?_
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hU]
    rintro ⟨w, e', x'⟩ hw
    cases w with
    | infty => rfl
    | coe w =>
      have h1 : ¬ V.orbitGauge w ≤ 1 := fun h ↦ hw ⟨w, h, rfl⟩
      exact (RelSmash.mk_of_mem (m.mapsTo _ (.inr (not_le.1 h1).le)) _).symm
  | coe v =>
    have h1 : IsOpenEmbedding (Prod.map ((↑) : V → OnePoint V) (id : D.carrier × X → _)) :=
      isOpenEmbedding_coe.prodMap .id
    refine (h1.continuousAt_iff (x := (v, e, x))).1 (Continuous.continuousAt ?_)
    change Continuous fun p : V × (D.carrier × X) ↦
      RelSmash.mk E X (m.toMap ((gaugePairEquiv V).symm (p.2.1, p.1))) p.2.2
    exact (m.toMap.continuous.comp ((gaugePairEquiv V).symm.continuous.comp
      (by fun_prop))).relSmash_mk (by fun_prop)

/-- The pointed `G`-map `S^V ∧ D ∧ X → E ∧ X`, `v ∧ d ∧ x ↦ m(d, v) ∧ x`. -/
def gaugePairSmash : (suspension V).obj (relSmash D X) ⟶ relSmash E X :=
  Smash.desc onePoint_smul_infty (relSmash D X).smul_pt (relSmash E X).smul_pt (gaugePairFun m X)
    (continuous_gaugePairFun m X) (gaugePairFun_smul m X) (gaugePairFun_infty m X)
      (gaugePairFun_pt m X)

/-- The map of pairs `d ↦ m(d, 0)`. -/
def gaugePairZero : D ⟶ E where
  toMap := ⟨⟨fun e ↦ m.toMap ((gaugePairEquiv V).symm (e, 0)), m.toMap.continuous.comp
    ((gaugePairEquiv V).symm.continuous.comp (continuous_id.prodMk continuous_const))⟩, fun g e ↦
      (congrArg (fun v : V ↦ m.toMap ((gaugePairEquiv V).symm (g • e, v))) (smul_zero g).symm).trans
        (m.toMap.map_smul g ((gaugePairEquiv V).symm (e, 0)))⟩
  mapsTo _ he := m.mapsTo _ (.inl he)

/-- The composite with the zero section is induced by the map of pairs `d ↦ m(d, 0)`. -/
theorem zeroSection_comp_gaugePairSmash :
    zeroSection V (relSmash D X) ≫ gaugePairSmash m X = RelSmash.map (gaugePairZero m) (𝟙 X) :=
  RelSmash.hom_ext fun _ _ ↦ rfl

/-- The maps `S^V ∧ D ∧ X → E ∧ X` are compatible with maps of pairs `E → E'`. -/
theorem gaugePairSmash_comp_map {E' : GTopPair G} (f : E ⟶ E') :
    gaugePairSmash m X ≫ RelSmash.map f (𝟙 X) = gaugePairSmash (m ≫ f) X := by
  refine Smash.map_ext fun v z ↦ ?_
  cases v using OnePoint.rec with
  | infty => rfl
  | coe v => induction z using RelSmash.induction <;> rfl

/-- Homotopic maps of pairs `(V × D₁, V × D₂ ∪ {‖v‖ ≥ 1} × D₁) → E` induce homotopic maps
`S^V ∧ D ∧ X → E ∧ X`. -/
theorem homotopic_gaugePairSmash {m₀ m₁ : gaugePair D V ⟶ E} (h : GTopPair.GHomotopic m₀ m₁) :
    Homotopic (gaugePairSmash m₀ X) (gaugePairSmash m₁ X) := by
  have h1 := (Homotopic.rfl' (f := gaugePairSmash (𝟙 (gaugePair D V)) X)).comp
    (RelSmash.homotopic_map_left h X)
  rwa [gaugePairSmash_comp_map, gaugePairSmash_comp_map, Category.id_comp, Category.id_comp] at h1

end Fun

/-- **The zero section `E ∧ X → S^V ∧ E ∧ X` has a left inverse up to homotopy**, if `V` belongs to
`S` and `E` is a pair of classifying spaces for the families `𝔉_∞` and `𝔉_S`. -/
theorem IsFamilyPair.exists_retraction_zeroSection_of_isLieGroup [IsTopologicalGroup G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hE : IsFamilyPair univ (eulerFamily S) E) (hV : ComplexRepClass.mk V ∈ S)
      (X : PointedGSpace.{u} G) :
    ∃ r : (suspension V).obj (relSmash E X) ⟶ relSmash E X,
      Homotopic (zeroSection V (relSmash E X) ≫ r) (𝟙 _) := by
  obtain ⟨m⟩ := hE.nonempty_hom_gaugePair V hG hV
  refine ⟨gaugePairSmash m X, ?_⟩
  rw [zeroSection_comp_gaugePairSmash, ← RelSmash.map_id]
  exact RelSmash.homotopic_map_left (hE.gHomotopic hE.halo _ _) X

variable {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*}
  [AddCommGroup A] [DecidableEq A] (T : StableHomologyTheoryOver.{u, u, w} 𝒜 C A)
    (hC : IsFamilyStable C)

/-- **The Euler classes of the representations of `S` act on `h_*(E ∧ X)` by isomorphisms**, if `E`
is a pair of classifying spaces for the families `𝔉_∞` and `𝔉_S`. -/
theorem StableHomologyTheoryOver.bijective_euler_relSmash [IsTopologicalGroup G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hcof : IsGCofibration G (E.sub : Set E.carrier)) (hE : IsFamilyPair univ (eulerFamily S) E)
    (hV : V ∈ 𝒜) (hVS : ComplexRepClass.mk V ∈ S) (X : C.FullSubcategory) :
    Function.Bijective (T.euler hC.suspension hV (hC.smashObj E hcof X)) := by
  obtain ⟨r, hr⟩ := hE.exists_retraction_zeroSection_of_isLieGroup V hG hVS X.obj
  exact bijective_euler_of_retraction hC.suspension hV _ (ObjectProperty.homMk r) hr

end Retraction

end TopComb
