module

public import TopComb.AdditiveInvariant.Over.Counting
public import TopComb.GCW.AttachCells
public import TopComb.HomotopyRepresentations.TorusJoins.PushoutInvariance

/-!
# Attachments of equivariant cells as pushouts

A `G`-space obtained from a closed subspace `A` by attaching cells `G/H_j × Dⁿ` is the pushout of
`∐ G/H_j × S^{n-1} → ∐ G/H_j × Dⁿ` with the attaching map. The first map is a `G`-cofibration.
So the `G`-homotopy type of the space depends only on the homotopy type of `A` and the homotopy
class of the attaching map. A map `∐ G/H_j × S^{n-1} → Y` into a `G`-complex is homotopic to a map
into the skeleton of dimension `n - 1`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory Metric

namespace TopComb

universe u

local notation "I" => unitInterval

variable {G : Type u} [Group G] [TopologicalSpace G] {ι : Type u} (H : ι → Subgroup G) (n : ℕ)

/-- `G` acts on the boundaries of the cells through the factors `G/H_j`. -/
instance CellBoundary.instMulAction : MulAction G (CellBoundary H n) where
  smul g q := ⟨q.1, (g • q.2.1, q.2.2)⟩
  one_smul := by
    rintro ⟨j, a, x⟩
    exact congrArg (fun a ↦ (⟨j, (a, x)⟩ : CellBoundary H n)) (one_smul G a)
  mul_smul g g' := by
    rintro ⟨j, a, x⟩
    exact congrArg (fun a ↦ (⟨j, (a, x)⟩ : CellBoundary H n)) (mul_smul g g' a)

variable [IsTopologicalGroup G]

instance CellBoundary.instContinuousSMul : ContinuousSMul G (CellBoundary H n) := by
  refine ⟨continuous_prod_sigma_iff.2 fun j ↦ ?_⟩
  change Continuous fun p : G × ((G ⧸ H j) × sphere (0 : Fin n → ℝ) 1) ↦
    (⟨j, (p.1 • p.2.1, p.2.2)⟩ : Σ j, (G ⧸ H j) × sphere (0 : Fin n → ℝ) 1)
  exact continuous_sigmaMk.comp ((continuous_fst.smul (continuous_fst.comp continuous_snd)).prodMk
    (continuous_snd.comp continuous_snd))

namespace GSpaceCat

/-- The `G`-space `∐ G/H_j × Dⁿ`. -/
abbrev cells : GSpaceCat G := ⟨CellSum H n⟩

/-- The `G`-space `∐ G/H_j × S^{n-1}`. -/
abbrev cellSpheres : GSpaceCat G := ⟨CellBoundary H n⟩

/-- The inclusion of the boundaries. -/
def cellIncl : cellSpheres H n ⟶ cells H n where
  toFun := ⟨CellBoundary.incl H n, (CellBoundary.isEmbedding_incl H n).continuous⟩
  map_smul _ _ := rfl

variable {H n}

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem cells_induction {p : CellSum H n → Prop} (h : ∀ j (g : G) x, p ⟨j, ((g : G ⧸ H j), x)⟩)
    (q) : p q := by
  obtain ⟨j, a, x⟩ := q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  exact h j g x

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem cellSpheres_induction {p : CellBoundary H n → Prop}
    (h : ∀ j (g : G) x, p ⟨j, ((g : G ⧸ H j), x)⟩) (q) : p q := by
  obtain ⟨j, a, x⟩ := q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  exact h j g x

/-- Families of maps `Φ_j : W × Dⁿ → T^{H_j}` are maps `W × ∐ G/H_j × Dⁿ → T`. -/
theorem exists_cellsMap {W D T : Type*} [TopologicalSpace W] [TopologicalSpace D]
    [TopologicalSpace T] [MulAction G T] [ContinuousSMul G T] (Φ : ι → C(W × D, T))
    (hΦ : ∀ j, ∀ h ∈ H j, ∀ p, h • Φ j p = Φ j p) :
    ∃ F : C(W × Σ j, (G ⧸ H j) × D, T),
      (∀ w j (g : G) x, F (w, ⟨j, ((g : G ⧸ H j), x)⟩) = g • Φ j (w, x)) ∧
      ∀ w (g : G) j a x, F (w, ⟨j, (g • a, x)⟩) = g • F (w, ⟨j, (a, x)⟩) := by
  choose Ψ hΨ hΨG using fun j => exists_orbitProd_hom (Φ j) (hΦ j)
  refine ⟨⟨fun p => Ψ p.2.1 (p.2.2.1, (p.1, p.2.2.2)), continuous_prod_sigma_iff.mpr fun j => ?_⟩,
    fun w j g x => hΨ j g (w, x), fun w g j a x => hΨG j g a (w, x)⟩
  exact (Ψ j).continuous.comp (by fun_prop :
    Continuous fun p : W × ((G ⧸ H j) × D) => (p.2.1, (p.1, p.2.2)))

/-- The inclusion of the boundaries of the cells is a `G`-cofibration. -/
theorem isGCofibration_cellIncl : IsGCofibration (cellIncl H n) := by
  intro T f h h0 hG
  have key : ∀ j, ∃ Φ : C(I × CubeDisk n, T), (∀ k ∈ H j, ∀ p, k • Φ p = Φ p) ∧
      (∀ x, Φ (0, x) = f.toFun ⟨j, ((1 : G) : G ⧸ H j), x⟩) ∧
      ∀ t (x : CubeDisk n) (hx : x.1 ∈ sphere (0 : Fin n → ℝ) 1),
        Φ (t, x) = h (t, ⟨j, ((1 : G) : G ⧸ H j), ⟨x.1, hx⟩⟩) := by
    intro j
    have hone (k : G) (hk : k ∈ H j) : k • ((1 : G) : G ⧸ H j) = ((1 : G) : G ⧸ H j) :=
      (QuotientGroup.eq.2 (by simpa using hk)).symm
    have hf : ∀ x, f.toFun (⟨j, ((1 : G) : G ⧸ H j), x⟩ : CellSum H n) ∈
        MulAction.fixedPoints (H j) T := fun x k => by
      refine (f.map_smul k.1 _).symm.trans (congrArg f.toFun ?_)
      exact congrArg (fun a => (⟨j, a, x⟩ : CellSum H n)) (hone k.1 k.2)
    have hh : ∀ t x, h (t, (⟨j, ((1 : G) : G ⧸ H j), x⟩ : CellBoundary H n)) ∈
        MulAction.fixedPoints (H j) T := fun t x k => by
      refine (hG t k.1 _).symm.trans (congrArg (fun q => h (t, q)) ?_)
      exact congrArg (fun a => (⟨j, a, x⟩ : CellBoundary H n)) (hone k.1 k.2)
    obtain ⟨Φ, hΦ0, hΦ⟩ := (TauCeti.hasHomotopyExtensionProperty_sphere_closedBall
      (E := Fin n → ℝ)).exists_extension_of_isClosed
      (isClosed_sphere.preimage continuous_subtype_val)
      (⟨fun x => ⟨_, hf x⟩, Continuous.subtype_mk (f.toFun.continuous.comp
        (continuous_sigmaMk.comp (by fun_prop))) _⟩ : C(CubeDisk n, MulAction.fixedPoints (H j) T))
      ⟨fun p => ⟨_, hh p.1 ⟨p.2.1.1, p.2.2⟩⟩, Continuous.subtype_mk (h.continuous.comp
        (continuous_fst.prodMk (continuous_sigmaMk.comp (by fun_prop)))) _⟩
      fun x => Subtype.ext (h0 _)
    refine ⟨⟨fun p => (Φ p).1, by fun_prop⟩, fun k hk p => (Φ p).2 ⟨k, hk⟩,
      fun x => congrArg Subtype.val (hΦ0 x), fun t x hx => congrArg Subtype.val (hΦ t ⟨x, hx⟩)⟩
  choose Φ hΦ hΦ0 hΦ1 using key
  obtain ⟨F, hF, hFG⟩ := exists_cellsMap Φ hΦ
  refine ⟨F, fun q => ?_, fun t g q => hFG t g _ _ _, fun t q => ?_⟩
  · induction q using cells_induction with
    | h j g x =>
      refine (hF 0 j g x).trans ?_
      rw [hΦ0]
      refine (f.map_smul g _).symm.trans (congrArg f.toFun ?_)
      change (⟨j, ((g * 1 : G) : G ⧸ H j), x⟩ : CellSum H n) = _
      rw [mul_one]
  · induction q using cellSpheres_induction with
    | h j g x =>
      refine (hF t j g _).trans ?_
      rw [hΦ1 j t _ x.2]
      refine (hG t g _).symm.trans (congrArg (fun q => h (t, q)) ?_)
      change (⟨j, ((g * 1 : G) : G ⧸ H j), x⟩ : CellBoundary H n) = _
      rw [mul_one]

/-! ### The pushout -/

section Pushout

variable {A P : GSpaceCat.{u} G} {i : A ⟶ P} (hi : IsClosedEmbedding i.toFun)
  (c : GCellAttachment.{u, u, u} G (range i.toFun) (univ : Set P) n) (e : ι ≃ c.ι)
  (he : ∀ j, c.isotropy (e j) = H j)
include hi he

/-- The space obtained by attaching cells is a pushout. -/
theorem exists_isPushout_of_attachment : ∃ (l : cellSpheres H n ⟶ A) (J : cells H n ⟶ P),
    IsPushout (cellIncl H n) l J i ∧
    (∀ j (g : G) x, J.toFun ⟨j, ((g : G ⧸ H j), x)⟩ = g • c.charMap (e j) x) ∧
    ∀ q, i.toFun (l.toFun q) = J.toFun ((cellIncl H n).toFun q) := by
  classical
  obtain ⟨F, hF, hFG⟩ := exists_cellsMap (H := H) (W := PUnit.{u + 1}) (fun j =>
    (c.charMap (e j)).comp ContinuousMap.snd) (fun j h hh p => c.smul_charMap (e j) h
      ((he j).symm ▸ hh) p.2)
  let J : cells H n ⟶ P := ⟨F.comp ⟨fun q => (⟨⟩, q), by fun_prop⟩, fun g q => hFG _ g _ _ _⟩
  have hJ : ∀ j (g : G) x, J.toFun ⟨j, ((g : G ⧸ H j), x)⟩ = g • c.charMap (e j) x :=
    fun j g x => hF _ j g x
  have hJA : ∀ q, J.toFun ((cellIncl H n).toFun q) ∈ range i.toFun := fun q => by
    induction q using cellSpheres_induction with
    | h j g x =>
      refine (hJ j g _).symm ▸ (c.smul_charMap_mem_base_iff _ g _).mpr ?_
      exact mem_sphere_zero_iff_norm.mp x.2
  let ei := hi.isEmbedding.toHomeomorph
  let l₀ : C(cellSpheres H n, A) := ⟨fun q => ei.symm ⟨_, hJA q⟩, by fun_prop⟩
  have hl₀ : ∀ q, i.toFun (l₀ q) = J.toFun ((cellIncl H n).toFun q) := fun q =>
    congrArg Subtype.val (ei.apply_symm_apply ⟨_, hJA q⟩)
  let l : cellSpheres H n ⟶ A := ⟨l₀, fun g q => hi.injective (by
    rw [hl₀, i.map_smul, hl₀, (cellIncl H n).map_smul, J.map_smul])⟩
  have hl : ∀ q, i.toFun (l.toFun q) = J.toFun ((cellIncl H n).toFun q) := hl₀
  have w : cellIncl H n ≫ J = l ≫ i := hom_ext_apply fun q => (hl q).symm
  refine ⟨l, J, ?_, hJ, hl⟩
  have hsurj : ∀ p, p ∉ range i.toFun → ∃ q, J.toFun q = p := fun p hp => by
    obtain ⟨j, g, x, -, rfl⟩ := c.exists_eq p trivial hp
    exact ⟨⟨e.symm j, ((g : G ⧸ H _), x)⟩, (hJ _ g x).trans (by rw [e.apply_symm_apply])⟩
  have hinj : ∀ q q', J.toFun q = J.toFun q' → J.toFun q ∉ range i.toFun → q = q' := by
    intro q q' h hq
    have hq' := h ▸ hq
    induction q using cells_induction with | h j g x =>
    induction q' using cells_induction with | h j' g' x' =>
    rw [hJ, c.smul_charMap_mem_base_iff] at hq hq'
    rw [hJ, hJ] at h
    obtain ⟨h₁, rfl, h₂⟩ := c.injective (x.norm_le_one.lt_of_ne hq) (x'.norm_le_one.lt_of_ne hq') h
    obtain rfl := e.injective h₁
    rw [he] at h₂
    rw [QuotientGroup.eq.mpr h₂]
  have hbd : ∀ q, J.toFun q ∈ range i.toFun → ∃ q', (cellIncl H n).toFun q' = q := fun q hq => by
    induction q using cells_induction with | h j g x =>
    rw [hJ, c.smul_charMap_mem_base_iff] at hq
    exact ⟨⟨j, ((g : G ⧸ H j), ⟨x.1, mem_sphere_zero_iff_norm.mpr hq⟩)⟩, rfl⟩
  have key : ∀ (T : GSpaceCat.{u} G) (u : cells H n ⟶ T) (v : A ⟶ T), cellIncl H n ≫ u = l ≫ v →
      ∃ d : P ⟶ T, J ≫ d = u ∧ i ≫ d = v := by
    intro T u v huv
    have huv' : ∀ q, u.toFun ((cellIncl H n).toFun q) = v.toFun (l.toFun q) := fun q ↦
      congrArg (fun f : cellSpheres H n ⟶ T ↦ f.toFun q) huv
    let F : P → T := fun p ↦ if h : p ∈ range i.toFun then v.toFun h.choose
      else u.toFun (hsurj p h).choose
    have hF₂ : ∀ y, F (i.toFun y) = v.toFun y := fun y => by
      have h : i.toFun y ∈ range i.toFun := ⟨y, rfl⟩
      simp only [F, h, ↓reduceDIte]
      exact congrArg v.toFun (hi.injective h.choose_spec)
    have hF₁ : ∀ q, F (J.toFun q) = u.toFun q := fun q => by
      by_cases h : J.toFun q ∈ range i.toFun
      · obtain ⟨q', rfl⟩ := hbd q h
        rw [← hl, hF₂, huv']
      · simp only [F, h, ↓reduceDIte]
        have hs := (hsurj _ h).choose_spec
        exact congrArg u.toFun (hinj _ _ hs (hs.symm ▸ h))
    have hFc : Continuous F := by
      rw [← continuousOn_univ]
      refine c.continuousOn_of hi.isClosed_range ?_ fun j => ?_
      · rw [continuousOn_iff_continuous_domRestrict, ← ei.comp_continuous_iff']
        exact v.toFun.continuous.congr fun y => (hF₂ y).symm
      · refine ((u.toFun.continuous.comp (continuous_sigmaMk (σ := fun j =>
          (G ⧸ H j) × CubeDisk n) (i := e.symm j))).comp
          (QuotientGroup.continuous_mk.prodMap continuous_id)).congr fun p => ?_
        refine (hF₁ _).symm.trans (congrArg F ((hJ _ p.1 p.2).trans ?_))
        rw [e.apply_symm_apply]
        rfl
    refine ⟨⟨⟨F, hFc⟩, fun g p ↦ ?_⟩, hom_ext_apply hF₁, hom_ext_apply hF₂⟩
    change F (g • p) = g • F p
    by_cases hp : p ∈ range i.toFun
    · obtain ⟨y, rfl⟩ := hp
      rw [← i.map_smul, hF₂, hF₂, v.map_smul]
    · obtain ⟨q, rfl⟩ := hsurj p hp
      rw [← J.map_smul, hF₁, hF₁, u.map_smul]
  refine ⟨⟨w⟩, ⟨Limits.PushoutCocone.IsColimit.mk w (fun s ↦ (key _ s.inl s.inr s.condition).choose)
    (fun s ↦ (key _ s.inl s.inr s.condition).choose_spec.1)
    (fun s ↦ (key _ s.inl s.inr s.condition).choose_spec.2) fun s m hm₁ hm₂ ↦ ?_⟩⟩
  obtain ⟨hd₁, hd₂⟩ := (key _ s.inl s.inr s.condition).choose_spec
  refine hom_ext_apply fun p ↦ ?_
  by_cases hp : p ∈ range i.toFun
  · obtain ⟨y, rfl⟩ := hp
    exact congrArg (fun f : A ⟶ s.pt ↦ f.toFun y) (hm₂.trans hd₂.symm)
  · obtain ⟨q, rfl⟩ := hsurj p hp
    exact congrArg (fun f : cells H n ⟶ s.pt ↦ f.toFun q) (hm₁.trans hd₁.symm)

end Pushout

/-! ### Cellular attaching maps -/

section Cellular

open TauCeti in
/-- The unit sphere of `ℝⁿ` is a complex of dimension less than `n`. -/
theorem exists_sphere_complex (n : ℕ) : ∃ (E : Type u) (_ : TopologicalSpace E) (S : Set E)
    (K : GCWComplex.{u, u} PUnit.{u + 1} S), K.skeletonLT n = S ∧
      Nonempty (S ≃ₜ sphere (0 : Fin n → ℝ) 1) := by
  let E := EuclideanSpace ℝ (ULift.{u} (Fin n))
  have : ContinuousSMul PUnit.{u + 1} E := ⟨continuous_snd⟩
  let L : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Equiv.ulift
  obtain ⟨θ, hθ⟩ := exists_homeomorph_ball_cubeDisk n
  have hs : Nonempty (sphere (0 : E) 1 ≃ₜ sphere (0 : Fin n → ℝ) 1) := by
    let a : sphere (0 : E) 1 ≃ₜ {x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 // ‖x.1‖ = 1} :=
      { toFun := fun x => ⟨⟨L x.1, by simp [mem_sphere_zero_iff_norm.mp x.2]⟩,
          (L.norm_map _).trans (mem_sphere_zero_iff_norm.mp x.2)⟩
        invFun := fun x => ⟨L.symm x.1.1, mem_sphere_zero_iff_norm.mpr
          ((L.symm.norm_map _).trans x.2)⟩
        left_inv := fun x => Subtype.ext (L.symm_apply_apply _)
        right_inv := fun x => Subtype.ext (Subtype.ext (L.apply_symm_apply _)) }
    let b : {x : CubeDisk n // ‖x.1‖ = 1} ≃ₜ sphere (0 : Fin n → ℝ) 1 :=
      { toFun := fun x => ⟨x.1.1, mem_sphere_zero_iff_norm.mpr x.2⟩
        invFun := fun x => ⟨⟨x.1, sphere_subset_closedBall x.2⟩, mem_sphere_zero_iff_norm.mp x.2⟩
        left_inv := fun x => rfl
        right_inv := fun x => rfl }
    exact ⟨a.trans ((θ.subtype fun x => (hθ x).symm).trans b)⟩
  have hsph (C : CWComplex (sphere (0 : E) 1)) :
      IsCellularAction PUnit.{u + 1} (sphere (0 : E) 1) :=
    ⟨fun g n i ↦ ⟨i, Set.ext fun x ↦ ⟨fun ⟨y, hy, h⟩ ↦ (show y = x from h) ▸ hy,
      fun hx ↦ ⟨x, hx, rfl⟩⟩⟩, fun _ _ _ _ _ _ ↦ rfl⟩
  cases n with
  | zero =>
    have h0 : sphere (0 : E) 1 = ∅ := sphere_eq_empty_of_subsingleton one_ne_zero
    let R : CWComplex (∅ : Set E) := .OfDiscreteClosed ⟨inferInstance⟩ isClosed_empty
    let C : CWComplex (sphere (0 : E) 1) := h0 ▸ R
    refine ⟨E, inferInstance, sphere 0 1, (hsph C).toGCWComplex, ?_, hs⟩
    rw [RelGCWComplex.skeletonLT_zero, h0]
  | succ n =>
    have h : Fintype.card (ULift.{u} (Fin (n + 1))) = n + 1 := by simp
    let C : CWComplex (sphere (0 : E) 1) := sphereCWComplex h
    refine ⟨E, inferInstance, sphere 0 1, (hsph C).toGCWComplex, ?_, hs⟩
    refine (RelGCWComplex.skeletonLT_subset _ _).antisymm fun x hx => ?_
    rw [← Topology.CWComplex.union (C := sphere (0 : E) 1)] at hx
    obtain ⟨k, l, hl⟩ := mem_iUnion₂.1 hx
    refine Topology.RelCWComplex.skeletonLT_mono ?_
      (Topology.RelCWComplex.closedCell_subset_skeletonLT k l hl)
    have : k < n + 1 := by
      by_contra hk
      exact (isEmpty_cell_sphereCWComplex h (not_lt.1 hk)).false l
    exact_mod_cast this

variable [LocallyCompactSpace G]

/-- A map `∐ G/H_j × S^{n-1} → Y` into a `G`-complex is homotopic to a map into the skeleton of
dimension `n - 1`. -/
theorem exists_cellular_attachingMap (hH : ∀ j, IsClosed (H j : Set G)) {Y : GSpaceCat.{u} G}
    (K : GCWComplex.{u, u} G (univ : Set Y)) (l : cellSpheres H n ⟶ Y) :
    ∃ l' : cellSpheres H n ⟶ Y, GHomotopic l l' ∧ ∀ q, l'.toFun q ∈ K.skeletonLT n := by
  obtain ⟨E, _, S, L, hL, ⟨s⟩⟩ := exists_sphere_complex.{u} n
  have key : ∀ j, ∃ F : C(I × ((G ⧸ H j) × sphere (0 : Fin n → ℝ) 1), Y),
      (∀ t (g : G) a x, F (t, (g • a, x)) = g • F (t, (a, x))) ∧
      (∀ p, F (0, p) = l.toFun ⟨j, p⟩) ∧ ∀ p, F (1, p) ∈ K.skeletonLT n := by
    intro j
    let R : SubMulAction G (OrbitProd (H j) E) := ⟨{p | p.2 ∈ S}, fun _ _ hp ↦ hp⟩
    let M₀ : RelGCWComplex G (R : Set (OrbitProd (H j) E)) ∅ := L.orbitProd (hH j)
    let M : GCWComplex G (univ : Set R) := (RelGCWComplex.toSubtype M₀).copy rfl
      preimage_empty.symm
    have hM : ∀ x, x ∈ M.skeletonLT n := fun x => by
      change x.1.2 ∈ L.skeletonLT n
      rw [hL]
      exact x.2
    let r : R ≃ₜ (G ⧸ H j) × sphere (0 : Fin n → ℝ) 1 :=
      (OrbitProd.restrictHomeomorph (H j) E S).trans ((Homeomorph.refl _).prodCongr s)
    have hr : ∀ (g : G) x, r (g • x) = (g • (r x).1, (r x).2) := fun _ _ => rfl
    have hr' : ∀ (g : G) a x, r.symm (g • a, x) = g • r.symm (a, x) := fun g a x => by
      rw [r.symm_apply_eq, hr, r.apply_symm_apply]
    obtain ⟨F, hFG, hF0, hF1⟩ := M.exists_cellular_homotopy K
      (l.toFun.comp ⟨fun x => ⟨j, r x⟩, continuous_sigmaMk.comp r.continuous⟩)
      fun g x => l.map_smul g ⟨j, r x⟩
    refine ⟨F.comp ⟨fun p => (p.1, r.symm p.2), by fun_prop⟩, fun t g a x => ?_, fun p => ?_,
      fun p => ?_⟩
    · change F (t, r.symm (g • a, x)) = g • F (t, r.symm (a, x))
      rw [hr', hFG]
    · change F (0, r.symm p) = _
      rw [hF0]
      change l.toFun ⟨j, r (r.symm p)⟩ = _
      rw [r.apply_symm_apply]
    · change F (1, r.symm p) ∈ _
      cases n with
      | zero =>
        have := hM (r.symm p)
        rw [M.skeletonLT_zero] at this
        exact this.elim
      | succ n => exact hF1 n _ (hM _)
  choose F hFG hF0 hF1 using key
  let Φ : C(I × CellBoundary H n, Y) := ⟨fun p => F p.2.1 (p.1, p.2.2),
    continuous_prod_sigma_iff.mpr fun j => (F j).continuous⟩
  have hΦG : ∀ t (g : G) q, Φ (t, g • q) = g • Φ (t, q) := fun t g q => hFG q.1 t g q.2.1 q.2.2
  exact ⟨⟨Φ.comp ⟨fun q => (1, q), by fun_prop⟩, fun g q => hΦG 1 g q⟩,
    ⟨⟨Φ, fun q => hF0 q.1 q.2, fun q => rfl⟩, hΦG⟩, fun q => hF1 q.1 q.2⟩

end Cellular

end GSpaceCat

end TopComb
